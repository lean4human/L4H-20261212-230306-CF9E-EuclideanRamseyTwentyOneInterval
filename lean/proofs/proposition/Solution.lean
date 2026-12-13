import Target
import RamseyGap.Stability
import RamseyTwentyOne.Center

theorem wishpool_solution : wishpool_target_prop := by
  have center := RamseyTwentyOne.center
  refine ⟨center, ?_⟩
  intro u hu
  have stability := RamseyGap.max_stability (p := 33) (m := 21)
    (by norm_num) (by decide) u (3/10)
  norm_num at stability
  rw [center] at stability
  have distance : |u - 3/10| ≤ (11 : ℝ)/700 :=
    abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  linarith only [(abs_le.mp stability).2, distance]
