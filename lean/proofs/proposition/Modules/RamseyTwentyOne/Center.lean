import RamseyTwentyOne.GapChecks

namespace RamseyTwentyOne

private theorem upper0 : gapCheck 33 3 10 45 7 0 = true := by
  decide +kernel

private theorem upper1 : gapCheck 33 3 10 45 7 1 = true := by
  decide +kernel

private theorem upper2 : gapCheck 33 3 10 45 7 2 = true := by
  decide +kernel

private theorem upper3 : gapCheck 33 3 10 45 7 3 = true := by
  decide +kernel

private theorem upper4 : gapCheck 33 3 10 45 7 4 = true := by
  decide +kernel

private theorem upper5 : gapCheck 33 3 10 45 7 5 = true := by
  decide +kernel

private theorem upper6 : gapCheck 33 3 10 45 7 6 = true := by
  decide +kernel

private theorem upper7 : gapCheck 33 3 10 45 7 7 = true := by
  decide +kernel

private theorem upper8 : gapCheck 33 3 10 45 7 8 = true := by
  decide +kernel

private theorem upper9 : gapCheck 33 3 10 45 7 9 = true := by
  decide +kernel

private theorem upper10 : gapCheck 33 3 10 45 7 10 = true := by
  decide +kernel

private theorem upper11 : gapCheck 33 3 10 45 7 11 = true := by
  decide +kernel

private theorem upper12 : gapCheck 33 3 10 45 7 12 = true := by
  decide +kernel

private theorem upper13 : gapCheck 33 3 10 45 7 13 = true := by
  decide +kernel

private theorem upper14 : gapCheck 33 3 10 45 7 14 = true := by
  decide +kernel

private theorem upper15 : gapCheck 33 3 10 45 7 15 = true := by
  decide +kernel

private theorem upper16 : gapCheck 33 3 10 45 7 16 = true := by
  decide +kernel

private theorem upper17 : gapCheck 33 3 10 45 7 17 = true := by
  decide +kernel

private theorem upper18 : gapCheck 33 3 10 45 7 18 = true := by
  decide +kernel

private theorem upper19 : gapCheck 33 3 10 45 7 19 = true := by
  decide +kernel

private theorem upper20 : gapCheck 33 3 10 45 7 20 = true := by
  decide +kernel

theorem center : ramseyMaxGap 33 21 (3/10) = 45/7 := by
  have upper : ∀ j : Fin 21, gapCheck 33 3 10 45 7 j.val = true := by
    intro j
    fin_cases j
    · exact upper0
    · exact upper1
    · exact upper2
    · exact upper3
    · exact upper4
    · exact upper5
    · exact upper6
    · exact upper7
    · exact upper8
    · exact upper9
    · exact upper10
    · exact upper11
    · exact upper12
    · exact upper13
    · exact upper14
    · exact upper15
    · exact upper16
    · exact upper17
    · exact upper18
    · exact upper19
    · exact upper20
  have lower : (45 : ℤ)*((10*(20-6) : ℕ) : ℤ) ≤
      (7 : ℤ)*gapTicks 33 3 10 21 6 20 9 := by
    decide +kernel
  simpa only [Nat.cast_ofNat, Nat.cast_one] using le_antisymm
    (maximum_le 33 3 10 45 7 (by decide) (by decide) (by decide) upper)
    (maximum_ge 33 3 10 45 7 6 20 9 (by decide) (by decide) (by decide) (by decide) lower)

end RamseyTwentyOne
