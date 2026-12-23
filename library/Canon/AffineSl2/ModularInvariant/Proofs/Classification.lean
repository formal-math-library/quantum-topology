import Canon.AffineSl2.ModularInvariant.Statements
import Canon.Lemmas.ModularInvariant.SlTwo.Classification
import Canon.Lemmas.ModularInvariant.SlTwo.MatrixCandidates

/-!
# Completeness of the list of modular invariants of affine `sl₂`
-/

open ModularInvariant.SlTwo

namespace AffineSl2

/-- The list of Cappelli, Itzykson and Zuber is complete.

Route: the Galois symmetry `ModularInvariant.SlTwo.IsInvariant.galois`, the vacuum row by
`ModularInvariant.SlTwo.IsInvariant.vacuumRow_cases` from the sign rule
`ModularInvariant.SlTwo.eq_of_sameSign`, then
`ModularInvariant.SlTwo.IsInvariant.eq_candA_or_candD_of_single`,
`ModularInvariant.SlTwo.IsInvariant.eq_candD_or_candE7_of_pair`,
`ModularInvariant.SlTwo.IsInvariant.eq_candE6` and `ModularInvariant.SlTwo.IsInvariant.eq_candE8`.
Departure: this is the proof of Gannon, in place of that of Cappelli, Itzykson and Zuber, to which
the source refers; it needs no basis of the matrices that commute with `S` and `T`. -/
theorem isModularInvariant_classification_proved (k : ℕ) (hk : 1 ≤ k)
    (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hZ : IsModularInvariant k Z) :
    Z = 1 ∨ (Even k ∧ Z = dSeriesMatrix k) ∨
      (∃ h : k = 10, Z = exceptionalE6.submatrix (Fin.cast (congrArg (· + 1) h))
        (Fin.cast (congrArg (· + 1) h))) ∨
      (∃ h : k = 16, Z = exceptionalE7.submatrix (Fin.cast (congrArg (· + 1) h))
        (Fin.cast (congrArg (· + 1) h))) ∨
      ∃ h : k = 28, Z = exceptionalE8.submatrix (Fin.cast (congrArg (· + 1) h))
        (Fin.cast (congrArg (· + 1) h)) := by
  obtain ⟨z, hz, rfl⟩ := exists_isInvariant hZ
  obtain ⟨C, hC, hzC⟩ := hz.classification (by omega)
  have hCeq : toMatrix k z = toMatrix k C := by
    ext a b
    simp [toMatrix, hzC (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)]
  rw [hCeq]
  rcases hC with rfl | ⟨h2, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact .inl (toMatrix_candA k)
  · have hk2 : Even k := Nat.even_iff.2 (by omega)
    exact .inr (.inl ⟨hk2, toMatrix_candD hk2⟩)
  · obtain rfl : k = 10 := by omega
    exact .inr (.inr (.inl ⟨rfl, toMatrix_candE6⟩))
  · obtain rfl : k = 16 := by omega
    exact .inr (.inr (.inr (.inl ⟨rfl, toMatrix_candE7⟩)))
  · obtain rfl : k = 28 := by omega
    exact .inr (.inr (.inr (.inr ⟨rfl, toMatrix_candE8⟩)))

end AffineSl2
