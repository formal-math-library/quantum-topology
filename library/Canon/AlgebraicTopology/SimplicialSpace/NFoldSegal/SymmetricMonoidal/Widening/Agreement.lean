import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal

namespace FinBasedSet

/-- The dictionary for `segalMorphism`: transported along
`Option (Fin m) ≃ Fin (m + 1)` (`none ↦ 0`, `some i ↦ i.succ`) at the source and at the target
`Option (Fin 1) ≃ Fin 2`, the underlying function of `segalMorphism m β` is the printed
`γ_{β+1} : {0, …, m} → {0, 1}`, `j ↦ 1` if `j = β + 1` and `j ↦ 0` otherwise.
Module: `Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.1.
Catalogue: qt-def-symmetric-monoidal-category-3. -/
theorem segalMorphism_transport_finSucc (m : ℕ) (β : Fin m) :
    (finSuccEquiv m).symm.arrowCongr (finSuccEquiv 1).symm (segalMorphism m β).hom.toFun =
      fun j => if j = β.succ then 1 else 0 := by
  funext j
  induction j using Fin.cases with
  | zero =>
    change (finSuccEquiv 1).symm ((segalMorphism m β).hom.toFun (finSuccEquiv m 0)) = _
    rw [finSuccEquiv_zero, if_neg (Fin.succ_ne_zero β).symm]
    rfl
  | succ i =>
    change (finSuccEquiv 1).symm ((segalMorphism m β).hom.toFun (finSuccEquiv m i.succ)) = _
    rw [finSuccEquiv_succ]
    change (finSuccEquiv 1).symm (if some i = some β then some 0 else none) = _
    by_cases h : i = β
    · subst h
      simp
    · rw [if_neg (by simpa using h), if_neg (by simpa using h)]
      rfl

/-- The dictionary pointwise: for `j : Fin (m + 1)` read as a point of `⟨m⟩` through
`finSuccEquiv m`, `segalMorphism m β` sends it to the point of `Option (Fin 1)` that reads as
`1` if `j = β + 1` and as `0` otherwise.
Module: `Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.1.
Catalogue: qt-def-symmetric-monoidal-category-3. -/
theorem segalMorphism_finSuccEquiv_apply (m : ℕ) (β : Fin m) (j : Fin (m + 1)) :
    (segalMorphism m β).hom.toFun (finSuccEquiv m j) =
      finSuccEquiv 1 (if j = β.succ then 1 else 0) := by
  have h := congrFun (segalMorphism_transport_finSucc m β) j
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply] at h
  rw [← h, Equiv.apply_symm_apply]

end FinBasedSet
