import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet.ExcisivePresheafWidening.ExcFiltered

/-- The simplicial set with no simplices, as the empty subcomplex of `Δ[0]`. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- `emptySSet` has no simplices. -/
theorem emptySSet_false {m : SimplexCategoryᵒᵖ} (x : (emptySSet.{u}).obj m) : False := by
  simpa using x.2

/-- The excluded instance, the dropped assumption: in `emptySSet` not every small diagram has a
colimit cocone (the empty diagram has none: a cocone has an apex, a vertex of `emptySSet`). -/
theorem not_hasSmallColimits_emptySSet :
    ¬ ∀ (K : SSet.{u}) (_ : ∀ m, Small.{w} (K.obj m)) (p : K ⟶ emptySSet.{u}),
      ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c := by
  intro h
  obtain ⟨c, -⟩ := h emptySSet.{u}
    (fun m ↦ small_of_injective (β := PEmpty.{w + 1}) (f := fun x ↦ (emptySSet_false x).elim)
      (fun x ↦ (emptySSet_false x).elim)) (𝟙 _)
  exact emptySSet_false (coconeApex c)

/-- At that instance every functor `emptySSet ⟶ D` preserves small filtered colimits. -/
theorem preservesFilteredColimits_emptySSet {D : SSet.{u}} (F : emptySSet.{u} ⟶ D) :
    PreservesFilteredColimits.{w} F :=
  fun _ _ _ c _ _ ↦ (emptySSet_false (coconeApex c)).elim

/-- At that instance every functor `emptySSet ⟶ D` is `n`-excisive. -/
theorem isNExcisive_emptySSet (n : ℕ) {D : SSet.{u}} (F : emptySSet.{u} ⟶ D) :
    IsNExcisive n F :=
  fun q _ ↦ (emptySSet_false (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩))).elim

/-- The declaration at the excluded instance: `Exc^n_c(emptySSet, D)` is formed and every vertex
of `Fun(emptySSet, D)` lies in it, though `emptySSet` has no small colimits. -/
theorem mem_excFiltered_emptySSet (n : ℕ) (D : SSet.{u})
    (F : ((ihom emptySSet.{u}).obj D) _⦋0⦌) :
    F ∈ (excFiltered.{w} n emptySSet.{u} D).obj (op ⦋0⦌) :=
  fun _ ↦ ⟨isNExcisive_emptySSet n _, preservesFilteredColimits_emptySSet _⟩

end SSet.ExcisivePresheafWidening.ExcFiltered
