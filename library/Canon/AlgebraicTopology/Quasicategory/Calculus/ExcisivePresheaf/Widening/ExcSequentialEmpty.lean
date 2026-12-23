import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet.ExcisivePresheafWidening.ExcSequential

/-- The simplicial set with no simplices, as the empty subcomplex of `Δ[0]`. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- `emptySSet` has no simplices. -/
theorem emptySSet_false {m : SimplexCategoryᵒᵖ} (x : (emptySSet.{u}).obj m) : False := by
  simpa using x.2

/-- The family with one member, `emptySSet`. -/
abbrev emptyFamily : PUnit.{u + 1} → SSet.{u} := fun _ ↦ emptySSet.{u}

/-- `∏ C_s` has no vertex. -/
theorem prod_false (x : (∏ᶜ emptyFamily.{u}) _⦋0⦌) : False :=
  emptySSet_false ((Pi.π emptyFamily.{u} PUnit.unit).app _ x)

/-- The excluded instance, the dropped assumption: the member `emptySSet` has no finite
colimits (the empty diagram has no colimit cocone). -/
theorem not_hasFiniteColimits_emptySSet : ¬ HasFiniteColimits emptySSet.{u} := by
  intro h
  obtain ⟨c, -⟩ := h emptySSet.{u} (𝟙 _)
  exact emptySSet_false (coconeApex c)

/-- The excluded instance, the other dropped assumption: `emptySSet` is not differentiable (it has
no finite limits: the empty diagram has no colimit cocone in `emptySSet.op`). -/
theorem not_isDifferentiable_emptySSet : ¬ IsDifferentiable emptySSet.{u} := by
  rintro ⟨-, h, -⟩
  obtain ⟨c, -⟩ := h emptySSet.{u} (Subcomplex.isInitialBot.to _)
  exact emptySSet_false (emptySSet.{u}.opObjEquiv (coconeApex c))

/-- At that instance every functor `∏ C_s ⟶ D` is reduced in each variable. -/
theorem isReducedInEachVariable {D : SSet.{u}} (F : ∏ᶜ emptyFamily.{u} ⟶ D) :
    IsReducedInEachVariable emptyFamily F :=
  fun x _ ↦ (prod_false x).elim

/-- At that instance every functor `∏ C_s ⟶ D` is excisive in each variable. -/
theorem isExcisiveInEachVariable {D : SSet.{u}} (F : ∏ᶜ emptyFamily.{u} ⟶ D) :
    IsExcisiveInEachVariable emptyFamily (fun _ ↦ 1) F :=
  fun _ x ↦ (prod_false x).elim

/-- At that instance every functor `∏ C_s ⟶ D` preserves sequential colimits. -/
theorem preservesSequentialColimits {D : SSet.{u}} (F : ∏ᶜ emptyFamily.{u} ⟶ D) :
    PreservesSequentialColimits F :=
  fun _ c _ ↦ (prod_false (coconeApex c)).elim

/-- The declaration at the excluded instance: `Fun^?(∏ C_s, D)` holds every vertex of
`Fun(∏ C_s, D)`, though the member `emptySSet` has no finite colimits. -/
theorem mem_funReducedSequential (D : SSet.{u})
    (F : ((ihom (∏ᶜ emptyFamily.{u})).obj D) _⦋0⦌) :
    F ∈ (funReducedSequential emptyFamily.{u} D).obj (op ⦋0⦌) :=
  fun _ ↦ ⟨isReducedInEachVariable _, preservesSequentialColimits _⟩

/-- The declaration at the excluded instance: `Exc^?(∏ C_s, D)` holds every vertex of
`Fun(∏ C_s, D)`, though the member `emptySSet` has no finite colimits. -/
theorem mem_excSequential (D : SSet.{u})
    (F : ((ihom (∏ᶜ emptyFamily.{u})).obj D) _⦋0⦌) :
    F ∈ (excSequential emptyFamily.{u} D).obj (op ⦋0⦌) :=
  fun _ ↦ ⟨⟨isReducedInEachVariable _, isExcisiveInEachVariable _⟩,
    preservesSequentialColimits _⟩

end SSet.ExcisivePresheafWidening.ExcSequential
