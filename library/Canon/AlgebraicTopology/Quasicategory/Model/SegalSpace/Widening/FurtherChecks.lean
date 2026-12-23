import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace

universe v u

namespace SSet.CoherentIsoSwap

open CategoryTheory Limits Opposite Simplicial
open CategoryTheory.Functor (weightedLimFlipObjMap weightedLimFlipObjMap_comp
  weightedLimFlipObjMap_id)

/-- The functor of the free-living isomorphism that exchanges its two objects. -/
def swapFunctor : WalkingIso.{u} ⥤ WalkingIso.{u} :=
  Codiscrete.functor fun x ↦ ULift.up !x.as.down

/-- Exchanging the two objects of the free-living isomorphism twice is the identity. -/
lemma swapFunctor_comp_swapFunctor : swapFunctor.{u} ⋙ swapFunctor.{u} = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rcases x with ⟨⟨b⟩⟩
  cases b <;> rfl

/-- The swap automorphism `σ` of `coherentIso`: the nerve of the functor exchanging the two
objects of the free-living isomorphism. -/
def swap : coherentIso.{u} ⟶ coherentIso.{u} :=
  nerveMap swapFunctor

/-- The swap automorphism `σ` sends the vertex `x₀` to the vertex `x₁`. -/
lemma swap_app_x₀ : swap.{u}.app (op ⦋0⦌) coherentIso.x₀ = coherentIso.x₁ :=
  nerveMap_app_mk₀ _ _

/-- The swap automorphism `σ` is an involution: `σ ≫ σ = 𝟙`. -/
lemma swap_comp_swap : swap.{u} ≫ swap.{u} = 𝟙 _ := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ ?_)
  change ∀ x : ComposableArrows WalkingIso.{u} (unop n).len,
    (x ⋙ swapFunctor) ⋙ swapFunctor = x
  intro x
  rw [CategoryTheory.Functor.assoc, swapFunctor_comp_swapFunctor, CategoryTheory.Functor.comp_id]

/-- The swap automorphism `σ` of `coherentIso`, as an isomorphism (its own inverse). -/
def swapIso : coherentIso.{u} ≅ coherentIso.{u} where
  hom := swap
  inv := swap
  hom_inv_id := swap_comp_swap
  inv_hom_id := swap_comp_swap

/-- The swap automorphism `σ` of `coherentIso` carries the `x₀`-inclusion to the
`x₁`-inclusion: `yonedaEquiv.symm x₀ ≫ σ = yonedaEquiv.symm x₁`.
Module: `Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace`.
Catalogue: ht-def-rezk-object. -/
theorem yonedaEquiv_symm_x₀_comp_swap :
    yonedaEquiv.symm coherentIso.x₀ ≫ swap.{u} = yonedaEquiv.symm coherentIso.x₁ := by
  rw [yonedaEquiv_symm_comp, swap_app_x₀]

/-- The `x₁`-inclusion `Δ[0] ⟶ 𝕀`: the class holding the single map `yonedaEquiv.symm x₁`, the
other endpoint than the one `coherentIsoVertex` chooses. -/
def coherentIsoVertexOne : MorphismProperty SSet.{0} :=
  .ofHoms fun _ : Unit ↦ yonedaEquiv.symm coherentIso.x₁

/-- For a class `T` of maps respecting isomorphisms, `X` is `T`-local along the `x₁`-inclusion
`Δ[0] ⟶ 𝕀` exactly when it is `T`-local along `coherentIsoVertex` (the `x₀`-inclusion), by the
swap automorphism `σ` of `coherentIso`.
Module: `Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace`.
Catalogue: ht-def-rezk-object. -/
theorem isWeightedLocal_coherentIsoVertexOne_iff {ℳ : Type u} [Category.{v} ℳ]
    (T : MorphismProperty ℳ) [T.RespectsIso] (X : SimplicialObject ℳ) :
    Functor.IsWeightedLocal T coherentIsoVertexOne X ↔
      Functor.IsWeightedLocal T coherentIsoVertex X := by
  have key : ∀ [HasWeightedLimit (stdSimplex.obj ⦋0⦌) X] [HasWeightedLimit coherentIso.{0} X],
      (T (weightedLimFlipObjMap (yonedaEquiv.symm coherentIso.x₁) X) ↔
        T (weightedLimFlipObjMap (yonedaEquiv.symm coherentIso.x₀) X)) := by
    intro _ _
    have : IsIso (weightedLimFlipObjMap swap.{0} X) :=
      ⟨weightedLimFlipObjMap swap.{0} X, by
        rw [weightedLimFlipObjMap_comp, swap_comp_swap, weightedLimFlipObjMap_id],
        by rw [weightedLimFlipObjMap_comp, swap_comp_swap, weightedLimFlipObjMap_id]⟩
    rw [← yonedaEquiv_symm_x₀_comp_swap, ← weightedLimFlipObjMap_comp]
    exact MorphismProperty.cancel_left_of_respectsIso T _ _
  constructor
  · rintro h A B i ⟨⟩
    obtain ⟨_, _, hT⟩ := h _ (.mk ())
    exact ⟨inferInstance, inferInstance, key.1 hT⟩
  · rintro h A B i ⟨⟩
    obtain ⟨_, _, hT⟩ := h _ (.mk ())
    exact ⟨inferInstance, inferInstance, key.2 hT⟩

end SSet.CoherentIsoSwap
