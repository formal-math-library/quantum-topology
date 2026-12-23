import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.ModuleFunctors

/-!
# Cocontinuous functors of two vector spaces

A transformation between functors of two vector spaces that are cocontinuous and linear in each
variable is determined by its component at the ground field, and every map between the values at
the ground field comes from one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits PrTensor

open ComplementaryLemmas.ModuleFunctors

universe u

namespace ComplementaryLemmas.TwoVariables

variable {k : Type u} [Field k] {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {T T' : ModuleCat.{u} k ⥤ ModuleCat.{u} k ⥤ L}

/-- Maps out of the value of a cocontinuous functor agree as soon as they agree after the images of
all vectors. -/
theorem hom_ext_of_element {G : ModuleCat.{u} k ⥤ L} (hG : IsCocontinuousLinear k G)
    {V : ModuleCat.{u} k} {Z : L} {f g : G.obj V ⟶ Z}
    (h : ∀ v : V, G.map (element v) ≫ f = G.map (element v) ≫ g) : f = g := by
  have := hG.2.2
  exact Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit G _ _
    (PrTensorLemmas.isColimitCofanBasis (Module.Free.chooseBasis k V))) _ _ fun i => h _

/-- Transformations out of a functor cocontinuous in each variable agree as soon as they agree at
the ground field. -/
theorem natTrans_ext (hT : IsCocontinuousBilinear k T) {α β : T ⟶ T'}
    (h : (α.app (ModuleCat.of k k)).app (ModuleCat.of k k) =
      (β.app (ModuleCat.of k k)).app (ModuleCat.of k k)) : α = β := by
  have h₁ : α.app (ModuleCat.of k k) = β.app (ModuleCat.of k k) :=
    have := (hT.1 (ModuleCat.of k k)).2.2
    natTrans_ext_of_app_ring h
  ext V W
  have := (hT.2 W).2.2
  have h₂ : ((flipFunctor _ _ _).map α).app W = ((flipFunctor _ _ _).map β).app W :=
    natTrans_ext_of_app_ring (G := T.flip.obj W) (G' := T'.flip.obj W)
      (congrArg (fun θ => θ.app W) h₁)
  exact congrArg (fun θ => θ.app V) h₂

/-- Every map between the values at the ground field of two cocontinuous linear functors extends to
a transformation. -/
theorem exists_natTrans_app_field [HasColimitsOfSize.{u, u} L] {G G' : ModuleCat.{u} k ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (f : G.obj (ModuleCat.of k k) ⟶ G'.obj (ModuleCat.of k k)) :
    ∃ α : G ⟶ G', α.app (ModuleCat.of k k) = f := by
  have := hG.1
  have := hG.2.1
  have := hG'.1
  have := hG'.2.1
  refine exists_natTrans_app_ring hG hG' f fun a => ?_
  have h : element (M := ModuleCat.of k k) a = a • 𝟙 (ModuleCat.of k k) :=
    ModuleCat.hom_ext (LinearMap.ext_ring (mul_comm (1 : k) a))
  rw [h, Functor.map_smul, Functor.map_smul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id]

/-- Every map between the values at the ground field extends to a transformation. -/
theorem exists_natTrans [HasColimitsOfSize.{u, u} L] (hT : IsCocontinuousBilinear k T)
    (hT' : IsCocontinuousBilinear k T')
    (f : (T.obj (ModuleCat.of k k)).obj (ModuleCat.of k k) ⟶
      (T'.obj (ModuleCat.of k k)).obj (ModuleCat.of k k)) :
    ∃ α : T ⟶ T', (α.app (ModuleCat.of k k)).app (ModuleCat.of k k) = f := by
  obtain ⟨α₁, hα₁⟩ :=
    exists_natTrans_app_field (hT.1 (ModuleCat.of k k)) (hT'.1 (ModuleCat.of k k)) f
  choose α₂ hα₂ using fun W =>
    exists_natTrans_app_field (hT.2 W) (hT'.2 W) (α₁.app W)
  refine ⟨(flipFunctor _ _ _).map (X := T.flip) (Y := T'.flip)
    { app := α₂, naturality := fun W W' g => ?_ }, ?_⟩
  · have := (hT.2 W).2.2
    refine natTrans_ext_of_app_ring ?_
    change (T.obj (ModuleCat.of k k)).map g ≫ (α₂ W').app (ModuleCat.of k k) =
      (α₂ W).app (ModuleCat.of k k) ≫ (T'.obj (ModuleCat.of k k)).map g
    rw [hα₂, hα₂, α₁.naturality]
  · exact (hα₂ (ModuleCat.of k k)).trans hα₁

/-- Every isomorphism between the values at the ground field extends to an isomorphism of
functors. -/
theorem exists_natIso [HasColimitsOfSize.{u, u} L] (hT : IsCocontinuousBilinear k T)
    (hT' : IsCocontinuousBilinear k T')
    (i : (T.obj (ModuleCat.of k k)).obj (ModuleCat.of k k) ≅
      (T'.obj (ModuleCat.of k k)).obj (ModuleCat.of k k)) :
    ∃ φ : T ≅ T', (φ.hom.app (ModuleCat.of k k)).app (ModuleCat.of k k) = i.hom := by
  obtain ⟨α, hα⟩ := exists_natTrans hT hT' i.hom
  obtain ⟨β, hβ⟩ := exists_natTrans hT' hT i.inv
  exact ⟨⟨α, β, natTrans_ext hT ((congrArg₂ (· ≫ ·) hα hβ).trans i.hom_inv_id),
    natTrans_ext hT' ((congrArg₂ (· ≫ ·) hβ hα).trans i.inv_hom_id)⟩, hα⟩

end ComplementaryLemmas.TwoVariables
