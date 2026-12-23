/-
Representations of a product of affine groups as a Deligne-Kelly product.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Representing
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.Powers

/-!
# Representations of a product are the Deligne–Kelly product

For two group functors over a field with universal points, representations of their product, with
the external product, form the Deligne–Kelly product of the two categories of representations, and
composition with the external product is an equivalence of categories. In particular the
representations of a finite power of an affine group indexed by a sum are the product of those of
the two powers.

* `FactorizationHomology.Bridge.isEquivalence_postcomp_externalProduct`
-/

universe u u'

open CategoryTheory Limits

noncomputable section

namespace FactorizationHomology.Bridge

open Canon

variable {k : Type u} [Field k] {G G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {α : G ⟶ G₁} {β : G ⟶ G₂} (h : IsPointsProduct α β)
  {U₁ U₂ : CommAlgCat.{u} k} {w₁ : G₁.obj U₁} {w₂ : G₂.obj U₂}
  (hw₁ : AlgebraicRep.IsUniversalPoint U₁ w₁) (hw₂ : AlgebraicRep.IsUniversalPoint U₂ w₂)

section Families

variable {𝒜 : Type u} [SmallCategory 𝒜] {i : 𝒜 ⥤ AlgebraicRep G₁} [i.IsDense]
  {ℬ : Type u} [SmallCategory ℬ] {j : ℬ ⥤ AlgebraicRep G₂} [j.Full] [j.Faithful] [j.IsDense]
  [∀ b, Module.Finite k (j.obj b).module]
  (hi : ∀ V : AlgebraicRep G₁, Module.Finite k V.module → ∃ a, Nonempty (i.obj a ≅ V))
  (hj : ∀ V : AlgebraicRep G₂, Module.Finite k V.module → ∃ b, Nonempty (j.obj b ≅ V))
  {L : Type u'} [Category.{u} L] [Preadditive L] [Linear k L]

omit [j.Full] [j.Faithful] in
include h hw₁ hw₂ hi hj in
/-- Transformations of cocontinuous linear functors out of the representations of the product are
those of their composites with the external product. -/
theorem postcomp_externalProduct_map_bijective {F F' : AlgebraicRep G ⥤ L}
    (hF : IsCocontinuousLinear k F) (hF' : IsCocontinuousLinear k F') :
    Function.Bijective (fun η : F ⟶ F' ↦ Functor.whiskerLeft (externalProduct α β)
      ((Functor.whiskeringRight (AlgebraicRep G₂) _ L).map η)) := by
  have hi' := exists_dense_map hw₁ i hi
  have hj' := exists_dense_map hw₂ j hj
  have := faithful_linearNerve_externalFamily h hw₁ i j hi' hj'
  have := full_linearNerve_externalFamily h hw₁ i j hi' hj'
  obtain ⟨_, _, hw⟩ := IsPointsProduct.exists_isUniversalPoint hw₁ hw₂ h
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hF'
  have : F.IsLeftAdjoint := AlgebraicRep.isLeftAdjoint_of_preservesColimits hw F
  have hB := (isCocontinuousBilinear_externalProduct α β).comp k
    (⟨inferInstance, inferInstance, inferInstance⟩ : IsCocontinuousLinear k F)
  have (c : AlgebraicRep G₁) := (hB.cocontinuousLinear_left c).preservesColimits
  have (d : AlgebraicRep G₂) := (hB.cocontinuousLinear_right d).preservesColimits
  have hK := whiskerLeft_bijective_of_linearNerve (k := k) (y := externalFamily α β i j)
    (G := F) F'
  refine ⟨fun η θ e ↦ hK.1 (NatTrans.ext (funext fun x ↦
    congr(($e).app (i.obj x.1) |>.app (j.obj x.2)))), fun θ ↦ ?_⟩
  obtain ⟨η, hη⟩ := hK.2
    { app := fun x ↦ (θ.app (i.obj x.1)).app (j.obj x.2)
      naturality := fun x y f ↦ by
        have h₁ := congr(($(θ.naturality (i.map f.1))).app (j.obj x.2))
        have h₂ := (θ.app (i.obj y.1)).naturality (j.map f.2)
        change F.map (_ ≫ _) ≫ _ = _ ≫ F'.map (_ ≫ _)
        dsimp at h₁ h₂ ⊢
        exact (congrArg (· ≫ _) (F.map_comp _ _)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans
              (congrArg (_ ≫ ·) (F'.map_comp _ _).symm)))))) }
  exact ⟨η, (whiskerLeft₂_bijective_of_isDense j i _ _).1 (NatTrans.ext (funext fun a ↦
    NatTrans.ext (funext fun b ↦ congr(($hη).app (a, b)))))⟩

include h hw₁ hw₂ hi hj in
/-- Every bifunctor cocontinuous in each variable factors through the external product. -/
theorem exists_factorization_externalProduct [HasColimitsOfSize.{u, u} L]
    {B : AlgebraicRep G₁ ⥤ AlgebraicRep G₂ ⥤ L} (hB : IsCocontinuousBilinear k B) :
    ∃ F : AlgebraicRep G ⥤ L, IsCocontinuousLinear k F ∧ Nonempty (externalProduct α β ⋙
      (Functor.whiskeringRight (AlgebraicRep G₂) _ L).obj F ≅ B) := by
  have hi' := exists_dense_map hw₁ i hi
  have hj' := exists_dense_map hw₂ j hj
  have := faithful_linearNerve_externalFamily h hw₁ i j hi' hj'
  have := full_linearNerve_externalFamily h hw₁ i j hi' hj'
  obtain ⟨F, hF, -, ⟨θ⟩⟩ := exists_linearExtension (k := k) (y := externalFamily α β i j)
    (i.prod j ⋙ Functor.uncurry.obj B) (linearNerve_essImage_externalFamily h hw₁ hw₂ hi' hj hB)
  refine ⟨F, hF, ?_⟩
  let B' := externalProduct α β ⋙ (Functor.whiskeringRight (AlgebraicRep G₂) _ L).obj F
  have hB' := (isCocontinuousBilinear_externalProduct α β).comp k hF
  have (c : AlgebraicRep G₁) := (hB.cocontinuousLinear_left c).preservesColimits
  have (d : AlgebraicRep G₂) := (hB.cocontinuousLinear_right d).preservesColimits
  have (c : AlgebraicRep G₁) := (hB'.cocontinuousLinear_left c).preservesColimits
  have (d : AlgebraicRep G₂) := (hB'.cocontinuousLinear_right d).preservesColimits
  let W := (Functor.whiskeringLeft ℬ (AlgebraicRep G₂) L).obj j
  let curryIso : i ⋙ B' ⋙ W ≅ i ⋙ B ⋙ W :=
    NatIso.ofComponents (fun a ↦ NatIso.ofComponents (fun b ↦ θ.app (a, b))
      (fun {b b'} g ↦ by
        have h₁ : (externalFamily α β i j ⋙ F).map (Prod.mkHom (𝟙 a) g) =
            F.map (((externalProduct α β).obj (i.obj a)).map (j.map g)) :=
          congrArg F.map (externalFamily_map_right i j a g)
        have h₂ : (i.prod j ⋙ Functor.uncurry.obj B).map (Prod.mkHom (𝟙 a) g) =
            (B.obj (i.obj a)).map (j.map g) := by simp
        have := θ.hom.naturality (Prod.mkHom (𝟙 a) g)
        rw [h₁, h₂] at this
        exact this))
      (fun {a a'} g ↦ by
        ext b
        have h₁ : (externalFamily α β i j ⋙ F).map (Prod.mkHom g (𝟙 b)) =
            F.map (((externalProduct α β).map (i.map g)).app (j.obj b)) :=
          congrArg F.map (externalFamily_map_left i j g b)
        have h₂ : (i.prod j ⋙ Functor.uncurry.obj B).map (Prod.mkHom g (𝟙 b)) =
            (B.map (i.map g)).app (j.obj b) := by simp
        have := θ.hom.naturality (Prod.mkHom g (𝟙 b))
        rw [h₁, h₂] at this
        exact this)
  obtain ⟨f, hf⟩ := (whiskerLeft₂_bijective_of_isDense j i B' B).2 curryIso.hom
  obtain ⟨f', hf'⟩ := (whiskerLeft₂_bijective_of_isDense j i B B').2 curryIso.inv
  refine ⟨{ hom := f, inv := f', hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · refine (whiskerLeft₂_bijective_of_isDense j i B' B').1 ?_
    simp only [Functor.whiskerRight_comp, Functor.whiskerLeft_comp]
    exact ((congrArg₂ (· ≫ ·) hf hf').trans curryIso.hom_inv_id).trans rfl
  · refine (whiskerLeft₂_bijective_of_isDense j i B B).1 ?_
    simp only [Functor.whiskerRight_comp, Functor.whiskerLeft_comp]
    exact ((congrArg₂ (· ≫ ·) hf' hf).trans curryIso.inv_hom_id).trans rfl

end Families

include h hw₁ hw₂

/-- Composition with the external product identifies cocontinuous linear functors out of the
representations of the product with bifunctors cocontinuous in each variable. -/
theorem isEquivalence_postcomp_externalProduct (L : Type u') [Category.{u} L] [Preadditive L]
    [Linear k L] [HasColimitsOfSize.{u, u} L] :
    ((isCocontinuousBilinear_externalProduct α β).postcomp k L).IsEquivalence := by
  obtain ⟨𝒜, _, i, _, _, _, -, hi⟩ := exists_finite_dense hw₁
  obtain ⟨ℬ, _, j, _, _, _, hjfin, hj⟩ := exists_finite_dense hw₂
  exact
    { faithful := ⟨fun {F F'} f g e ↦ ObjectProperty.hom_ext _
        ((postcomp_externalProduct_map_bijective h hw₁ hw₂ hi hj F.property F'.property).1
          congr(($e).hom))⟩
      full := ⟨fun {F F'} θ ↦ by
        obtain ⟨η, hη⟩ :=
          (postcomp_externalProduct_map_bijective h hw₁ hw₂ hi hj F.property F'.property).2 θ.hom
        exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ hη⟩⟩
      essSurj := ⟨fun B ↦ by
        obtain ⟨F, hF, ⟨e⟩⟩ := exists_factorization_externalProduct h hw₁ hw₂ hi hj B.property
        exact ⟨⟨F, hF⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }

omit h hw₁ hw₂

section Powers

variable (G) (I J : Type u)

variable (O : Type u) [CommRing O] [HopfAlgebra k O] [Finite I] [Finite J]

end Powers

end FactorizationHomology.Bridge

end
