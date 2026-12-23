import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence

universe v u w

namespace CategoryTheory

namespace AutoequivalenceUnitIff

open MonoidalCategory LaxMonoidalFunctor Functor.LaxMonoidal

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If the class of `X` is a unit of the monoid of isomorphism classes of a monoidal full
subcategory `P` of lax monoidal endofunctors of `C` (composition as tensor product), the
underlying functor of `X` is an equivalence of categories: an inverse class gives a quasi-inverse.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isEquivalence_of_isUnit (P : ObjectProperty (LaxMonoidalFunctor C C)) [P.IsMonoidal]
    (X : P.FullSubcategory) (hX : IsUnit (toSkeleton X)) : X.obj.toFunctor.IsEquivalence := by
  obtain ⟨u, hu⟩ := hX
  let Y := (fromSkeleton P.FullSubcategory).obj (u⁻¹).val
  have hY : toSkeleton Y = (u⁻¹).val := toSkeleton_fromSkeleton_obj _
  have e₁ : X ⊗ Y ≅ 𝟙_ _ := Skeleton.isoOfEq (by
    rw [Skeleton.toSkeleton_tensorObj, hY, ← Skeleton.one_eq, ← hu, Units.mul_inv])
  have e₂ : Y ⊗ X ≅ 𝟙_ _ := Skeleton.isoOfEq (by
    rw [Skeleton.toSkeleton_tensorObj, hY, ← Skeleton.one_eq, ← hu, Units.inv_mul])
  let f {A B : P.FullSubcategory} (i : A ≅ B) : A.obj.toFunctor ≅ B.obj.toFunctor :=
    { hom := i.hom.hom.hom
      inv := i.inv.hom.hom
      hom_inv_id := congrArg (fun t => t.hom.hom) i.hom_inv_id
      inv_hom_id := congrArg (fun t => t.hom.hom) i.inv_hom_id }
  exact (Equivalence.mk X.obj.toFunctor Y.obj.toFunctor (f e₂).symm (f e₁)).isEquivalence_functor

/-- Linearity-free: for a strong monoidal endofunctor `F` of `C`, the class of `F` is a unit of
the monoid of isomorphism classes of strong monoidal endofunctors iff `F` is an equivalence of
categories.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isUnit_toSkeleton_iff_isEquivalence (F : LaxMonoidalFunctor C C) (h : isStrong C F) :
    IsUnit (toSkeleton (⟨F, h⟩ : (isStrong C).FullSubcategory)) ↔ F.toFunctor.IsEquivalence := by
  refine ⟨isEquivalence_of_isUnit (isStrong C) ⟨F, h⟩, fun hE => ?_⟩
  have : IsIso (ε F.toFunctor) := h.1
  have : ∀ X Y, IsIso (μ F.toFunctor X Y) := h.2
  let e := F.toFunctor.asEquivalence
  let : e.functor.Monoidal := Functor.Monoidal.ofLaxMonoidal F.toFunctor
  let : e.inverse.Monoidal := e.inverseMonoidal
  have : e.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have hc : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
  have : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  have hu : NatTrans.IsMonoidal e.unitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv)
  have hG : isStrong C (LaxMonoidalFunctor.of e.inverse) :=
    ⟨inferInstanceAs (IsIso (ε e.inverse)), fun X Y => inferInstanceAs (IsIso (μ e.inverse X Y))⟩
  let X : (isStrong C).FullSubcategory := ⟨F, h⟩
  let Y : (isStrong C).FullSubcategory := ⟨_, hG⟩
  have hXY : X ⊗ Y ≅ 𝟙_ _ :=
    ObjectProperty.isoMk _ (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ e.counitIso hc)
  have hYX : Y ⊗ X ≅ 𝟙_ _ :=
    ObjectProperty.isoMk _ (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ e.unitIso.symm hu)
  refine ⟨⟨toSkeleton X, toSkeleton Y, ?_, ?_⟩, rfl⟩
  · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congr_toSkeleton_of_iso hXY
  · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congr_toSkeleton_of_iso hYX

/-- For a strong `k`-linear monoidal endofunctor `F` of a `k`-linear monoidal category `C`, the
class of `F` is a unit of the monoid of isomorphism classes of strong `k`-linear
monoidal endofunctors iff `F` is an equivalence of categories.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isUnit_toSkeleton_linear_iff_isEquivalence [Preadditive C] [Linear k C]
    (F : LaxMonoidalFunctor C C) (h : (isStrong C ⊓ isLinear k C) F) :
    IsUnit (toSkeleton (⟨F, h⟩ : (isStrong C ⊓ isLinear k C).FullSubcategory)) ↔
      F.toFunctor.IsEquivalence := by
  refine ⟨isEquivalence_of_isUnit (isStrong C ⊓ isLinear k C) ⟨F, h⟩, fun hE => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, ⟨hA, hL⟩⟩ := id h
  have : IsIso (ε F.toFunctor) := h₁
  have : ∀ X Y, IsIso (μ F.toFunctor X Y) := h₂
  let e := F.toFunctor.asEquivalence
  let : e.functor.Monoidal := Functor.Monoidal.ofLaxMonoidal F.toFunctor
  let : e.functor.Additive := hA
  let : e.functor.Linear k := hL
  let : e.inverse.Monoidal := e.inverseMonoidal
  have : e.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have hc : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
  have : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  have hu : NatTrans.IsMonoidal e.unitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv)
  have hG : (isStrong C ⊓ isLinear k C) (LaxMonoidalFunctor.of e.inverse) :=
    ⟨⟨inferInstanceAs (IsIso (ε e.inverse)), fun X Y => inferInstanceAs (IsIso (μ e.inverse X Y))⟩,
      ⟨e.inverse_additive, e.inverseLinear k⟩⟩
  let X : (isStrong C ⊓ isLinear k C).FullSubcategory := ⟨F, h⟩
  let Y : (isStrong C ⊓ isLinear k C).FullSubcategory := ⟨_, hG⟩
  have hXY : X ⊗ Y ≅ 𝟙_ _ :=
    ObjectProperty.isoMk _ (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ e.counitIso hc)
  have hYX : Y ⊗ X ≅ 𝟙_ _ :=
    ObjectProperty.isoMk _ (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ e.unitIso.symm hu)
  refine ⟨⟨toSkeleton X, toSkeleton Y, ?_, ?_⟩, rfl⟩
  · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congr_toSkeleton_of_iso hXY
  · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congr_toSkeleton_of_iso hYX

/-- The source's notion back, linearity-free: a lax monoidal endofunctor is a tensor
autoequivalence iff it is strong and an equivalence of categories.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isTensorAutoequivalence_iff (F : LaxMonoidalFunctor C C) :
    isTensorAutoequivalence C F ↔ ∃ _ : isStrong C F, F.toFunctor.IsEquivalence :=
  ⟨fun ⟨h, hu⟩ => ⟨h, (isUnit_toSkeleton_iff_isEquivalence F h).1 hu⟩,
    fun ⟨h, hE⟩ => ⟨h, (isUnit_toSkeleton_iff_isEquivalence F h).2 hE⟩⟩

/-- The source's notion back: a lax monoidal endofunctor of a `k`-linear monoidal category is a
`k`-linear tensor autoequivalence iff it is strong, `k`-linear and an equivalence of categories.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isLinearTensorAutoequivalence_iff [Preadditive C] [Linear k C]
    (F : LaxMonoidalFunctor C C) :
    isLinearTensorAutoequivalence k C F ↔
      ∃ _ : (isStrong C ⊓ isLinear k C) F, F.toFunctor.IsEquivalence :=
  ⟨fun ⟨h, hu⟩ => ⟨h, (isUnit_toSkeleton_linear_iff_isEquivalence F h).1 hu⟩,
    fun ⟨h, hE⟩ => ⟨h, (isUnit_toSkeleton_linear_iff_isEquivalence F h).2 hE⟩⟩

end AutoequivalenceUnitIff

end CategoryTheory
