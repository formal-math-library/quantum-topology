import Canon.AlgebraicGeometry.IndCoh.Formalism
import Canon.Lemmas.ComplementaryLemmas.ArthurInduction.ExtendScalars

/-!
# Modules on affine schemes: pushforward and pullback

On affine schemes `Spec R`, i.e. on the opposite of the category of commutative rings, modules have
a pushforward along every map (restriction of scalars) and a pullback (extension of scalars), which
is left adjoint to the pushforward along every map and right adjoint to it along isomorphisms. Along
the projection of the affine line over `Spec R` to `Spec R` the pullback is not a right adjoint.

* `ComplementaryLemmas.affinePushforward`, `ComplementaryLemmas.affinePullback`: the two theories.
* `ComplementaryLemmas.affineProjectionFormula`: the pushforward is linear over the target.
* `ComplementaryLemmas.not_isRightAdjoint_affinePullback`: a pullback that is not a right adjoint.
-/

universe u

open AlgebraicGeometry CategoryTheory ModuleCat Opposite

namespace ComplementaryLemmas

/-- Modules on affine schemes with restriction of scalars as pushforward along every map. -/
noncomputable def affinePushforward :
    IndCohPushforward CommRingCat.{u}ᵒᵖ (fun X => ModuleCat.{u} X.unop) ⊤ where
  push f _ := restrictScalars f.unop.hom
  pushId X := restrictScalarsId X.unop
  pushComp f g _ _ := restrictScalarsComp g.unop.hom f.unop.hom
  pushComp_assoc _ _ _ _ _ _ _ := rfl
  pushComp_id_left _ _ _ := rfl
  pushComp_id_right _ _ _ := rfl

/-- Along an isomorphism of affine schemes the pushforward is also left adjoint to the pullback. -/
noncomputable def restrictExtendScalarsAdj {X Y : CommRingCat.{u}ᵒᵖ} (f : X ⟶ Y) [IsIso f] :
    restrictScalars.{u} f.unop.hom ⊣ extendScalars f.unop.hom :=
  haveI : (restrictScalars.{u} f.unop.hom).IsEquivalence :=
    inferInstanceAs (restrictScalars.{u}
      (asIso f.unop).commRingCatIsoToRingEquiv.toRingHom).IsEquivalence
  haveI := (extendRestrictScalarsAdj.{u} f.unop.hom).isEquivalence_left_of_isEquivalence_right
  (extendRestrictScalarsAdj.{u} f.unop.hom).toEquivalence.symm.toAdjunction

/-- Modules on affine schemes with extension of scalars as pullback: left adjoint to the pushforward
along every map, right adjoint to it along isomorphisms. -/
noncomputable def affinePullback :
    ExceptionalPullback affinePushforward.{u} (MorphismProperty.isomorphisms _) ⊤ where
  shriek f := extendScalars f.unop.hom
  shriekId X := extendScalarsId X.unop
  shriekComp f g := extendScalarsComp g.unop.hom f.unop.hom
  shriekComp_assoc f g h M :=
    (NatTrans.congr_app (extendScalars_assoc h.unop.hom g.unop.hom f.unop.hom) M).symm
  shriekComp_id_left f M := NatTrans.congr_app (extendScalars_comp_id f.unop.hom) M
  shriekComp_id_right f M := NatTrans.congr_app (extendScalars_id_comp f.unop.hom) M
  proper_le := le_top
  isOpen_le := le_rfl
  adjProper {_ _ f} hf :=
    haveI : IsIso f := hf
    restrictExtendScalarsAdj f
  adjOpen _ := extendRestrictScalarsAdj _

section Tensor

variable {X Y Z : CommRingCat.{u}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The pullback of modules on affine schemes is a braided monoidal functor. -/
noncomputable instance instBraidedAffinePullback : (affinePullback.{u}.shriek f).Braided :=
  braidedExtendScalars f.unop.hom

/-- The isomorphism of the pullback along an identity with the identity functor is monoidal. -/
theorem isMonoidal_affinePullback_shriekId (X : CommRingCat.{u}ᵒᵖ) :
    NatTrans.IsMonoidal (affinePullback.{u}.shriekId X).hom :=
  instIsMonoidalExtendScalarsId (R := X.unop)

/-- The isomorphism of the pullback along a composite with the composite of the pullbacks is
monoidal. -/
theorem isMonoidal_affinePullback_shriekComp :
    NatTrans.IsMonoidal (affinePullback.{u}.shriekComp f g).hom :=
  instIsMonoidalExtendScalarsComp g.unop.hom f.unop.hom

/-- The projection formula on affine schemes: the pushforward along `f : X ⟶ Y` is linear over
modules on `Y`, which act on modules on `X` through the pullback along `f`. -/
@[reducible]
noncomputable def affineProjectionFormula (hf : (⊤ : MorphismProperty CommRingCat.{u}ᵒᵖ) f) :
    letI := PrTensorLemmas.actionAlong (affinePullback.{u}.shriek f) (ModuleCat.{u} X.unop)
    (affinePushforward.{u}.push f hf).LeftLinear (ModuleCat.{u} Y.unop) :=
  leftLinearOfProjection (extendRestrictScalarsAdj f.unop.hom)
    (isIso_projectionHom_extendScalars f.unop.hom)

end Tensor

/-- For a nonzero ring `R`, the pullback along the projection of the affine line over `Spec R` to
`Spec R` is not a right adjoint. -/
theorem not_isRightAdjoint_affinePullback (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ (affinePullback.{u}.shriek
      (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)).op).IsRightAdjoint :=
  not_isRightAdjoint_extendScalars_C

end ComplementaryLemmas
