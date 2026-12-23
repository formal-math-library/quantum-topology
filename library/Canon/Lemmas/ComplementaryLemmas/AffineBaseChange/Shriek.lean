import Canon.Lemmas.ComplementaryLemmas.AffineBaseChange.Bicategory
import Canon.Lemmas.ComplementaryLemmas.RightAdjointPseudofunctor
import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence

/-!
# Exceptional inverse images of affine schemes

The direct image along a map of affine schemes keeps coproducts and the derived category of modules
is compactly generated, so the direct image has a right adjoint, the exceptional inverse image. For
a closed embedding it takes a module to the derived sections with support. The exceptional inverse
images form a pseudofunctor on the opposite of the category of affine schemes. Their base change map
for a cartesian square is conjugate to that of the usual inverse images, so it is invertible if and
only if the two maps to the base are Tor-independent.

## Main definitions

* `ComplementaryLemmas.AffineBaseChange.shriek`: the exceptional inverse image.
* `ComplementaryLemmas.AffineBaseChange.shriekPseudofunctor`: the pseudofunctor of these.

## Main results

* `ComplementaryLemmas.AffineBaseChange.isIso_mateEquiv_symm_shriek_iff`: base change.
* `ComplementaryLemmas.AffineBaseChange.not_isIso_mateEquiv_symm_shriek_closedSubscheme`: its failure for
  the self-intersection of a closed subscheme.
-/

universe w u

open CategoryTheory Bicategory Opposite DerivedCategory

noncomputable section

namespace ComplementaryLemmas.AffineBaseChange

variable [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The direct image along a map of affine schemes has a right adjoint. -/
instance isLeftAdjoint_push {R S : CommRingCat.{u}} (φ : R ⟶ S) : (push φ).IsLeftAdjoint :=
  have := fun J : Type u => preservesColimitsOfShape_push φ J
  Triangulated.isLeftAdjoint_of_compact_generators
    (fun _ : PUnit.{u + 1} => (singleFunctor _ 0).obj (ModuleCat.of S S))
    (fun _ => factorsFiniteSums_free) fun _ hX => isZero_of_free_shift (hX ⟨⟩)

/-- The exceptional inverse image along `Spec S ⟶ Spec R`, the right adjoint of the direct image. -/
def shriek {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S) :=
  (push φ).rightAdjoint

/-- The exceptional inverse image is right adjoint to the direct image. -/
def pushShriekAdj {R S : CommRingCat.{u}} (φ : R ⟶ S) : push φ ⊣ shriek φ :=
  Adjunction.ofIsLeftAdjoint (push φ)

/-- The exceptional inverse image is right adjoint to the direct image, in the bicategory of
categories. -/
def pushShriekAdjCat {X Y : CommRingCat.{u}ᵒᵖ} (p : X ⟶ Y) :
    Bicategory.Adjunction (pushPseudofunctor.{w, u}.map p.toLoc) (shriek p.unop).toCatHom :=
  (pushShriekAdj p.unop).toCat

/-- The pseudofunctor that takes an affine scheme to the derived category of modules over its ring
and a map to the exceptional inverse image. -/
def shriekPseudofunctor : LocallyDiscrete CommRingCat.{u}ᵒᵖᵒᵖ ⥤ᵖ Cat.{w, u + 1} :=
  rightAdjoints pushPseudofunctor.{w, u} pushShriekAdjCat.{w, u}

/-- **Base change for exceptional inverse images**: the base change map of a cartesian square of
affine schemes is invertible if and only if the two maps to the base are Tor-independent. -/
theorem isIso_mateEquiv_symm_shriek_iff {X₁ X₂ Y₁ Y₂ : CommRingCat.{u}ᵒᵖ} {t : X₁ ⟶ Y₁}
    {l : X₁ ⟶ X₂} {s : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : IsPullback t l s b) :
    IsIso ((Bicategory.mateEquiv (pushShriekAdjCat.{w, u} s) (pushShriekAdjCat.{w, u} l)).symm
      (shriekPseudofunctor.{w, u}.isoMapOfCommSq sq.toCommSq.flip.op.toLoc).hom) ↔
      TorIndependent.{w, u} s.unop b.unop :=
  (isIso_mateEquiv_symm_rightAdjoints_iff pushPseudofunctor.{w, u} pushShriekAdjCat.{w, u}
    sq.toCommSq (pullPushAdjCat s) (pullPushAdjCat l)).trans (isIso_mateEquiv_symm_iff sq.flip)

/-- Exceptional inverse images satisfy base change for cartesian squares of affine schemes if the
map along which one takes the inverse image is flat. -/
theorem isIso_mateEquiv_symm_shriek_of_flat {X₁ X₂ Y₁ Y₂ : CommRingCat.{u}ᵒᵖ} {t : X₁ ⟶ Y₁}
    {l : X₁ ⟶ X₂} {s : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : IsPullback t l s b) (hb : b.unop.hom.Flat) :
    IsIso ((Bicategory.mateEquiv (pushShriekAdjCat.{w, u} s) (pushShriekAdjCat.{w, u} l)).symm
      (shriekPseudofunctor.{w, u}.isoMapOfCommSq sq.toCommSq.flip.op.toLoc).hom) :=
  (isIso_mateEquiv_symm_shriek_iff sq).2 (torIndependent_of_flat_right hb)

/-- **Base change fails for the self-intersection of a closed subscheme**: for a closed subscheme of
an integral affine scheme which is given by finitely many equations and is neither empty nor the
whole scheme. -/
theorem not_isIso_mateEquiv_symm_shriek_closedSubscheme {R : CommRingCat.{u}} [IsDomain R]
    {I : Ideal R} (hI : I.FG) (h₀ : I ≠ ⊥) (h₁ : I ≠ ⊤) :
    ¬ IsIso ((Bicategory.mateEquiv (pushShriekAdjCat.{w, u} (closedSubscheme I).op)
      (pushShriekAdjCat.{w, u} (𝟙 _))).symm (shriekPseudofunctor.{w, u}.isoMapOfCommSq
        (isPullback_closedSubscheme I).toCommSq.flip.op.toLoc).hom) :=
  fun h => ((Ideal.isIdempotentElem_iff_eq_bot_or_top I hI).1 (isIdempotentElem_of_torIndependent I
    ((isIso_mateEquiv_symm_shriek_iff (isPullback_closedSubscheme I)).1 h))).elim h₀ h₁

end ComplementaryLemmas.AffineBaseChange

end
