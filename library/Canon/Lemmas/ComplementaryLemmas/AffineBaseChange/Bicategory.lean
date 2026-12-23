import Canon.Lemmas.ComplementaryLemmas.AffineBaseChange.SelfIntersection
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# Base change for affine schemes in the bicategory of categories

The direct images along maps of affine schemes form a pseudofunctor to the bicategory of categories.
Its Beck-Chevalley map for a cartesian square, the mate of the identification of the direct images
along the two sides, is invertible if and only if the two maps to the base are Tor-independent.

## Main results

* `ComplementaryLemmas.AffineBaseChange.mateEquiv_symm_isoMapOfCommSq_hom`: the Beck-Chevalley map.
* `ComplementaryLemmas.AffineBaseChange.isIso_mateEquiv_symm_iff`: base change.
* `ComplementaryLemmas.AffineBaseChange.not_isIso_mateEquiv_symm_closedSubscheme`: its failure for the
  self-intersection of a closed subscheme.
-/

universe w u

open CategoryTheory Bicategory Opposite

noncomputable section

namespace ComplementaryLemmas.AffineBaseChange

/-- Mates in the bicategory of categories are mates of functors. -/
theorem toNatTrans_mateEquiv_symm {C D E F : Cat} {G : C ⟶ E} {H : D ⟶ F} {L₁ : C ⟶ D}
    {R₁ : D ⟶ C} {L₂ : E ⟶ F} {R₂ : F ⟶ E} (adj₁ : Bicategory.Adjunction L₁ R₁)
    (adj₂ : Bicategory.Adjunction L₂ R₂) (f : R₁ ≫ G ⟶ H ≫ R₂) :
    ((Bicategory.mateEquiv adj₁ adj₂).symm f).toNatTrans =
      (CategoryTheory.mateEquiv (Adjunction.ofCat adj₁) (Adjunction.ofCat adj₂)).symm
        f.toNatTrans :=
  (Equiv.eq_symm_apply _).2 ((toNatTrans_mateEquiv adj₁ adj₂ _).symm.trans
    (congrArg Cat.Hom₂.toNatTrans (Equiv.apply_symm_apply _ f)))

/-- A map of functors is invertible in the bicategory of categories if and only if it is a natural
isomorphism. -/
theorem isIso_toNatTrans_iff {C D : Cat} {F G : C ⟶ D} (f : F ⟶ G) :
    IsIso f.toNatTrans ↔ IsIso f :=
  ⟨fun _ => ⟨⟨(inv f.toNatTrans).toCatHom₂, Cat.Hom₂.ext (IsIso.hom_inv_id f.toNatTrans),
    Cat.Hom₂.ext (IsIso.inv_hom_id f.toNatTrans)⟩⟩, fun _ =>
    ⟨⟨(inv f).toNatTrans, congrArg Cat.Hom₂.toNatTrans (IsIso.hom_inv_id f),
      congrArg Cat.Hom₂.toNatTrans (IsIso.inv_hom_id f)⟩⟩⟩

variable [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {R S R' S' : CommRingCat.{u}} {φ : R ⟶ S} {ψ : R ⟶ R'} {ψ' : S ⟶ S'} {φ' : R' ⟶ S'}

/-- The inverse image is left adjoint to the direct image, in the bicategory of categories. -/
def pullPushAdjCat {X Y : CommRingCat.{u}ᵒᵖ} (p : X ⟶ Y) :
    Bicategory.Adjunction (pull p.unop).toCatHom (pushPseudofunctor.{w, u}.map p.toLoc) :=
  (pullPushAdj p.unop).toCat

/-- The identification of direct images along the two sides of a square, in the bicategory of
categories. -/
theorem isoMapOfCommSq_hom_toNatTrans {X₁ X₂ Y₁ Y₂ : CommRingCat.{u}ᵒᵖ} {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂}
    {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t l r b) :
    (pushPseudofunctor.{w, u}.isoMapOfCommSq sq.toLoc).hom.toNatTrans =
      (pushSquare (φ := b.unop) (ψ := r.unop) (ψ' := l.unop) (φ' := t.unop)
        (congrArg Quiver.Hom.unop sq.w.symm)).hom := by
  have h : pushPseudofunctor.{w, u}.map₂ (eqToHom sq.toLoc.w) =
      eqToHom (congrArg pushPseudofunctor.{w, u}.map sq.toLoc.w) := PrelaxFunctor.map₂_eqToHom ..
  change (pushComp r.unop t.unop).inv ≫
    (pushPseudofunctor.{w, u}.map₂ (eqToHom sq.toLoc.w)).toNatTrans ≫
      (pushComp b.unop l.unop).hom = _
  rw [h, Cat.Hom₂.eqToHom_toNatTrans, pushSquare_hom]
  rfl

/-- The base change map in the bicategory of categories is the base change map of affine schemes. -/
theorem mateEquiv_symm_isoMapOfCommSq_hom {X₁ X₂ Y₁ Y₂ : CommRingCat.{u}ᵒᵖ} {t : X₁ ⟶ Y₁}
    {l : X₁ ⟶ X₂} {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t l r b) :
    ((Bicategory.mateEquiv (pullPushAdjCat.{w, u} t) (pullPushAdjCat.{w, u} b)).symm
      (pushPseudofunctor.{w, u}.isoMapOfCommSq sq.toLoc).hom).toNatTrans =
      baseChange (φ := b.unop) (ψ := r.unop) (ψ' := l.unop) (φ' := t.unop)
        (congrArg Quiver.Hom.unop sq.w.symm) := by
  exact (toNatTrans_mateEquiv_symm (pullPushAdjCat.{w, u} t) (pullPushAdjCat.{w, u} b) _).trans
    (congrArg (CategoryTheory.mateEquiv (pullPushAdj t.unop) (pullPushAdj b.unop)).symm
      (isoMapOfCommSq_hom_toNatTrans.{w, u} sq))

/-- **Base change for affine schemes in the bicategory of categories**: the base change map of a
cartesian square is invertible if and only if the two maps to the base are Tor-independent. -/
theorem isIso_mateEquiv_symm_iff {X₁ X₂ Y₁ Y₂ : CommRingCat.{u}ᵒᵖ} {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂}
    {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : IsPullback t l r b) :
    IsIso ((Bicategory.mateEquiv (pullPushAdjCat.{w, u} t) (pullPushAdjCat.{w, u} b)).symm
      (pushPseudofunctor.{w, u}.isoMapOfCommSq sq.toCommSq.toLoc).hom) ↔
      TorIndependent.{w, u} b.unop r.unop := by
  rw [← isIso_toNatTrans_iff]
  have h := mateEquiv_symm_isoMapOfCommSq_hom.{w, u} sq.toCommSq
  constructor
  · intro hi
    exact torIndependent_of_isIso_baseChange sq.unop.w (h ▸ hi)
  · intro hT
    exact h ▸ isIso_baseChange sq.unop hT

/-- Base change in the bicategory of categories holds for cartesian squares of affine schemes if the
map along which one takes inverse images is flat. -/
theorem isIso_mateEquiv_symm_of_flat {X₁ X₂ Y₁ Y₂ : CommRingCat.{u}ᵒᵖ} {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂}
    {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : IsPullback t l r b) (hb : b.unop.hom.Flat) :
    IsIso ((Bicategory.mateEquiv (pullPushAdjCat.{w, u} t) (pullPushAdjCat.{w, u} b)).symm
      (pushPseudofunctor.{w, u}.isoMapOfCommSq sq.toCommSq.toLoc).hom) :=
  (isIso_mateEquiv_symm_iff sq).2 (torIndependent_of_flat hb)

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The fibre product of a closed subscheme of an affine scheme with itself is the subscheme. -/
theorem isPullback_closedSubscheme {R : CommRingCat.{u}} (I : Ideal R) :
    IsPullback (𝟙 _) (𝟙 _) (closedSubscheme I).op (closedSubscheme I).op :=
  (isPushout_closedSubscheme I).op

/-- **Base change fails for the self-intersection of a closed subscheme**, in the bicategory of
categories: for a closed subscheme of an integral affine scheme which is given by finitely many
equations and is neither empty nor the whole scheme. -/
theorem not_isIso_mateEquiv_symm_closedSubscheme {R : CommRingCat.{u}} [IsDomain R] {I : Ideal R}
    (hI : I.FG) (h₀ : I ≠ ⊥) (h₁ : I ≠ ⊤) :
    ¬ IsIso ((Bicategory.mateEquiv (pullPushAdjCat.{w, u} (𝟙 _))
      (pullPushAdjCat.{w, u} (closedSubscheme I).op)).symm (pushPseudofunctor.{w, u}.isoMapOfCommSq
        (isPullback_closedSubscheme I).toCommSq.toLoc).hom) :=
  fun h => ((Ideal.isIdempotentElem_iff_eq_bot_or_top I hI).1 (isIdempotentElem_of_torIndependent I
    ((isIso_mateEquiv_symm_iff (isPullback_closedSubscheme I)).1 h))).elim h₀ h₁

end ComplementaryLemmas.AffineBaseChange

end
