import Canon.Lemmas.ComplementaryLemmas.EtaleFrobenius.Cartesian
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The direct image along the absolute Frobenius

## Main definitions

* `ComplementaryLemmas.etaleBaseChangeFrobeniusIso`: the base change of an étale scheme along the absolute
  Frobenius of the base is the scheme itself, by its own Frobenius.
* `ComplementaryLemmas.etalePushFrobeniusIso`: so the direct image along the absolute Frobenius is the
  identity.

## Main results

* `ComplementaryLemmas.isFinite_absoluteFrobenius`: the absolute Frobenius of a scheme locally of finite
  type over the field with `p` elements is finite.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable (p : ℕ) [Fact p.Prime] {X Y : Scheme.{u}}

omit [Fact p.Prime] in
/-- A scheme over a scheme of characteristic `p` has characteristic `p`. -/
lemma natCast_eq_zero_of_hom (f : Y ⟶ X) (h : (p : Γ(X, ⊤)) = 0) : (p : Γ(Y, ⊤)) = 0 := by
  rw [← map_natCast f.appTop.hom, h, map_zero]

/-- An étale scheme `V` over `X` is its own base change along the absolute Frobenius of `X`, by the
absolute Frobenius of `V`. -/
def etaleFrobeniusIso (h : (p : Γ(X, ⊤)) = 0) (V : X.Etale) :
    V ≅ (X.absoluteFrobenius p h).etaleBaseChange.obj V :=
  have : AlgebraicGeometry.Etale V.hom := V.prop
  MorphismProperty.Over.isoMk (EtaleFrobenius.isPullback_absoluteFrobenius p V.hom
    (natCast_eq_zero_of_hom p V.hom h) h).isoPullback (IsPullback.isoPullback_hom_snd _)

/-- Followed by the projection to `V`, this isomorphism is the absolute Frobenius of `V`. -/
lemma etaleFrobeniusIso_hom_left_fst (h : (p : Γ(X, ⊤)) = 0) (V : X.Etale) :
    (etaleFrobeniusIso p h V).hom.left ≫ pullback.fst V.hom (X.absoluteFrobenius p h) =
      V.left.absoluteFrobenius p (natCast_eq_zero_of_hom p V.hom h) :=
  have : AlgebraicGeometry.Etale V.hom := V.prop
  IsPullback.isoPullback_hom_fst _

/-- Base change of étale schemes along the absolute Frobenius is the identity. -/
def etaleBaseChangeFrobeniusIso (h : (p : Γ(X, ⊤)) = 0) :
    (X.absoluteFrobenius p h).etaleBaseChange ≅ 𝟭 X.Etale :=
  Iso.symm <| NatIso.ofComponents (etaleFrobeniusIso p h) fun {V W} f ↦ by
    apply MorphismProperty.Over.Hom.ext
    have h1 : ((X.absoluteFrobenius p h).etaleBaseChange.map f).left ≫ pullback.fst W.hom _ =
        pullback.fst V.hom _ ≫ f.left := pullback.lift_fst _ _ _
    apply pullback.hom_ext
    · have h2 : (f.left ≫ (etaleFrobeniusIso p h W).hom.left) ≫ pullback.fst W.hom _ =
          f.left ≫ W.left.absoluteFrobenius p (natCast_eq_zero_of_hom p W.hom h) :=
        (Category.assoc _ _ _).trans (congrArg (f.left ≫ ·) (etaleFrobeniusIso_hom_left_fst p h W))
      refine h2.trans ((EtaleFrobenius.absoluteFrobenius_comp p f.left
        (natCast_eq_zero_of_hom p V.hom h) _).symm.trans ?_)
      exact (congrArg (· ≫ f.left) (etaleFrobeniusIso_hom_left_fst p h V)).symm.trans
        ((Category.assoc _ _ _).trans ((congrArg ((etaleFrobeniusIso p h V).hom.left ≫ ·)
          h1).symm.trans (Category.assoc _ _ _).symm))
    · exact (Over.w (f ≫ (etaleFrobeniusIso p h W).hom).hom).trans
        (Over.w ((etaleFrobeniusIso p h V).hom ≫
          (X.absoluteFrobenius p h).etaleBaseChange.map f).hom).symm

/-- The direct image along the absolute Frobenius is the identity. -/
def etalePushFrobeniusIso (h : (p : Γ(X, ⊤)) = 0) : etalePush (X.absoluteFrobenius p h) ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (etaleBaseChangeFrobeniusIso p h) AddCommGrpCat.{u} _

/-- A scheme has at most one morphism to the spectrum of the field with `p` elements. -/
lemma subsingleton_hom_zmod : Subsingleton (X ⟶ Spec (.of (ULift.{u} (ZMod p)))) where
  allEq f g := by
    apply ext_of_isAffine
    rw [← cancel_epi (ΓSpecIso (.of (ULift.{u} (ZMod p)))).inv]
    ext ⟨x⟩
    exact congrArg (fun φ : ZMod p →+* Γ(X, ⊤) ↦ φ x) (Subsingleton.elim
      (((ΓSpecIso (.of (ULift.{u} (ZMod p)))).inv ≫ f.appTop).hom.comp
        ULift.ringEquiv.symm.toRingHom)
      (((ΓSpecIso (.of (ULift.{u} (ZMod p)))).inv ≫ g.appTop).hom.comp
        ULift.ringEquiv.symm.toRingHom))

/-- A ring is integral over its `p`-th powers. -/
lemma isIntegral_frobeniusOfCastEqZero (R : Type*) [CommRing R] (h : (p : R) = 0) :
    (frobeniusOfCastEqZero p R h).IsIntegral := fun r ↦
  ⟨Polynomial.X ^ p - Polynomial.C r,
    Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      exact sub_self (r ^ p)⟩

/-- The absolute Frobenius is integral. -/
lemma isIntegralHom_absoluteFrobenius (h : (p : Γ(X, ⊤)) = 0) :
    IsIntegralHom (X.absoluteFrobenius p h) where
  isAffine_preimage _ hU := hU
  isIntegral_app U _ := isIntegral_frobeniusOfCastEqZero p Γ(X, U) (by
    rw [← map_natCast (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom, h, map_zero])

/-- The absolute Frobenius of a scheme locally of finite type over the field with `p` elements is
finite. -/
theorem isFinite_absoluteFrobenius (s : X ⟶ Spec (.of (ULift.{u} (ZMod p))))
    [LocallyOfFiniteType s] (h : (p : Γ(X, ⊤)) = 0) : IsFinite (X.absoluteFrobenius p h) := by
  have : LocallyOfFiniteType (X.absoluteFrobenius p h ≫ s) := by
    rwa [(subsingleton_hom_zmod p).elim (X.absoluteFrobenius p h ≫ s) s]
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).2
    ⟨isIntegralHom_absoluteFrobenius p h, locallyOfFiniteType_of_comp _ s⟩

end ComplementaryLemmas
