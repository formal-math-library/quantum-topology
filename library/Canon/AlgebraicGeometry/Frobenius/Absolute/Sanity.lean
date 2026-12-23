import Canon.AlgebraicGeometry.Frobenius.Absolute
import Mathlib.FieldTheory.Finite.Basic

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Sanity.FrobeniusTwist

variable (p : ℕ) [Fact p.Prime]

/-- `Γ(Spec R, ⊤) ≅ R` composed with its inverse is the identity on elements. -/
theorem ΓSpecIso_hom_inv_apply (R : CommRingCat.{u}) (r : R) :
    (Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom r) = r := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id]
  rfl

/-- The inverse of `Γ(Spec R, ⊤) ≅ R` composed with it is the identity on sections. -/
theorem ΓSpecIso_inv_hom_apply (R : CommRingCat.{u}) (a : Γ(Spec R, ⊤)) :
    (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom a) = a := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id]
  rfl

/-- If `g` raises global sections to the `m`-th power, `g ^ n` (in `End Y`) raises them
to the `m ^ n`-th power. -/
theorem endPow_appTop {Y : Scheme.{u}} (g : Y ⟶ Y) (m : ℕ) (hg : ∀ a, g.appTop.hom a = a ^ m)
    (n : ℕ) (a : Γ(Y, ⊤)) : (End.of g ^ n).appTop.hom a = a ^ m ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one, End.one_def, Scheme.Hom.id_appTop]; rfl
  | succ n ih =>
    rw [pow_succ, End.mul_def, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
      ih, hg, ← pow_mul, ← pow_succ]

/-- The affine line `𝔸¹ = Spec F_p[T]` over `Spec F_p`. -/
noncomputable abbrev affineLine : Spec (.of (Polynomial (ZMod p))) ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p))))

/-- Example: the absolute Frobenius of `Spec F_p` is the identity (`a ^ p = a` on `F_p`).
Catalogue: nt-def-absolute-frobenius-of-a-scheme-of-characteristic-p. -/
theorem absoluteFrobenius_spec_zmod (h : (p : Γ(Spec (.of (ZMod p)), ⊤)) = 0) :
    (Spec (.of (ZMod p))).absoluteFrobenius p h = 𝟙 _ :=
  ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun a => by
    rw [Scheme.Hom.id_appTop]
    change a ^ p = a
    rw [← ΓSpecIso_inv_hom_apply _ a, ← map_pow, ZMod.pow_card]))

/-- `X^{(q)}` with its structure morphism is the base change of `f : X ⟶ S` along `F_S^n`: the
square `(pullback.fst, frobeniusTwistToBase, f, F_S^n)` is cartesian.
Catalogue: nt-con-q-power-frobenius-morphism. -/
theorem frobeniusTwist_isPullback {X S : Scheme.{u}} (f : X ⟶ S) (hS : (p : Γ(S, ⊤)) = 0)
    (n : ℕ) :
    IsPullback (pullback.fst f (End.of (S.absoluteFrobenius p hS) ^ n))
      (Scheme.frobeniusTwistToBase p f hS n) f (End.of (S.absoluteFrobenius p hS) ^ n) :=
  IsPullback.of_hasPullback _ _

/-- Over `S = Spec F_p` the `q`-power twist is trivial: `X^{(q)} ⟶ X` is an isomorphism for every
`n`, because `F_S = 𝟙`.
Catalogue: nt-con-q-power-frobenius-morphism. -/
theorem frobeniusTwist_zmod_fst_isIso {X : Scheme.{0}} (f : X ⟶ Spec (.of (ZMod p)))
    (hS : (p : Γ(Spec (.of (ZMod p)), ⊤)) = 0) (n : ℕ) :
    IsIso (pullback.fst f (End.of ((Spec (.of (ZMod p))).absoluteFrobenius p hS) ^ n)) := by
  have e : End.of ((Spec (.of (ZMod p))).absoluteFrobenius p hS) ^ n = 1 := by
    rw [absoluteFrobenius_spec_zmod p hS]
    exact one_pow n
  rw [e]
  exact inferInstanceAs (IsIso (pullback.fst f (𝟙 _)))

/-- The relative `q`-power Frobenius is an `S`-morphism, `F^{(q)}_{X/S} ≫ (X^{(q)} ⟶ S) = f`, and
its composite with the first projection `X^{(q)} ⟶ X` is the absolute `q`-power Frobenius `F_X^n`.
Catalogue: nt-con-q-power-frobenius-morphism. -/
theorem relativeFrobenius_fst_toBase {X S : Scheme.{u}} (f : X ⟶ S) (hS : (p : Γ(S, ⊤)) = 0)
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    Scheme.relativeFrobenius p f hS n ≫ pullback.fst _ _ = End.of (X.absoluteFrobenius p hX) ^ n ∧
      Scheme.relativeFrobenius p f hS n ≫ Scheme.frobeniusTwistToBase p f hS n = f :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- The relative `q`-power Frobenius of `S` over itself is an isomorphism `S ≅ S^{(q)}`.
Catalogue: nt-con-q-power-frobenius-morphism. -/
theorem relativeFrobenius_self_isIso {S : Scheme.{u}} (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) :
    IsIso (Scheme.relativeFrobenius p (𝟙 S) hS n) := by
  have e : Scheme.relativeFrobenius p (𝟙 S) hS n ≫ Scheme.frobeniusTwistToBase p (𝟙 S) hS n =
      𝟙 S := pullback.lift_snd _ _ _
  have : IsIso (Scheme.frobeniusTwistToBase p (𝟙 S) hS n) :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 S) (End.of (S.absoluteFrobenius p hS) ^ n)))
  exact IsIso.of_isIso_fac_right e

/-- Non-instance: on the affine line `𝔸¹` over `F_p`, for `n ≥ 1`, the relative `q`-power
Frobenius followed by the first projection (an isomorphism, as `F_{F_p} = 𝟙`) is not the
identity: it sends `T` to `T ^ q`. So `F^{(q)}_{X/S}` is not the identification `X ≅ X^{(q)}`.
Catalogue: nt-con-q-power-frobenius-morphism. -/
theorem relativeFrobenius_affineLine_fst_ne_id (hS : (p : Γ(Spec (.of (ZMod p)), ⊤)) = 0)
    (n : ℕ) (hn : n ≠ 0) :
    Scheme.relativeFrobenius p (affineLine p) hS n ≫ pullback.fst _ _ ≠ 𝟙 _ := by
  intro e
  have hX : (p : Γ(Spec (.of (Polynomial (ZMod p))), ⊤)) = 0 := by
    rw [← map_natCast (affineLine p).appTop.hom, hS, map_zero]
  have h := endPow_appTop ((Spec (.of (Polynomial (ZMod p)))).absoluteFrobenius p hX) p
    (fun _ => rfl) n
    ((Scheme.ΓSpecIso (.of (Polynomial (ZMod p)))).inv.hom Polynomial.X)
  rw [← (relativeFrobenius_fst_toBase p (affineLine p) hS hX n).1, e, Scheme.Hom.id_appTop,
    ← map_pow] at h
  have hX' : (Polynomial.X : Polynomial (ZMod p)) = Polynomial.X ^ p ^ n :=
    (ΓSpecIso_hom_inv_apply (.of (Polynomial (ZMod p))) Polynomial.X).symm.trans
      ((congrArg (Scheme.ΓSpecIso (.of (Polynomial (ZMod p)))).hom.hom h).trans
        (ΓSpecIso_hom_inv_apply _ _))
  have h' := congrArg Polynomial.natDegree hX'
  rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at h'
  exact (one_lt_pow₀ (Fact.out : p.Prime).one_lt hn).ne h'

end AlgebraicGeometry.Sanity.FrobeniusTwist
