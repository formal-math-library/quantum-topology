/-
The double cover of the projective line given by a polynomial.
-/
import Canon.Lemmas.Checks.Cases.DoubleCoverRing
import Canon.Lemmas.Checks.Cases.GluedCurve

/-!
# Double covers of the projective line

Let `f 0` and `f 1` be polynomials with `f 1 (1/x) x^(2n) = f 0 x`.  The affine curves
`y² = f 0 (x)` and `v² = f 1 (u)`, glued by `u = 1/x`, `v = y/xⁿ`, form a smooth projective curve
when the polynomials are separable and have roots.

## Main results

* `Checks.DoubleCover.isSmoothProjectiveCurve`: the double cover is a smooth projective curve.
* `Checks.DoubleCover.specMap_piece_eq_iff`: when solutions of the two equations are one point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

noncomputable section

namespace Checks.DoubleCover

variable {k : Type u} [Field k] {n : ℕ} {p q : k[X]}

/-- The polynomials `p` and `q` are related by `q(1/x) x^(2n) = p(x)`. -/
def IsReverse (n : ℕ) (p q : k[X]) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra k S] (a b : S), a * b = 1 →
    aeval b q = aeval a p * b ^ (2 * n)

/-- The relation is symmetric. -/
theorem IsReverse.symm (h : IsReverse n p q) : IsReverse n q p := fun S _ _ a b hab => by
  rw [h S b a ((mul_comm b a).trans hab), mul_assoc, ← mul_pow, hab, one_pow, mul_one]

/-- The ring of the common part. -/
abbrev overlapRing (p : k[X]) : Type u := Localization.Away (coordX p)

/-- The inverse of the coordinate `x` on the common part. -/
def invX (p : k[X]) : overlapRing p := IsLocalization.Away.invSelf (coordX p)

/-- The inverse of `x` is one. -/
theorem mul_invX (p : k[X]) : algebraMap (coordRing p) (overlapRing p) (coordX p) * invX p = 1 :=
  IsLocalization.Away.mul_invSelf _

/-- The change of coordinates `u = 1/x`, `v = y/xⁿ`. -/
def transition (h : IsReverse n p q) : coordRing q →ₐ[k] overlapRing p :=
  lift q (invX p) (algebraMap (coordRing p) _ (coordY p) * invX p ^ n) (by
    rw [h _ _ _ (mul_invX p), mul_pow, ← pow_mul, mul_comm n 2, ← map_pow, coordY_sq,
      aeval_algebraMap_apply])

/-- The new coordinate `u` is the inverse of `x`. -/
theorem transition_coordX (h : IsReverse n p q) : transition h (coordX q) = invX p :=
  lift_coordX ..

/-- The new coordinate `v` is `y/xⁿ`. -/
theorem transition_coordY (h : IsReverse n p q) :
    transition h (coordY q) = algebraMap (coordRing p) _ (coordY p) * invX p ^ n :=
  lift_coordY ..

/-- The new coordinate `u` is invertible. -/
theorem isUnit_transition (h : IsReverse n p q) : IsUnit (transition h (coordX q)) := by
  rw [transition_coordX]
  exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (mul_invX p))

/-- The change of coordinates on the common part. -/
def flip (h : IsReverse n p q) : overlapRing q →ₐ[k] overlapRing p :=
  IsLocalization.Away.liftAlgHom (coordX q) (f := transition h) (isUnit_transition h)

/-- The change of coordinates on functions of the piece. -/
theorem flip_algebraMap (h : IsReverse n p q) (z : coordRing q) :
    flip h (algebraMap (coordRing q) _ z) = transition h z :=
  IsLocalization.Away.lift_eq _ (isUnit_transition h) z

/-- The inverse of `u` is `x`. -/
theorem flip_invX (h : IsReverse n p q) :
    flip h (invX q) = algebraMap (coordRing p) _ (coordX p) := by
  have h1 := congrArg (flip h) (mul_invX q)
  rw [map_mul, map_one, flip_algebraMap, transition_coordX] at h1
  exact (left_inv_eq_right_inv (mul_invX p) h1).symm

/-- The two changes of coordinates are inverse to each other. -/
theorem flip_comp_flip (h : IsReverse n p q) : (flip h).comp (flip h.symm) = AlgHom.id k _ := by
  apply AlgHom.coe_ringHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (coordX p)) (RingHom.ext fun z => ?_)
  change flip h (flip h.symm (algebraMap (coordRing p) _ z)) = algebraMap (coordRing p) _ z
  rw [flip_algebraMap]
  refine AlgHom.congr_fun (algHom_ext (φ := (flip h).comp (transition h.symm))
    (ψ := IsScalarTower.toAlgHom k (coordRing p) (overlapRing p)) ?_ ?_) z
  · simp only [AlgHom.comp_apply, transition_coordX, flip_invX, IsScalarTower.coe_toAlgHom']
  · simp only [AlgHom.comp_apply, transition_coordY, map_mul, map_pow, flip_invX, flip_algebraMap,
      IsScalarTower.coe_toAlgHom']
    rw [mul_assoc, ← mul_pow, mul_comm (invX p), mul_invX, one_pow, mul_one]

variable {f : Fin 2 → k[X]}

/-- The ring of the common part of the two affine pieces. -/
def Common (_ : IsReverse n (f 0) (f 1)) : Type u := overlapRing (f 0)

variable (h : IsReverse n (f 0) (f 1))

/-- The functions on the common part form a ring. -/
instance : CommRing (Common h) := inferInstanceAs (CommRing (overlapRing (f 0)))

/-- The common part is defined over the field. -/
instance : Algebra k (Common h) := inferInstanceAs (Algebra k (overlapRing (f 0)))

/-- The common part lies in both pieces. -/
instance algebraCommon : ∀ i, Algebra (coordRing (f i)) (Common h)
  | 0 => inferInstanceAs (Algebra (coordRing (f 0)) (overlapRing (f 0)))
  | 1 => (transition h).toRingHom.toAlgebra

/-- The inclusions of the common part are defined over the field. -/
instance isScalarTower_common : ∀ i, IsScalarTower k (coordRing (f i)) (Common h)
  | 0 => inferInstanceAs (IsScalarTower k (coordRing (f 0)) (overlapRing (f 0)))
  | 1 => IsScalarTower.of_algebraMap_eq (R := k) (S := coordRing (f 1)) (A := Common h)
      fun c => ((transition h).commutes c).symm

/-- The common part is where the coordinate of a piece is invertible. -/
instance isLocalization_common : ∀ i, IsLocalization.Away (coordX (f i)) (Common h)
  | 0 => inferInstanceAs (IsLocalization.Away (coordX (f 0)) (overlapRing (f 0)))
  | 1 =>
    let e : overlapRing (f 1) ≃ₐ[coordRing (f 1)] Common h :=
      { (AlgEquiv.ofAlgHom (flip h) (flip h.symm) (flip_comp_flip h)
          (flip_comp_flip h.symm)).toRingEquiv with
        commutes' := flip_algebraMap h }
    IsLocalization.isLocalization_of_algEquiv _ e

/-- The coordinates of the two pieces are inverse to each other. -/
theorem coordX_mul_coordX :
    algebraMap (coordRing (f 0)) (Common h) (coordX (f 0)) *
      algebraMap (coordRing (f 1)) (Common h) (coordX (f 1)) = 1 :=
  (congrArg (algebraMap (coordRing (f 0)) (overlapRing (f 0)) (coordX (f 0)) * ·)
    (transition_coordX h)).trans (mul_invX (f 0))

/-- The common part is open in a piece. -/
instance (i : Fin 2) :
    IsOpenImmersion (GluedCurve.overlapMap (fun i => coordRing (f i)) (Common h) i) :=
  .of_isLocalization (coordX (f i))

/-- The double cover of the projective line. -/
def curve : Over (Spec (CommRingCat.of k)) :=
  Over.mk (GluedCurve.structureMap k (fun i => coordRing (f i)) (Common h))

/-- **The double cover of the line is a smooth projective curve** when its polynomials are separable
and have roots. -/
theorem isSmoothProjectiveCurve (h2 : (2 : k) ≠ 0) (hs : ∀ i, (f i).Separable) {c : k}
    (hc : ∀ i, (f i).eval c = 0) : IsSmoothProjectiveCurve (curve h).hom := by
  have hd : ∀ i, IsDomain (coordRing (f i)) := fun i =>
    isDomain (hc i) ((hs i).eval₂_derivative_ne_zero (RingHom.id k) (hc i))
  have hn : Nontrivial (Common h) :=
    (IsLocalization.injective (Common h) (M := Submonoid.powers (coordX (f 0)))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (coordX_ne_zero (f 0)))).nontrivial
  exact GluedCurve.isSmoothProjectiveCurve (coordX_mul_coordX h)
    (fun i => finite_aeval_coordX (f i)) fun i => isStandardSmooth_locally (hs i) h2

/-- Solutions of the two equations come from a point of the common part when the coordinates
change as they should. -/
theorem exists_common_iff {a b a' b' : k} (h0 : b ^ 2 = aeval a (f 0))
    (h1 : b' ^ 2 = aeval a' (f 1)) :
    (∃ χ : Common h →+* k, χ.comp (algebraMap (coordRing (f 0)) (Common h)) =
        (lift (f 0) a b h0 : coordRing (f 0) →+* k) ∧
      χ.comp (algebraMap (coordRing (f 1)) (Common h)) =
        (lift (f 1) a' b' h1 : coordRing (f 1) →+* k)) ↔ a * a' = 1 ∧ b' * a ^ n = b := by
  have hx := coordX_mul_coordX h
  have hy : algebraMap (coordRing (f 1)) (Common h) (coordY (f 1)) =
      algebraMap (coordRing (f 0)) (Common h) (coordY (f 0)) *
        algebraMap (coordRing (f 1)) (Common h) (coordX (f 1)) ^ n :=
    (transition_coordY h).trans (congrArg (algebraMap (coordRing (f 0)) (overlapRing (f 0))
      (coordY (f 0)) * · ^ n) (transition_coordX h).symm)
  constructor
  · rintro ⟨χ, h0', h1'⟩
    have e0 : χ (algebraMap (coordRing (f 0)) (Common h) (coordX (f 0))) = a :=
      congr($h0' (coordX (f 0))).trans (lift_coordX _ _ _ h0)
    have e1 : χ (algebraMap (coordRing (f 1)) (Common h) (coordX (f 1))) = a' :=
      congr($h1' (coordX (f 1))).trans (lift_coordX _ _ _ h1)
    have e2 : χ (algebraMap (coordRing (f 0)) (Common h) (coordY (f 0))) = b :=
      congr($h0' (coordY (f 0))).trans (lift_coordY _ _ _ h0)
    have e3 : χ (algebraMap (coordRing (f 1)) (Common h) (coordY (f 1))) = b' :=
      congr($h1' (coordY (f 1))).trans (lift_coordY _ _ _ h1)
    have hx' : a * a' = 1 := by rw [← e0, ← e1, ← map_mul, hx, map_one]
    refine ⟨hx', ?_⟩
    rw [← e3, hy, map_mul, map_pow, e2, e1, mul_assoc, ← mul_pow, mul_comm a', hx', one_pow,
      mul_one]
  · rintro ⟨ha, hb⟩
    have hu : IsUnit (lift (f 0) a b h0 (coordX (f 0))) := by
      rw [lift_coordX]
      exact IsUnit.of_mul_eq_one _ ha
    let χ : Common h →ₐ[k] k := IsLocalization.Away.liftAlgHom (coordX (f 0)) hu
    have hχ : ∀ z, χ (algebraMap (coordRing (f 0)) (Common h) z) = lift (f 0) a b h0 z :=
      fun z => IsLocalization.Away.lift_eq _ hu z
    have e0 := congrArg χ hx
    rw [map_mul, map_one, hχ, lift_coordX] at e0
    have e1 : χ (algebraMap (coordRing (f 1)) (Common h) (coordX (f 1))) = a' :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ha) (e0.trans ha.symm)
    have e2 : (χ.comp (IsScalarTower.toAlgHom k (coordRing (f 1)) (Common h))) =
        lift (f 1) a' b' h1 := by
      refine algHom_ext (e1.trans (lift_coordX _ _ _ h1).symm) ?_
      rw [lift_coordY]
      change χ (algebraMap (coordRing (f 1)) (Common h) (coordY (f 1))) = b'
      rw [hy, map_mul, map_pow, e1, hχ, lift_coordY, ← hb, mul_assoc, ← mul_pow, ha, one_pow,
        mul_one]
    exact ⟨χ, RingHom.ext hχ, congrArg AlgHom.toRingHom e2⟩

/-- Solutions of the two equations are the same point of the curve when the coordinates change as
they should. -/
theorem specMap_piece_eq_iff {a b a' b' : k} (h0 : b ^ 2 = aeval a (f 0))
    (h1 : b' ^ 2 = aeval a' (f 1)) :
    Spec.map (CommRingCat.ofHom (lift (f 0) a b h0 : coordRing (f 0) →+* k)) ≫
        GluedCurve.piece (fun i => coordRing (f i)) (Common h) 0 =
      Spec.map (CommRingCat.ofHom (lift (f 1) a' b' h1 : coordRing (f 1) →+* k)) ≫
        GluedCurve.piece (fun i => coordRing (f i)) (Common h) 1 ↔ a * a' = 1 ∧ b' * a ^ n = b :=
  (GluedCurve.specMap_piece_eq_iff (A := fun i => coordRing (f i)) (t := fun i => coordX (f i)) k
    (coordX_mul_coordX h) _ _).trans (exists_common_iff h h0 h1)

end Checks.DoubleCover
