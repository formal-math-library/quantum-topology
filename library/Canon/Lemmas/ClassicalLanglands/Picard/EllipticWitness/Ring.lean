import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# The affine cubic `ω² = t³ - t`

Over a field of characteristic zero the ring `k[t, ω]/(ω² - t³ + t)` is a domain and smooth of
relative dimension one: where `ω` is invertible it is standard étale over `k[t]`, where `3 t² - 1`
is invertible over `k[ω]`, and the two open sets cover. The ideal of the point `(1, 0)` is not
principal.

## Main results

* `AlgebraicGeometry.EllipticWitness.isStandardSmooth_locally`.
* `AlgebraicGeometry.EllipticWitness.ker_evalOne_ne_span_singleton`.
-/

universe u

open Polynomial

noncomputable section

namespace AlgebraicGeometry.EllipticWitness

variable (k : Type u) [Field k]

/-- The cubic `t³ - t`. -/
abbrev cubic : k[X] := X ^ 3 - X

/-- The coordinate ring of `ω² = t³ - t`. -/
abbrev coordRing : Type u := QuadraticAlgebra k[X] (cubic k) 0

/-- The coordinate `t`. -/
abbrev coordT : coordRing k := ⟨X, 0⟩

/-- The coordinate `ω`. -/
abbrev coordW : coordRing k := ⟨0, 1⟩

variable {k}

theorem coordW_sq : coordW k * coordW k = coordT k ^ 3 - coordT k := by
  ext1 <;> simp [pow_succ]

theorem eq_aeval_add (z : coordRing k) :
    z = aeval (coordT k) z.re + aeval (coordT k) z.im * coordW k := by
  have h : ∀ p : k[X], aeval (coordT k) p = (⟨p, 0⟩ : coordRing k) := fun p => by
    have hT : coordT k = algebraMap k[X] (coordRing k) X := rfl
    rw [hT, aeval_algebraMap_apply, aeval_X_left_apply]
    rfl
  rw [h, h]
  ext1 <;> simp

variable {S : Type*} [CommRing S] [Algebra k S]

/-- The homomorphism given by a solution of `b² = a³ - a`. -/
def lift (a b : S) (h : b * b = a ^ 3 - a) : coordRing k →ₐ[k] S where
  toFun z := aeval a z.re + aeval a z.im * b
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' z w := by simp [add_mul]; ring
  map_mul' z w := by
    have hc : aeval a (cubic k) = b * b := by simp [h]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero, map_add,
      map_mul, hc]
    ring
  commutes' c := by
    have : algebraMap k (coordRing k) c = ⟨C c, 0⟩ := rfl
    simp [this]

theorem lift_coordT (a b : S) (h : b * b = a ^ 3 - a) : lift a b h (coordT k) = a := by
  simp [lift]

theorem lift_coordW (a b : S) (h : b * b = a ^ 3 - a) : lift a b h (coordW k) = b := by
  simp [lift]

theorem algHom_ext {f g : coordRing k →ₐ[k] S} (h₁ : f (coordT k) = g (coordT k))
    (h₂ : f (coordW k) = g (coordW k)) : f = g := by
  refine AlgHom.ext fun z => ?_
  rw [eq_aeval_add z, map_add, map_add, map_mul, map_mul, ← aeval_algHom_apply,
    ← aeval_algHom_apply, ← aeval_algHom_apply, ← aeval_algHom_apply, h₁, h₂]

theorem natDegree_cubic : (cubic k).natDegree = 3 := by
  rw [cubic, natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

theorem cubic_ne_zero : cubic k ≠ 0 := fun h => by simpa [h] using natDegree_cubic (k := k)

/-- The norm of a non-zero element is non-zero, of degree at least three unless the element is a
polynomial in `t`. -/
theorem norm_ne_zero {z : coordRing k} (hz : z ≠ 0) :
    z.norm ≠ 0 ∧ (z.im ≠ 0 → 3 ≤ z.norm.natDegree) := by
  have hN : z.norm = z.re * z.re - cubic k * z.im * z.im := by
    rw [QuadraticAlgebra.norm_def]; ring
  by_cases him : z.im = 0
  · refine ⟨fun h => hz ?_, fun h => (h him).elim⟩
    rw [hN, him, mul_zero, sub_zero, mul_self_eq_zero] at h
    exact QuadraticAlgebra.ext h him
  · have hr : (cubic k * z.im * z.im).natDegree = 3 + 2 * z.im.natDegree := by
      rw [natDegree_mul (mul_ne_zero cubic_ne_zero him) him, natDegree_mul cubic_ne_zero him,
        natDegree_cubic]
      ring
    have hl : (z.re * z.re).natDegree = 2 * z.re.natDegree := by
      by_cases h : z.re = 0
      · simp [h]
      · rw [natDegree_mul h h]; ring
    have hd : 3 ≤ z.norm.natDegree := by
      rw [hN]
      rcases Nat.lt_or_ge (z.re * z.re).natDegree (cubic k * z.im * z.im).natDegree with h | h
      · rw [natDegree_sub_eq_right_of_natDegree_lt h]; omega
      · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]; omega
    exact ⟨fun h => by simp [h] at hd, fun _ => hd⟩

instance : IsDomain (coordRing k) :=
  have : NoZeroDivisors (coordRing k) := ⟨fun {z w} h => by
    by_contra! hzw
    exact mul_ne_zero (norm_ne_zero hzw.1).1 (norm_ne_zero hzw.2).1
      (by rw [← map_mul, h, QuadraticAlgebra.norm_zero])⟩
  NoZeroDivisors.to_isDomain _

variable (k)

/-- The point `(1, 0)`. -/
def evalOne : coordRing k →ₐ[k] k := lift 1 0 (by simp)

variable {k} [CharZero k]

/-- The ideal of the point `(1, 0)` is not principal. -/
theorem ker_evalOne_ne_span_singleton (g : coordRing k) :
    RingHom.ker (evalOne k) ≠ Ideal.span {g} := by
  intro h
  have hev : ∀ z : coordRing k, evalOne k z = z.re.eval 1 := fun z => by
    simp [evalOne, lift]
  have mem : ∀ z : coordRing k, z.re.eval 1 = 0 → g ∣ z := fun z hz =>
    Ideal.mem_span_singleton.1 (h ▸ RingHom.mem_ker.2 ((hev z).trans hz))
  obtain ⟨c, hc⟩ := mem ⟨X - 1, 0⟩ (by simp)
  obtain ⟨d, hd⟩ := mem ⟨0, 1⟩ (by simp)
  have hre : g.re.eval 1 = 0 :=
    (hev g).symm.trans (RingHom.mem_ker.1 (h ▸ Ideal.mem_span_singleton_self g))
  have hgne : g ≠ 0 := fun h0 => by
    simpa [h0] using congrArg QuadraticAlgebra.im hd
  have h₁ : g.norm ∣ (X - 1) ^ 2 :=
    ⟨c.norm, by rw [← map_mul, ← hc, QuadraticAlgebra.norm_def]; ring⟩
  have h₂ : g.norm ∣ cubic k :=
    ⟨-d.norm, by rw [mul_neg, ← map_mul, ← hd, QuadraticAlgebra.norm_def]; ring⟩
  have hle := natDegree_le_of_dvd h₁ (pow_ne_zero _ (X_sub_C_ne_zero (1 : k)))
  by_cases him : g.im = 0
  · have hN : g.norm = g.re * g.re := by rw [QuadraticAlgebra.norm_def, him]; ring
    obtain ⟨r, hr⟩ := (dvd_iff_isRoot (a := (1 : k))).2 hre
    obtain ⟨s, hs⟩ := h₂
    have := congrArg (fun p : k[X] => (derivative p).eval 1) (hs.trans (congrArg (· * s) hN))
    rw [hr] at this
    norm_num [cubic, derivative_mul] at this
  · have h3 := (norm_ne_zero hgne).2 him
    rw [natDegree_pow, show (X - 1 : k[X]) = X - C 1 by simp, natDegree_X_sub_C] at hle
    omega

omit [CharZero k] in
/-- A standard étale algebra over the polynomial ring is smooth of relative dimension one. -/
theorem isStandardSmooth_of_etale {S : Type u} [CommRing S] [Algebra k S]
    [Algebra k[X] S] [IsScalarTower k k[X] S] (P : StandardEtalePresentation k[X] S) :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap k S) := by
  have := P.toSubmersivePresentation.isStandardSmoothOfRelativeDimension (n := 0)
    (by simp [Algebra.Presentation.dimension])
  have h1 : RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap k k[X]) := by
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    let Q : Algebra.SubmersivePresentation k (MvPolynomial (Fin 1) k) (Fin 1) PEmpty.{1} :=
      { toGenerators := Algebra.Generators.mvPolynomial k (Fin 1)
        relation := PEmpty.elim
        span_range_relation_eq_ker := by
          rw [Algebra.Generators.ker_mvPolynomial, Set.range_eq_empty, Ideal.span_empty]
        map := PEmpty.elim
        map_inj := fun a => a.elim
        jacobian_isUnit := by
          rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
            map_one]
          exact isUnit_one }
    have := Q.isStandardSmoothOfRelativeDimension (n := 1)
      (by simp [Algebra.Presentation.dimension])
    exact .of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv k (Fin 1))
  rw [IsScalarTower.algebraMap_eq k k[X] S]
  simpa using RingHom.IsStandardSmoothOfRelativeDimension.comp (n := 0) (m := 1)
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 0).2 this) h1

variable (k)

/-- Where `ω` is invertible the cubic is standard étale over `k[t]`. -/
theorem isStandardSmooth_away_coordW :
    RingHom.IsStandardSmoothOfRelativeDimension 1
      (algebraMap k (Localization.Away (coordW k))) := by
  let S := Localization.Away (coordW k)
  let ι := algebraMap (coordRing k) S
  have hC : (X ^ 2 - C (cubic k) : (k[X])[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  let P : StandardEtalePair k[X] :=
    ⟨X ^ 2 - C (cubic k), hC, X, C (C 2⁻¹), 0, 1, by
      have h : (C (C 2⁻¹) : (k[X])[X]) * C (2 : k[X]) = 1 := by
        rw [← C_mul, show (2 : k[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul, inv_mul_cancel₀ two_ne_zero,
          map_one, map_one]
      rw [derivative_sub, derivative_C, derivative_X_pow]
      simp only [Nat.cast_ofNat, pow_one, sub_zero, mul_zero, add_zero]
      rw [show (C (2 : k[X]) : (k[X])[X]) = 2 from map_ofNat _ 2] at h ⊢
      linear_combination X * h⟩
  have hw : P.HasMap (ι (coordW k)) := by
    refine ⟨?_, by simpa [P] using IsLocalization.Away.algebraMap_isUnit (coordW k)⟩
    simp only [P, map_sub, map_pow, aeval_X, aeval_C, cubic]
    rw [sub_eq_zero, IsScalarTower.algebraMap_apply k[X] (coordRing k) S, ← map_pow, ← map_pow,
      ← map_sub]
    exact congrArg ι ((pow_two (coordW k)).trans coordW_sq)
  let _ : Algebra k P.Ring := ((algebraMap k[X] P.Ring).comp C).toAlgebra
  have : IsScalarTower k k[X] P.Ring := .of_algebraMap_eq fun _ => rfl
  let p := Polynomial.aeval (R := k) (algebraMap k[X] P.Ring X)
  have hp : ∀ q : k[X], p q = algebraMap k[X] P.Ring q := fun q => by
    rw [aeval_algebraMap_apply, aeval_X_left_apply]
  let φ : coordRing k →ₐ[k] P.Ring := lift (algebraMap k[X] P.Ring X) P.X (by
    have h := P.hasMap_X.1
    simp only [P, map_sub, map_pow, aeval_C, sub_eq_zero, pow_two] at h
    simpa [cubic] using h)
  have hu : IsUnit (φ (coordW k)) := by
    rw [lift_coordW]
    simpa [P] using P.hasMap_X.2
  let ψ₀ := IsLocalization.Away.lift (S := S) (coordW k) hu
  let ψ : S →ₐ[k[X]] P.Ring :=
    { toRingHom := ψ₀
      commutes' := fun q => by
        rw [IsScalarTower.algebraMap_apply k[X] (coordRing k) S]
        refine (IsLocalization.Away.lift_eq _ hu _).trans ?_
        simp [φ, lift, hp, QuadraticAlgebra.algebraMap_eq, p] }
  have h₁ : ψ.comp (P.lift _ hw) = AlgHom.id _ _ := P.hom_ext (by
    simp only [AlgHom.comp_apply, StandardEtalePair.lift_X, AlgHom.id_apply]
    exact (IsLocalization.Away.lift_eq _ hu _).trans (lift_coordW ..))
  have h₂ : (P.lift _ hw).comp ψ = AlgHom.id _ _ := by
    apply AlgHom.coe_ringHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers (coordW k)) ?_
    refine RingHom.ext fun z => ?_
    change P.lift _ hw (ψ₀ (ι z)) = ι z
    rw [show ψ₀ (ι z) = φ z from IsLocalization.Away.lift_eq _ hu z]
    conv_rhs => rw [eq_aeval_add z]
    change P.lift _ hw (p z.re + p z.im * P.X) = _
    rw [hp, hp, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, StandardEtalePair.lift_X,
      IsScalarTower.algebraMap_apply k[X] (coordRing k) S,
      IsScalarTower.algebraMap_apply k[X] (coordRing k) S, ← map_mul, ← map_add]
    congr 1
    conv_lhs => rw [← aeval_X_left_apply z.re, ← aeval_X_left_apply z.im,
      ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
    rfl
  exact isStandardSmooth_of_etale ⟨P, ι (coordW k), hw,
    (AlgEquiv.ofAlgHom _ ψ h₂ h₁).bijective⟩

omit [CharZero k] in
/-- Where `3 t² - 1` is invertible the cubic is standard étale over `k[ω]`. -/
theorem isStandardSmooth_away_derivative (S : Type u) [CommRing S] [Algebra k S]
    [Algebra (coordRing k) S] [IsScalarTower k (coordRing k) S]
    [IsLocalization.Away (3 * coordT k ^ 2 - 1) S] :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap k S) := by
  let ι := algebraMap (coordRing k) S
  let _ : Algebra k[X] S := (aeval (R := k) (ι (coordW k))).toRingHom.toAlgebra
  have : IsScalarTower k k[X] S := .of_algebraMap_eq fun c => (aeval_C (ι (coordW k)) c).symm
  have hX : algebraMap k[X] S X = ι (coordW k) := aeval_X _
  let c : k[X] := X ^ 2
  let P : StandardEtalePair k[X] :=
    ⟨X ^ 3 + (-X - C c), monic_X_pow_add (by
        refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
        · rw [degree_neg, degree_X]; exact WithBot.coe_lt_coe.2 (by norm_num)
        · exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 (by norm_num))),
      C 3 * X ^ 2 - 1, 1, 0, 1, by
        simp only [derivative_add, derivative_sub, derivative_neg, derivative_X, derivative_C,
          derivative_X_pow, Nat.cast_ofNat]
        ring⟩
  have hw : P.HasMap (ι (coordT k)) := by
    refine ⟨?_, ?_⟩
    · have h := congrArg ι (coordW_sq (k := k))
      simp only [map_mul, map_sub, map_pow] at h
      simp [P, c, hX, pow_two, h]
      ring
    · have h := IsLocalization.Away.algebraMap_isUnit (S := S) (3 * coordT k ^ 2 - 1)
      rw [map_sub, map_mul, map_pow, map_ofNat, map_one] at h
      simpa [P, map_ofNat] using h
  let _ : Algebra k P.Ring := ((algebraMap k[X] P.Ring).comp C).toAlgebra
  have : IsScalarTower k k[X] P.Ring := .of_algebraMap_eq fun _ => rfl
  let W : P.Ring := algebraMap k[X] P.Ring X
  let φ : coordRing k →ₐ[k] P.Ring := lift P.X W (by
    have h := P.hasMap_X.1
    simp [P, c] at h
    linear_combination -h)
  have hu : IsUnit (φ (3 * coordT k ^ 2 - 1)) := by
    rw [map_sub, map_mul, map_pow, map_ofNat, map_one, lift_coordT]
    simpa [P, map_ofNat] using P.hasMap_X.2
  let ψ₀ := IsLocalization.Away.lift (S := S) (3 * coordT k ^ 2 - 1) hu
  have hψ : ∀ z, ψ₀ (ι z) = φ z := fun z => IsLocalization.Away.lift_eq _ hu z
  let ψ : S →ₐ[k[X]] P.Ring :=
    { toRingHom := ψ₀
      commutes' := fun q => by
        change ψ₀ (aeval (ι (coordW k)) q) = _
        rw [show aeval (ι (coordW k)) q = ι (aeval (coordW k) q) from
          aeval_algebraMap_apply S (coordW k) q, hψ, ← aeval_algHom_apply, lift_coordW,
          aeval_algebraMap_apply, aeval_X_left_apply] }
  have h₁ : ψ.comp (P.lift _ hw) = AlgHom.id _ _ := P.hom_ext (by
    simp only [AlgHom.comp_apply, StandardEtalePair.lift_X, AlgHom.id_apply]
    exact (hψ _).trans (lift_coordT ..))
  have h₂ : (P.lift _ hw).comp ψ = AlgHom.id _ _ := by
    apply AlgHom.coe_ringHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers (3 * coordT k ^ 2 - 1)) ?_
    have key : ((P.lift _ hw).restrictScalars k).comp φ =
        IsScalarTower.toAlgHom k (coordRing k) S := algHom_ext
      (by simp [φ, lift_coordT, ι])
      (by simp [φ, lift_coordW, W, hX, ι])
    refine RingHom.ext fun z => ?_
    change P.lift _ hw (ψ₀ (ι z)) = ι z
    rw [hψ]
    exact congr($key z)
  exact isStandardSmooth_of_etale ⟨P, ι (coordT k), hw,
    (AlgEquiv.ofAlgHom _ ψ h₂ h₁).bijective⟩

/-- The affine cubic is smooth of relative dimension one. -/
theorem isStandardSmooth_locally :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap k (coordRing k)) := by
  refine ⟨{coordW k, 3 * coordT k ^ 2 - 1}, ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    let t := coordT k
    let h : coordRing k := algebraMap k (coordRing k) 2⁻¹
    refine ⟨-(9 * t * h) * coordW k, 3 * t ^ 2 * h - 1, ?_⟩
    have h2 : 2 * h = 1 := by
      rw [show (2 : coordRing k) = algebraMap k (coordRing k) 2 from (map_ofNat _ 2).symm,
        ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
    linear_combination (-(9 * t * h)) * coordW_sq (k := k) + (3 * t ^ 2) * h2
  · rintro r (rfl | rfl)
    · rw [← IsScalarTower.algebraMap_eq]; exact isStandardSmooth_away_coordW k
    · rw [← IsScalarTower.algebraMap_eq]; exact isStandardSmooth_away_derivative k _

end AlgebraicGeometry.EllipticWitness
