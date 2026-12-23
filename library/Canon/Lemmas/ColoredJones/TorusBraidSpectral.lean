import Canon.Lemmas.ColoredJones.FullTwist
import Canon.Lemmas.ColoredJones.WeightTrace
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.LaurentPolynomial.FiniteRange
import Canon.Lemmas.LinearAlgebra.TracePowOfPowEqSmul
import Canon.Lemmas.QuantumGroup.Sl2Weight.Basic
import Canon.Lemmas.QuantumGroup.Sl2Weight.Casimir
import Canon.Lemmas.QuantumGroup.Sl2Weight.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The spectral step for the torus braids at a real point

At a real point `u > 1` the matrices of the braids on `p` strands act on the highest weight
vectors of weight `l` of the `p`-th tensor power of the `(n + 1)`-dimensional representation of
quantum `sl₂`, and the full twist acts there by the scalar `u ^ a`,
`a = p (n² + 2 n) - (l² + 2 l)`. So the torus braid with one twist is `u ^ (a / p)` times an
operator of order dividing `p`, and the trace of the torus braid with `q` twists on the highest
weight vectors is `u ^ (q a / p)` times a sum of `p`-th roots of unity with multiplicities.
This trace is the value at `u` of the difference of two weight traces.

## Main results

* `ColoredJones.exists_eval₂_weightTrace_sub_eq`: the value of
  `weightTrace n p w l - weightTrace n p w (l + 2)` at a real point `u > 1`, for a word `w` of
  the torus braid on `p` strands with `q` twists.
-/

open LaurentPolynomial QuantumGroup QuantumGroup.Sl2RMatrix SiteMatrix

noncomputable section

/-! ## The spectral step -/

namespace ColoredJones

open QuantumGroup.Sl2Weight

/-- A family of endomorphisms `g k`, `k` an integer, of a finite-dimensional complex vector
space, with `g 0 = 1`, `g (a + b) = g a * g b` and `g p = z ^ p`, `z ≠ 0`: the trace of `g q` is
`z ^ q` times a sum of `p`-th roots of unity with natural multiplicities that add up to the
dimension. -/
private theorem exists_trace_eq_of_add {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (g : ℤ → V →ₗ[ℂ] V) (h0 : g 0 = 1)
    (hadd : ∀ a b : ℤ, g (a + b) = g a * g b) {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : z ≠ 0)
    (hg : g p = (z ^ p) • (1 : V →ₗ[ℂ] V)) (q : ℤ) :
    ∃ m : Fin p → ℕ, ∑ j, m j = Module.finrank ℂ V ∧
      LinearMap.trace ℂ V (g q) =
        z ^ q * ∑ j : Fin p, (m j : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (q.natAbs : ℕ) / p) := by
  have hpow : ∀ (e : ℤ) (k : ℕ), g (e * k) = g e ^ k := by
    intro e k
    induction k with
    | zero => rw [Nat.cast_zero, mul_zero, h0, pow_zero]
    | succ k ih => rw [Nat.cast_succ, mul_add, mul_one, hadd, ih, pow_succ]
  rcases le_or_gt 0 q with hq | hq
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    have h1 : g 1 ^ p = (z ^ p) • (1 : V →ₗ[ℂ] V) := by rw [← hpow, one_mul, hg]
    obtain ⟨m, hm, htr⟩ := LinearMap.exists_trace_pow_eq_of_pow_eq_smul (g 1) hp hz h1
    refine ⟨m, hm, ?_⟩
    rw [Int.natAbs_natCast, zpow_natCast, ← htr k, ← hpow, one_mul]
  · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hq.le
    have h2 : g (-1) ^ p = (z⁻¹ ^ p) • (1 : V →ₗ[ℂ] V) := by
      have h3 : g (-(p : ℤ)) * g p = 1 := by rw [← hadd, neg_add_cancel, h0]
      rw [hg, mul_smul_comm, mul_one] at h3
      rw [← hpow, neg_one_mul, inv_pow, ← h3, smul_smul, inv_mul_cancel₀ (pow_ne_zero p hz),
        one_smul]
    obtain ⟨m, hm, htr⟩ :=
      LinearMap.exists_trace_pow_eq_of_pow_eq_smul (g (-1)) hp (inv_ne_zero hz) h2
    refine ⟨m, hm, ?_⟩
    rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← htr k, ← hpow,
      neg_one_mul]

/-- The value of a Laurent polynomial with integer coefficients at a real point, read in the
complex numbers, is its value at the same point of the complex numbers. -/
private theorem ofReal_eval₂ (u : ℝˣ) (f : LaurentPolynomial ℤ) :
    ((LaurentPolynomial.eval₂ (Int.castRingHom ℝ) u f : ℝ) : ℂ) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.map (Complex.ofRealHom : ℝ →* ℂ) u) f := by
  rw [LaurentPolynomial.eval₂_eq_sum, LaurentPolynomial.eval₂_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_mul, ← map_zpow, Units.coe_map]
  simp

/-- The matrix of the torus braid on `p` strands with `k` twists, with its entries mapped to a
field. -/
private def torusMat {𝕜 : Type*} [Field 𝕜] (φ : LaurentPolynomial ℤ →+* 𝕜) (n p : ℕ) (k : ℤ) :
    Matrix (Fin p → Fin (n + 1)) (Fin p → Fin (n + 1)) 𝕜 :=
  (braidRep n p (Braid.torusBraid p k)).val.map φ

/-- The matrix of the torus braid without twists is the identity. -/
private theorem torusMat_zero {𝕜 : Type*} [Field 𝕜] (φ : LaurentPolynomial ℤ →+* 𝕜) (n p : ℕ) :
    torusMat φ n p 0 = 1 := by
  rw [torusMat, Braid.torusBraid_zero_right, map_one, Units.val_one,
    Matrix.map_one _ (map_zero φ) (map_one φ)]

/-- The matrices of the torus braids multiply as the numbers of twists add. -/
private theorem torusMat_add {𝕜 : Type*} [Field 𝕜] (φ : LaurentPolynomial ℤ →+* 𝕜) (n p : ℕ)
    (a b : ℤ) : torusMat φ n p (a + b) = torusMat φ n p a * torusMat φ n p b := by
  rw [torusMat, Braid.torusBraid_add, map_mul, Units.val_mul, Matrix.map_mul]
  rfl

/-- The matrix of a torus braid is the mapped matrix of any of its words. -/
private theorem torusMat_eq_map_braidMatrix {𝕜 : Type*} [Field 𝕜]
    (φ : LaurentPolynomial ℤ →+* 𝕜) (n p : ℕ) (k : ℤ) (w : List (Fin (p - 1) × Bool))
    (hw : Braid.BraidGroup.mk p (FreeGroup.mk w) = Braid.torusBraid p k) :
    torusMat φ n p k = (braidMatrix (n + 1) p w).map φ := by
  rw [torusMat, braidMatrix_succ, hw]

/-- The matrix of a torus braid commutes with the actions of `E`, `F` and `K`. -/
private theorem torusMat_commute {𝕜 : Type*} [Field 𝕜] (φ : LaurentPolynomial ℤ →+* 𝕜)
    (n p : ℕ) (k : ℤ) :
    Commute (torusMat φ n p k) (eAll (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n p) ∧
      Commute (torusMat φ n p k) (fAll (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n p) ∧
      Commute (torusMat φ n p k)
        (kMat (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) (weight n p)) := by
  obtain ⟨x, hx⟩ := Braid.BraidGroup.mk_surjective p (Braid.torusBraid p k)
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  rw [torusMat_eq_map_braidMatrix φ n p k w hx]
  exact map_braidMatrix_commute φ n p w

/-- The matrix of the full twist is a scalar on the highest weight vectors. -/
private theorem torusMat_self_mulVec {𝕜 : Type*} [Field 𝕜] (φ : LaurentPolynomial ℤ →+* 𝕜)
    (hv : ∀ a : ℤ, Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v ^ a = 1 → a = 0) (n p l : ℕ)
    (x : (Fin p → Fin (n + 1)) → 𝕜)
    (hx : x ∈ hwSpace (weight n p) (eAll (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n p) l) :
    (torusMat φ n p p).mulVec x =
      φ (T ((p : ℤ) * ((n : ℤ) ^ 2 + 2 * n) - ((l : ℤ) ^ 2 + 2 * l))) • x :=
  mulVec_braidRep_torusBraid_self φ hv n p l x hx

/-- The spectral step at a point of the complex numbers at which the image of `v` is not a root
of unity, with a `p`-th root `z` of the scalar of the full twist. -/
private theorem exists_map_weightTrace_sub_eq (φ : LaurentPolynomial ℤ →+* ℂ)
    (hv : ∀ a : ℤ, Units.map (φ : LaurentPolynomial ℤ →* ℂ) v ^ a = 1 → a = 0) (n p : ℕ)
    (hp : 1 ≤ p) (q : ℤ) (w : List (Fin (p - 1) × Bool))
    (hw : Braid.BraidGroup.mk p (FreeGroup.mk w) = Braid.torusBraid p q) (l : ℕ) {z : ℂ}
    (hz : z ≠ 0)
    (hzp : z ^ p = φ (T ((p : ℤ) * ((n : ℤ) ^ 2 + 2 * n) - ((l : ℤ) ^ 2 + 2 * l)))) :
    ∃ m : Fin p → ℕ, ∑ j, m j ≤ (n + 1) ^ p ∧
      φ (weightTrace n p w l - weightTrace n p w ((l : ℤ) + 2)) =
        z ^ q * ∑ j : Fin p, (m j : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (q.natAbs : ℕ) / p) := by
  have hrep := isRep_eAll_fAll_inv (Units.map (φ : LaurentPolynomial ℤ →* ℂ) v) hv n p
  -- the matrices of the torus braids preserve the highest weight vectors
  have hinv : ∀ k : ℤ,
      ∀ x ∈ hwSpace (weight n p) (eAll (Units.map (φ : LaurentPolynomial ℤ →* ℂ) v) n p) l,
        (torusMat φ n p k).mulVecLin x ∈
          hwSpace (weight n p) (eAll (Units.map (φ : LaurentPolynomial ℤ →* ℂ) v) n p) l :=
    fun k => mulVec_mem_hwSpace hrep (torusMat_commute φ n p k).1 (torusMat_commute φ n p k).2.2 l
  -- the family of the restrictions
  have h0 : (torusMat φ n p 0).mulVecLin.restrict (hinv 0) = 1 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [LinearMap.coe_restrict_apply, Matrix.mulVecLin_apply, torusMat_zero, Matrix.one_mulVec]
    rfl
  have hadd : ∀ b c : ℤ, (torusMat φ n p (b + c)).mulVecLin.restrict (hinv (b + c)) =
      (torusMat φ n p b).mulVecLin.restrict (hinv b) *
        (torusMat φ n p c).mulVecLin.restrict (hinv c) := by
    intro b c
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [LinearMap.coe_restrict_apply, Matrix.mulVecLin_apply, torusMat_add,
      ← Matrix.mulVec_mulVec]
    rfl
  have hgp : (torusMat φ n p (p : ℤ)).mulVecLin.restrict (hinv p) = (z ^ p) • 1 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [LinearMap.coe_restrict_apply, Matrix.mulVecLin_apply,
      torusMat_self_mulVec φ hv n p l x.1 x.2, ← hzp]
    rfl
  obtain ⟨m, hm, htr⟩ := exists_trace_eq_of_add
    (fun k => (torusMat φ n p k).mulVecLin.restrict (hinv k)) h0 hadd (by omega) hz hgp q
  refine ⟨m, ?_, ?_⟩
  · rw [hm]
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · rw [map_sub, ← sum_filter_map_braidMatrix, ← sum_filter_map_braidMatrix,
      ← torusMat_eq_map_braidMatrix φ n p q w hw,
      sum_diag_sub_sum_diag hrep (torusMat_commute φ n p q).1 (torusMat_commute φ n p q).2.1
        (torusMat_commute φ n p q).2.2 l (hinv q), htr]

/-- **The spectral step at a real point.** At a real point `u > 1` the value of
`weightTrace l - weightTrace (l + 2)` for a word of the torus braid on `p` strands with `q`
twists is `u ^ (q a / p)`, `a = p (n² + 2 n) - (l² + 2 l)`, times a sum of `p`-th roots of
unity with natural multiplicities that add up to at most `(n + 1) ^ p`. -/
theorem exists_eval₂_weightTrace_sub_eq (n p : ℕ) (hp : 1 ≤ p) (q : ℤ)
    (w : List (Fin (p - 1) × Bool))
    (hw : Braid.BraidGroup.mk p (FreeGroup.mk w) = Braid.torusBraid p q) (l : ℕ) (u : ℝˣ)
    (hu : 1 < (u : ℝ)) :
    ∃ m : Fin p → ℕ, ∑ j, m j ≤ (n + 1) ^ p ∧
      ((LaurentPolynomial.eval₂ (Int.castRingHom ℝ) u
          (weightTrace n p w l - weightTrace n p w ((l : ℤ) + 2)) : ℝ) : ℂ) =
        (((u : ℝ) ^ ((q : ℝ) * ((p : ℝ) * ((n : ℝ) ^ 2 + 2 * n) - ((l : ℝ) ^ 2 + 2 * l)) / p) :
            ℝ) : ℂ) *
          ∑ j : Fin p, (m j : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (q.natAbs : ℕ) / p) := by
  have hu0 : (0 : ℝ) < u := zero_lt_one.trans hu
  -- the point, in the complex numbers
  obtain ⟨φ, hφ⟩ : ∃ φ : LaurentPolynomial ℤ →+* ℂ, φ = LaurentPolynomial.eval₂
      (Int.castRingHom ℂ) (Units.map (Complex.ofRealHom : ℝ →* ℂ) u) := ⟨_, rfl⟩
  have hφT : ∀ a : ℤ, φ (T a) = (((u : ℝ) ^ a : ℝ) : ℂ) := by
    intro a
    rw [hφ, eval₂_T, ← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]
    rfl
  -- the image of `v` is not a root of unity
  have hv : ∀ a : ℤ, Units.map (φ : LaurentPolynomial ℤ →* ℂ) v ^ a = 1 → a = 0 := by
    intro a ha
    have h1 : ((Units.map (φ : LaurentPolynomial ℤ →* ℂ) v ^ a : ℂˣ) : ℂ) = 1 := by
      rw [ha, Units.val_one]
    rw [← map_zpow, Units.coe_map, val_v_zpow] at h1
    have h2 : (u : ℝ) ^ (2 * a) = 1 := by
      have h3 := (hφT (2 * a)).symm.trans h1
      exact_mod_cast h3
    have h4 := (zpow_eq_one_iff_right₀ hu0.le hu.ne').1 h2
    omega
  -- the exponent of the full twist and a `p`-th root of its scalar
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (p : ℤ) * ((n : ℤ) ^ 2 + 2 * n) - ((l : ℤ) ^ 2 + 2 * l) :=
    ⟨_, rfl⟩
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (u : ℝ) ^ ((a : ℝ) / p) := ⟨_, rfl⟩
  have hz0 : (z : ℂ) ≠ 0 := by
    rw [hz]
    exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hu0 _).ne'
  have hzp : (z : ℂ) ^ p = φ (T a) := by
    rw [hφT, ← Complex.ofReal_pow, hz, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le,
      div_mul_cancel₀ _ hp0, Real.rpow_intCast]
  have hzq : (z : ℂ) ^ q = (((u : ℝ) ^ ((q : ℝ) * ((p : ℝ) * ((n : ℝ) ^ 2 + 2 * n) -
      ((l : ℝ) ^ 2 + 2 * l)) / p) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_zpow, hz, ← Real.rpow_intCast, ← Real.rpow_mul hu0.le, ha]
    congr 2
    push_cast
    ring
  rw [ha] at hzp
  obtain ⟨m, hm, hval⟩ := exists_map_weightTrace_sub_eq φ hv n p hp q w hw l hz0 hzp
  exact ⟨m, hm, by rw [ofReal_eval₂, ← hφ, hval, hzq]⟩

end ColoredJones
