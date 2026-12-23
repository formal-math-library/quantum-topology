import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Polynomial

namespace WeilWeight.Sanity

/-- Dimensions of the cohomology of `ℙ¹`: `1` in degrees `0` and `2`, else `0`. -/
def projLineDim : ℕ → ℕ
  | 0 => 1
  | 2 => 1
  | _ => 0

section Frobenius

variable {K : Type*} [Field K]

/-- The endomorphism `c i • 1` of `K^{d i}` in each degree `i`. -/
noncomputable def scalarFrob (d : ℕ → ℕ) (c : ℕ → K) (i : ℕ) : Module.End K (Fin (d i) → K) :=
  Matrix.toLin' (Matrix.diagonal fun _ => c i)

/-- The eigenvalues of `scalarFrob d c i` are `c i`, when `d i ≠ 0`. -/
theorem mem_aroots_scalarFrob {d : ℕ → ℕ} {c : ℕ → K} {i : ℕ} {α : AlgebraicClosure K} :
    α ∈ (scalarFrob d c i).charpoly.aroots (AlgebraicClosure K) ↔
      d i ≠ 0 ∧ α = algebraMap K _ (c i) := by
  rw [scalarFrob, Matrix.charpoly_toLin', Matrix.charpoly_diagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, aroots_pow, aroots_X_sub_C, Multiset.mem_nsmul,
    Multiset.mem_singleton]

end Frobenius

/-- The roots of `X² + X + 2` in `ℂ` have absolute value `√2`. -/
theorem norm_of_sq_add_self_add_two {β : ℂ} (hβ : β ^ 2 + β + 2 = 0) :
    ‖β‖ = (2 : ℝ) ^ (((1 : ℤ) : ℝ) / 2) := by
  have hre := congrArg Complex.re hβ
  have him := congrArg Complex.im hβ
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im] at hre him
  have hy : β.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg (β.re + 1 / 2)]
  have hx : β.re = -1 / 2 := by
    have : β.im * (2 * β.re + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hy
    · linarith
  have hn : ‖β‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hx] at hre ⊢
    nlinarith
  rw [show ((1 : ℤ) : ℝ) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← hn,
    Real.sqrt_sq (norm_nonneg _)]

/-- A rational number `r` is a Weil number of weight `w` relative to `q` iff `|r| = q ^ (w / 2)`. -/
theorem isWeilNumber_algebraMap_rat_iff {K : Type*} [Field K] [CharZero K] (q : ℕ) (w : ℤ)
    (r : ℚ) : IsWeilNumber q w (algebraMap ℚ K r) ↔ |(r : ℝ)| = (q : ℝ) ^ ((w : ℝ) / 2) := by
  unfold IsWeilNumber
  rw [minpoly.eq_X_sub_C]
  constructor
  · rintro ⟨-, h⟩
    rw [← Complex.norm_ratCast]
    exact h r (by simp)
  · intro h
    refine ⟨isAlgebraic_algebraMap r, fun β hβ => ?_⟩
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hβ
    rw [hβ, eq_ratCast, Complex.norm_ratCast, h]

/-- `2` is not a Weil number of weight `1` relative to `2` (its absolute value is `2 ≠ √2`). -/
theorem not_isWeilNumber_two : ¬ IsWeilNumber 2 1 (2 : ℂ) := by
  intro h
  have := (isWeilNumber_algebraMap_rat_iff (K := ℂ) 2 1 2).1 (by simpa using h)
  rw [show ((1 : ℤ) : ℝ) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at this
  norm_num at this
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- The Frobenius eigenvalues of `y² + xy = x³ + 1` over `𝔽₂` (four points, trace `-1`),
the roots of `X² + X + 2`, are Weil numbers of weight `1` relative to `2`. -/
theorem isWeilNumber_of_sq_add_self_add_two {α : ℂ} (hα : α ^ 2 + α + 2 = 0) :
    IsWeilNumber 2 1 α := by
  have hP : aeval α (X ^ 2 + X + C 2 : ℚ[X]) = 0 := by
    simp only [map_add, map_pow, aeval_X, map_ofNat, hα]
  have hne : (X ^ 2 + X + C 2 : ℚ[X]) ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp at this
  refine ⟨⟨_, hne, hP⟩, fun β hβ => norm_of_sq_add_self_add_two ?_⟩
  obtain ⟨c, hc⟩ := minpoly.dvd ℚ α hP
  have := congrArg (aeval β) hc
  simp only [map_mul, hβ, zero_mul, map_add, map_pow, aeval_X, map_ofNat] at this
  exact this

/-- The complex conjugates of a Weil number (roots of its minimal polynomial, in any field of
characteristic zero) are Weil numbers of the same weight. -/
theorem IsWeilNumber.of_aeval_minpoly {K L : Type*} [Field K] [CharZero K] [Field L]
    [CharZero L] {q : ℕ} {w : ℤ} {α : K} (hα : IsWeilNumber q w α) {β : L}
    (hβ : aeval β (minpoly ℚ α) = 0) : IsWeilNumber q w β := by
  obtain ⟨halg, habs⟩ := hα
  have hint := halg.isIntegral
  have e : minpoly ℚ α = minpoly ℚ β :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hβ (minpoly.monic hint)
  exact ⟨⟨minpoly ℚ α, minpoly.ne_zero hint, hβ⟩, fun γ hγ => habs γ (by rwa [e])⟩

section RiemannHypothesis

variable {K : Type*} [Field K] [CharZero K]

/-- The cohomology of `ℙ¹` over `𝔽_p` (coefficients in any `K` of characteristic zero,
e.g. `ℚ_ℓ`), with geometric Frobenius `1` on `H⁰` and `p` on `H²`, satisfies the Riemann
hypothesis. -/
theorem weilRiemannHypothesis_projectiveLine (p : ℕ) :
    WeilRiemannHypothesis p (fun i => Fin (projLineDim i) → K)
      (scalarFrob projLineDim fun i => (p : K) ^ (i / 2)) := by
  intro i α hα
  obtain ⟨hd, rfl⟩ := mem_aroots_scalarFrob.1 hα
  have e (k : ℕ) : algebraMap K (AlgebraicClosure K) ((p : K) ^ k) =
      algebraMap ℚ (AlgebraicClosure K) ((p : ℚ) ^ k) := by simp
  have hint (k : ℕ) : IsIntegral ℤ (algebraMap K (AlgebraicClosure K) ((p : K) ^ k)) := by
    rw [map_pow, map_natCast]
    exact (isIntegral_natCast p).pow k
  rcases i with _ | _ | _ | i
  · refine ⟨hint _, ?_⟩
    rw [e, isWeilNumber_algebraMap_rat_iff]
    simp
  · exact absurd rfl hd
  · refine ⟨hint _, ?_⟩
    rw [e, isWeilNumber_algebraMap_rat_iff,
      show (((0 + 1 + 1 : ℕ) : ℤ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    simp
  · exact absurd rfl hd

/-- Non-instance: with the arithmetic Frobenius (`p⁻¹` on `H²` of `ℙ¹`, here `p = 2`) the
Riemann hypothesis fails. -/
theorem not_weilRiemannHypothesis_projectiveLine_arithmetic :
    ¬ WeilRiemannHypothesis 2 (fun i => Fin (projLineDim i) → K)
      (scalarFrob projLineDim fun i => (((2 : ℕ) : K) ^ (i / 2))⁻¹) := by
  intro h
  have := (h 2 _ (mem_aroots_scalarFrob.2 ⟨by simp [projLineDim], rfl⟩)).2
  have e : algebraMap K (AlgebraicClosure K) (((2 : ℕ) : K) ^ (2 / 2))⁻¹ =
      algebraMap ℚ (AlgebraicClosure K) (((2 : ℕ) : ℚ) ^ (2 / 2))⁻¹ := by
    rw [map_inv₀, map_pow, map_natCast, map_inv₀, map_pow, map_natCast]
  rw [e, isWeilNumber_algebraMap_rat_iff, show (((2 : ℕ) : ℤ) : ℝ) / 2 = 1 by norm_num,
    Real.rpow_one] at this
  norm_num at this

/-- Non-instance: a rotation `!![0, -1; 1, 0]` in degree `1` (eigenvalues `±i`, of absolute
value `1 ≠ √2`, not in `K` for `K = ℚ`) violates the Riemann hypothesis relative to `q = 2`. -/
theorem not_weilRiemannHypothesis_rotation :
    ¬ WeilRiemannHypothesis 2 (fun _ => Fin 2 → K)
      (fun _ => Matrix.toLin' !![(0 : K), -1; 1, 0]) := by
  intro h
  have hc : (Matrix.toLin' !![(0 : K), -1; 1, 0]).charpoly = X ^ 2 + C 1 := by
    rw [Matrix.charpoly_toLin', Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) (X ^ 2 + C 1 : K[X])
    (by rw [degree_X_pow_add_C (by norm_num)]; norm_num)
  have hmem : α ∈ (X ^ 2 + C 1 : K[X]).aroots (AlgebraicClosure K) :=
    mem_aroots.2 ⟨X_pow_add_C_ne_zero (by norm_num) 1, hα⟩
  obtain ⟨-, halg, habs⟩ := h 1 α (hc ▸ hmem)
  have hα2 : α ^ 2 + 1 = 0 := by simpa using hα
  have hQ : aeval α (X ^ 2 + C 1 : ℚ[X]) = 0 := by simpa using hα2
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (minpoly ℚ α)
    (minpoly.degree_pos halg.isIntegral).ne'
  have hβ2 : β ^ 2 = -1 := by
    obtain ⟨c, hc'⟩ := minpoly.dvd ℚ α hQ
    have := congrArg (aeval β) hc'
    simp only [map_mul, hβ, zero_mul, map_add, map_pow, aeval_X, map_one] at this
    linear_combination this
  have h1 : ‖β‖ = 1 := by
    have := congrArg norm hβ2
    rw [norm_pow, norm_neg, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have h2 := habs β hβ
  rw [h1, show (((1 : ℕ) : ℤ) : ℝ) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h2
  have h3 : (1 : ℝ) = √2 := by exact_mod_cast h2
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end RiemannHypothesis

section Monodromy

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Degenerate case `N = 0` (no monodromy): the filtration is `0` in negative degrees and `V` in
degrees `≥ 0`. -/
theorem monodromyFiltration_zero (k : ℤ) :
    (0 : Module.End K V).monodromyFiltration k = if 0 ≤ k then ⊤ else ⊥ := by
  unfold Module.End.monodromyFiltration
  split_ifs with hk
  · refine eq_top_iff.2 (le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le (by push_cast; omega)
      ?_)))
    simp [Module.End.one_eq_id]
  · refine eq_bot_iff.2 (iSup_le fun j => iSup_le fun l => iSup_le fun h => ?_)
    rcases j with _ | j
    · have hl : l = 0 := by push_cast at h; omega
      subst hl
      simp [Module.End.one_eq_id]
    · simp [zero_pow (Nat.succ_ne_zero j)]

/-- For `N² = 0` the monodromy filtration is `0 ⊆ im N ⊆ ker N ⊆ V` in degrees `-2, -1, 0, 1`
(as for the Tate module of a semistable abelian variety). -/
theorem monodromyFiltration_of_sq_eq_zero (N : Module.End K V) (hN : N ^ 2 = 0) :
    N.monodromyFiltration (-2) = ⊥ ∧ N.monodromyFiltration (-1) = LinearMap.range N ∧
      N.monodromyFiltration 0 = LinearMap.ker N ∧ N.monodromyFiltration 1 = ⊤ := by
  have h2 (j : ℕ) : N ^ (j + 1 + 1) = 0 := by rw [add_assoc, pow_add, hN, mul_zero]
  have hle : LinearMap.range N ≤ LinearMap.ker N := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← sq, hN, LinearMap.zero_apply]
  have h0' : LinearMap.range (N ^ 0) = ⊤ := by
    rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id]
  have hk2 : LinearMap.ker (N ^ 2) = ⊤ := by rw [hN, LinearMap.ker_zero]
  have hr (j : ℕ) (l : ℕ) : LinearMap.range (N ^ (j + 1 + 1)) ⊓ LinearMap.ker (N ^ l) = ⊥ := by
    rw [h2, LinearMap.range_zero, bot_inf_eq]
  have hb (j : ℕ) : LinearMap.range (N ^ j) ⊓ LinearMap.ker (N ^ 0) = ⊥ := by
    simp [Module.End.one_eq_id]
  have h1 : LinearMap.range (N ^ 1) = LinearMap.range N ∧ LinearMap.ker (N ^ 1) = LinearMap.ker N :=
    by rw [pow_one]; exact ⟨rfl, rfl⟩
  unfold Module.End.monodromyFiltration
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine eq_bot_iff.2 (iSup_le fun j => iSup_le fun l => iSup_le fun h => ?_)
    rcases j with _ | _ | j
    · exfalso; push_cast at h; omega
    · rcases l with _ | l
      · exact (hb _).le
      · exfalso; push_cast at h; omega
    · exact (hr j l).le
  · refine le_antisymm (iSup_le fun j => iSup_le fun l => iSup_le fun h => ?_) ?_
    · rcases j with _ | _ | j
      · rcases l with _ | l
        · exact (hb _).trans_le bot_le
        · exfalso; push_cast at h; omega
      · exact inf_le_left.trans h1.1.le
      · exact (hr j l).trans_le bot_le
    · exact le_iSup_of_le 1 (le_iSup_of_le 1 (le_iSup_of_le (by norm_num)
        (le_inf h1.1.ge (hle.trans h1.2.ge))))
  · refine le_antisymm (iSup_le fun j => iSup_le fun l => iSup_le fun h => ?_) ?_
    · rcases j with _ | _ | j
      · rcases l with _ | _ | l
        · exact (hb _).trans_le bot_le
        · exact inf_le_right.trans h1.2.le
        · exfalso; push_cast at h; omega
      · exact inf_le_left.trans (h1.1.le.trans hle)
      · exact (hr j l).trans_le bot_le
    · exact le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le (by norm_num)
        (le_inf (le_top.trans h0'.ge) h1.2.ge)))
  · exact eq_top_iff.2 (le_iSup_of_le 0 (le_iSup_of_le 2 (le_iSup_of_le (by norm_num)
      (le_inf h0'.ge hk2.ge))))

/-- The monodromy operator lowers the filtration by two: `N M_k ⊆ M_{k-2}`. -/
theorem map_monodromyFiltration_le (N : Module.End K V) (k : ℤ) :
    (N.monodromyFiltration k).map N ≤ N.monodromyFiltration (k - 2) := by
  simp only [Module.End.monodromyFiltration, Submodule.map_iSup]
  refine iSup_le fun j => iSup_le fun l => iSup_le fun h => ?_
  rcases l with _ | l
  · simp [Module.End.one_eq_id]
  · refine le_iSup_of_le (j + 1) (le_iSup_of_le l (le_iSup_of_le (by push_cast at h ⊢; omega) ?_))
    rintro _ ⟨_, ⟨⟨y, rfl⟩, hx⟩, rfl⟩
    refine ⟨⟨y, ?_⟩, ?_⟩
    · rw [pow_succ', Module.End.mul_apply]
    · change (N ^ l) (N ((N ^ j) y)) = 0
      rw [← Module.End.mul_apply, ← pow_succ]
      exact hx

end Monodromy

end WeilWeight.Sanity
