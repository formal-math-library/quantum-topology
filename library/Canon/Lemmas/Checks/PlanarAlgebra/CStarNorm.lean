/-
The norm of a C*-planar algebra, after V. F. R. Jones, Planar algebras I, Corollary 1.36.
-/
import Canon.Lemmas.PlanarAlgebra.TracePositive
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The levels of a C*-planar algebra are C*-algebras

On every level of a C*-planar algebra there is exactly one norm of algebras with
`‖x* x‖ = ‖x‖ ^ 2`: the norm of the multiplication by `x` on the level, a Hilbert space for the
form of the trace.

## Main results

* `Checks.PlanarAlgebra.existsUnique_norm_star_mul_self`: a finite-dimensional star algebra with a
  positive definite functional has exactly one such norm.
* `Checks.PlanarAlgebra.existsUnique_norm_of_isCStar`: the levels of a C*-planar algebra.
-/

open PlanarAlgebraB

namespace Checks.PlanarAlgebra

universe u v w

section StarAlgebra

variable {𝕜 : Type w} [RCLike 𝕜] {A : Type v} [Ring A] [Algebra 𝕜 A]

/-- On a finite-dimensional algebra any norm is bounded by a multiple of any other one. -/
theorem exists_algebraNorm_le_mul [Module.Finite 𝕜 A] (p q : AlgebraNorm 𝕜 A) :
    ∃ C : ℝ, ∀ x, p x ≤ C * q x := by
  let : NormedRing A := q.toRingNorm.toNormedRing
  let : NormedSpace 𝕜 A := { norm_smul_le := fun r x => (q.smul' r x).le }
  let b := Module.finBasis 𝕜 A
  refine ⟨∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * p (b i), fun x => ?_⟩
  calc p x = p (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
    _ ≤ ∑ i, p (b.repr x i • b i) :=
      Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ ≤ _ := ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul_eq_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm x) (apply_nonneg p _)

variable [StarRing A]

/-- A norm with `‖x* x‖ = ‖x‖ ^ 2` multiplies on the powers `x ^ 2 ^ n` of a self-adjoint
element. -/
theorem algebraNorm_pow_two_pow {p : AlgebraNorm 𝕜 A} (hp : ∀ x, p (star x * x) = p x ^ 2) {x : A}
    (hx : IsSelfAdjoint x) (n : ℕ) : p (x ^ 2 ^ n) = p x ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hp (x ^ 2 ^ n)
    rw [(hx.pow _).star_eq, ih, ← pow_add, ← pow_mul, ← two_mul] at h
    rw [pow_succ, mul_comm, h, mul_comm]

variable [Module.Finite 𝕜 A]

/-- A norm with `‖x* x‖ = ‖x‖ ^ 2` on a finite-dimensional star algebra is at most any other one. -/
theorem algebraNorm_le {p q : AlgebraNorm 𝕜 A} (hp : ∀ x, p (star x * x) = p x ^ 2)
    (hq : ∀ x, q (star x * x) = q x ^ 2) (x : A) : p x ≤ q x := by
  obtain ⟨C, hC⟩ := exists_algebraNorm_le_mul p q
  refine le_of_sq_le_sq ?_ (apply_nonneg q x)
  rw [← hp, ← hq]
  set h := star x * x
  have hs : IsSelfAdjoint h := .star_mul_self x
  by_contra! hlt
  rcases (apply_nonneg q h).eq_or_lt with h0 | h0
  · rw [eq_zero_of_map_eq_zero q h0.symm, map_zero, map_zero] at hlt
    exact lt_irrefl _ hlt
  · have hr : 1 < p h / q h := (one_lt_div h0).2 hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hr
    have h1 := hC (h ^ 2 ^ n)
    rw [algebraNorm_pow_two_pow hp hs, algebraNorm_pow_two_pow hq hs, ← div_le_iff₀ (by positivity),
      ← div_pow] at h1
    exact (hn.trans_le (pow_le_pow_right₀ hr.le n.lt_two_pow_self.le)).not_ge h1

/-- A finite-dimensional star algebra with a positive definite functional has exactly one norm of
algebras with `‖x* x‖ = ‖x‖ ^ 2`. -/
theorem existsUnique_norm_star_mul_self (τ : A →ₗ[𝕜] 𝕜)
    (hstar : ∀ x, τ (star x) = starRingEnd 𝕜 (τ x))
    (hpos : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ τ (star x * x) = (r : 𝕜))
    (hdef : ∀ x, τ (star x * x) = 0 → x = 0) [StarModule 𝕜 A] :
    ∃! p : AlgebraNorm 𝕜 A, ∀ x, p (star x * x) = p x ^ 2 := by
  let core : InnerProductSpace.Core 𝕜 A :=
    { inner x y := τ (star x * y)
      conj_inner_symm x y := by rw [← hstar, star_mul, star_star]
      re_inner_nonneg x := by
        obtain ⟨r, hr, e⟩ := hpos x
        rwa [e, RCLike.ofReal_re]
      add_left x y z := by rw [star_add, add_mul, map_add]
      smul_left x y r := by rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul]; rfl
      definite := hdef }
  let : NormedAddCommGroup A := core.toNormedAddCommGroup
  let : InnerProductSpace 𝕜 A := .ofCore core.toCore
  have : CompleteSpace A := FiniteDimensional.complete 𝕜 A
  let M : A →ₐ[𝕜] A →L[𝕜] A :=
    (Module.End.toContinuousLinearMap A).toAlgHom.comp (Algebra.lmul 𝕜 A)
  have hM : ∀ x y, M x y = x * y := fun _ _ => rfl
  have hadj : ∀ x, M (star x) = (M x).adjoint := fun x =>
    (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun a b => by
      rw [hM, hM]
      show τ (star (star x * a) * b) = τ (star a * (x * b))
      rw [star_mul, star_star, mul_assoc]
  refine existsUnique_of_exists_of_unique ⟨{
    toFun x := ‖M x‖
    map_zero' := by rw [map_zero, norm_zero]
    add_le' x y := by rw [map_add]; exact norm_add_le _ _
    neg' x := by rw [map_neg, norm_neg]
    mul_le' x y := by rw [map_mul]; exact norm_mul_le _ _
    eq_zero_of_map_eq_zero' x hx := by rw [← mul_one x, ← hM, norm_eq_zero.1 hx]; rfl
    smul' r x := by rw [map_smul]; exact norm_smul _ _ }, fun x => ?_⟩
    fun p q hp hq => AlgebraNorm.ext fun x =>
      (algebraNorm_le hp hq x).antisymm (algebraNorm_le hq hp x)
  show ‖M (star x * x)‖ = ‖M x‖ ^ 2
  rw [map_mul, hadj, sq]
  exact ContinuousLinearMap.norm_adjoint_comp_self (M x)

end StarAlgebra

/-- **Corollary 1.36.** On every level of a C*-planar algebra there is exactly one norm of algebras
with `‖x* x‖ = ‖x‖ ^ 2`. -/
theorem existsUnique_norm_of_isCStar {𝕜 : Type w} [RCLike 𝕜] {L : ℕ → Type u} {P : ℕ → Type v}
    [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)]
    [∀ k, StarModule 𝕜 (P k)] {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)} {Φ : Presentation 𝕜 L P incl}
    (h : Φ.IsCStar) (k : ℕ) :
    ∃! p : AlgebraNorm 𝕜 (P k), ∀ x, p (star x * x) = p x ^ 2 := by
  have := h.2.1 k
  exact existsUnique_norm_star_mul_self
    { toFun := Φ.trace k
      map_add' := h.1.trace_add k
      map_smul' := h.1.trace_smul k }
    (h.trace_star k) (h.trace_star_mul_self k) (h.eq_zero_of_trace_star_mul_self k)

end Checks.PlanarAlgebra
