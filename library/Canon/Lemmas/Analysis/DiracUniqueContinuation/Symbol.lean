/-
The splitting of an operator with conformal symbol along a function without critical points.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Splitting
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Operators of Dirac type and their splittings

The coefficients `γ` of a first order system `∑ γᵢ ∂ᵢ` are of Dirac type when the symbol at each
nonzero covector is a positive multiple of an isometry.  Then, after multiplication by the
adjoint of the symbol at `dt`, the system splits along `t`, with elliptic tangential part.

## Main results

* `DiracUniqueContinuation.IsDiracType.splitting`, `DiracUniqueContinuation.IsDiracType.exists_elliptic`.
-/

open Set Finset Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DiracUniqueContinuation

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The symbol `∑ ξᵢ γᵢ` of the coefficients at a covector. -/
def symbol (γ : ι → E → V →L[ℝ] V) (ξ : ι → ℝ) (x : E) : V →L[ℝ] V := ∑ i, ξ i • γ i x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ V] in
/-- The value of the symbol on a vector. -/
theorem symbol_apply (γ : ι → E → V →L[ℝ] V) (ξ : ι → ℝ) (x : E) (v : V) :
    symbol γ ξ x v = ∑ i, ξ i • γ i x v := by
  simp [symbol]

/-- Continuously differentiable coefficients are of Dirac type on a set if the symbol at every
nonzero covector multiplies all norms by one positive number. -/
structure IsDiracType (γ : ι → E → V →L[ℝ] V) (Ω : Set E) : Prop where
  contDiffOn : ∀ i, ContDiffOn ℝ 1 (γ i) Ω
  conformal : ∀ x ∈ Ω, ∀ ξ : ι → ℝ, ξ ≠ 0 → ∃ c > 0, ∀ v, ‖symbol γ ξ x v‖ = c * ‖v‖

/-- The symmetric form of the coefficients at a unit vector `v₀`. -/
def gram (γ : ι → E → V →L[ℝ] V) (v₀ : V) (i j : ι) (x : E) : ℝ := ⟪γ i x v₀, γ j x v₀⟫

/-- The squared norm `∑ gᵢⱼ ξᵢ ξⱼ` of a covector. -/
def covNormSq (γ : ι → E → V →L[ℝ] V) (v₀ : V) (ξ : ι → ℝ) (x : E) : ℝ :=
  ‖symbol γ ξ x v₀‖ ^ 2

/-- Taking adjoints, as a continuous linear map. -/
def adjointCLM : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => by simp }

/-- The defining property of the adjoint map. -/
theorem adjointCLM_inner (A : V →L[ℝ] V) (a b : V) : ⟪adjointCLM A a, b⟫ = ⟪a, A b⟫ :=
  ContinuousLinearMap.adjoint_inner_left A b a

namespace IsDiracType

variable {γ : ι → E → V →L[ℝ] V} {Ω : Set E} (h : IsDiracType γ Ω) {v₀ : V} {e : ι → E}
include h

omit [FiniteDimensional ℝ V] in
/-- Restriction to a smaller set. -/
theorem mono {Ω' : Set E} (hs : Ω' ⊆ Ω) : IsDiracType γ Ω' :=
  ⟨fun i => (h.contDiffOn i).mono hs, fun x hx => h.conformal x (hs hx)⟩

omit [FiniteDimensional ℝ V] in
/-- Nonzero covectors have positive squared norm. -/
theorem covNormSq_pos (hv₀ : ‖v₀‖ = 1) {x : E} (hx : x ∈ Ω) {ξ : ι → ℝ} (hξ : ξ ≠ 0) :
    0 < covNormSq γ v₀ ξ x := by
  obtain ⟨c, hc, hcv⟩ := h.conformal x hx ξ hξ
  rw [covNormSq, hcv, hv₀, mul_one]
  positivity

omit [FiniteDimensional ℝ V] in
/-- The symbol multiplies inner products by the squared norm of the covector. -/
theorem inner_symbol (hv₀ : ‖v₀‖ = 1) {x : E} (hx : x ∈ Ω) (ξ : ι → ℝ) (a b : V) :
    ⟪symbol γ ξ x a, symbol γ ξ x b⟫ = covNormSq γ v₀ ξ x * ⟪a, b⟫ := by
  have hn : ∀ v, ‖symbol γ ξ x v‖ ^ 2 = covNormSq γ v₀ ξ x * ‖v‖ ^ 2 := fun v => by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [covNormSq, symbol]
    · obtain ⟨c, -, hcv⟩ := h.conformal x hx ξ hξ
      rw [covNormSq, hcv, hcv, hv₀, mul_one, mul_pow]
  have := hn (a + b)
  rw [map_add, norm_add_sq_real, norm_add_sq_real, hn, hn] at this
  linarith

omit [FiniteDimensional ℝ V] in
/-- The relations of the coefficients. -/
theorem inner_add_inner (hv₀ : ‖v₀‖ = 1) {x : E} (hx : x ∈ Ω) (i j : ι) (a b : V) :
    ⟪γ i x a, γ j x b⟫ + ⟪γ j x a, γ i x b⟫ = 2 * gram γ v₀ i j x * ⟪a, b⟫ := by
  classical
  have hsym : ∀ k, ∀ v, symbol γ (Pi.single k 1) x v = γ k x v := fun k v => by
    simp [symbol_apply, Pi.single_apply]
  have hadd : ∀ v, symbol γ (Pi.single i 1 + Pi.single j 1) x v = γ i x v + γ j x v := fun v => by
    rw [← hsym i, ← hsym j]
    simp [symbol_apply, add_smul, sum_add_distrib]
  have hi := h.inner_symbol hv₀ hx (Pi.single i 1) a b
  have hj := h.inner_symbol hv₀ hx (Pi.single j 1) a b
  have hij := h.inner_symbol hv₀ hx (Pi.single i 1 + Pi.single j 1) a b
  simp only [covNormSq, hsym, hadd] at hi hj hij
  simp only [norm_add_sq_real, inner_add_left, inner_add_right] at hij
  simp only [gram]
  linarith [real_inner_comm (γ j x v₀) (γ i x v₀)]

omit [FiniteDimensional ℝ V] in
/-- The polarised relation between the symbol and one coefficient. -/
theorem inner_symbol_coeff (hv₀ : ‖v₀‖ = 1) {x : E} (hx : x ∈ Ω) (ξ : ι → ℝ) (i : ι) (a b : V) :
    ⟪symbol γ ξ x a, γ i x b⟫ + ⟪γ i x a, symbol γ ξ x b⟫ =
      2 * (∑ j, ξ j * gram γ v₀ j i x) * ⟪a, b⟫ := by
  simp only [symbol_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    ← sum_add_distrib, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_add, h.inner_add_inner hv₀ hx]
  ring

end IsDiracType

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ V] in
/-- The squared norm of a covector in terms of the symmetric form. -/
theorem covNormSq_eq (γ : ι → E → V →L[ℝ] V) (v₀ : V) (ξ : ι → ℝ) (x : E) :
    covNormSq γ v₀ ξ x = ∑ i, ∑ j, ξ i * ξ j * gram γ v₀ i j x := by
  rw [covNormSq, ← real_inner_self_eq_norm_sq, symbol_apply, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, gram]
  ring

/-- The differential of `t` in the family of vectors. -/
def differential (e : ι → E) (t : E → ℝ) (x : E) : ι → ℝ := fun i => dirDeriv e t i x

/-- The transversal field of the splitting along `t`. -/
def transversal (γ : ι → E → V →L[ℝ] V) (v₀ : V) (e : ι → E) (t : E → ℝ) (i : ι) (x : E) : ℝ :=
  (covNormSq γ v₀ (differential e t x) x)⁻¹ * ∑ j, differential e t x j * gram γ v₀ j i x

/-- The normalised adjoint of the symbol at `dt`. -/
def normalizer (γ : ι → E → V →L[ℝ] V) (v₀ : V) (e : ι → E) (t : E → ℝ) (x : E) : V →L[ℝ] V :=
  (covNormSq γ v₀ (differential e t x) x)⁻¹ • adjointCLM (symbol γ (differential e t x) x)

namespace IsDiracType

variable {γ : ι → E → V →L[ℝ] V} {Ω : Set E} (h : IsDiracType γ Ω) {v₀ : V} {e : ι → E}
  {t : E → ℝ}
include h

omit [FiniteDimensional ℝ V] in
/-- The symbol at `dt` is continuously differentiable. -/
theorem contDiffOn_symbol_differential (hΩ : IsOpen Ω) (ht : ContDiffOn ℝ 2 t Ω) :
    ContDiffOn ℝ 1 (fun x => symbol γ (differential e t x) x) Ω :=
  ContDiffOn.sum fun i _ =>
    ContDiffOn.smul (f := fun x => differential e t x i) (g := γ i)
      (contDiffOn_dirDeriv e hΩ (n := 1) (by exact_mod_cast ht) i) (h.contDiffOn i)

omit [FiniteDimensional ℝ V] in
/-- The squared norm of `dt` is continuously differentiable. -/
theorem contDiffOn_covNormSq (hΩ : IsOpen Ω) (ht : ContDiffOn ℝ 2 t Ω) :
    ContDiffOn ℝ 1 (fun x => covNormSq γ v₀ (differential e t x) x) Ω :=
  ((h.contDiffOn_symbol_differential hΩ ht).clm_apply contDiffOn_const).norm_sq ℝ

/-- The normalised adjoint is continuously differentiable. -/
theorem contDiffOn_normalizer (hv₀ : ‖v₀‖ = 1) (hΩ : IsOpen Ω) (ht : ContDiffOn ℝ 2 t Ω)
    (hdt : ∀ x ∈ Ω, differential e t x ≠ 0) : ContDiffOn ℝ 1 (normalizer γ v₀ e t) Ω :=
  ((h.contDiffOn_covNormSq hΩ ht).inv fun x hx => (h.covNormSq_pos hv₀ hx (hdt x hx)).ne').smul
    ((adjointCLM (V := V)).contDiff.comp_contDiffOn (h.contDiffOn_symbol_differential (e := e) hΩ ht))

omit [FiniteDimensional ℝ V] in
/-- The transversal field is continuously differentiable. -/
theorem contDiffOn_transversal (hv₀ : ‖v₀‖ = 1) (hΩ : IsOpen Ω) (ht : ContDiffOn ℝ 2 t Ω)
    (hdt : ∀ x ∈ Ω, differential e t x ≠ 0) (i : ι) :
    ContDiffOn ℝ 1 (transversal γ v₀ e t i) Ω :=
  ((h.contDiffOn_covNormSq hΩ ht).inv fun x hx => (h.covNormSq_pos hv₀ hx (hdt x hx)).ne').mul
    (ContDiffOn.sum fun j _ => (contDiffOn_dirDeriv e hΩ (n := 1) (by exact_mod_cast ht) j).mul
      (((h.contDiffOn j).clm_apply contDiffOn_const).inner ℝ
        ((h.contDiffOn i).clm_apply contDiffOn_const)))

omit [FiniteDimensional ℝ V] in
/-- The transversal field has derivative one on `t`. -/
theorem sum_differential_transversal (hv₀ : ‖v₀‖ = 1) {x : E} (hx : x ∈ Ω)
    (hdt : differential e t x ≠ 0) : ∑ i, dirDeriv e t i x * transversal γ v₀ e t i x = 1 := by
  have hQ := (h.covNormSq_pos hv₀ hx hdt).ne'
  calc ∑ i, dirDeriv e t i x * transversal γ v₀ e t i x
      = (covNormSq γ v₀ (differential e t x) x)⁻¹ *
          ∑ i, dirDeriv e t i x * ∑ j, differential e t x j * gram γ v₀ j i x := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [transversal]; ring
    _ = (covNormSq γ v₀ (differential e t x) x)⁻¹ * covNormSq γ v₀ (differential e t x) x := by
        congr 1
        rw [covNormSq_eq, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by simp only [differential]; ring
    _ = 1 := inv_mul_cancel₀ hQ

/-- The normalised adjoint inverts the symbol at `dt`. -/
theorem normalizer_symbol (hv₀ : ‖v₀‖ = 1) {x : E} (hx : x ∈ Ω) (hdt : differential e t x ≠ 0)
    (a : V) : normalizer γ v₀ e t x (symbol γ (differential e t x) x a) = a := by
  refine ext_inner_right ℝ fun b => ?_
  rw [normalizer, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left, adjointCLM_inner,
    h.inner_symbol hv₀ hx, inv_mul_cancel_left₀ (h.covNormSq_pos hv₀ hx hdt).ne']

/-- The splitting along `t` of an operator of Dirac type. -/
def splitting (hv₀ : ‖v₀‖ = 1) (hΩ : IsOpen Ω) (ht : ContDiffOn ℝ 2 t Ω)
    (hdt : ∀ x ∈ Ω, differential e t x ≠ 0) : Splitting e Ω V where
  t := t
  X := transversal γ v₀ e t
  S i x := (normalizer γ v₀ e t x).comp (γ i x) -
    transversal γ v₀ e t i x • ContinuousLinearMap.id ℝ V
  contDiffOn_t := ht
  contDiffOn_X i := h.contDiffOn_transversal hv₀ hΩ ht hdt i
  contDiffOn_S i :=
    ((h.contDiffOn_normalizer hv₀ hΩ ht hdt).clm_comp (h.contDiffOn i)).sub
      ((h.contDiffOn_transversal hv₀ hΩ ht hdt i).smul contDiffOn_const)
  X_t x hx := h.sum_differential_transversal hv₀ hx (hdt x hx)
  S_t x hx := by
    ext a
    have h1 : ∑ i, dirDeriv e t i x • normalizer γ v₀ e t x (γ i x a) = a := by
      conv_rhs => rw [← h.normalizer_symbol hv₀ hx (hdt x hx) a, symbol_apply, map_sum]
      simp only [map_smul]
      rfl
    simp only [_root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, sub_apply, zero_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_sub, sum_sub_distrib,
      smul_smul, ← sum_smul, h.sum_differential_transversal hv₀ hx (hdt x hx), one_smul, h1,
      sub_self]
  skew i x hx a b := by
    have hQ := (h.covNormSq_pos hv₀ hx (hdt x hx)).ne'
    have hs := h.inner_symbol_coeff hv₀ hx (differential e t x) i b a
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, normalizer, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, adjointCLM_inner, transversal]
    rw [real_inner_comm (adjointCLM _ (γ i x b)) a, adjointCLM_inner]
    rw [real_inner_comm (γ i x a) (symbol γ _ x b)] at hs
    rw [real_inner_comm a b] at hs
    linear_combination (covNormSq γ v₀ (differential e t x) x)⁻¹ * hs

/-- The split operator is the normalised adjoint applied to the system. -/
theorem along_add_tang (hv₀ : ‖v₀‖ = 1) (hΩ : IsOpen Ω) (ht : ContDiffOn ℝ 2 t Ω)
    (hdt : ∀ x ∈ Ω, differential e t x ≠ 0) (u : E → V) (x : E) :
    (h.splitting hv₀ hΩ ht hdt).along u x + (h.splitting hv₀ hΩ ht hdt).tang u x =
      normalizer γ v₀ e t x (∑ i, γ i x (dirDeriv e u i x)) := by
  simp only [Splitting.along, Splitting.tang, splitting, sub_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sum_sub_distrib,
    map_sum]
  abel

/-- The tangential symbol, as a form on the derivatives. -/
theorem symbolForm_eq (hv₀ : ‖v₀‖ = 1) (hΩ : IsOpen Ω) (ht : ContDiffOn ℝ 2 t Ω)
    (hdt : ∀ x ∈ Ω, differential e t x ≠ 0) (u : E → V) {x : E} (hx : x ∈ Ω) :
    (h.splitting hv₀ hΩ ht hdt).symbolForm u x =
      (covNormSq γ v₀ (differential e t x) x)⁻¹ * ∑ i, ∑ j, gram γ v₀ i j x *
        ⟪(h.splitting hv₀ hΩ ht hdt).tangDeriv u i x,
          (h.splitting hv₀ hΩ ht hdt).tangDeriv u j x⟫ := by
  set P := h.splitting hv₀ hΩ ht hdt with hP
  set Q := covNormSq γ v₀ (differential e t x) x with hQdef
  have hQ : Q ≠ 0 := (h.covNormSq_pos hv₀ hx (hdt x hx)).ne'
  set X : ι → ℝ := fun i => transversal γ v₀ e t i x
  set w : ι → V := fun i => dirDeriv e u i x
  set σ := symbol γ (differential e t x) x
  set N := normalizer γ v₀ e t x
  -- the normalised adjoint is a conformal map
  have hsurj : Function.Surjective σ :=
    (LinearMap.injective_iff_surjective (f := σ.toLinearMap)).1 fun a b hab => by
      have := congrArg N (show σ a = σ b from hab)
      rwa [h.normalizer_symbol hv₀ hx (hdt x hx), h.normalizer_symbol hv₀ hx (hdt x hx)] at this
  have hN : ∀ p q, ⟪N p, N q⟫ = Q⁻¹ * ⟪p, q⟫ := fun p q => by
    obtain ⟨p, rfl⟩ := hsurj p
    obtain ⟨q, rfl⟩ := hsurj q
    rw [h.normalizer_symbol hv₀ hx (hdt x hx), h.normalizer_symbol hv₀ hx (hdt x hx),
      h.inner_symbol hv₀ hx, inv_mul_cancel_left₀ hQ]
  have hskew : ∀ k a b, ⟪N (γ k x a), b⟫ + ⟪a, N (γ k x b)⟫ = 2 * X k * ⟪a, b⟫ := fun k a b => by
    have := P.skew k x hx a b
    simp only [hP, splitting, sub_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right] at this
    linarith
  have hSS : ∀ i j a b, ⟪P.S i x a, P.S j x b⟫ + ⟪P.S j x a, P.S i x b⟫ =
      2 * (Q⁻¹ * gram γ v₀ i j x - X i * X j) * ⟪a, b⟫ := fun i j a b => by
    have := h.inner_add_inner hv₀ hx i j a b
    simp only [hP, splitting, sub_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    linear_combination hN (γ i x a) (γ j x b) + hN (γ j x a) (γ i x b) + Q⁻¹ * this -
      X j * hskew i a b - X i * hskew j a b
  have hform : P.symbolForm u x =
      ∑ i, ∑ j, (Q⁻¹ * gram γ v₀ i j x - X i * X j) * ⟪w i, w j⟫ := by
    have hterm : ∀ i j, ⟪P.S i x (P.S j x (w i)) + P.S j x (P.S i x (w i)), w j⟫ =
        -2 * ((Q⁻¹ * gram γ v₀ i j x - X i * X j) * ⟪w i, w j⟫) := fun i j => by
      rw [inner_add_left, P.skew i x hx (P.S j x (w i)), P.skew j x hx (P.S i x (w i))]
      linarith [hSS i j (w i) (w j)]
    simp only [Splitting.symbolForm, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hterm]; ring
  -- the contraction of the symmetric form with `dt` is the transversal field
  have hgd : ∀ i, ∑ j, gram γ v₀ i j x * differential e t x j = Q * X i := fun i => by
    rw [show X i = Q⁻¹ * ∑ j, differential e t x j * gram γ v₀ j i x from rfl,
      mul_inv_cancel_left₀ hQ]
    exact sum_congr rfl fun j _ => by
      rw [show gram γ v₀ i j x = gram γ v₀ j i x from real_inner_comm _ _, mul_comm]
  have hsymm : ∀ i j, gram γ v₀ i j x = gram γ v₀ j i x := fun i j => real_inner_comm _ _
  set T := P.along u x with hT
  have hTw : T = ∑ i, X i • w i := rfl
  have h1 : ∑ i, ∑ j, gram γ v₀ i j x * (differential e t x j * ⟪w i, T⟫) = Q * ⟪T, T⟫ := by
    rw [show ⟪T, T⟫ = ⟪∑ i, X i • w i, T⟫ by rw [← hTw], sum_inner, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [← mul_assoc, ← sum_mul, hgd, real_inner_smul_left]
  have h2 : ∑ i, ∑ j, gram γ v₀ i j x * (differential e t x i * ⟪T, w j⟫) = Q * ⟪T, T⟫ := by
    rw [sum_comm, ← h1]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsymm j i, real_inner_comm T]
  have h3 : ∑ i, ∑ j, gram γ v₀ i j x * (differential e t x i * differential e t x j * ⟪T, T⟫) =
      Q * ⟪T, T⟫ := by
    rw [hQdef, covNormSq_eq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have h4 : ∑ i, ∑ j, X i * X j * ⟪w i, w j⟫ = ⟪T, T⟫ := by
    rw [hTw, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact sum_congr rfl fun j _ => by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hexp : ∑ i, ∑ j, gram γ v₀ i j x * ⟪P.tangDeriv u i x, P.tangDeriv u j x⟫ =
      ∑ i, ∑ j, gram γ v₀ i j x * ⟪w i, w j⟫ - Q * ⟪T, T⟫ := by
    have : ∀ i j, gram γ v₀ i j x * ⟪P.tangDeriv u i x, P.tangDeriv u j x⟫ =
        gram γ v₀ i j x * ⟪w i, w j⟫ - gram γ v₀ i j x * (differential e t x j * ⟪w i, T⟫) -
          gram γ v₀ i j x * (differential e t x i * ⟪T, w j⟫) +
          gram γ v₀ i j x * (differential e t x i * differential e t x j * ⟪T, T⟫) := fun i j => by
      change gram γ v₀ i j x * ⟪w i - differential e t x i • T,
        w j - differential e t x j • T⟫ = _
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      ring
    simp only [this, sum_add_distrib, sum_sub_distrib, h1, h2, h3]
    ring
  rw [hform, hexp, mul_sub, inv_mul_cancel_left₀ hQ, ← h4]
  simp only [sub_mul, sum_sub_distrib, mul_sum, mul_assoc]

/-- The tangential part of the splitting is elliptic on compact sets. -/
theorem exists_elliptic (hv₀ : ‖v₀‖ = 1) (hΩ : IsOpen Ω) (ht : ContDiffOn ℝ 2 t Ω)
    (hdt : ∀ x ∈ Ω, differential e t x ≠ 0) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ c > 0, ∀ (u : E → V), ∀ x ∈ K,
      c * ∑ i, ‖(h.splitting hv₀ hΩ ht hdt).tangDeriv u i x‖ ^ 2 ≤
        (h.splitting hv₀ hΩ ht hdt).symbolForm u x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun u x hx => absurd (Subsingleton.elim _ 0) (hdt x (hKΩ hx))⟩
  -- lower bound of the symbol on covectors of unit length, over its value at `dt`
  let f : E × (ι → ℝ) → ℝ := fun p =>
    (covNormSq γ v₀ (differential e t p.1) p.1)⁻¹ * covNormSq γ v₀ p.2 p.1
  have hfpos : ∀ p ∈ K ×ˢ Metric.sphere (0 : ι → ℝ) 1, 0 < f p := fun p hp => by
    have h2 : p.2 ≠ 0 := fun h0 => by simpa [h0] using (hp.2 : p.2 ∈ Metric.sphere (0 : ι → ℝ) 1)
    exact mul_pos (inv_pos.2 (h.covNormSq_pos hv₀ (hKΩ hp.1) (hdt _ (hKΩ hp.1))))
      (h.covNormSq_pos hv₀ (hKΩ hp.1) h2)
  have hfc : ContinuousOn f (K ×ˢ Metric.sphere (0 : ι → ℝ) 1) := by
    have hfst : Set.MapsTo Prod.fst (K ×ˢ Metric.sphere (0 : ι → ℝ) 1) Ω := fun p hp => hKΩ hp.1
    refine ((((h.contDiffOn_covNormSq hΩ ht).continuousOn.inv₀ fun x hx =>
      (h.covNormSq_pos hv₀ hx (hdt x hx)).ne').comp continuousOn_fst hfst)).mul ?_
    refine ContinuousOn.pow (ContinuousOn.norm (ContinuousOn.clm_apply ?_ continuousOn_const)) 2
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn continuousOn_snd).smul
        ((h.contDiffOn i).continuousOn.comp continuousOn_fst hfst)
  obtain ⟨m, hm, hmb⟩ : ∃ m > 0, ∀ p ∈ K ×ˢ Metric.sphere (0 : ι → ℝ) 1, m ≤ f p := by
    rcases (K ×ˢ Metric.sphere (0 : ι → ℝ) 1).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    · obtain ⟨p, hp, hmin⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn h0 hfc
      exact ⟨f p, hfpos p hp, fun q hq => hmin hq⟩
  have hlow : ∀ x ∈ K, ∀ ξ : ι → ℝ, m / (Fintype.card ι) * ∑ i, ξ i ^ 2 ≤
      (covNormSq γ v₀ (differential e t x) x)⁻¹ * covNormSq γ v₀ ξ x := fun x hx ξ => by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [covNormSq, symbol]
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have h1 := hmb (x, ‖ξ‖⁻¹ • ξ) ⟨hx, by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
      have hsc : symbol γ (‖ξ‖⁻¹ • ξ) x v₀ = ‖ξ‖⁻¹ • symbol γ ξ x v₀ := by
        simp [symbol_apply, smul_sum, smul_smul]
      have hsum : ∑ i, ξ i ^ 2 ≤ (Fintype.card ι) * ‖ξ‖ ^ 2 := by
        calc ∑ i, ξ i ^ 2 ≤ ∑ _i : ι, ‖ξ‖ ^ 2 := sum_le_sum fun i _ => by
              have := norm_le_pi_norm ξ i
              rw [Real.norm_eq_abs] at this
              rw [← sq_abs (ξ i)]
              exact pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = _ := by simp
      simp only [f, covNormSq, hsc, norm_smul, mul_pow, norm_inv, norm_norm] at h1
      calc m / (Fintype.card ι) * ∑ i, ξ i ^ 2
          ≤ m / (Fintype.card ι) * ((Fintype.card ι) * ‖ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = m * ‖ξ‖ ^ 2 := by field_simp
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ξ‖)
            refine this.trans_eq ?_
            simp only [covNormSq]
            field_simp
  refine ⟨m / (Fintype.card ι), by positivity, fun u x hx => ?_⟩
  rw [h.symbolForm_eq hv₀ hΩ ht hdt u (hKΩ hx)]
  set z := fun i => (h.splitting hv₀ hΩ ht hdt).tangDeriv u i x
  set b := stdOrthonormalBasis ℝ V
  have hin : ∀ i j, ⟪z i, z j⟫ = ∑ a, ⟪b a, z i⟫ * ⟪b a, z j⟫ := fun i j => by
    rw [← b.sum_inner_mul_inner (z i) (z j)]
    exact sum_congr rfl fun a _ => by rw [real_inner_comm (z i) (b a)]
  calc m / (Fintype.card ι) * ∑ i, ‖z i‖ ^ 2
      = ∑ a, m / (Fintype.card ι) * ∑ i, ⟪b a, z i⟫ ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp only [← real_inner_self_eq_norm_sq]
        simp only [hin, sq]
    _ ≤ ∑ a, (covNormSq γ v₀ (differential e t x) x)⁻¹ *
          covNormSq γ v₀ (fun i => ⟪b a, z i⟫) x := sum_le_sum fun a _ => hlow x hx _
    _ = _ := by
        rw [← mul_sum]
        congr 1
        change ∑ a, covNormSq γ v₀ (fun i => ⟪b a, z i⟫) x =
          ∑ i, ∑ j, gram γ v₀ i j x * ⟪z i, z j⟫
        simp only [covNormSq_eq, hin, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring

end IsDiracType

end DiracUniqueContinuation
