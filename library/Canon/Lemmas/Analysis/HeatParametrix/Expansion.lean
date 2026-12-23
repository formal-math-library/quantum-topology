/-
Taylor jets of smooth families of coefficients, uniform in a compact parameter.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Residual
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Taylor jets of families of coefficients

For a family `f x z` over a compact space of centres `x`, smooth in `z` with derivatives
continuous in both variables, the Taylor terms at `z = 0` are homogeneous polynomials with
coefficients in `C(X, A)`, and the remainder is bounded uniformly in the centre.  This is what
`HeatParametrix.HasExpansion` asks of the coefficients of an operator.
-/

open Finset AddMonoidAlgebra
open scoped ContDiff Topology

noncomputable section

namespace HeatParametrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}

omit [NormedAlgebra ℝ A] in
/-- A monomial is homogeneous. -/
theorem isHomog_single (α : Fin d → ℕ) (a : A) : IsHomog (deg α) (single α a) := by
  intro β hβ
  rw [coeff_single, Finsupp.single_apply] at hβ
  split at hβ
  · rename_i h; rw [h]
  · exact absurd rfl hβ

omit [NormedAlgebra ℝ A] in
/-- A sum of homogeneous polynomials of one degree is homogeneous. -/
theorem isHomog_sum {ι : Type*} (S : Finset ι) {m : ℕ} {p : ι → Poly A d}
    (h : ∀ k ∈ S, IsHomog m (p k)) : IsHomog m (∑ k ∈ S, p k) := by
  intro α hα
  rw [coeff_sum, Finsupp.finsetSum_apply] at hα
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  exact h k hk α hne

/-- The exponent of the monomial `w (σ 0) * ⋯ * w (σ (m - 1))`. -/
def exponent {m : ℕ} (σ : Fin m → Fin d) : Fin d → ℕ := ∑ k, Pi.single (σ k) 1

/-- The monomial of `exponent σ` has degree `m`. -/
theorem deg_exponent {m : ℕ} (σ : Fin m → Fin d) : deg (exponent σ) = m := by
  simp only [deg, exponent, Finset.sum_apply]
  rw [sum_comm]
  simp [Finset.sum_pi_single']

/-- The value of the monomial of `exponent σ`. -/
theorem monoVal_exponent {m : ℕ} (σ : Fin m → Fin d) (w : Fin d → ℝ) :
    monoVal w (exponent σ) = ∏ k, w (σ k) := by
  induction m with
  | zero => simp [exponent, monoVal_zero]
  | succ m ih =>
    rw [exponent, Fin.sum_univ_succ, monoVal_add, monoVal_single, Fin.prod_univ_succ]
    rw [show ∑ i : Fin m, Pi.single (σ i.succ) 1 = exponent (σ ∘ Fin.succ) from rfl, ih]
    rfl

/-- A multilinear map on `ℝ ^ d` as a homogeneous polynomial with the symmetric sums of its
values on basis vectors as coefficients. -/
def multilinearPoly {m : ℕ} (c : (Fin m → Fin d) → A) : Poly A d :=
  ∑ σ, single (exponent σ) (c σ)

omit [NormedAlgebra ℝ A] in
/-- `multilinearPoly` is homogeneous. -/
theorem isHomog_multilinearPoly {m : ℕ} (c : (Fin m → Fin d) → A) :
    IsHomog m (multilinearPoly c) :=
  isHomog_sum _ fun σ _ => by simpa [deg_exponent] using isHomog_single (exponent σ) (c σ)

/-- The value of a multilinear map on the diagonal, in its values on basis vectors. -/
theorem diagonal_eq_sum {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin d → ℝ) B) (z : Fin d → ℝ) :
    M (fun _ => z) = ∑ σ : Fin m → Fin d, (∏ k, z (σ k)) • M fun k => Pi.single (σ k) 1 := by
  have hz : z = ∑ i, z i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    simp [← Pi.single_smul, Finset.univ_sum_single]
  conv_lhs => rw [hz, M.map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [M.map_smul_univ]

/-- The values of `multilinearPoly`. -/
theorem evalAt_multilinearPoly {m : ℕ} (c : (Fin m → Fin d) → A) (z : Fin d → ℝ) :
    evalAt z (multilinearPoly c) = ∑ σ, (∏ k, z (σ k)) • c σ := by
  simp [multilinearPoly, map_sum, monoVal_exponent]

/-- The values of the derivatives of a function valued in a closed subspace lie in it. -/
theorem iteratedFDeriv_mem {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {S : Submodule ℝ B} [IsClosed (S : Set B)]
    {f : E → B} {z : E} {m : ℕ} (hf : ContDiffAt ℝ m f z) (hS : ∀ᶠ y in 𝓝 z, f y ∈ S)
    (v : Fin m → E) : iteratedFDeriv ℝ m f z v ∈ S := by
  have h := S.mkQL.iteratedFDeriv_comp_left hf le_rfl
  have he : S.mkQL ∘ f =ᶠ[𝓝 z] fun _ => (0 : B ⧸ S) :=
    hS.mono fun y hy => (Submodule.Quotient.mk_eq_zero S).2 hy
  have h' := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) (B ⧸ S) => M v) h
  have hz : iteratedFDeriv ℝ m (fun _ : E => (0 : B ⧸ S)) z v = 0 := by
    cases m <;> simp
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he m).eq_of_nhds, hz] at h'
  exact (Submodule.Quotient.mk_eq_zero S).1 h'.symm

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Continuous functions with values in a submodule. -/
def pointwise (S : Submodule ℝ A) : Submodule ℝ C(X, A) where
  carrier := {g | ∀ x, g x ∈ S}
  add_mem' hf hg x := S.add_mem (hf x) (hg x)
  zero_mem' _ := S.zero_mem
  smul_mem' c _ hg x := S.smul_mem c (hg x)

/-- **Uniform Taylor expansion.**  A family smooth in `z`, with derivatives continuous in centre
and point, has homogeneous Taylor polynomials with coefficients in `C(X, A)` whose remainder of
order `n + 1` is bounded uniformly in the centre.  If the family takes values in a closed
submodule near the origin, so do the coefficients. -/
theorem exists_taylor_family [CompleteSpace A] {f : X → (Fin d → ℝ) → A} {R : ℝ} (hR : 0 < R)
    (n : ℕ) (hf : ∀ x, ∀ z ∈ Metric.closedBall (0 : Fin d → ℝ) R, ContDiffAt ℝ (n + 1) (f x) z)
    (hc : ∀ m ≤ n + 1, ContinuousOn (fun q : X × (Fin d → ℝ) => iteratedFDeriv ℝ m (f q.1) q.2)
      (Set.univ ×ˢ Metric.closedBall 0 R))
    {g : (Fin d → ℝ) → C(X, A)} (hg : ∀ x, ∀ z ∈ Metric.closedBall (0 : Fin d → ℝ) R,
      g z x = f x z) :
    ∃ p : ℕ → Poly C(X, A) d, (∀ m, IsHomog m (p m)) ∧
      (∀ m ≤ n, ∃ c : (Fin m → Fin d) → C(X, A), p m = multilinearPoly c ∧
        ∀ σ x, c σ x = (m.factorial : ℝ)⁻¹ •
          iteratedFDeriv ℝ m (f x) 0 fun k => Pi.single (σ k) 1) ∧
      (∀ S : Submodule ℝ A, IsClosed (S : Set A) →
        (∀ x, ∀ᶠ z in 𝓝 0, f x z ∈ S) → ∀ m, p m ∈ CoeffsIn (pointwise S)) ∧
      ∃ C, ∀ z, ‖z‖ ≤ R → ‖g z - ∑ m ∈ range (n + 1), evalAt z (p m)‖ ≤ C * ‖z‖ ^ (n + 1) := by
  classical
  have h0 : (0 : Fin d → ℝ) ∈ Metric.closedBall (0 : Fin d → ℝ) R := Metric.mem_closedBall_self hR.le
  have hcoef : ∀ m ≤ n + 1, ∀ v : Fin m → Fin d → ℝ,
      Continuous fun x => (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m (f x) 0 v := fun m hm v => by
    have h1 : Continuous fun x : X => (x, (0 : Fin d → ℝ)) := by fun_prop
    have h2 := (hc m hm).comp_continuous h1 fun x => ⟨Set.mem_univ x, h0⟩
    exact ((continuous_eval_const v).comp h2).const_smul _
  set c : (m : ℕ) → (Fin m → Fin d) → C(X, A) := fun m σ =>
    if hm : m ≤ n then ⟨_, hcoef m (hm.trans n.le_succ) fun k => Pi.single (σ k) 1⟩ else 0
  refine ⟨fun m => multilinearPoly (c m), fun m => isHomog_multilinearPoly _,
    fun m hm => ⟨c m, rfl, fun σ x => by simp [c, hm]⟩, fun S hS hev m => ?_, ?_⟩
  · refine sum_mem fun σ _ => single_mem_coeffsIn fun x => ?_
    by_cases hm : m ≤ n
    · simp only [c, hm, dif_pos, ContinuousMap.coe_mk]
      have := hS
      exact S.smul_mem _ (iteratedFDeriv_mem ((hf x 0 h0).of_le (by exact_mod_cast hm.trans n.le_succ))
        (hev x) _)
    · simp [c, hm]
  obtain ⟨K, hK⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : Fin d → ℝ) R)
    ).exists_bound_of_continuousOn (hc (n + 1) le_rfl)
  refine ⟨(n.factorial : ℝ)⁻¹ * |K|, fun z hz => ?_⟩
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • z ∈ Metric.closedBall (0 : Fin d → ℝ) R := fun t ht => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (f := f x) (x := 0) (y := z) (n := n)
    fun t ht => by simpa using hf x _ (by simpa using hseg t ht)
  simp only [zero_add] at hT
  have hev : (∑ m ∈ range (n + 1), evalAt z (multilinearPoly (c m))) x
      = ∑ m ∈ range (n + 1), (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m (f x) 0 (fun _ => z) := by
    rw [ContinuousMap.sum_apply]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
    rw [evalAt_multilinearPoly, ContinuousMap.sum_apply, diagonal_eq_sum, smul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [c, hm', dif_pos, ContinuousMap.smul_apply, ContinuousMap.coe_mk]
    exact smul_comm _ _ _
  rw [ContinuousMap.sub_apply, hg x z (by simpa using hz), hev, hT, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans
    (le_of_eq (by simp : (|K| * ‖z‖ ^ (n + 1)) * |(1 : ℝ) - 0| = |K| * ‖z‖ ^ (n + 1)))
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · refine ((iteratedFDeriv ℝ (n + 1) (f x) (t • z)).le_opNorm _).trans ?_
    simp only [prod_const, card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right (((hK (x, t • z) ⟨Set.mem_univ x, ?_⟩)).trans (le_abs_self K))
      (by positivity)
    exact hseg t ⟨ht.1.le, ht.2⟩

/-- A multiplicative continuous linear map, such as evaluation at a centre, commutes with the
operator on smooth functions. -/
theorem map_opApply {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (φ : A →L[ℝ] B)
    (hφ : ∀ x y, φ (x * y) = φ x * φ y) (a : Fin d → Fin d → A) (b : Fin d → A) (c : A)
    {u : (Fin d → ℝ) → A} (hu : ContDiff ℝ ∞ u) (z : Fin d → ℝ) :
    φ (opApply a b c u z)
      = opApply (fun i j => φ (a i j)) (fun i => φ (b i)) (φ c) (fun y => φ (u y)) z := by
  have h1 : ∀ (i : Fin d) (v : (Fin d → ℝ) → A), ContDiff ℝ ∞ v →
      partialDeriv i (fun y => φ (v y)) = fun y => φ (partialDeriv i v y) := by
    intro i v hv
    funext y
    rw [partialDeriv, show (fun y => φ (v y)) = φ ∘ v from rfl,
      fderiv_comp y φ.differentiableAt (hv.differentiable (by simp)).differentiableAt, φ.fderiv]
    rfl
  simp only [opApply, h1 _ u hu, h1 _ _ (contDiff_partialDeriv _ hu), map_add, map_neg, map_sum, hφ]

end HeatParametrix
