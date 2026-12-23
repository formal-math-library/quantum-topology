/-
A function with two saddles and two minima in dimension three.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.HandleSlide.Plane
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A function with two saddles and two minima

We compute the critical points of a function on a trivial bundle with fibre of dimension three, and
their indices.
-/

open Set Filter Bundle Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.OddSlide

theorem forall_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

/-- The trivial bundle over the line with fibre of dimension three. -/
abbrev Tot : Type := TotalSpace (Fin 3 → ℝ) (Bundle.Trivial ℝ (Fin 3 → ℝ))

/-- A function with the saddles `(0, 0, 0)` and `(1, 0, 0)` and the minima `(1, 1, 0)` and
`(1, -1, 0)` in each fibre. -/
def f (z : Tot) : ℝ := z.2 0 ^ 3 / 3 - z.2 0 ^ 2 / 2 +
  (1 - 2 * z.2 0) * (z.2 1 ^ 2 / (1 + z.2 0 ^ 4 * z.2 1 ^ 4)) + z.2 2 ^ 2 / 2

/-- The linear map with the coefficients `a`, `b` and `c`. -/
abbrev lin (a b c : ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.proj 0 + b • ContinuousLinearMap.proj 1 + c • ContinuousLinearMap.proj 2

theorem lin_eq_zero_iff {a b c : ℝ} : lin a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun h ↦ by simp [lin, h]⟩
  · simpa using DFunLike.congr_fun h ![1, 0, 0]
  · simpa using DFunLike.congr_fun h ![0, 1, 0]
  · simpa using DFunLike.congr_fun h ![0, 0, 1]

theorem secondDerivInChart_apply {g P Q R : (Fin 3 → ℝ) → ℝ}
    (h : ∀ w, HasFDerivAt g (lin (P w) (Q w) (R w)) w) {w : Fin 3 → ℝ}
    {P' Q' R' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hP : HasFDerivAt P P' w) (hQ : HasFDerivAt Q Q' w)
    (hR : HasFDerivAt R R' w) (u v : Fin 3 → ℝ) :
    secondDerivInChart 𝓘(ℝ, Fin 3 → ℝ) g w u v = P' u * v 0 + Q' u * v 1 + R' u * v 2 := by
  have e : secondDerivInChart 𝓘(ℝ, Fin 3 → ℝ) g w = fderiv ℝ (fderiv ℝ g) w := by
    simp [secondDerivInChart, chartAt_self_eq]
  have hd : fderiv ℝ g = fun w ↦ lin (P w) (Q w) (R w) := funext fun w ↦ (h w).fderiv
  have h2 : HasFDerivAt (fun w ↦ lin (P w) (Q w) (R w)) _ w :=
    ((hP.smul_const (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)).add
      (hQ.smul_const (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ))).add
        (hR.smul_const (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ))
  rw [e, hd, h2.fderiv]
  simp

/-- The derivative of `f` by the first coordinate. -/
def fx (w : Fin 3 → ℝ) : ℝ := w 0 ^ 2 - w 0 - 2 * w 1 ^ 2 * (1 + w 0 ^ 4 * w 1 ^ 4)⁻¹ -
  (1 - 2 * w 0) * (4 * w 0 ^ 3 * w 1 ^ 6) * (1 + w 0 ^ 4 * w 1 ^ 4)⁻¹ ^ 2

/-- The derivative of `f` by the second coordinate. -/
def fw (w : Fin 3 → ℝ) : ℝ :=
  (1 - 2 * w 0) * (2 * w 1 - 2 * w 0 ^ 4 * w 1 ^ 5) * (1 + w 0 ^ 4 * w 1 ^ 4)⁻¹ ^ 2

theorem hasFDerivAt_inv (w : Fin 3 → ℝ) :
    HasFDerivAt (fun w : Fin 3 → ℝ ↦ (1 + w 0 ^ 4 * w 1 ^ 4)⁻¹)
      (lin (-(4 * w 0 ^ 3 * w 1 ^ 4 * (1 + w 0 ^ 4 * w 1 ^ 4)⁻¹ ^ 2))
        (-(4 * w 0 ^ 4 * w 1 ^ 3 * (1 + w 0 ^ 4 * w 1 ^ 4)⁻¹ ^ 2)) 0) w := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) w
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) w
  have hd : 1 + w 0 ^ 4 * w 1 ^ 4 ≠ 0 := by positivity
  refine ((hasDerivAt_inv hd).comp_hasFDerivAt w
    (((h0.pow 4).mul (h1.pow 4)).const_add 1)).congr_fderiv ?_
  ext v
  simp [lin]
  ring

theorem hasFDerivAt_fiberRep (b : ℝ) (w : Fin 3 → ℝ) :
    HasFDerivAt (fiberRep f b) (lin (fx w) (fw w) (w 2)) w := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) w
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) w
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) w
  have h : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 0 ^ 3 * (1 / 3) - w 0 ^ 2 * (1 / 2) +
      (1 - 2 * w 0) * (w 1 ^ 2 * (1 + w 0 ^ 4 * w 1 ^ 4)⁻¹) + w 2 ^ 2 * (1 / 2)) _ w :=
    ((((h0.pow 3).mul_const (1 / 3)).sub ((h0.pow 2).mul_const (1 / 2))).add
      (((h0.const_mul 2).const_sub 1).mul ((h1.pow 2).mul (hasFDerivAt_inv w)))).add
        ((h2.pow 2).mul_const (1 / 2))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_)
  · have hd : 1 + w 0 ^ 4 * w 1 ^ 4 ≠ 0 := by positivity
    ext v
    simp [lin, fx, fw]
    field_simp
    ring
  · change v 0 ^ 3 / 3 - v 0 ^ 2 / 2 + (1 - 2 * v 0) * (v 1 ^ 2 / (1 + v 0 ^ 4 * v 1 ^ 4)) +
      v 2 ^ 2 / 2 = _
    ring

/-- The critical points. -/
def crit : Set (Fin 3 → ℝ) := {![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, -1, 0]}

theorem mem_crit_iff {w : Fin 3 → ℝ} : w ∈ crit ↔
    (w 0 = 0 ∧ w 1 = 0 ∨ w 0 = 1 ∧ (w 1 = 0 ∨ w 1 = 1 ∨ w 1 = -1)) ∧ w 2 = 0 := by
  have h {a b : ℝ} : w = ![a, b, 0] ↔ w 0 = a ∧ w 1 = b ∧ w 2 = 0 :=
    funext_iff.trans forall_three
  simp only [crit, mem_insert_iff, mem_singleton_iff, h]
  tauto

theorem mem_fiberwiseCriticalSet_iff (z : Tot) : z ∈ fiberwiseCriticalSet f ↔ z.2 ∈ crit := by
  obtain ⟨b, w⟩ := z
  change fderiv ℝ (fiberRep f b) w = 0 ↔ w ∈ crit
  have hd : 0 < 1 + w 0 ^ 4 * w 1 ^ 4 := by positivity
  rw [(hasFDerivAt_fiberRep b w).fderiv, lin_eq_zero_iff, mem_crit_iff, ← and_assoc]
  refine and_congr_left fun _ ↦ ⟨fun ⟨hx, hw⟩ ↦ ?_, ?_⟩
  · have hw : (1 - 2 * w 0) * (w 1 * (1 - w 0 ^ 4 * w 1 ^ 4)) = 0 := by
      have := (mul_eq_zero.1 hw).resolve_right (by positivity)
      linear_combination this / 2
    rcases mul_eq_zero.1 hw with h | h
    · have h : w 0 = 1 / 2 := by linarith
      rw [fx, h] at hx
      have : 0 ≤ 2 * w 1 ^ 2 * (1 + (1 / 2) ^ 4 * w 1 ^ 4)⁻¹ := by positivity
      norm_num at hx this
      linarith
    rcases mul_eq_zero.1 h with h | h
    · rw [fx, h] at hx
      have : w 0 * (w 0 - 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.1 this with h0 | h0
      exacts [.inl ⟨h0, h⟩, .inr ⟨sub_eq_zero.1 h0, .inl h⟩]
    · have h4 : w 0 ^ 4 * w 1 ^ 4 = 1 := by linarith
      rw [fx, h4] at hx
      have h0 : (w 0 - 1) * (w 0 ^ 2 + w 1 ^ 2) = 0 := by
        norm_num at hx
        linear_combination w 0 * hx - (1 - 2 * w 0) * w 1 ^ 2 * h
      have h1 : w 0 ≠ 0 := by
        intro h0
        rw [h0] at h4
        norm_num at h4
      have h0 : w 0 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (by positivity))
      rw [h0] at h4
      have : (w 1 - 1) * ((w 1 + 1) * (w 1 ^ 2 + 1)) = 0 := by linear_combination h4
      rcases mul_eq_zero.1 this with h | h
      · exact .inr ⟨h0, .inr (.inl (sub_eq_zero.1 h))⟩
      · exact .inr ⟨h0, .inr (.inr (eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.1 h).resolve_right (by positivity))))⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1 | h1 | h1⟩) <;> rw [fx, fw, h0, h1] <;> norm_num

theorem secondDerivInChart_fiberRep (b : ℝ) {w : Fin 3 → ℝ} (hw : w ∈ crit) (u v : Fin 3 → ℝ) :
    secondDerivInChart 𝓘(ℝ, Fin 3 → ℝ) (fiberRep f b) w u v =
      (2 * w 0 - 1 + 3 * w 1 ^ 2) * u 0 * v 0 + 2 * w 1 * (u 0 * v 1 + u 1 * v 0) +
        (2 - 4 * w 0 + 4 * w 1 ^ 2) * u 1 * v 1 + u 2 * v 2 := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) w
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) w
  have hP : HasFDerivAt fx _ w :=
    (((h0.pow 2).sub h0).sub (((h1.pow 2).const_mul 2).mul (hasFDerivAt_inv w))).sub
      ((((h0.const_mul 2).const_sub 1).mul (((h0.pow 3).const_mul 4).mul (h1.pow 6))).mul
        ((hasFDerivAt_inv w).pow 2))
  have hQ : HasFDerivAt fw _ w :=
    (((h0.const_mul 2).const_sub 1).mul ((h1.const_mul 2).sub
      (((h0.pow 4).const_mul 2).mul (h1.pow 5)))).mul ((hasFDerivAt_inv w).pow 2)
  rw [secondDerivInChart_apply (hasFDerivAt_fiberRep b) hP hQ (hasFDerivAt_apply 2 w)]
  rcases (mem_crit_iff.1 hw).1 with ⟨h0, h1⟩ | ⟨h0, h1 | h1 | h1⟩ <;> simp [lin, h0, h1] <;> ring

/-- The index of a critical point at which the Hessian is negative on one vector and not negative on
a hyperplane. -/
theorem morseIndex_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → ℝ} {w u : E} {φ : E →ₗ[ℝ] ℝ} (hφ : φ ≠ 0)
    (hu : secondDerivInChart 𝓘(ℝ, E) g w u u < 0)
    (hv : ∀ v, φ v = 0 → 0 ≤ secondDerivInChart 𝓘(ℝ, E) g w v v) :
    morseIndex 𝓘(ℝ, E) g w = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h1 := finrank_span_singleton (K := ℝ) hu0
  rw [← h1]
  refine HandleSlide.morseIndex_eq (W := LinearMap.ker φ) (fun z hz hz0 ↦ ?_) hv ?_
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have ha : a ≠ 0 := by rintro rfl; simp at hz0
    have : secondDerivInChart 𝓘(ℝ, E) g w (a • u) (a • u) =
        a ^ 2 * secondDerivInChart 𝓘(ℝ, E) g w u u := by
      simp [sq, mul_assoc]
    rw [this]
    exact mul_neg_of_pos_of_neg (by positivity) hu
  · rw [h1, add_comm, Module.Dual.finrank_ker_add_one_of_ne_zero hφ]

/-- The index of a critical point. -/
def ind (w : Fin 3 → ℝ) : ℕ := if w 1 = 0 then 1 else 0

theorem morseIndex_fiberRep (b : ℝ) {w : Fin 3 → ℝ} (hw : w ∈ crit) :
    morseIndex 𝓘(ℝ, Fin 3 → ℝ) (fiberRep f b) w = ind w := by
  have hφ (i : Fin 3) : (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ≠ 0 := fun h ↦ by
    simpa using LinearMap.congr_fun h (Pi.single i 1)
  rcases (mem_crit_iff.1 hw).1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [ind, if_pos h1]
    refine morseIndex_eq_one (u := ![1, 0, 0]) (hφ 0) ?_ fun v hv ↦ ?_
    · simp [secondDerivInChart_fiberRep b hw, h0, h1]
    · have hv : v 0 = 0 := hv
      rw [secondDerivInChart_fiberRep b hw, h0, h1, hv]
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  · by_cases h1' : w 1 = 0
    · rw [ind, if_pos h1']
      refine morseIndex_eq_one (u := ![0, 1, 0]) (hφ 1) ?_ fun v hv ↦ ?_
      · simp [secondDerivInChart_fiberRep b hw, h0, h1']
        norm_num
      · have hv : v 1 = 0 := hv
        rw [secondDerivInChart_fiberRep b hw, h0, h1', hv]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    · rw [ind, if_neg h1']
      have h2 : w 1 ^ 2 = 1 := by rcases h1.resolve_left h1' with h | h <;> rw [h] <;> norm_num
      refine (HandleSlide.morseIndex_eq (V := ⊥) (W := ⊤)
        (fun v hv h ↦ absurd ((Submodule.mem_bot ℝ).1 hv) h) (fun v _ ↦ ?_) (by simp)).trans
          (by simp)
      rw [secondDerivInChart_fiberRep b hw, h0, h2]
      nlinarith [sq_nonneg (v 0 + w 1 * v 1), sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (v 1)]

end ComplementaryLemmas.ZPath.OddSlide
