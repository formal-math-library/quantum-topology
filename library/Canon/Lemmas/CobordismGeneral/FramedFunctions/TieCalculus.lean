import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Topology.Order.Compact

/-!
# Ties by the second order part of coordinates

A change from new to old coordinates with derivative the identity at a critical point keeps the
Hessian and changes the third derivative along a vector `v` by three times the Hessian on `v` and
the second derivative of the change on `v`.  When the new coordinates have, as functions of the old
ones, the second derivative `tieQuadratic C H w`, built from the Hessian and a covector `w`, so
that the change has its opposite, the third derivative in the new coordinates gains
`3 C (w v) |H v|²`: its product with `w v` grows with `C` where `v` is not in the kernel of the
Hessian, so one constant orders the cubic terms by the covector over a compact set of data.

## Main definitions

* `CobordismGeneral.FramedFunctions.tieQuadratic`: the quadratic part.

## Main results

* `CobordismGeneral.FramedFunctions.iteratedDeriv_two_comp`, `iteratedDeriv_three_comp`: the
  derivatives along a curve.
* `CobordismGeneral.FramedFunctions.iteratedDeriv_three_of_change`: the third derivative in
  changed coordinates.
* `CobordismGeneral.FramedFunctions.apply_tieQuadratic`: the gain.
* `CobordismGeneral.FramedFunctions.exists_tieConstant`: one constant over a compact set.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {γ : ℝ → E} {r : ℝ}

/-- The second derivative of a function along a curve, by Faà di Bruno's formula. -/
theorem iteratedDeriv_two_comp (hf : ContDiffAt ℝ 2 f (γ r)) (hγ : ContDiffAt ℝ 2 γ r) :
    iteratedDeriv 2 (f ∘ γ) r =
      fderiv ℝ (fderiv ℝ f) (γ r) (deriv γ r) (deriv γ r) +
        fderiv ℝ f (γ r) (iteratedDeriv 2 γ r) := by
  rw [iteratedDeriv_vcomp_two hf hγ, iteratedFDeriv_two_apply]

/-- The third derivative of a function along a curve, by Faà di Bruno's formula and the symmetry
of the second derivative. -/
theorem iteratedDeriv_three_comp (hf : ContDiffAt ℝ 3 f (γ r)) (hγ : ContDiffAt ℝ 3 γ r) :
    iteratedDeriv 3 (f ∘ γ) r =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ r) (deriv γ r) (deriv γ r) (deriv γ r) +
        3 * fderiv ℝ (fderiv ℝ f) (γ r) (deriv γ r) (iteratedDeriv 2 γ r) +
          fderiv ℝ f (γ r) (iteratedDeriv 3 γ r) := by
  have hsymm := ((hf.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq
  rw [iteratedDeriv_vcomp_three hf hγ, iteratedFDeriv_succ_apply_right]
  simp only [iteratedFDeriv_two_apply, Fin.init_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    nsmul_eq_mul, hsymm (iteratedDeriv 2 γ r) (deriv γ r)]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ} {φ : E → F} {e : E}

/-- The second and third derivatives of a function read in changed coordinates at a critical
point: they are those of the changed function, with three times its Hessian on the first and
second derivative of the change added to the third one. -/
theorem iteratedDeriv_three_of_change (hg : ContDiffAt ℝ 3 g (φ e)) (hφ : ContDiffAt ℝ 3 φ e)
    (h₀ : fderiv ℝ g (φ e) = 0) (v : E) :
    iteratedDeriv 2 (fun s : ℝ ↦ g (φ (e + s • v))) 0 =
        fderiv ℝ (fderiv ℝ g) (φ e) (fderiv ℝ φ e v) (fderiv ℝ φ e v) ∧
      iteratedDeriv 3 (fun s : ℝ ↦ g (φ (e + s • v))) 0 =
        fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (φ e) (fderiv ℝ φ e v) (fderiv ℝ φ e v)
            (fderiv ℝ φ e v) +
          3 * fderiv ℝ (fderiv ℝ g) (φ e) (fderiv ℝ φ e v)
            (fderiv ℝ (fderiv ℝ φ) e v v) := by
  let γ : ℝ → E := fun s ↦ e + s • v
  have hline : ContDiff ℝ 3 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = e := by simp [γ]
  have hφγ : ContDiffAt ℝ 3 (φ ∘ γ) 0 := (hγ0.symm ▸ hφ).comp 0 hline.contDiffAt
  have hd : ∀ u, HasDerivAt γ v u := fun u ↦ by
    have h := ((hasDerivAt_id u).smul_const v).const_add e
    rw [one_smul] at h
    exact h
  have hev : deriv (φ ∘ γ) =ᶠ[𝓝 0] fun u ↦ fderiv ℝ φ (γ u) v := by
    have hc := hline.continuous.continuousAt.tendsto (x := 0)
    rw [hγ0] at hc
    filter_upwards [hc.eventually (hφ.eventually (by simp))] with u hu
    exact ((hu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u (hd u)).deriv
  have h₁ : deriv (φ ∘ γ) 0 = fderiv ℝ φ e v := by rw [hev.eq_of_nhds, hγ0]
  have h₂ : iteratedDeriv 2 (φ ∘ γ) 0 = fderiv ℝ (fderiv ℝ φ) e v v := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hev.deriv_eq]
    have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) (γ 0) :=
      hγ0.symm ▸ (hφ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)
    have h := ((hφ'.hasFDerivAt.comp_hasDerivAt 0 (hd 0)).clm_apply (hasDerivAt_const 0 v)).deriv
    simpa [hγ0] using h
  have hpt : (φ ∘ γ) 0 = φ e := congrArg φ hγ0
  refine ⟨?_, ?_⟩
  · have h := iteratedDeriv_two_comp (hpt.symm ▸ hg.of_le (by norm_num)) (hφγ.of_le (by norm_num))
    rw [hpt, h₀, h₁] at h
    simpa [Function.comp_def, γ] using h
  · have h := iteratedDeriv_three_comp (hpt.symm ▸ hg) hφγ
    rw [hpt, h₀, h₁, h₂] at h
    simpa [Function.comp_def, γ] using h

end Curve

variable {n : ℕ}

/-- The second derivative of new coordinates in terms of the old ones which tie cubic terms to the
covector `w`: its coordinate `l` is minus `C` times the symmetrised product of `w` with
`H (·, e_l)`. -/
def tieQuadratic (C : ℝ) (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (w : (Fin n → ℝ) →L[ℝ] ℝ)
    (u v : Fin n → ℝ) : Fin n → ℝ :=
  fun l ↦ -C / 2 * (w u * H v (Pi.single l 1) + w v * H u (Pi.single l 1))

/-- The tie is symmetric. -/
theorem tieQuadratic_comm (C : ℝ) (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (w : (Fin n → ℝ) →L[ℝ] ℝ) (u v : Fin n → ℝ) :
    tieQuadratic C H w u v = tieQuadratic C H w v u :=
  funext fun l ↦ by simp only [tieQuadratic]; ring

/-- The tie depends continuously on the constant, the Hessian, the covector and the vectors. -/
theorem continuous_tieQuadratic : Continuous fun p : ℝ × ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) ×
    ((Fin n → ℝ) →L[ℝ] ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      tieQuadratic p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold tieQuadratic
  fun_prop

/-- **The gain.** On a vector `v` the Hessian of `v` and the tie of `v` is minus `C` times the
value of the covector times the squared length of the Hessian of `v`. -/
theorem apply_tieQuadratic (C : ℝ) (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (w : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    H v (tieQuadratic C H w v v) = -C * w v * ∑ l, H v (Pi.single l 1) ^ 2 := by
  have e : tieQuadratic C H w v v =
      ∑ l, (-C * w v * H v (Pi.single l 1)) • (Pi.single l 1 : Fin n → ℝ) := by
    funext j
    simp only [tieQuadratic, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  rw [e, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul]; ring

/-- A vector on which all these values vanish is in the kernel. -/
theorem eq_zero_of_sum_sq_eq_zero {H : (Fin n → ℝ) →L[ℝ] ℝ}
    (h : ∑ l, H (Pi.single l 1) ^ 2 = 0) : H = 0 := by
  ext u
  rw [show u = ∑ l, u l • (Pi.single l 1 : Fin n → ℝ) from funext fun j ↦ by
    simp [Finset.sum_apply, Pi.single_apply], map_sum, zero_apply]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [map_smul, pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).1 h l hl), smul_zero]

/-- **One constant over a compact set of data.** Let the covector be nonzero and, where the gain
vanishes, of the sign of the cubic term.  Then for all large constants the cubic term with the
gain has the sign of the covector everywhere. -/
theorem exists_tieConstant {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {w T s : X → ℝ} (hw : ContinuousOn w K) (hT : ContinuousOn T K) (hs : ContinuousOn s K)
    (hs₀ : ∀ x ∈ K, 0 ≤ s x) (hne : ∀ x ∈ K, w x ≠ 0) (h₀ : ∀ x ∈ K, s x = 0 → 0 < w x * T x) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ C, C₀ ≤ C → ∀ x ∈ K, 0 < w x * (T x + 3 * C * w x * s x) := by
  -- outside the open set where the product is already positive the gain is bounded below
  obtain ⟨B, hB, hBK⟩ := (continuousOn_iff'.1 (hw.mul hT)) (Ioi 0) isOpen_Ioi
  have hK' : IsCompact (K \ B) := hK.diff hB
  have hpos : ∀ x ∈ K \ B, 0 < w x ^ 2 * s x := fun x hx ↦ by
    refine mul_pos (pow_two_pos_of_ne_zero (hne x hx.1)) ((hs₀ x hx.1).lt_of_ne' fun e ↦ hx.2 ?_)
    exact (hBK.subset ⟨h₀ x hx.1 e, hx.1⟩).1
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ x ∈ K \ B, δ ≤ w x ^ 2 * s x :=
    hK'.exists_forall_le' (((hw.pow 2).mul hs).mono sdiff_subset) hpos
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hw.mul hT)).bddBelow
  refine ⟨max 0 (-M / δ + 1), le_max_left _ _, fun C hC x hx ↦ ?_⟩
  have hC0 : 0 ≤ C := (le_max_left _ _).trans hC
  rw [show w x * (T x + 3 * C * w x * s x) = w x * T x + 3 * C * (w x ^ 2 * s x) by ring]
  by_cases hxB : x ∈ B
  · have h₁ : 0 < w x * T x := (hBK.symm.subset ⟨hxB, hx⟩).1
    have h₂ : 0 ≤ 3 * C * (w x ^ 2 * s x) :=
      mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (hs₀ x hx))
    linarith
  · have h₁ : M ≤ w x * T x := hM ⟨x, hx, rfl⟩
    have h₂ := hδ' x ⟨hx, hxB⟩
    have h₃ : -M + δ ≤ C * δ := by
      have h := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) hδ.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at h
    have h₄ : C * δ ≤ C * (w x ^ 2 * s x) := mul_le_mul_of_nonneg_left h₂ hC0
    nlinarith [mul_nonneg hC0 (hpos x ⟨hx, hxB⟩).le]

end CobordismGeneral.FramedFunctions
