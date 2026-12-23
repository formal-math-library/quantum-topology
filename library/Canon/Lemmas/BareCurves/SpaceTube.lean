/-
Tubes around a knot of three-space, with an orthonormal frame of the normal planes.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.BareCurves.PhaseTube
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Tubes around a knot

The points `K t + x₀ N t + x₁ N' t` for small `x` are a tube around the knot `K`.

## Main definitions and results

* `BareCurves.tubeBase K N N' (t, x)`, `BareCurves.tubeSpeed K N N' (t, x)`: the point of the tube
  and its derivative in the direction of `t`.
* `BareCurves.tubeCovector K N N' (t, x) p y`: the covector with given values on the derivatives.
* `BareCurves.exists_tube_radius`: thin tubes are embedded.
* `BareCurves.exists_contDiff_of_tube`: functions on a tube that are constant near its end extend.
-/

open KnotContact Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

variable {K : SpaceKnot} {N N' : ℝ → Space}

/-- The point of a tube around a knot. -/
def tubeBase (K : SpaceKnot) (N N' : ℝ → Space) (q : ℝ × (Fin 2 → ℝ)) : Space :=
  K 0 q.1 + q.2 0 • N q.1 + q.2 1 • N' q.1

/-- The velocity of the point of a tube in the direction of the knot. -/
def tubeSpeed (K : SpaceKnot) (N N' : ℝ → Space) (q : ℝ × (Fin 2 → ℝ)) : Space :=
  deriv (K 0) q.1 + q.2 0 • deriv N q.1 + q.2 1 • deriv N' q.1

/-- The covector at a point of a tube with the values `p`, `y` on the derivatives of the point. -/
def tubeCovector (K : SpaceKnot) (N N' : ℝ → Space) (q : ℝ × (Fin 2 → ℝ)) (p : ℝ)
    (y : Fin 2 → ℝ) : Space :=
  y 0 • N q.1 + y 1 • N' q.1 +
    ((p - ⟪y 0 • N q.1 + y 1 • N' q.1, tubeSpeed K N N' q⟫) /
      ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫) • deriv (K 0) q.1

variable (hN : IsSpaceFrame K N N')
include hN

/-- The point depends smoothly on its coordinates. -/
theorem contDiff_tubeBase : ContDiff ℝ ∞ (tubeBase K N N') := by
  have h1 := K.contDiff 0
  have h2 := hN.contDiff.1
  have h3 := hN.contDiff.2
  unfold tubeBase
  fun_prop

/-- The derivative of the point. -/
theorem hasFDerivAt_tubeBase (q : ℝ × (Fin 2 → ℝ)) : ∃ L : ℝ × (Fin 2 → ℝ) →L[ℝ] Space,
    HasFDerivAt (tubeBase K N N') L q ∧
      ∀ v, L v = v.1 • tubeSpeed K N N' q + v.2 0 • N q.1 + v.2 1 • N' q.1 := by
  have h1 {f : ℝ → Space} (hf : ContDiff ℝ ∞ f) :
      HasFDerivAt (fun q : ℝ × (Fin 2 → ℝ) => f q.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f q.1)).comp (.fst ℝ ℝ (Fin 2 → ℝ))) q :=
    ((hf.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt).comp q hasFDerivAt_fst
  have h2 (j : Fin 2) : HasFDerivAt (fun q : ℝ × (Fin 2 → ℝ) => q.2 j)
      ((ContinuousLinearMap.proj (R := ℝ) j).comp (.snd ℝ ℝ (Fin 2 → ℝ))) q :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
      (.snd ℝ ℝ (Fin 2 → ℝ))).hasFDerivAt
  refine ⟨_, ((h1 (K.contDiff 0)).add ((h2 0).smul (h1 hN.contDiff.1))).add
    ((h2 1).smul (h1 hN.contDiff.2)), fun v => ?_⟩
  simp [tubeSpeed]
  module

/-- The values of the covector on the derivatives of the point. -/
theorem inner_tubeCovector (q : ℝ × (Fin 2 → ℝ))
    (hq : ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫ ≠ 0) (p : ℝ) (y : Fin 2 → ℝ)
    (v : ℝ × (Fin 2 → ℝ)) :
    ⟪tubeCovector K N N' q p y, v.1 • tubeSpeed K N N' q + v.2 0 • N q.1 + v.2 1 • N' q.1⟫ =
      p * v.1 + y 0 * v.2 0 + y 1 * v.2 1 := by
  obtain ⟨h1, h2⟩ := hN.orthonormal q.1
  obtain ⟨h3, h4⟩ := hN.inner_deriv q.1
  rw [real_inner_comm] at h3 h4
  have h5 : ‖N q.1‖ = 1 := h1 0
  have h6 : ‖N' q.1‖ = 1 := h1 1
  have h7 : ⟪N q.1, N' q.1⟫ = 0 := h2 (i := 0) (j := 1) (by simp)
  have h8 : ⟪N' q.1, N q.1⟫ = 0 := h2 (i := 1) (j := 0) (by simp)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = y 0 • N q.1 + y 1 • N' q.1 := ⟨_, rfl⟩
  have h9 : ⟪Z, N q.1⟫ = y 0 ∧ ⟪Z, N' q.1⟫ = y 1 := by
    simp [hZ, inner_add_left, real_inner_smul_left, h5, h6, h7, h8]
  rw [tubeCovector, ← hZ, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, inner_add_left, inner_add_left, inner_add_left,
    h9.1, h9.2, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    div_mul_cancel₀ _ hq, h3, h4]
  ring

/-- The derivative of the point is invertible near the knot. -/
theorem exists_hasFDerivAt_tubeBase (q : ℝ × (Fin 2 → ℝ))
    (hq : ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫ ≠ 0) :
    ∃ e : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] Space,
      HasFDerivAt (tubeBase K N N') (e : ℝ × (Fin 2 → ℝ) →L[ℝ] Space) q := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_tubeBase hN q
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hLv] at hv
    have h2 (p : ℝ) (y : Fin 2 → ℝ) : p * v.1 + y 0 * v.2 0 + y 1 * v.2 1 = 0 := by
      rw [← inner_tubeCovector hN q hq p y v, hv, inner_zero_right]
    refine Prod.ext (by simpa using h2 1 0) (funext fun j => ?_)
    fin_cases j
    · simpa using h2 0 ![1, 0]
    · simpa using h2 0 ![0, 1]
  exact ⟨(LinearMap.linearEquivOfInjective L.toLinearMap hinj
    (by simp)).toContinuousLinearEquiv, hL⟩

/-- Thin tubes are embedded, up to the period of the knot. -/
theorem exists_tube_radius : ∃ δ > 0,
    (∀ q : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → 0 < ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫) ∧
      ∀ q q' : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → ‖q'.2‖ < δ → tubeBase K N N' q = tubeBase K N N' q' →
        q.2 = q'.2 ∧ ∃ k : ℤ, q.1 - q'.1 = k * (2 * Real.pi) := by
  have hd {f : ℝ → Space} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
    (contDiff_infty_iff_deriv.1 hf).2
  have hp {f : ℝ → Space} (hf : f.Periodic (2 * Real.pi)) : (deriv f).Periodic (2 * Real.pi) :=
    fun t => by rw [← deriv_comp_add_const, funext hf]
  have hK := K.periodic 0
  obtain ⟨hNp, hNp'⟩ := hN.periodic
  have h0 (t : ℝ) : tubeSpeed K N N' (t, 0) = deriv (K 0) t := by simp [tubeSpeed]
  obtain ⟨δ₁, hδ₁, h1⟩ := ThinTube.exists_pos_forall_mem
    (Φ := fun q : ℝ × (Fin 2 → ℝ) => ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫) (U := Ioi 0) (by
      have h1 := (hd (K.contDiff 0)).continuous
      have h2 := (hd hN.contDiff.1).continuous
      have h3 := (hd hN.contDiff.2).continuous
      unfold tubeSpeed
      fun_prop) (fun t x => by simp only [tubeSpeed, hp hK t, hp hNp t, hp hNp' t]) isOpen_Ioi
    (fun t => by
      rw [h0, mem_Ioi, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 (K.deriv_ne_zero 0 t)) 2)
  have hinv (t : ℝ) : ∃ e : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] Space,
      (e : ℝ × (Fin 2 → ℝ) →L[ℝ] Space) = fderiv ℝ (tubeBase K N N') (t, 0) := by
    obtain ⟨e, he⟩ := exists_hasFDerivAt_tubeBase hN (t, 0) (by
      rw [h0, real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 t)))
    exact ⟨e, he.fderiv.symm⟩
  obtain ⟨δ₂, hδ₂, h2⟩ := ThinTube.exists_pos_forall_eq_imp (Φ := tubeBase K N N')
    ((contDiff_tubeBase hN).of_le (by simp))
    (fun t x => by simp only [tubeBase, hK t, hNp t, hNp' t]) hinv
    fun s t h => (K.injective (i := 0) (j := 0) (by simpa [tubeBase] using h)).2
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => h1 q.1 q.2 (hq.trans_le (min_le_left _ _)),
    fun q q' hq hq' h => h2 q.1 q'.1 q.2 q'.2 (hq.trans_le (min_le_right _ _))
      (hq'.trans_le (min_le_right _ _)) h⟩

/-- Point, velocity and covector have the period of the knot. -/
theorem tube_add_int_mul (t : ℝ) (k : ℤ) (x : Fin 2 → ℝ) :
    tubeBase K N N' (t + k * (2 * Real.pi), x) = tubeBase K N N' (t, x) ∧
      tubeSpeed K N N' (t + k * (2 * Real.pi), x) = tubeSpeed K N N' (t, x) ∧
      tubeCovector K N N' (t + k * (2 * Real.pi), x) = tubeCovector K N N' (t, x) := by
  have hp {f : ℝ → Space} (hf : f.Periodic (2 * Real.pi)) : (deriv f).Periodic (2 * Real.pi) :=
    fun t => by rw [← deriv_comp_add_const, funext hf]
  have h1 := (K.periodic 0).int_mul k t
  have h2 := hN.periodic.1.int_mul k t
  have h3 := hN.periodic.2.int_mul k t
  have h4 := (hp (K.periodic 0)).int_mul k t
  have h5 := (hp hN.periodic.1).int_mul k t
  have h6 := (hp hN.periodic.2).int_mul k t
  have h7 : tubeSpeed K N N' (t + k * (2 * Real.pi), x) = tubeSpeed K N N' (t, x) := by
    simp only [tubeSpeed, h4, h5, h6]
  refine ⟨by simp only [tubeBase, h1, h2, h3], h7, ?_⟩
  funext p y
  simp only [tubeCovector, h7, h2, h3, h4]

/-- Point and covector depend smoothly on their coordinates. -/
theorem contDiffAt_tubeCovector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {q : E → ℝ × (Fin 2 → ℝ)} (hq : ContDiffAt ℝ ∞ q z) {p : E → ℝ} (hp : ContDiffAt ℝ ∞ p z)
    {y : E → Fin 2 → ℝ} (hy : ContDiffAt ℝ ∞ y z)
    (h : ⟪deriv (K 0) (q z).1, tubeSpeed K N N' (q z)⟫ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => (tubeBase K N N' (q z), tubeCovector K N N' (q z) (p z) (y z))) z := by
  have hd {f : ℝ → Space} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
    (contDiff_infty_iff_deriv.1 hf).2
  have hc {f : ℝ → Space} (hf : ContDiff ℝ ∞ f) : ContDiffAt ℝ ∞ (fun z => f (q z).1) z :=
    hf.contDiffAt.comp z hq.fst
  have hx (j : Fin 2) : ContDiffAt ℝ ∞ (fun z => (q z).2 j) z := contDiffAt_pi.1 hq.snd j
  have hy' (j : Fin 2) : ContDiffAt ℝ ∞ (fun z => y z j) z := contDiffAt_pi.1 hy j
  have h1 := hc (K.contDiff 0)
  have h2 := hc hN.contDiff.1
  have h3 := hc hN.contDiff.2
  have h4 := hc (hd (K.contDiff 0))
  have h5 : ContDiffAt ℝ ∞ (fun z => tubeSpeed K N N' (q z)) z :=
    (h4.add ((hx 0).smul (hc (hd hN.contDiff.1)))).add ((hx 1).smul (hc (hd hN.contDiff.2)))
  have h6 := ((hy' 0).smul h2).add ((hy' 1).smul h3)
  exact ((h1.add ((hx 0).smul h2)).add ((hx 1).smul h3)).prodMk
    (h6.add (((hp.sub (h6.inner ℝ h5)).div (h4.inner ℝ h5) h).smul h4))

/-- A function on the tube that is constant near its end is defined on the whole space. -/
theorem exists_contDiff_of_tube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r δ : ℝ}
    (hr : r < δ)
    (h1 : ∀ q : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫ ≠ 0)
    (h2 : ∀ q q' : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → ‖q'.2‖ < δ →
      tubeBase K N N' q = tubeBase K N N' q' → q.2 = q'.2 ∧ ∃ k : ℤ, q.1 - q'.1 = k * (2 * Real.pi))
    {G : ℝ × (Fin 2 → ℝ) → F} (hG : ∀ q, ‖q.2‖ < δ → ContDiffAt ℝ ∞ G q)
    (hGp : ∀ t (k : ℤ) x, G (t + k * (2 * Real.pi), x) = G (t, x)) {e : F}
    (hGe : ∀ q, r < ‖q.2‖ → ‖q.2‖ < δ → G q = e) :
    ∃ ξ : Space → F, ContDiff ℝ ∞ ξ ∧ (∀ q, ‖q.2‖ < δ → ξ (tubeBase K N N' q) = G q) ∧
      ∀ x, (∀ q, ‖q.2‖ < δ → tubeBase K N N' q ≠ x) → ξ x = e := by
  classical
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Space → F, ξ = fun x =>
      if h : ∃ q, ‖q.2‖ < δ ∧ tubeBase K N N' q = x then G h.choose else e := ⟨_, rfl⟩
  have hξG (q) (hq : ‖q.2‖ < δ) : ξ (tubeBase K N N' q) = G q := by
    have h : ∃ q', ‖q'.2‖ < δ ∧ tubeBase K N N' q' = tubeBase K N N' q := ⟨q, hq, rfl⟩
    obtain ⟨h3, k, hk⟩ := h2 _ _ h.choose_spec.1 hq h.choose_spec.2
    rw [hξ]
    dsimp only
    rw [dif_pos h, ← hGp q.1 k q.2, ← hk, ← h3, add_sub_cancel]
  have hξe (x) (hx : ∀ q, ‖q.2‖ < δ → tubeBase K N N' q ≠ x) : ξ x = e := by
    rw [hξ]
    exact dif_neg fun ⟨q, hq, h⟩ => hx q hq h
  refine ⟨ξ, contDiff_iff_contDiffAt.2 fun x => ?_, hξG, hξe⟩
  by_cases hx : ∀ q, ‖q.2‖ < δ → tubeBase K N N' q ≠ x
  · -- The closed thinner tube is compact.
    have hc : IsClosed (tubeBase K N N' '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 r)) :=
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
        (contDiff_tubeBase hN).continuous).isClosed
    refine (contDiffAt_const (c := e)).congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds (x := x) (by
      rintro ⟨q, hq, rfl⟩
      exact hx q ((mem_closedBall_zero_iff.1 hq.2).trans_lt hr) rfl)] with y hy
    by_cases h : ∀ q, ‖q.2‖ < δ → tubeBase K N N' q ≠ y
    · exact hξe y h
    · push Not at h
      obtain ⟨q, hq, rfl⟩ := h
      refine (hξG q hq).trans (hGe q (lt_of_not_ge fun h => hy ?_) hq)
      obtain ⟨t, ht, k, hk⟩ := ThinTube.exists_mem_Ico_add_int_mul q.1
      exact ⟨(t, q.2), ⟨Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 h⟩, by
        rw [← (tube_add_int_mul hN t k q.2).1, ← hk]⟩
  · push Not at hx
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨L, hL⟩ := exists_hasFDerivAt_tubeBase hN q (h1 q hq)
    have hΦ := (contDiff_tubeBase hN).contDiffAt (x := q)
    have hg := hΦ.to_localInverse hL (by simp)
    have hgq := hΦ.localInverse_apply_image hL (by simp)
    refine (ContDiffAt.comp (g := G) _ (by rw [hgq]; exact hG q hq) hg).congr_of_eventuallyEq ?_
    filter_upwards [(hΦ.hasStrictFDerivAt' hL (by simp)).eventually_right_inverse,
      hg.continuousAt.eventually (p := fun q => ‖q.2‖ < δ) (by
        rw [hgq]
        exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds hq)] with y hy hyδ
    exact (congrArg ξ hy).symm.trans (hξG _ hyδ)

end BareCurves
