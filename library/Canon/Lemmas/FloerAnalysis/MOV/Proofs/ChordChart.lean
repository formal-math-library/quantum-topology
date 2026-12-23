/-
A chart of an arc with straight ends in a collared side, modelled on a circle cut by a chord.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Lemmas.FloerAnalysis.MOV.NormalChart
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ChordModel
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.TubeExtend

/-!
# The chord chart of an arc

A smooth embedded arc in a collared side which ends in two vertical segments over the two points
`±1` of a parametrised piece of the surface has a chart of the chord model: the collar over the
piece about the upper part of the circle, continued by a tube about the lower part, which is
carried onto the arc, with a height of the side which is the height under the chord.

## Main results

* `FloerAnalysis.MOV.exists_chordChart`.
-/

noncomputable section

open Set Filter Function Topology Metric Canon
open scoped Manifold ContDiff Real

namespace FloerAnalysis.MOV

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A point of the unit circle of the horizontal plane. -/
private def rimPoint (θ : ℝ) : E3 := planePoint (Complex.exp (θ * Complex.I))

private theorem rimPoint_eq (θ : ℝ) : rimPoint θ = !₂[Real.cos θ, Real.sin θ, 0] := by
  simp [rimPoint, planePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem contDiff_rimPoint : ContDiff ℝ ∞ rimPoint := by
  refine (contDiff_piLp 2).2 fun i => ?_
  simp only [rimPoint_eq]
  fin_cases i <;> simp <;> fun_prop

private theorem rimPoint_add_int (θ : ℝ) (k : ℤ) : rimPoint (θ + k * (2 * π)) = rimPoint θ := by
  rw [rimPoint_eq, rimPoint_eq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem exists_int_of_rimPoint_eq {θ θ' : ℝ} (h : rimPoint θ = rimPoint θ') :
    ∃ k : ℤ, θ = θ' + k * (2 * π) := by
  rw [rimPoint_eq, rimPoint_eq] at h
  have hc := congrArg (fun p : E3 => p 0) h
  have hs := congrArg (fun p : E3 => p 1) h
  simp at hc hs
  have h1 : Real.cos (θ - θ') = 1 := by
    rw [Real.cos_sub, hc, hs]
    linear_combination Real.sin_sq_add_cos_sq θ'
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h1
  exact ⟨k, by linarith⟩

private theorem norm_tubeVec_rimPoint (θ : ℝ) : ‖tubeVec (rimPoint θ)‖ = 0 := by
  rw [rimPoint, norm_tubeVec_planePoint, Complex.norm_exp_ofReal_mul_I, sub_self, abs_zero]

/-- The circle with the rectangle about its upper half. -/
private def chordCore : Set E3 :=
  rimPoint '' Icc (-π) π ∪ (fun q : ℝ × ℝ => (!₂[q.1, q.2, 0] : E3)) '' (Icc (-2) 2 ×ˢ Icc 0 2)

private theorem isCompact_chordCore : IsCompact chordCore :=
  (isCompact_Icc.image contDiff_rimPoint.continuous).union
    ((isCompact_Icc.prod isCompact_Icc).image ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)))

private theorem dist_rimPoint_arg {p : E3} (hr : 0 < √(p 0 ^ 2 + p 1 ^ 2)) :
    dist p (rimPoint (⟨p 0, p 1⟩ : ℂ).arg) = ‖tubeVec p‖ := by
  set r := √(p 0 ^ 2 + p 1 ^ 2)
  have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    show √(p 0 * p 0 + p 1 * p 1) = r
    rw [← sq, ← sq]
  have hz0 : (⟨p 0, p 1⟩ : ℂ) ≠ 0 := norm_pos_iff.1 (hn ▸ hr)
  have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  have e : (p 0 - p 0 / r) ^ 2 + (p 1 - p 1 / r) ^ 2 = (1 - r) ^ 2 := by
    field_simp
    linear_combination (-(r - 1) ^ 2) * hr2
  rw [rimPoint_eq, Complex.cos_arg hz0, Complex.sin_arg, hn, EuclideanSpace.dist_eq,
    Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_three]
  congr 1
  simp [tubeVec, Real.dist_eq, sq_abs]
  linear_combination e

/-- The domains of the charts shrink to their core. -/
private theorem exists_chordDomain_subset {V : Set E3} (hV : IsOpen V) (hKV : chordCore ⊆ V)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : ∃ τ > 0, τ ≤ 1 / 16 ∧ τ ≤ τ₀ ∧ chordDomain τ ⊆ V := by
  obtain ⟨δ, hδ, hδV⟩ := isCompact_chordCore.exists_thickening_subset_open hV hKV
  refine ⟨min (min δ τ₀) (1 / 16), lt_min (lt_min hδ hτ₀) (by norm_num), min_le_right _ _,
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  rintro p (hp | ⟨hp0, hp1, hp2⟩) <;> refine hδV (mem_thickening_iff.2 ?_)
  · have hp' : ‖tubeVec p‖ < min (min δ τ₀) (1 / 16) := hp
    refine ⟨_, Or.inl ⟨(⟨p 0, p 1⟩ : ℂ).arg,
      ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, rfl⟩, ?_⟩
    rw [dist_rimPoint_arg (axis_pos (hp'.trans_le ((min_le_right _ _).trans (by norm_num))))]
    exact hp'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · refine ⟨!₂[p 0, p 1, 0], Or.inr ⟨(p 0, p 1), ⟨abs_le.1 hp0.le, hp1.1.le, hp1.2.le⟩, rfl⟩, ?_⟩
    have hd : dist p !₂[p 0, p 1, 0] = |p 2| := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
      simp [Real.sqrt_sq_eq_abs]
    rw [hd]
    exact hp2.trans_le ((min_le_left _ _).trans (min_le_left _ _))

/-! ### The stretch of the layer -/

/-- The stretch of the cap is smooth. -/
theorem contDiff_capStretch : ContDiff ℝ ∞ capStretch := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hβ : ContDiff ℝ ∞ fun w : ℝ => Real.smoothTransition (9 / 5 - 16 / 5 * w ^ 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  by_cases hz : z ^ 2 < 1
  · have h : ContDiffAt ℝ ∞ (fun w : ℝ =>
        Real.smoothTransition (9 / 5 - 16 / 5 * w ^ 2) * (√(1 - w ^ 2))⁻¹ +
          (1 - Real.smoothTransition (9 / 5 - 16 / 5 * w ^ 2))) z :=
      (hβ.contDiffAt.mul (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
        (by simp only [id]; linarith)).inv
          (Real.sqrt_ne_zero'.2 (by simp only [id]; linarith)))).add
        (contDiff_const.sub hβ).contDiffAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (f := fun w : ℝ => w ^ 2) (by fun_prop) continuous_const).mem_nhds
      hz] with w hw
    have hw' : w ^ 2 < 1 := hw
    by_cases h9 : w ^ 2 ≤ 9 / 16
    · rw [capStretch, max_eq_left (by linarith), div_eq_mul_inv]
    · have h0 : Real.smoothTransition (9 / 5 - 16 / 5 * w ^ 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [capStretch, h0]
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (g := fun w : ℝ => w ^ 2) continuous_const (by fun_prop)).mem_nhds
      (show (9 / 16 : ℝ) < z ^ 2 by linarith)] with w hw
    have hw' : 9 / 16 < w ^ 2 := hw
    simp [capStretch, Real.smoothTransition.zero_of_nonpos
      (show 9 / 5 - 16 / 5 * w ^ 2 ≤ 0 by linarith)]

/-- Near height zero the stretch makes the unit circle vertical. -/
theorem capStretch_mul_sqrt {w : ℝ} (hw : |w| ≤ 1 / 2) :
    capStretch w * √(1 - w ^ 2) = 1 := by
  have h4 : w ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs w, abs_nonneg w]
  rw [capStretch, Real.smoothTransition.one_of_one_le (by linarith), max_eq_left (by linarith),
    sub_self, add_zero, one_div, inv_mul_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne']

private theorem cos_mul_capStretch_of_nonpos {θ : ℝ} (hc : Real.cos θ ≤ 0)
    (hs : |Real.sin θ| ≤ 1 / 2) : Real.cos θ * capStretch (Real.sin θ) = -1 := by
  have h := capStretch_mul_sqrt hs
  rw [← Real.cos_sq', Real.sqrt_sq_eq_abs, abs_of_nonpos hc] at h
  linarith

private theorem cos_mul_capStretch_of_nonneg {θ : ℝ} (hc : 0 ≤ Real.cos θ)
    (hs : |Real.sin θ| ≤ 1 / 2) : Real.cos θ * capStretch (Real.sin θ) = 1 := by
  have h := capStretch_mul_sqrt hs
  rw [← Real.cos_sq', Real.sqrt_sq_eq_abs, abs_of_nonneg hc] at h
  linarith

/-- The layer coordinates of the chord model. -/
private def layerCoord (c s : ℝ) (p : E3) : E2 × ℝ :=
  (!₂[p 0 * capStretch (p 1), p 2], c * (p 1 - s))

private theorem isLocalDiffeomorph_layerCoord {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    IsLocalDiffeomorph (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (layerCoord c s) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun p : E3 => p i := fun i => contDiff_piLp_apply 2
  have hz : ∀ i, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun z : E2 × ℝ => z.1 i := fun i =>
    (contDiff_piLp_apply 2).contMDiff.comp contMDiff_fst
  let Φ : E3 ≃ₘ⟮𝓡 3, (𝓡 2).prod 𝓘(ℝ)⟯ (E2 × ℝ) :=
    { toFun := layerCoord c s
      invFun := fun z => !₂[z.1 0 / capStretch (z.2 / c + s), z.2 / c + s, z.1 1]
      left_inv := fun p => by
        have h1 : c * (p 1 - s) / c + s = p 1 := by field_simp; ring
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp [layerCoord, h1, (capStretch_pos _).ne']
      right_inv := fun z => by
        refine Prod.ext (PiLp.ext fun i => ?_) (by simp [layerCoord]; field_simp)
        fin_cases i <;> simp [layerCoord, (capStretch_pos _).ne']
      contMDiff_toFun := ((show ContDiff ℝ ∞ fun p : E3 =>
          !₂[p 0 * capStretch (p 1), p 2] from (contDiff_piLp 2).2 fun i => by
            fin_cases i <;> simp
            exacts [(hp 0).mul (contDiff_capStretch.comp (hp 1)), hp 2]).contMDiff).prodMk
        (contDiff_const.mul ((hp 1).sub contDiff_const)).contMDiff
      contMDiff_invFun := by
        have h : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
            (!₂[z.1 / capStretch (z.2.2 / c + s), z.2.2 / c + s, z.2.1] : E3) := by
          have hw : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.2 / c + s := by fun_prop
          refine (contDiff_piLp 2).2 fun i => ?_
          fin_cases i <;> simp
          exacts [contDiff_fst.div (contDiff_capStretch.comp hw) fun _ => (capStretch_pos _).ne',
            hw, contDiff_fst.comp contDiff_snd]
        exact h.contMDiff.comp ((hz 0).prodMk_space ((hz 1).prodMk_space contMDiff_snd)) }
  exact Φ.isLocalDiffeomorph

/-! ### Two general lemmas -/

/-- A map injective on an open set and a local diffeomorphism there is a chart of it. -/
private theorem exists_chart_of_injOn {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    {f : E3 → M} {V : Set E3} (hV : IsOpen V)
    (hd : ∀ p ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f p) (hi : InjOn f V) :
    ∃ g : OpenPartialHomeomorph E3 M, g.source = V ∧ ⇑g = f ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target := by
  let e : PartialEquiv E3 M := hi.toPartialEquiv f V
  have hloc : ∀ p (hp : p ∈ V), ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞,
      f '' V ∈ 𝓝 (f p) ∧ e.symm =ᶠ[𝓝 (f p)] Φ.symm ∧ f p ∈ Φ.target := fun p hp => by
    obtain ⟨Φ, hpΦ, he⟩ := hd p hp
    have hW : Φ.toOpenPartialHomeomorph '' (Φ.source ∩ V) ∈ 𝓝 (f p) :=
      (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hV)
        inter_subset_left).mem_nhds ⟨p, ⟨hpΦ, hp⟩, (he hpΦ).symm⟩
    refine ⟨Φ, mem_of_superset hW ?_, mem_of_superset hW ?_, he hpΦ ▸ Φ.map_source hpΦ⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, hq.2, he hq.1⟩
    · rintro _ ⟨q, hq, rfl⟩
      show e.symm (Φ q) = Φ.symm (Φ q)
      rw [← he hq.1]
      exact (e.left_inv hq.2).trans ((Φ.left_inv hq.1).symm.trans (congrArg _ (he hq.1).symm))
  refine ⟨{ toPartialEquiv := e
            open_source := hV
            open_target := isOpen_iff_mem_nhds.2 fun y hy => ?_
            continuousOn_toFun := fun p hp => (hd p hp).contMDiffAt.continuousAt.continuousWithinAt
            continuousOn_invFun := fun y hy => ?_ }, rfl, rfl,
    fun p hp => (hd p hp).contMDiffAt.contMDiffWithinAt, fun y hy => ?_⟩
  all_goals
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨Φ, hn, h, hm⟩ := hloc p hp
  exacts [((Φ.contMDiffOn_invFun.continuousOn.continuousAt
      (Φ.open_target.mem_nhds hm)).congr h.symm).continuousWithinAt, hn,
    ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hm)).congr_of_eventuallyEq
      h).contMDiffWithinAt]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]

/-- The velocity of the image of a moving point by a local diffeomorphism does not vanish. -/
private theorem mfderiv_comp_ne_zero [IsManifold (𝓡 3) ∞ M] {f : E3 → M} {a : ℝ → E3} {t : ℝ}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (a t)) {a' : E3} (ha : HasDerivAt a a' t)
    (ha' : a' ≠ 0) : mfderiv 𝓘(ℝ) (𝓡 3) (f ∘ a) t ≠ 0 := by
  have hcomp := (hf.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    ha.hasFDerivAt.hasMFDerivAt
  intro h
  rw [hcomp.mfderiv] at h
  refine ha' ((bijective_differential hf (by simp)).1 ?_)
  rw [map_zero]
  show differential (𝓡 3) (𝓡 3) f (a t) a' = 0
  have h1 := DFunLike.congr_fun h (1 : ℝ)
  change differential (𝓡 3) (𝓡 3) f (a t) ((1 : ℝ) • a') = 0 at h1
  rwa [one_smul] at h1

/-- The velocity of a curve run at a non-zero speed does not vanish. -/
private theorem mfderiv_reparam_ne_zero {α : ℝ → M} {h : ℝ → ℝ} {t h' : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ) (𝓡 3) α (h t)) (hne : mfderiv 𝓘(ℝ) (𝓡 3) α (h t) ≠ 0)
    (hh : HasDerivAt h h' t) (hh' : h' ≠ 0) : mfderiv 𝓘(ℝ) (𝓡 3) (α ∘ h) t ≠ 0 := by
  have hcomp := hα.hasMFDerivAt.comp t hh.hasFDerivAt.hasMFDerivAt
  intro e
  rw [hcomp.mfderiv] at e
  let D : ℝ →L[ℝ] E3 := mfderiv 𝓘(ℝ) (𝓡 3) α (h t)
  refine hne (show D = 0 from ContinuousLinearMap.ext_ring ?_)
  have h1 := DFunLike.congr_fun e (1 : ℝ)
  change D ((1 : ℝ) • h') = 0 at h1
  rw [one_smul, show h' = h' • (1 : ℝ) by simp, map_smul, smul_eq_zero] at h1
  simpa using h1.resolve_left hh'

/-! ### The parameter of the arc along the circle -/

/-- An increasing parameter of the arc along the lower part of the circle, linear in the height
at its two ends. -/
private theorem exists_archParameter {c s : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4)
    (hs4 : s ≤ 1 / 4) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (∀ θ ∈ Ioo (π / 2) (5 * π / 2), 0 < deriv h θ) ∧
      (∀ θ ≤ 7 * π / 6, h θ = -1 + c * (s - Real.sin θ)) ∧
      ∀ θ, 11 * π / 6 ≤ θ → h θ = 1 - c * (s - Real.sin θ) := by
  have hπ := Real.pi_pos
  set χ₁ : ℝ → ℝ := fun θ => Real.smoothTransition ((θ - 7 * π / 6) / (π / 6))
  set χ₂ : ℝ → ℝ := fun θ => Real.smoothTransition ((θ - 5 * π / 3) / (π / 6))
  set L : ℝ → ℝ := fun θ => -1 + c * (s - Real.sin θ)
  set R : ℝ → ℝ := fun θ => 1 - c * (s - Real.sin θ)
  set l : ℝ → ℝ := fun θ => (θ - 3 * π / 2) / 10
  have hχ₁ : ContDiff ℝ ∞ χ₁ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ₂ : ContDiff ℝ ∞ χ₂ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hL : ContDiff ℝ ∞ L := by fun_prop
  have hR : ContDiff ℝ ∞ R := by fun_prop
  have hl : ContDiff ℝ ∞ l := by fun_prop
  have h1m : Monotone χ₁ := fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have h2m : Monotone χ₂ := fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by positivity))
  refine ⟨fun θ => L θ + χ₁ θ * (l θ - L θ) + χ₂ θ * (R θ - l θ),
    (hL.add (hχ₁.mul (hl.sub hL))).add (hχ₂.mul (hR.sub hl)), fun θ hθ => ?_, fun θ hθ => ?_,
    fun θ hθ => ?_⟩
  · have dL : HasDerivAt L (-(c * Real.cos θ)) θ := by
      simpa [L] using (((Real.hasDerivAt_sin θ).const_sub s).const_mul c).const_add (-1)
    have dR : HasDerivAt R (c * Real.cos θ) θ := by
      simpa [R] using (((Real.hasDerivAt_sin θ).const_sub s).const_mul c).const_sub 1
    have dl : HasDerivAt l (1 / 10) θ := by
      simpa [l] using ((hasDerivAt_id θ).sub_const (3 * π / 2)).div_const 10
    have d1 := ((hχ₁.differentiable (by simp)) θ).hasDerivAt
    have d2 := ((hχ₂.differentiable (by simp)) θ).hasDerivAt
    have hp1 : 0 ≤ deriv χ₁ θ := h1m.deriv_nonneg
    have hp2 : 0 ≤ deriv χ₂ θ := h2m.deriv_nonneg
    have a0 : 0 ≤ χ₁ θ := Real.smoothTransition.nonneg _
    have a1 : χ₁ θ ≤ 1 := Real.smoothTransition.le_one _
    have b0 : 0 ≤ χ₂ θ := Real.smoothTransition.nonneg _
    have b1 : χ₂ θ ≤ 1 := Real.smoothTransition.le_one _
    have hsin := abs_le.1 (Real.abs_sin_le_one θ)
    have hlb : |l θ| ≤ 2 / 5 := by
      rw [abs_le]
      constructor <;> simp only [l] <;> linarith [hθ.1, hθ.2, Real.pi_lt_d2]
    have hgap1 : 0 ≤ l θ - L θ := by
      simp only [L]
      nlinarith [abs_le.1 hlb, hsin.1, hsin.2]
    have hgap2 : 0 ≤ R θ - l θ := by
      simp only [R]
      nlinarith [abs_le.1 hlb, hsin.1, hsin.2]
    have hd : HasDerivAt (fun x => L x + χ₁ x * (l x - L x) + χ₂ x * (R x - l x))
        (-(c * Real.cos θ) + (deriv χ₁ θ * (l θ - L θ) + χ₁ θ * (1 / 10 - -(c * Real.cos θ))) +
          (deriv χ₂ θ * (R θ - l θ) + χ₂ θ * (c * Real.cos θ - 1 / 10))) θ :=
      (dL.add (d1.mul (dl.sub dL))).add (d2.mul (dR.sub dl))
    rw [hd.deriv]
    rcases lt_trichotomy θ (3 * π / 2) with h | h | h
    · have h20 : χ₂ θ = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      have hcos : 0 < -(c * Real.cos θ) := by
        nlinarith [Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith)]
      have : 0 < (1 - χ₁ θ) * -(c * Real.cos θ) + χ₁ θ * (1 / 10) := by
        rcases a1.lt_or_eq with h' | h'
        · nlinarith
        · rw [h']; norm_num
      rw [h20]
      nlinarith [mul_nonneg hp1 hgap1, mul_nonneg hp2 hgap2]
    · have h20 : χ₂ θ = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      have h11 : χ₁ θ = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div (by positivity)).2 (by linarith))
      rw [h20, h11]
      nlinarith [mul_nonneg hp1 hgap1, mul_nonneg hp2 hgap2]
    · have h11 : χ₁ θ = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div (by positivity)).2 (by linarith))
      have hcos : 0 < c * Real.cos θ := by
        refine mul_pos hc ?_
        rw [← Real.cos_sub_two_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hθ.2]⟩
      have : 0 < (1 - χ₂ θ) * (1 / 10) + χ₂ θ * (c * Real.cos θ) := by
        rcases b1.lt_or_eq with h' | h'
        · nlinarith
        · rw [h']; linarith
      rw [h11]
      nlinarith [mul_nonneg hp1 hgap1, mul_nonneg hp2 hgap2]
  · have h10 : χ₁ θ = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have h20 : χ₂ θ = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    simp [h10, h20, L]
  · have h11 : χ₁ θ = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by positivity)).2 (by linarith))
    have h21 : χ₂ θ = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by positivity)).2 (by linarith))
    simp [h11, h21, R]

/-! ### The collar near the surface -/

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace E2 S] {A : Set M} {u : S × ℝ → M}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [CompactSpace S] in
/-- The interior of the side meets the bicollar in the negative heights. -/
private theorem mem_interior_iff_neg (hu : Bridge.IsSideBicollar A u) (q : S) (r : ℝ) :
    u (q, r) ∈ interior A ↔ r < 0 := by
  rw [← self_sdiff_frontier A]
  refine ⟨fun ⟨hA, hf⟩ => ((hu.mem_iff q r).1 hA).lt_of_ne fun e => hf ?_, fun hr =>
    ⟨(hu.mem_iff q r).2 hr.le, fun hf => ?_⟩⟩
  · rw [hu.frontier_eq]
    exact ⟨q, by rw [e]⟩
  · rw [hu.frontier_eq] at hf
    obtain ⟨q', hq'⟩ := hf
    exact hr.ne (congrArg Prod.snd (hu.injective hq')).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- An arc of the interior with vertical ends comes close to the surface only in the ends. -/
private theorem exists_narrow (hu : Bridge.IsSideBicollar A u) {α : ℝ → M} (hα : Continuous α)
    {η : ℝ} (hη : 0 < η) {qL qR : S} (hL : ∀ t ∈ Ico 0 η, α (-1 + t) = u (qL, -t))
    (hR : ∀ t ∈ Ico 0 η, α (1 - t) = u (qR, -t))
    (hαA : ∀ t ∈ Ioo (-1 : ℝ) 1, α t ∈ interior A) :
    ∃ c > 0, 4 * c < η ∧ c ≤ 1 / 4 ∧ ∀ t ∈ Icc (-1 : ℝ) 1, ∀ q r, |r| ≤ 2 * c →
      α t = u (q, r) → t + 1 = -r ∨ 1 - t = -r := by
  set η' := min η 1
  have hη' : 0 < η' := lt_min hη one_pos
  set C := α '' Icc (-1 + η' / 2) (1 - η' / 2)
  obtain ⟨δ, hδ, hband⟩ := Bridge.exists_band_subset (W := Cᶜ) hu.isOpenEmbedding.continuous
    (isCompact_Icc.image hα).isClosed.isOpen_compl fun p hp => by
      obtain ⟨t, ht, e⟩ := hp
      have h := hαA t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [e, mem_interior_iff_neg hu] at h
      exact lt_irrefl 0 h
  refine ⟨min (min (1 / 4) (η' / 16)) (δ / 8), lt_min (lt_min (by norm_num) (by linarith))
    (by linarith), ?_, (min_le_left _ _).trans (min_le_left _ _), fun t ht q r hr e => ?_⟩
  · linarith [min_le_left (min (1 / 4) (η' / 16)) (δ / 8), min_le_right (1 / 4) (η' / 16),
      min_le_left η 1]
  rcases lt_or_ge t (-1 + η' / 2) with h | h
  · have h1 := hL (t + 1) ⟨by linarith [ht.1], by linarith [min_le_left η 1]⟩
    rw [show -1 + (t + 1) = t by ring, e] at h1
    exact Or.inl (by linarith [congrArg Prod.snd (hu.injective h1)])
  rcases lt_or_ge (1 - η' / 2) t with h' | h'
  · have h1 := hR (1 - t) ⟨by linarith [ht.2], by linarith [min_le_left η 1]⟩
    rw [show 1 - (1 - t) = t by ring, e] at h1
    exact Or.inr (by linarith [congrArg Prod.snd (hu.injective h1)])
  · exact absurd ⟨t, ⟨h, h'⟩, e⟩ (hband q r (by
      linarith [min_le_right (min (1 / 4) (η' / 16)) (δ / 8)]))

/-- The identity between `-1 / 2` and `1 / 2`, constant beyond `3 / 4` on both sides. -/
private def clamp (t : ℝ) : ℝ := -saturate (-saturate t)

private theorem saturate_pos_iff {t : ℝ} : 0 < saturate t ↔ 0 < t := by
  refine ⟨fun h => not_le.1 fun ht => ?_, saturate_pos⟩
  rw [saturate_of_le (by linarith)] at h
  linarith

private theorem clamp_pos_iff {t : ℝ} : 0 < clamp t ↔ 0 < t := by
  refine ⟨fun h => not_le.1 fun ht => ?_, fun ht => ?_⟩
  · have := saturate_monotone (show (0 : ℝ) ≤ -saturate t by
      rw [saturate_of_le (by linarith)]; linarith)
    rw [saturate_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at this
    simp only [clamp] at h
    linarith
  · have := saturate_pos ht
    rw [clamp, saturate_of_le (by linarith)]
    linarith

private theorem clamp_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 2) : clamp t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clamp, saturate_of_le h2, saturate_of_le (by linarith), neg_neg]

private theorem clamp_of_le {t : ℝ} (h : t ≤ -(3 / 4)) : clamp t = -1 := by
  rw [clamp, saturate_of_le (t := t) (by linarith), saturate_of_ge (t := -t) (by linarith)]

private theorem clamp_monotone : Monotone clamp := fun _ _ h =>
  neg_le_neg (saturate_monotone (neg_le_neg (saturate_monotone h)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A height of the side which is the height under the chord in a narrow collar. -/
private theorem exists_sideHeight [Nonempty S] (hu : Bridge.IsSideBicollar A u) {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
    ∃ D : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ D ∧ (∀ x, 0 < D x ↔ x ∈ interior A) ∧
      (∀ q r, |r| ≤ 2 * c → D (u (q, r)) = saturate (4 * -r / (c * s))) ∧
      ∀ x ∈ interior A, x ∉ u '' (univ ×ˢ Icc (-(c * s) / 2) 0) → D x = 1 := by
  classical
  set F : ℝ → ℝ := fun t => saturate (4 * (4 * c * clamp (-t / (4 * c))) / (c * s))
  have hcs : 0 < c * s := mul_pos hc hs
  have hF : ContDiff ℝ ∞ F := contDiff_saturate.comp
    (((contDiff_const.mul (contDiff_const.mul ((contDiff_saturate.comp
      (contDiff_saturate.comp (contDiff_neg.div_const _)).neg).neg))).div_const _))
  have hF0 : ∀ t, 0 < F t ↔ t < 0 := fun t => by
    rw [show F t = saturate (4 * (4 * c * clamp (-t / (4 * c))) / (c * s)) from rfl,
      saturate_pos_iff, div_pos_iff_of_pos_right hcs, mul_pos_iff_of_pos_left (by norm_num),
      mul_pos_iff_of_pos_left (by positivity), clamp_pos_iff,
      div_pos_iff_of_pos_right (by positivity), neg_pos]
  have hF1 : ∀ t ≤ -(c * s) / 2, F t = 1 := fun t ht => by
    have h1 : s / 8 ≤ -t / (4 * c) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2 : s / 8 ≤ clamp (-t / (4 * c)) :=
      (clamp_of_abs_le (by rw [abs_of_pos (by linarith)]; linarith)).symm.le.trans
        (clamp_monotone h1)
    refine saturate_of_ge ?_
    rw [le_div_iff₀ hcs]
    nlinarith
  have hFout : ∀ t, 3 * c ≤ t → F t = F (3 * c) := fun t ht => by
    have e : ∀ r, 3 * c ≤ r → clamp (-r / (4 * c)) = -1 := fun r hr => clamp_of_le (by
      rw [div_le_iff₀ (by positivity)]; linarith)
    simp only [F, e t ht, e (3 * c) le_rfl]
  set D : M → ℝ := fun x =>
    if x ∈ range u then F (invFun u x).2 else if x ∈ A then 1 else F (3 * c)
  have hD : ∀ q r, D (u (q, r)) = F r := fun q r => by
    simp only [D, if_pos (mem_range_self (q, r)), leftInverse_invFun hu.injective (q, r)]
  have hoff : ∀ x, x ∉ range u → x ∈ A → x ∈ interior A := fun x hx hA => by
    rw [← self_sdiff_frontier A]
    refine ⟨hA, fun hf => hx ?_⟩
    rw [hu.frontier_eq] at hf
    obtain ⟨q, rfl⟩ := hf
    exact mem_range_self _
  refine ⟨D, fun x => ?_, fun x => ?_, fun q r hr => ?_, fun x hx hband => ?_⟩
  · by_cases hx : x ∈ range u
    · obtain ⟨z, rfl⟩ := hx
      obtain ⟨Φ, hzΦ, he⟩ := hu.isLocalDiffeomorph z
      have hm : u z ∈ Φ.target := he hzΦ ▸ Φ.map_source hzΦ
      refine ((hF.contMDiff _).comp (u z) (contMDiffAt_snd.comp (u z)
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hm)))).congr_of_eventuallyEq ?_
      filter_upwards [Φ.open_target.mem_nhds hm] with y hy
      have hy' : u (Φ.invFun y) = y := (he (Φ.map_target hy)).trans (Φ.right_inv hy)
      show D y = F (Φ.invFun y).2
      conv_lhs => rw [← hy']
      exact hD _ _
    · have hLc : IsClosed (u '' (univ ×ˢ Icc (-(3 * c)) (3 * c))) :=
        ((isCompact_univ.prod isCompact_Icc).image hu.isOpenEmbedding.continuous).isClosed
      have hxL : x ∉ u '' (univ ×ˢ Icc (-(3 * c)) (3 * c)) := fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩
      by_cases hA : x ∈ A
      · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hLc.isOpen_compl.mem_nhds hxL,
          isOpen_interior.mem_nhds (hoff x hx hA)] with y hyL hyA
        by_cases hy : y ∈ range u
        · obtain ⟨⟨q, r⟩, rfl⟩ := hy
          rw [hD]
          refine hF1 r ?_
          have hr := (mem_interior_iff_neg hu q r).1 hyA
          by_contra! hr'
          exact hyL ⟨(q, r), ⟨mem_univ q, by nlinarith, by linarith⟩, rfl⟩
        · simp only [D, if_neg hy, if_pos (interior_subset hyA)]
      · refine (contMDiffAt_const (c := F (3 * c))).congr_of_eventuallyEq ?_
        filter_upwards [hLc.isOpen_compl.mem_nhds hxL,
          hu.isClosed.isOpen_compl.mem_nhds hA] with y hyL hyA
        by_cases hy : y ∈ range u
        · obtain ⟨⟨q, r⟩, rfl⟩ := hy
          rw [hD]
          refine hFout r ?_
          have hr : 0 < r := not_le.1 fun h => hyA ((hu.mem_iff q r).2 h)
          by_contra! hr'
          exact hyL ⟨(q, r), ⟨mem_univ q, by linarith, hr'.le⟩, rfl⟩
        · simp only [D, if_neg hy, if_neg (show y ∉ A from hyA)]
  · by_cases hx : x ∈ range u
    · obtain ⟨⟨q, r⟩, rfl⟩ := hx
      rw [hD, hF0, mem_interior_iff_neg hu]
    · by_cases hA : x ∈ A
      · simp only [D, if_neg hx, if_pos hA, one_pos, hoff x hx hA]
      · simp only [D, if_neg hx, if_neg hA, hF0]
        exact iff_of_false (by linarith) fun h => hA (interior_subset h)
  · rw [hD, show F r = saturate (4 * (4 * c * clamp (-r / (4 * c))) / (c * s)) from rfl,
      clamp_of_abs_le (by
        rw [abs_div, abs_neg, abs_of_pos (show 0 < 4 * c by positivity),
          div_le_iff₀ (by positivity)]
        linarith)]
    congr 1
    field_simp
  · by_cases hy : x ∈ range u
    · obtain ⟨⟨q, r⟩, rfl⟩ := hy
      rw [hD]
      refine hF1 r ?_
      by_contra! hr'
      exact hband ⟨(q, r), ⟨mem_univ q, hr'.le, ((mem_interior_iff_neg hu q r).1 hx).le⟩, rfl⟩
    · simp only [D, if_neg hy, if_pos (interior_subset hx)]

omit [CompactSpace S] [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- Where it is between zero and one half such a height is regular. -/
private theorem mfderiv_sideHeight_ne_zero (hu : Bridge.IsSideBicollar A u) {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hs4 : s ≤ 1 / 4) {D : M → ℝ}
    (hD : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ D) (hDA : ∀ x, 0 < D x ↔ x ∈ interior A)
    (hDu : ∀ q r, |r| ≤ 2 * c → D (u (q, r)) = saturate (4 * -r / (c * s)))
    (hD1 : ∀ x ∈ interior A, x ∉ u '' (univ ×ˢ Icc (-(c * s) / 2) 0) → D x = 1)
    {x : M} (hx0 : 0 < D x) (hx1 : D x < 1 / 2) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) D x ≠ 0 := by
  have hcs : 0 < c * s := mul_pos hc hs
  obtain ⟨⟨q, r⟩, ⟨-, hr, hr'⟩, rfl⟩ : x ∈ u '' (univ ×ˢ Icc (-(c * s) / 2) 0) := by
    by_contra hx
    rw [hD1 x ((hDA x).1 hx0) hx] at hx1
    linarith
  have hrc : |r| < 2 * c := abs_lt.2 ⟨by nlinarith, by linarith⟩
  have hlow : 4 * -r / (c * s) < 1 / 2 := by
    by_contra! h
    rw [hDu q r hrc.le] at hx1
    linarith [saturate_monotone h, saturate_of_le (le_refl (1 / 2 : ℝ))]
  have hd : HasDerivAt (fun t => D (u (q, t))) (4 * -1 / (c * s)) r := by
    refine (((hasDerivAt_id r).neg.const_mul 4).div_const (c * s)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hrc,
      (isOpen_lt (f := fun t : ℝ => 4 * -t / (c * s)) (by fun_prop) continuous_const).mem_nhds
        hlow] with t ht ht'
    rw [hDu q t (show |t| < 2 * c from ht).le,
      saturate_of_le (show 4 * -t / (c * s) < 1 / 2 from ht').le]
    rfl
  intro h0
  have hline : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (fun t : ℝ => u (q, t)) r :=
    (((hu.isLocalDiffeomorph (q, r)).contMDiffAt).comp r
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt).mdifferentiableAt (by simp)
  have hcomp := ((hD.mdifferentiableAt (by simp) (x := u (q, r))).hasMFDerivAt.comp r
    hline.hasMFDerivAt).mfderiv
  rw [h0, ContinuousLinearMap.zero_comp] at hcomp
  have h2 : HasFDerivAt (fun t => D (u (q, t))) (0 : ℝ →L[ℝ] ℝ) r := by
    have := hd.differentiableAt.hasFDerivAt
    rw [← mfderiv_eq_fderiv] at this
    exact hcomp ▸ this
  have h3 : (4 * -1 / (c * s) : ℝ) = 0 := by simpa using hd.unique h2.hasDerivAt
  simp [hc.ne', hs.ne'] at h3

/-! ### The chart -/

/-- **The chord chart of an arc.** An arc in a collared side with vertical ends over the two
points `±1` of a piece of the surface has a chart of the chord model with a height. -/
theorem exists_chordChart (o : Manifold.Orientation (𝓡 3) M)
    (hu : Bridge.IsSideBicollar A u)
    {σ : EuclideanSpace ℝ (Fin 2) → S} (hσ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ)
    (hσi : Injective σ) {η : ℝ} (hη : 0 < η) {α : ℝ → M} (hα : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ α)
    (hαi : InjOn α (Icc (-1) 1)) (hαd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 3) α t ≠ 0)
    (hends : ∀ t ∈ Ico 0 η,
      α (-1 + t) = u (σ !₂[-1, 0], -t) ∧ α (1 - t) = u (σ !₂[1, 0], -t))
    (hαA : MapsTo α (Ioo (-1) 1) (interior A)) {U : Set M} (hU : IsOpen U)
    (hαU : α '' Icc (-1) 1 ⊆ U)
    (huU : ∀ (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ), |t| < η → u (σ v, t) ∈ U) :
    ∃ (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M) (τ s c : ℝ) (D : M → ℝ),
      0 < τ ∧ τ < 1 / 8 ∧ 0 < s ∧ s ≤ 1 / 4 ∧ 0 < c ∧ 4 * c < η ∧
      chordDomain τ ⊆ g.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target ∧ g '' chordDomain τ ⊆ U ∧
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ D ∧ (∀ x, 0 < D x ↔ x ∈ interior A) ∧
      (∀ x, 0 < D x → D x < 1 / 2 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) D x ≠ 0) ∧
      (∀ p ∈ chordDomain τ, D (g p) = chordHeight s (p 1)) ∧
      (∀ p ∈ chordDomain τ, -1 / 4 ≤ p 1 →
        g p = u (σ !₂[p 0 * capStretch (p 1), p 2], c * (p 1 - s))) ∧
      (fun θ : ℝ => g (planePoint (Complex.exp (θ * Complex.I)))) ''
          Icc (π - Real.arcsin s) (2 * π + Real.arcsin s) = α '' Icc (-1) 1 := by
  classical
  have : Nonempty S := ⟨σ 0⟩
  have hπ := Real.pi_pos
  obtain ⟨c, hc, hcη, hc4, hnarrow⟩ := exists_narrow hu hα.continuous hη
    (fun t ht => (hends t ht).1) (fun t ht => (hends t ht).2) fun t ht => hαA ht
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 1 / 4 := ⟨_, rfl⟩
  have hs : 0 < s := by norm_num [hsdef]
  set a := Real.arcsin s
  have ha : 0 < a := Real.arcsin_pos.2 hs
  have hsa : Real.sin a = s := Real.sin_arcsin (by linarith) (by norm_num [hsdef])
  have ha6 : a < π / 6 := by
    refine (Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩).2 ?_
    rw [Real.sin_pi_div_six]
    norm_num [hsdef]
  obtain ⟨h, hh, hh', hhL, hhR⟩ := exists_archParameter hc hc4 hsdef.le
  have hmono : StrictMonoOn h (Ioo (π / 2) (5 * π / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hh.continuous.continuousOn fun x hx => hh' x (by
      rwa [interior_Ioo] at hx)
  have hI : Icc (π - a) (2 * π + a) ⊆ Ioo (π / 2) (5 * π / 2) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hha : h (π - a) = -1 := by
    rw [hhL _ (by linarith), Real.sin_pi_sub, hsa]; ring
  have hhb : h (2 * π + a) = 1 := by
    rw [hhR _ (by linarith), add_comm, Real.sin_add_two_pi, hsa]; ring
  have himage : h '' Icc (π - a) (2 * π + a) = Icc (-1) 1 := by
    rw [hh.continuous.continuousOn.image_Icc_of_monotoneOn (by linarith)
      (hmono.mono hI).monotoneOn, hha, hhb]
  have hmem : ∀ θ ∈ Icc (π - a) (2 * π + a), h θ ∈ Icc (-1 : ℝ) 1 := fun θ hθ =>
    himage ▸ mem_image_of_mem h hθ
  -- the layer
  set g₀ : E3 → M := u ∘ Prod.map σ id ∘ layerCoord c s
  have hg₀d : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g₀ p := fun p => by
    have h1 := isLocalDiffeomorph_layerCoord hc.ne' s p
    have h2 : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (Prod.map σ id)
        (layerCoord c s p) :=
      (hσ _).prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _)
    exact (h1.comp (K := (𝓡 2).prod 𝓘(ℝ)) (P := S × ℝ) h2).comp (K := 𝓡 3) (P := M)
      (hu.isLocalDiffeomorph _)
  have hg₀i : Injective g₀ := fun p q e => by
    have e1 := hu.injective e
    simp only [comp_apply, layerCoord, Prod.map_apply, id_eq, Prod.mk.injEq] at e1
    have hp1 : p 1 = q 1 := by linarith [mul_left_cancel₀ hc.ne' e1.2]
    have hv := hσi e1.1
    have hp0 := congrArg (fun v : E2 => v 0) hv
    have hp2 := congrArg (fun v : E2 => v 1) hv
    simp [hp1, (capStretch_pos _).ne'] at hp0 hp2
    exact PiLp.ext fun i => by fin_cases i <;> assumption
  have hg₀u : ∀ p, g₀ p = u (σ !₂[p 0 * capStretch (p 1), p 2], c * (p 1 - s)) := fun p => rfl
  have hg₀A : ∀ p, g₀ p ∈ A ↔ p 1 ≤ s := fun p => by
    rw [hg₀u, hu.mem_iff, mul_nonpos_iff_pos_imp_nonpos]
    exact ⟨fun e => by linarith [e.1 hc], fun e => ⟨fun _ => by linarith, fun _ => hc.le⟩⟩
  obtain ⟨e₀, he₀V, he₀, he₀s, he₀s'⟩ :=
    exists_chart_of_injOn isOpen_univ (fun p _ => hg₀d p) hg₀i.injOn
  -- the layer and the arc agree on the two ends
  set e : ℝ → M := g₀ ∘ rimPoint
  have hes : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ e := fun θ =>
    (hg₀d _).contMDiffAt.comp θ (contDiff_rimPoint.contMDiff θ)
  have heper : ∀ θ (k : ℤ), e (θ + k * (2 * π)) = e θ := fun θ k =>
    congrArg g₀ (rimPoint_add_int θ k)
  have hagree : ∀ θ ∈ Icc (π - a) (2 * π + a), -1 / 2 ≤ Real.sin θ → e θ = α (h θ) := by
    intro θ hθ hsin
    have hv : rimPoint θ 0 = Real.cos θ ∧ rimPoint θ 1 = Real.sin θ ∧ rimPoint θ 2 = 0 := by
      rw [rimPoint_eq]; simp
    show g₀ (rimPoint θ) = _
    rw [hg₀u, hv.1, hv.2.1, hv.2.2]
    have hside : θ ≤ 7 * π / 6 ∨ 11 * π / 6 ≤ θ := by
      by_contra! hm
      have h1 : Real.cos (π / 3) < Real.cos |θ - 3 * π / 2| :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [Real.cos_abs, Real.cos_pi_div_three,
        show θ - 3 * π / 2 = (θ - π / 2) - π by ring, Real.cos_sub_pi,
        Real.cos_sub_pi_div_two] at h1
      linarith
    rcases hside with hl | hr
    · have hsin' : Real.sin θ ≤ s := by
        rw [← hsa, ← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
          (by linarith [hθ.1])
      rw [cos_mul_capStretch_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le
          (by linarith [hθ.1]) (by linarith)) (abs_le.2 ⟨by linarith, by linarith⟩),
        hhL θ hl, (hends (c * (s - Real.sin θ)) ⟨mul_nonneg hc.le (by linarith),
          by nlinarith⟩).1, show c * (Real.sin θ - s) = -(c * (s - Real.sin θ)) by ring]
    · have hsin' : Real.sin θ ≤ s := by
        rw [← hsa, ← Real.sin_sub_two_pi θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
          (by linarith [hθ.2])
      rw [cos_mul_capStretch_of_nonneg (by
          rw [← Real.cos_sub_two_pi]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hθ.2]⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩),
        hhR θ hr, (hends (c * (s - Real.sin θ)) ⟨mul_nonneg hc.le (by linarith),
          by nlinarith⟩).2, show c * (Real.sin θ - s) = -(c * (s - Real.sin θ)) by ring]
  -- the closed curve
  set rep : ℝ → ℝ := toIcoMod Real.two_pi_pos π
  set γ : ℝ → M := fun θ => if -1 / 2 ≤ Real.sin θ then e θ else α (h (rep θ))
  have hγper : Periodic γ (2 * π) := fun θ => by
    have h1 : e (θ + 2 * π) = e θ := by simpa using heper θ 1
    simp only [γ, rep, Real.sin_add_two_pi, h1, toIcoMod_add_right]
  have hrep : ∀ θ, ∃ k : ℤ, rep θ = θ - k * (2 * π) ∧ rep θ ∈ Ico π (π + 2 * π) := fun θ =>
    ⟨toIcoDiv Real.two_pi_pos π θ, by
      rw [← zsmul_eq_mul]; exact (self_sub_toIcoDiv_zsmul Real.two_pi_pos π θ).symm,
      toIcoMod_mem_Ico _ _ _⟩
  have hlow : ∀ θ, Real.sin θ < 0 → rep θ ∈ Ioo π (2 * π) := fun θ hθ => by
    obtain ⟨k, hk, hk'⟩ := hrep θ
    have hsin : Real.sin (rep θ) < 0 := by rw [hk, Real.sin_sub_int_mul_two_pi]; exact hθ
    refine ⟨hk'.1.lt_of_ne fun e' => ?_, not_le.1 fun e' => ?_⟩
    · rw [← e', Real.sin_pi] at hsin
      exact lt_irrefl 0 hsin
    · rw [← Real.sin_sub_two_pi] at hsin
      exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hk'.2]))
        (not_le.2 hsin)
  have hγarc : ∀ θ ∈ Icc (π - a) (2 * π + a), γ θ = α (h θ) := fun θ hθ => by
    by_cases hsin : -1 / 2 ≤ Real.sin θ
    · exact (if_pos hsin).trans (hagree θ hθ hsin)
    · refine (if_neg hsin).trans (congrArg (α ∘ h) ?_)
      refine (toIcoMod_eq_self Real.two_pi_pos).2 ⟨not_lt.1 fun hlt => hsin ?_, ?_⟩
      · linarith [Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ by linarith [hθ.1]) hlt.le]
      · linarith [hθ.2]
  have hγhigh : ∀ θ, -1 / 2 < Real.sin θ → γ =ᶠ[𝓝 θ] e := fun θ hθ => by
    filter_upwards [(isOpen_lt continuous_const Real.continuous_sin).mem_nhds hθ] with x hx
    exact if_pos (le_of_lt hx)
  have hγlow : ∀ θ, Real.sin θ ≤ -1 / 2 → ∃ k : ℤ, θ - k * (2 * π) ∈ Ioo π (2 * π) ∧
      γ =ᶠ[𝓝 θ] α ∘ fun x => h (x - k * (2 * π)) := fun θ hθ => by
    obtain ⟨k, hk, -⟩ := hrep θ
    have hm : θ - k * (2 * π) ∈ Ioo π (2 * π) := hk ▸ hlow θ (by linarith)
    refine ⟨k, hm, ?_⟩
    filter_upwards [(isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds hm]
      with x hx
    have hx' : x - k * (2 * π) ∈ Ioo π (2 * π) := hx
    obtain ⟨hx1, hx2⟩ := hx'
    rw [comp_apply, ← hγarc _ ⟨by linarith, by linarith⟩]
    simpa using (hγper.sub_int_mul_eq (x := x) k).symm
  have hγs : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ := fun θ => by
    rcases lt_or_ge (-1 / 2) (Real.sin θ) with hθ | hθ
    · exact (hes θ).congr_of_eventuallyEq (hγhigh θ hθ)
    · obtain ⟨k, -, he⟩ := hγlow θ hθ
      exact (hα.comp (hh.comp (contDiff_id.sub contDiff_const)).contMDiff θ).congr_of_eventuallyEq
        he
  have hγd : ∀ θ, mfderiv 𝓘(ℝ) (𝓡 3) γ θ ≠ 0 := fun θ => by
    rcases lt_or_ge (-1 / 2) (Real.sin θ) with hθ | hθ
    · rw [(hγhigh θ hθ).mfderiv_eq]
      refine mfderiv_comp_ne_zero (hg₀d _)
        ((contDiff_rimPoint.differentiable (by simp)) θ).hasDerivAt fun h0 => ?_
      have hd : ∀ i, HasDerivAt (fun x => rimPoint x i) 0 θ := fun i => by
        have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt θ
          ((contDiff_rimPoint.differentiable (by simp)) θ).hasDerivAt
        rw [h0, map_zero] at this
        exact this
      have h1 : -Real.sin θ = 0 := (Real.hasDerivAt_cos θ).unique (by
        simpa [rimPoint_eq] using hd 0)
      have h2 : Real.cos θ = 0 := (Real.hasDerivAt_sin θ).unique (by
        simpa [rimPoint_eq] using hd 1)
      nlinarith [Real.sin_sq_add_cos_sq θ]
    · obtain ⟨k, hm, he⟩ := hγlow θ hθ
      rw [he.mfderiv_eq]
      have hd : HasDerivAt (fun x => h (x - k * (2 * π))) (deriv h (θ - k * (2 * π))) θ :=
        ((hh.differentiable (by simp)) _).hasDerivAt.comp_sub_const θ _
      exact mfderiv_reparam_ne_zero (hα.mdifferentiableAt (by simp))
        (hαd _ (hmem _ ⟨by linarith [hm.1], by linarith [hm.2]⟩)) hd
        (hh' _ ⟨by linarith [hm.1], by linarith [hm.2]⟩).ne'
  have hαA' : ∀ t ∈ Icc (-1 : ℝ) 1, α t ∈ A := fun t ht => by
    rcases ht.1.eq_or_lt with h1 | h1
    · have := (hends 0 ⟨le_rfl, hη⟩).1
      rw [add_zero, neg_zero, h1] at this
      rw [this, hu.mem_iff]
    rcases ht.2.eq_or_lt with h2 | h2
    · have := (hends 0 ⟨le_rfl, hη⟩).2
      rw [sub_zero, neg_zero, ← h2] at this
      rw [this, hu.mem_iff]
    · exact interior_subset (hαA ⟨h1, h2⟩)
  -- every parameter of the closed curve is on the arc or in the layer above the chord
  have hcases : ∀ θ, (s < Real.sin θ ∧ γ θ = g₀ (rimPoint θ)) ∨
      ∃ (k : ℤ), θ - k * (2 * π) ∈ Icc (π - a) (2 * π + a) ∧ γ θ = α (h (θ - k * (2 * π))) := by
    intro θ
    by_cases hθ : s < Real.sin θ
    · exact Or.inl ⟨hθ, if_pos (by linarith)⟩
    right
    obtain ⟨k, hk, hk'⟩ := hrep θ
    have hsin : Real.sin (rep θ) ≤ s := by
      rw [hk, Real.sin_sub_int_mul_two_pi]; exact not_lt.1 hθ
    have key : ∀ j : ℤ, θ - j * (2 * π) ∈ Icc (π - a) (2 * π + a) →
        γ θ = α (h (θ - j * (2 * π))) := fun j hj => by
      rw [← hγarc _ hj]
      simpa using (hγper.sub_int_mul_eq (x := θ) j).symm
    rcases le_or_gt (rep θ) (2 * π + a) with hle | hle
    · exact ⟨k, by rw [← hk]; exact ⟨by linarith [hk'.1], hle⟩,
        key k (by rw [← hk]; exact ⟨by linarith [hk'.1], hle⟩)⟩
    · rcases lt_or_ge (rep θ - 2 * π) (π - a) with hle' | hle'
      · exfalso
        have hpos : s < Real.sin (rep θ - 2 * π) := by
          rcases le_total (rep θ - 2 * π) (π / 2) with hh2 | hh2
          · rw [← hsa]
            exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hh2 (by linarith)
          · rw [← hsa, ← Real.sin_pi_sub (rep θ - 2 * π)]
            exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        rw [Real.sin_sub_two_pi] at hpos
        linarith
      · have hj : θ - ((k + 1 : ℤ) : ℝ) * (2 * π) ∈ Icc (π - a) (2 * π + a) := by
          push_cast
          exact ⟨by linarith, by linarith [hk'.2]⟩
        exact ⟨k + 1, hj, key _ hj⟩
  have hγi : InjOn γ (Ico 0 (2 * π)) := fun θ hθ θ' hθ' hee => by
    suffices hr : rimPoint θ = rimPoint θ' by
      obtain ⟨k, hk⟩ := exists_int_of_rimPoint_eq hr
      have h1 : (-1 : ℝ) < k := by nlinarith [hθ.1, hθ'.2]
      have h2 : (k : ℝ) < 1 := by nlinarith [hθ.2, hθ'.1]
      have : k = 0 := Int.abs_lt_one_iff.1 (abs_lt.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
      simpa [this] using hk
    have hout : ∀ {x}, s < Real.sin x → g₀ (rimPoint x) ∉ A := fun {x} hx hA => by
      rw [hg₀A, rimPoint_eq] at hA
      simp at hA
      linarith
    rcases hcases θ with ⟨h1, e1⟩ | ⟨k, h1, e1⟩ <;>
      rcases hcases θ' with ⟨h2, e2⟩ | ⟨k', h2, e2⟩ <;> rw [e1, e2] at hee
    · exact hg₀i hee
    · exact absurd (hee ▸ hαA' _ (hmem _ h2)) (hout h1)
    · exact absurd (hee ▸ hαA' _ (hmem _ h1)) (hout h2)
    · have := (hmono.injOn.mono hI) h1 h2 (hαi (hmem _ h1) (hmem _ h2) hee)
      rw [show θ = θ' + (k - k' : ℤ) * (2 * π) by push_cast; linarith, rimPoint_add_int]
  -- the tube and the union
  obtain ⟨gT, τ₀, hτ₀, hτ₀1, hgTs, hgT, hgT', hgTγ, hgT0⟩ := exists_tube_extending o hγs hγper
    hγi hγd (g₀ := e₀) he₀s he₀s' fun t ht => ⟨he₀V ▸ mem_univ _, by
      rw [he₀]; exact (if_pos ht).symm⟩
  rw [he₀] at hgT0
  set G : E3 → M := fun p => if -1 / 8 < p 1 then g₀ p else gT p
  set W : Set E3 := {p | ‖tubeVec p‖ < τ₀} ∪ {p | -1 / 8 < p 1}
  have hp1o : IsOpen {p : E3 | -1 / 8 < p 1} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have hTo : IsOpen {p : E3 | ‖tubeVec p‖ < τ₀} :=
    isOpen_lt continuous_tubeVec.norm continuous_const
  have hGtube : ∀ p, ‖tubeVec p‖ < τ₀ → G p = gT p := fun p hp => by
    by_cases hp1 : -1 / 8 < p 1
    · exact (if_pos hp1).trans (hgT0 p hp (by linarith)).symm
    · exact if_neg hp1
  have hGd : ∀ p ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G p := fun p hp => by
    by_cases hp1 : -1 / 8 < p 1
    · refine (hg₀d p).congr_of_eventuallyEq ?_
      filter_upwards [hp1o.mem_nhds hp1] with x hx using if_pos hx
    · have hpT : ‖tubeVec p‖ < τ₀ := hp.resolve_right hp1
      have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ gT p :=
        ⟨⟨gT.toPartialEquiv, gT.open_source, gT.open_target, hgT, hgT'⟩, hgTs p hpT,
          fun _ _ => rfl⟩
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hTo.mem_nhds hpT] with x hx using hGtube x hx
  have hGrim : ∀ θ, G (rimPoint θ) = γ θ := fun θ => by
    rw [hGtube _ (by rw [norm_tubeVec_rimPoint]; exact hτ₀)]
    exact hgTγ θ
  set K : Set E3 := chordCore
  have hK : IsCompact K := isCompact_chordCore
  have hKcases : ∀ p ∈ K, (0 ≤ p 1 ∧ p 1 ≤ 2) ∨
      ∃ θ ∈ Ioo π (2 * π), p = rimPoint θ := by
    rintro p (⟨θ, hθ, rfl⟩ | ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩)
    · rcases lt_or_ge (Real.sin θ) 0 with hsn | hsn
      · right
        obtain ⟨k, hk, -⟩ := hrep θ
        refine ⟨rep θ, hlow θ hsn, ?_⟩
        rw [hk, show θ - k * (2 * π) = θ + (-k : ℤ) * (2 * π) by push_cast; ring,
          rimPoint_add_int]
      · left
        rw [rimPoint_eq]
        simp
        exact ⟨hsn, by linarith [Real.sin_le_one θ]⟩
    · left
      simpa using hy
  have hKW : K ⊆ W := fun p hp => by
    rcases hKcases p hp with ⟨h1, -⟩ | ⟨θ, -, rfl⟩
    · exact Or.inr (by rw [mem_ofPred_eq]; linarith)
    · exact Or.inl (by rw [mem_ofPred_eq, norm_tubeVec_rimPoint]; exact hτ₀)
  have hdeep : ∀ θ ∈ Ioo π (2 * π), G (rimPoint θ) = α (h θ) ∧ h θ ∈ Icc (-1 : ℝ) 1 ∧
      c * s < h θ + 1 ∧ c * s < 1 - h θ := fun θ hθ => by
    have hm : θ ∈ Icc (π - a) (2 * π + a) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    refine ⟨(hGrim θ).trans (hγarc θ hm), hmem θ hm, ?_, ?_⟩
    · have := hmono ⟨by linarith, by linarith⟩ (hI hm) hθ.1
      rw [hhL π (by linarith), Real.sin_pi] at this
      linarith
    · have := hmono (hI hm) ⟨by linarith, by linarith⟩ hθ.2
      rw [hhR (2 * π) (by linarith), Real.sin_two_pi] at this
      linarith
  have hbound : ∀ p : E3, -1 / 8 < p 1 → p 1 ≤ 2 → |c * (p 1 - s)| ≤ 2 * c := fun p h1 h2 => by
    rw [abs_mul, abs_of_pos hc, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hc.le
  have hGi : InjOn G K := fun p hp q hq hpq => by
    have hmix : ∀ x : E3, 0 ≤ x 1 → x 1 ≤ 2 → ∀ θ ∈ Ioo π (2 * π),
        G x ≠ G (rimPoint θ) := fun x h1 h2 θ hθ he' => by
      obtain ⟨e1, hm, d1, d2⟩ := hdeep θ hθ
      rw [e1, show G x = g₀ x from if_pos (by linarith), hg₀u] at he'
      rcases hnarrow _ hm _ _ (hbound x (by linarith) h2) he'.symm with e' | e' <;>
        nlinarith [mul_nonneg hc.le h1]
    rcases hKcases p hp with ⟨a1, a2⟩ | ⟨θ, hθ, rfl⟩ <;>
      rcases hKcases q hq with ⟨b1, b2⟩ | ⟨θ', hθ', rfl⟩
    · rw [show G p = g₀ p from if_pos (by linarith),
        show G q = g₀ q from if_pos (by linarith)] at hpq
      exact hg₀i hpq
    · exact absurd hpq (hmix p a1 a2 θ' hθ')
    · exact absurd hpq.symm (hmix q b1 b2 θ hθ)
    · obtain ⟨e1, m1, -⟩ := hdeep θ hθ
      obtain ⟨e2, m2, -⟩ := hdeep θ' hθ'
      rw [e1, e2] at hpq
      rw [(hmono.injOn.mono (Ioo_subset_Ioo (by linarith) (by linarith))) hθ hθ'
        (hαi m1 m2 hpq)]
  obtain ⟨T, hT, hKT, hTi⟩ := hGi.exists_isOpen_superset hK
    (fun p hp => (hGd p (hKW hp)).contMDiffAt.continuousAt) fun p hp => by
      obtain ⟨Φ, hΦ, heq⟩ := hGd p (hKW hp)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun x hx y hy e' =>
        Φ.toPartialEquiv.injOn hx hy (by rwa [← heq hx, ← heq hy])⟩
  obtain ⟨D, hDs, hDA, hDu, hD1⟩ := exists_sideHeight hu hc hs hsdef.le
  set O : Set M := interior A \ u '' (univ ×ˢ Icc (-(c * s) / 2) 0)
  have hO : IsOpen O := isOpen_interior.sdiff
    ((isCompact_univ.prod isCompact_Icc).image hu.isOpenEmbedding.continuous).isClosed
  have hWo : IsOpen W := hTo.union hp1o
  have hGc : ContinuousOn G W := fun p hp => (hGd p hp).contMDiffAt.continuousAt.continuousWithinAt
  set V : Set E3 := T ∩ (W ∩ G ⁻¹' U) ∩ ({p | -1 / 8 < p 1} ∪ W ∩ G ⁻¹' O)
  have hV : IsOpen V := (hT.inter (hGc.isOpen_inter_preimage hWo hU)).inter
    (hp1o.union (hGc.isOpen_inter_preimage hWo hO))
  have hKV : K ⊆ V := fun p hp => by
    refine ⟨⟨hKT hp, hKW hp, ?_⟩, ?_⟩
    · rcases hKcases p hp with ⟨h1, h2⟩ | ⟨θ, hθ, rfl⟩
      · show G p ∈ U
        rw [show G p = g₀ p from if_pos (by linarith), hg₀u]
        exact huU _ _ ((hbound p (by linarith) h2).trans_lt (by linarith))
      · show G (rimPoint θ) ∈ U
        obtain ⟨e1, m1, -⟩ := hdeep θ hθ
        rw [e1]
        exact hαU (mem_image_of_mem α m1)
    · rcases hKcases p hp with ⟨h1, -⟩ | ⟨θ, hθ, rfl⟩
      · exact Or.inl (by rw [mem_ofPred_eq]; linarith)
      · refine Or.inr ⟨hKW hp, ?_⟩
        obtain ⟨e1, m1, d1, d2⟩ := hdeep θ hθ
        have hcs : 0 < c * s := mul_pos hc hs
        show G (rimPoint θ) ∈ O
        rw [e1]
        refine ⟨hαA ⟨by linarith, by linarith⟩, fun hband => ?_⟩
        obtain ⟨⟨q, r⟩, ⟨-, hr⟩, he'⟩ := hband
        rcases hnarrow _ m1 q r (abs_le.2 ⟨by nlinarith [hr.1], by linarith [hr.2]⟩) he'.symm
          with e' | e' <;> nlinarith [hr.1]
  obtain ⟨τ, hτ, hτ16, hττ₀, hdom⟩ := exists_chordDomain_subset hV hKV hτ₀
  obtain ⟨g, hgV, hgG, hgs, hgs'⟩ := exists_chart_of_injOn hV
    (fun p hp => hGd p hp.1.2.1) (hTi.mono fun p hp => hp.1.1)
  have hτs : ∀ p ∈ chordDomain τ, p 1 ≤ 2 := fun p hp => by
    rcases hp with hp | ⟨-, hp1, -⟩
    · have h1 := (Complex.abs_re_le_norm (tubeVec p)).trans_lt hp
      have h1' : |1 - √(p 0 ^ 2 + p 1 ^ 2)| < τ := h1
      have h2 : |p 1| ≤ √(p 0 ^ 2 + p 1 ^ 2) := Real.abs_le_sqrt (by nlinarith)
      linarith [(abs_lt.1 h1').1, le_abs_self (p 1)]
    · exact hp1.2.le
  refine ⟨g, τ, s, c, D, hτ, hτ16.trans_lt (by norm_num), hs, hsdef.le, hc, hcη,
    hgV ▸ hdom, hgs, hgs', ?_, hDs, hDA, fun x hx0 hx1 => ?_, fun p hp => ?_,
    fun p hp hp1 => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hgG]
    exact (hdom hp).1.2.2
  · exact mfderiv_sideHeight_ne_zero hu hc hs hsdef.le hDs hDA hDu hD1 hx0 hx1
  · rw [hgG]
    by_cases h1 : -1 / 8 < p 1
    · rw [show G p = g₀ p from if_pos h1, hg₀u, hDu _ _ (hbound p h1 (hτs p hp)), chordHeight]
      congr 1
      field_simp
      ring
    · have hO' : G p ∈ O := ((hdom hp).2.resolve_left h1).2
      rw [hD1 _ hO'.1 hO'.2, chordHeight_eq_one hs (by linarith [not_lt.1 h1])]
  · rw [hgG, ← hg₀u]
    by_cases h1 : -1 / 8 < p 1
    · exact if_pos h1
    · have hT' : ‖tubeVec p‖ < τ₀ := by
        rcases hp with hp | ⟨-, hb, -⟩
        · exact lt_of_lt_of_le hp hττ₀
        · linarith [hb.1, not_lt.1 h1]
      rw [hGtube p hT']
      exact hgT0 p hT' hp1
  · rw [← himage, image_image]
    refine image_congr fun θ hθ => ?_
    rw [hgG]
    exact (hGrim θ).trans (hγarc θ hθ)

end FloerAnalysis.MOV

end
