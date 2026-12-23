/-
A chart along a returning arc of a surface.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.Surface.ArcPlane
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SegmentChart
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlaneDiffeomorph
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The chart along a returning arc

A topological arc of a surface with its ends on a smooth curve and its interior off the curve has
a plane round it. There it can be traded for a straight segment: a chart onto the plane in which
the curve is two parallel lines and the segment between them has the ends of the arc and is
homotopic to it.

## Main results

* `Canon.exists_arcChart`
-/

noncomputable section

open Set Filter Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Canon

open Floer.Heegaard
open Floer.Heegaard.Examples (E2)

/-- The open square about the origin. -/
private theorem square_facts {ε : ℝ} (hε : 0 < ε) :
    IsOpen {w : E2 | |w 0| < ε ∧ |w 1| < ε} ∧ Convex ℝ {w : E2 | |w 0| < ε ∧ |w 1| < ε} ∧
      {w : E2 | |w 0| < ε ∧ |w 1| < ε} ∈ 𝓝 0 := by
  have ho : IsOpen {w : E2 | |w 0| < ε ∧ |w 1| < ε} :=
    (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  refine ⟨ho, ?_, ho.mem_nhds ⟨by simpa using hε, by simpa using hε⟩⟩
  have hl : ∀ i : Fin 2, Convex ℝ {w : E2 | |w i| < ε} := fun i => by
    simp only [abs_lt]
    exact (convex_Ioo (-ε) ε).linear_preimage
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).toLinearMap
  exact (hl 0).inter (hl 1)

/-- A chart with the curve as its axis gives positive squares on either side of it. -/
private theorem exists_square {e : OpenPartialHomeomorph E2 E2}
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target) {p : E2}
    (hp : p ∈ e.source) (hp1 : e p 1 = 0) {s : ℝ} (hs : s = 1 ∨ s = -1) {W : Set E2}
    (hW : W ∈ 𝓝 p) :
    ∃ (ε : ℝ) (c : OpenPartialHomeomorph E2 E2), 0 < ε ∧
      IsPositiveChart (standardOrientation 2) c ∧ c.target = {w | |w 0| < ε ∧ |w 1| < ε} ∧
      p ∈ c.source ∧ c p = 0 ∧ c.source ⊆ e.source ∩ W ∧ ∀ z ∈ c.source, c z 1 = s * e z 1 := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let d : E2 → ℝ := fun z => (fderiv ℝ e z).det
  have hd0 : ∀ z ∈ e.source, d z ≠ 0 := fun z hz h0 => by
    have h1 := (((he'.differentiableOn (by simp)) _ (e.map_source hz)).differentiableAt
      (e.open_target.mem_nhds (e.map_source hz))).hasFDerivAt.comp z
      (((he.differentiableOn (by simp)) z hz).differentiableAt
        (e.open_source.mem_nhds hz)).hasFDerivAt
    have h2 : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ E2) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq
        (eventually_of_mem (e.open_source.mem_nhds hz) fun y hy => e.left_inv hy)
    have h3 := congrArg ContinuousLinearMap.det (h1.unique h2)
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at h3
    simp only [d, ContinuousLinearMap.det] at h0
    rw [h0, mul_zero] at h3
    exact zero_ne_one h3
  have hdc : ContinuousAt d p :=
    (ContinuousLinearMap.continuous_det.continuousAt).comp
      ((he.continuousOn_fderiv_of_isOpen e.open_source (by simp)).continuousAt
        (e.open_source.mem_nhds hp))
  obtain ⟨τ, hτ, hτd⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * s * d p := by
    have : s * d p ≠ 0 := mul_ne_zero (by rintro rfl; simp at hs2) (hd0 p hp)
    rcases this.lt_or_gt with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  let D : E2 →L[ℝ] E2 := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight
      (EuclideanSpace.single 0 τ) +
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (EuclideanSpace.single 1 s)
  have hDa : ∀ w, D w = !₂[τ * w 0, s * w 1] := fun w => by
    ext i
    fin_cases i <;> simp [D, mul_comm]
  have hDd : D.det = τ * s := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hDa]
  have hDD : ∀ w, D (D w) = w := fun w => by
    ext i
    fin_cases i <;> simp [hDa, ← mul_assoc, hτ2, hs2]
  let A : OpenPartialHomeomorph E2 E2 := Homeomorph.toOpenPartialHomeomorph
    { toFun := fun w => D (w - e p)
      invFun := fun w => D w + e p
      left_inv := fun w => by simp [hDD]
      right_inv := fun w => by simp [hDD]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  set f := e ≫ₕ A with hf
  have hfp : p ∈ f.source := ⟨hp, trivial⟩
  have hfp0 : f p = 0 := by show D (e p - e p) = 0; simp
  have hev : ∀ᶠ z in 𝓝 p, 0 < τ * s * d z :=
    (continuousAt_const.mul hdc).eventually (eventually_gt_nhds hτd)
  obtain ⟨V, hVW, hV, hpV⟩ := _root_.mem_nhds_iff.1 (inter_mem hW hev)
  have hT : f.target ∩ f.symm ⁻¹' V ∈ 𝓝 0 := by
    refine (f.isOpen_inter_preimage_symm hV).mem_nhds ⟨hfp0 ▸ f.map_source hfp, ?_⟩
    rw [← hfp0, mem_preimage, f.left_inv hfp]
    exact hpV
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hT
  have hsq : {w : E2 | |w 0| < r / 2 ∧ |w 1| < r / 2} ⊆ ball 0 r := fun w ⟨h0, h1⟩ => by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' hr,
      Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]
  obtain ⟨hTo, -, hT0⟩ := square_facts (ε := r / 2) (half_pos hr)
  set T : Set E2 := {w | |w 0| < r / 2 ∧ |w 1| < r / 2}
  let c := (f.symm.restrOpen T hTo).symm
  have hct : c.target = T :=
    inter_eq_right.2 fun w hw => (hball (hsq hw)).1
  have hcs : c.source ⊆ f.source ∩ V := fun z hz => by
    have hzT : c z ∈ T := hct.le (c.map_source hz)
    rw [← c.left_inv hz]
    exact ⟨f.map_target (hball (hsq hzT)).1, (hball (hsq hzT)).2⟩
  have hA : ContDiff ℝ ∞ fun w => D (w - e p) := by fun_prop
  have hA' : ContDiff ℝ ∞ fun w => D w + e p := by fun_prop
  refine ⟨r / 2, c, half_pos hr, isPositiveChart_of_det_pos ?_ ?_ ?_, hct,
    ⟨hfp, ?_⟩, hfp0, fun z hz => ⟨(hcs hz).1.1, (hVW (hcs hz).2).1⟩, fun z _ => ?_⟩
  · exact hA.comp_contDiffOn (he.mono fun z hz => (hcs hz).1.1)
  · exact he'.comp hA'.contDiffOn fun w hw => ((hball (hsq (hct.le hw))).1.2 :)
  · intro z hz
    have hez : z ∈ e.source := (hcs hz).1.1
    have h := (D.hasFDerivAt.comp (e z) ((hasFDerivAt_id (e z)).sub_const (e p))).comp z
      (((he.differentiableOn (by simp)) z hez).differentiableAt
        (e.open_source.mem_nhds hez)).hasFDerivAt
    have hpos : (0 : ℝ) < τ * s * d z := (hVW (hcs hz).2).2
    show 0 < (fderiv ℝ ((fun w => D (w - e p)) ∘ e) z).det
    erw [h.fderiv]
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id,
      mul_one]
    rw [show LinearMap.det (D : E2 →ₗ[ℝ] E2) = τ * s from hDd]
    exact hpos
  · show f p ∈ T
    rw [hfp0]
    exact mem_of_mem_nhds hT0
  · show D (e z - e p) 1 = _
    simp [hDa, hp1]

/-- Next to an end, an arc stays on one side of the curve. -/
private theorem exists_sign {R : Set E2} {e : OpenPartialHomeomorph E2 E2}
    (hR : ∀ z ∈ e.source, z ∈ R ↔ e z 1 = 0) {a : E2} (ha : a ∈ e.source) {γ : ℝ → E2}
    (hγ : Continuous γ) {l : Filter ℝ} (hl : Tendsto γ l (𝓝 a))
    (hlI : ∀ S ∈ l, ∃ J ∈ l, J ⊆ S ∧ IsPreconnected J) (hfree : ∀ᶠ t in l, γ t ∉ R) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ t in l, γ t ∈ e.source ∧ 0 < s * e (γ t) 1 := by
  obtain ⟨J, hJ, hJS, hJc⟩ := hlI _ ((hl.eventually (e.open_source.mem_nhds ha)).and hfree)
  have hc : ContinuousOn (fun t => e (γ t) 1) J := (PiLp.continuous_apply 2 _ 1).comp_continuousOn
    (e.continuousOn.comp hγ.continuousOn fun t ht => (hJS ht).1)
  have hne : ∀ t ∈ J, e (γ t) 1 ≠ 0 := fun t ht h => (hJS ht).2 ((hR _ (hJS ht).1).2 h)
  by_cases hpos : ∃ t ∈ J, 0 < e (γ t) 1
  · obtain ⟨t₀, ht₀, h₀⟩ := hpos
    refine ⟨1, .inl rfl, eventually_of_mem hJ fun t ht => ⟨(hJS ht).1, ?_⟩⟩
    by_contra! hle
    obtain ⟨z, hz, hz0⟩ := hJc.intermediate_value ht ht₀ hc ⟨by linarith, h₀.le⟩
    exact hne z hz hz0
  · push Not at hpos
    exact ⟨-1, .inr rfl, eventually_of_mem hJ fun t ht =>
      ⟨(hJS ht).1, by linarith [lt_of_le_of_ne (hpos t ht) (hne t ht)]⟩⟩

/-- The upper half of a square next to the end of an arc lies in the region of the arc. -/
private theorem upper_subset {R U : Set E2} (hU : ∀ P : Set E2, IsPreconnected P → P ⊆ Rᶜ →
      (P ∩ U).Nonempty → P ⊆ U) {ε : ℝ} (hε : 0 < ε) {c : OpenPartialHomeomorph E2 E2}
    (hct : c.target = {w | |w 0| < ε ∧ |w 1| < ε})
    (hR : ∀ z ∈ c.source, z ∈ R ↔ c z 1 = 0) {y : E2} (hy : y ∈ c.source) (hy1 : 0 < c y 1)
    (hyU : y ∈ U) : ∀ z ∈ c.source, 0 < c z 1 → z ∈ U := by
  intro z hz hz1
  let P : Set E2 := {w | |w 0| < ε ∧ |w 1| < ε} ∩ {w | 0 < w 1}
  have hPt : P ⊆ c.target := fun w hw => hct.ge hw.1
  have hP : IsPreconnected (c.symm '' P) :=
    (((square_facts hε).2.1.inter ((convex_Ioi (0 : ℝ)).linear_preimage
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap)).isPreconnected).image _
      (c.continuousOn_symm.mono hPt)
  refine hU _ hP ?_ ⟨y, ⟨c y, ⟨hct.le (c.map_source hy), hy1⟩, c.left_inv hy⟩, hyU⟩
    ⟨c z, ⟨hct.le (c.map_source hz), hz1⟩, c.left_inv hz⟩
  rintro _ ⟨w, hw, rfl⟩ h
  have := (hR _ (c.map_target (hPt hw))).1 h
  rw [c.right_inv (hPt hw)] at this
  exact hw.2.ne' this

private theorem exists_preconnected_nhdsGT {S : Set ℝ} (hS : S ∈ 𝓝[>] (0 : ℝ)) :
    ∃ J ∈ 𝓝[>] (0 : ℝ), J ⊆ S ∧ IsPreconnected J := by
  obtain ⟨u, hu, huS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
  exact ⟨_, Ioo_mem_nhdsGT hu, huS, isPreconnected_Ioo⟩

private theorem exists_preconnected_nhdsLT {S : Set ℝ} (hS : S ∈ 𝓝[<] (1 : ℝ)) :
    ∃ J ∈ 𝓝[<] (1 : ℝ), J ⊆ S ∧ IsPreconnected J := by
  obtain ⟨u, hu, huS⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hS
  exact ⟨_, Ioo_mem_nhdsLT hu, huS, isPreconnected_Ioo⟩

/-- A diffeomorphism supported in a square chart moves a point of its axis to another and keeps
the height in the chart. -/
private theorem exists_axisSlide {ε : ℝ} (hε : 0 < ε) {c : OpenPartialHomeomorph E2 E2}
    (hc : ContDiffOn ℝ ∞ c c.source) (hc' : ContDiffOn ℝ ∞ c.symm c.target)
    (hct : c.target = {w | |w 0| < ε ∧ |w 1| < ε}) {x x' : ℝ} (hx : |x| < ε) (hx' : |x'| < ε) :
    ∃ Φ : E2 ≃ₜ E2, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧ (∀ z ∉ c.source, Φ z = z) ∧
      (∀ z ∈ c.source, Φ z ∈ c.source ∧ c (Φ z) 1 = c z 1) ∧
      Φ (c.symm !₂[x, 0]) = c.symm !₂[x', 0] := by
  obtain ⟨θ, hθ, hθx⟩ := Manifold.exists_isSupportedFamily_apply_eq (E := ℝ) isOpen_Ioo
    (convex_Ioo (-ε) ε).isPreconnected (abs_lt.1 hx) (abs_lt.1 hx')
  obtain ⟨θ', hθ', hinv⟩ := hθ.exists_inverse
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let P : (ℝ → ℝ → ℝ) → ℝ → E2 → E2 := fun f t v => !₂[f (b (v 1) * t) (v 0), v 1]
  have hP : ∀ f : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ (uncurry (P f)) := by
    intro f hf
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact hf.comp (f := fun q : ℝ × E2 => (b (q.2 1) * q.1, q.2 0))
        (((b.contDiff.comp ((contDiff_piLp_apply 2 (i := (1 : Fin 2))).comp contDiff_snd)).mul
          contDiff_fst).prodMk ((contDiff_piLp_apply 2 (i := (0 : Fin 2))).comp contDiff_snd))
    · exact ((contDiff_piLp_apply 2 (i := (1 : Fin 2))).comp contDiff_snd :
        ContDiff ℝ ∞ fun q : ℝ × E2 => q.2 1)
  obtain ⟨hθs, hθ0, -, C, hC, hCI, hCfix⟩ := id hθ
  let B : Set E2 := {v | v 0 ∈ C ∧ |v 1| ≤ ε / 2}
  have hB : IsCompact B := by
    have : IsCompact ((fun q : ℝ × ℝ => (!₂[q.1, q.2] : E2)) '' C ×ˢ Icc (-(ε / 2)) (ε / 2)) :=
      (hC.prod isCompact_Icc).image (by fun_prop)
    convert this using 1
    ext v
    constructor
    · exact fun hv => ⟨(v 0, v 1), ⟨hv.1, abs_le.1 hv.2⟩, by ext i; fin_cases i <;> simp⟩
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      exact ⟨by simpa using hq, by simpa using abs_le.2 hq'⟩
  have hfam : Manifold.IsSupportedFamily c.target (P θ) := by
    refine ⟨hP θ hθs, fun v => ?_, ⟨P θ', hP θ' hθ'.1, fun t v => ?_⟩, B, hB, fun v hv => ?_,
      fun t v hv => ?_⟩
    · ext i; fin_cases i <;> simp [P, hθ0]
    · constructor <;> ext i <;> fin_cases i <;> simp [P, (hinv _ _).1, (hinv _ _).2]
    · rw [hct]
      exact ⟨abs_lt.2 (hCI hv.1), hv.2.trans_lt (by linarith)⟩
    · ext i
      fin_cases i
      · show θ (b (v 1) * t) (v 0) = v 0
        rcases not_and_or.1 hv with h | h
        · exact hCfix _ _ h
        · rw [b.zero_of_le_dist (by simpa using (not_le.1 h).le), zero_mul, hθ0]
      · simp [P]
  have hder : ∀ w ∈ c.target, Bijective (fderiv ℝ c.symm w) := fun w hw => by
    have h1 := (((hc.differentiableOn (by simp)) _ (c.map_target hw)).differentiableAt
      (c.open_source.mem_nhds (c.map_target hw))).hasFDerivAt.comp w
      (((hc'.differentiableOn (by simp)) w hw).differentiableAt
        (c.open_target.mem_nhds hw)).hasFDerivAt
    have h2 : HasFDerivAt (c ∘ c.symm) (ContinuousLinearMap.id ℝ E2) w :=
      (hasFDerivAt_id w).congr_of_eventuallyEq
        (eventually_of_mem (c.open_target.mem_nhds hw) fun y hy => c.right_inv hy)
    have h3 := h1.unique h2
    have hinj : Injective (fderiv ℝ c.symm w) := LeftInverse.injective
      (g := fderiv ℝ c (c.symm w)) fun u => congrArg (fun L : E2 →L[ℝ] E2 => L u) h3
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ c.symm w).toLinearMap) hinj⟩
  obtain ⟨R, hR, hRc⟩ := hfam.exists_conj c.open_target hc' c.symm.injOn hder
  rw [c.symm_image_target_eq_source] at hR
  obtain ⟨R', hR', hRinv⟩ := hR.exists_inverse
  refine ⟨⟨⟨R 1, R' 1, fun z => (hRinv 1 z).1, fun z => (hRinv 1 z).2⟩,
    (hR.contDiff 1).continuous, (hR'.contDiff 1).continuous⟩, hR.contDiff 1, hR'.contDiff 1,
    fun z hz => hR.eq_of_notMem 1 hz, fun z hz => ⟨hR.mapsTo 1 hz, ?_⟩, ?_⟩
  · show c (R 1 z) 1 = c z 1
    conv_lhs => rw [← c.left_inv hz, hRc 1 _ (c.map_source hz),
      c.right_inv (hfam.mapsTo 1 (c.map_source hz))]
    simp [P]
  · show R 1 (c.symm !₂[x, 0]) = _
    rw [hRc 1 _ (hct ▸ ⟨by simpa using hx, by simpa using hε⟩)]
    congr 1
    ext i
    have hb : b (0 : ℝ) = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
    fin_cases i <;> simp [P, hb, hθx]

/-- The chart in the plane. -/
private theorem exists_arcChart_plane {R : Set E2} (hR : IsClosed R) {a b : E2} (ha : a ∈ R)
    (hb : b ∈ R) (δ : Path a b) (hδ : Injective δ) (hδR : ∀ t, δ t ∈ R → t = 0 ∨ t = 1)
    {e₀ : OpenPartialHomeomorph E2 E2} (he₀ : ContDiffOn ℝ ∞ e₀ e₀.source)
    (he₀' : ContDiffOn ℝ ∞ e₀.symm e₀.target) (hae : a ∈ e₀.source)
    (hR₀ : ∀ z ∈ e₀.source, z ∈ R ↔ e₀ z 1 = 0)
    {e₁ : OpenPartialHomeomorph E2 E2} (he₁ : ContDiffOn ℝ ∞ e₁ e₁.source)
    (he₁' : ContDiffOn ℝ ∞ e₁.symm e₁.target) (hbe : b ∈ e₁.source)
    (hR₁ : ∀ z ∈ e₁.source, z ∈ R ↔ e₁ z 1 = 0) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ E2, c.target = univ ∧
      (∀ z ∈ c.source, z ∈ R ↔ c z 1 = 0 ∨ c z 1 = 1) ∧
      c.symm !₂[0, 0] = a ∧ c.symm !₂[0, 1] = b := by
  have hfree : ∀ t ∈ Ioo (0 : ℝ) 1, δ.extend t ∉ R := fun t ht h => by
    rw [δ.extend_apply (Ioo_subset_Icc_self ht)] at h
    rcases hδR _ h with h | h
    · exact ht.1.ne' (congrArg Subtype.val h :)
    · exact ht.2.ne (congrArg Subtype.val h :)
  set U := connectedComponentIn Rᶜ (δ.extend (1 / 2)) with hU
  have hUo : IsOpen U := hR.isOpen_compl.connectedComponentIn
  have hUmax : ∀ P : Set E2, IsPreconnected P → P ⊆ Rᶜ → (P ∩ U).Nonempty → P ⊆ U :=
    fun P hP hPR ⟨z, hzP, hzU⟩ =>
      (hP.subset_connectedComponentIn hzP hPR).trans (connectedComponentIn_eq hzU).ge
  have hδU : ∀ t ∈ Ioo (0 : ℝ) 1, δ.extend t ∈ U := fun t ht =>
    (isPreconnected_Ioo.image _ δ.continuous_extend.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1))
      (by rintro _ ⟨t, ht, rfl⟩; exact hfree t ht) (mem_image_of_mem _ ht)
  have hl₀ : Tendsto δ.extend (𝓝[>] (0 : ℝ)) (𝓝 a) :=
    (δ.continuous_extend.tendsto' 0 a δ.extend_zero).mono_left nhdsWithin_le_nhds
  have hl₁ : Tendsto δ.extend (𝓝[<] (1 : ℝ)) (𝓝 b) :=
    (δ.continuous_extend.tendsto' 1 b δ.extend_one).mono_left nhdsWithin_le_nhds
  obtain ⟨s₀, hs₀, hev₀⟩ := exists_sign hR₀ hae δ.continuous_extend hl₀
    (fun S => exists_preconnected_nhdsGT) (eventually_of_mem (Ioo_mem_nhdsGT one_pos) hfree)
  obtain ⟨s₁, hs₁, hev₁⟩ := exists_sign hR₁ hbe δ.continuous_extend hl₁
    (fun S => exists_preconnected_nhdsLT) (eventually_of_mem (Ioo_mem_nhdsLT one_pos) hfree)
  have hab : a ≠ b := fun h => zero_ne_one (congrArg Subtype.val
    (hδ (a₁ := 0) (a₂ := 1) (by rw [δ.source, δ.target, h])) :)
  set r := dist a b / 2
  have hr : 0 < r := half_pos (dist_pos.2 hab)
  obtain ⟨ε', cq, hε', hcqp, hcqt, hbq, hcqb, hcqs, hcq1⟩ := exists_square he₁ he₁' hbe
    ((hR₁ b hbe).1 hb) hs₁ (ball_mem_nhds b hr)
  obtain ⟨ε, cp, hε, hcpp, hcpt, hap, hcpa, hcps, hcp1⟩ := exists_square he₀ he₀' hae
    ((hR₀ a hae).1 ha) hs₀ (isClosed_closedBall.isOpen_compl.mem_nhds
      (show a ∉ closedBall b r from fun h => by
        linarith [mem_closedBall.1 h, show r = dist a b / 2 from rfl]))
  have hne : ∀ {s : ℝ}, s = 1 ∨ s = -1 → s ≠ 0 := fun h => by
    rcases h with rfl | rfl <;> norm_num
  have hqR : ∀ z ∈ cq.source, z ∈ R ↔ cq z 1 = 0 := fun z hz => by
    rw [hcq1 z hz, mul_eq_zero, or_iff_right (hne hs₁)]
    exact hR₁ z (hcqs hz).1
  have hpR : ∀ z ∈ cp.source, z ∈ R ↔ cp z 1 = 0 := fun z hz => by
    rw [hcp1 z hz, mul_eq_zero, or_iff_right (hne hs₀)]
    exact hR₀ z (hcps hz).1
  have hupq : ∀ z ∈ cq.source, 0 < cq z 1 → z ∈ U := by
    have hI : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    obtain ⟨t, ⟨-, hpos⟩, ht, hts⟩ :=
      (hev₁.and (hI.and (hl₁.eventually (cq.open_source.mem_nhds hbq)))).exists
    exact upper_subset hUmax hε' hcqt hqR hts (by rwa [hcq1 _ hts]) (hδU t ht)
  have hupp : ∀ z ∈ cp.source, 0 < cp z 1 → z ∈ U := by
    have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨t, ⟨-, hpos⟩, ht, hts⟩ :=
      (hev₀.and (hI.and (hl₀.eventually (cp.open_source.mem_nhds hap)))).exists
    exact upper_subset hUmax hε hcpt hpR hts (by rwa [hcp1 _ hts]) (hδU t ht)
  have hAB : (R ∩ closedBall b r) ∪ R \ ball b r ∪ ∅ = R := by
    ext z
    simp only [mem_union, mem_inter_iff, Set.mem_sdiff, mem_closedBall, mem_ball,
      mem_empty_iff_false]
    constructor
    · tauto
    · intro h
      rcases le_or_gt (dist z b) r with h' | h'
      · exact .inl (.inl ⟨h, h'⟩)
      · exact .inl (.inr ⟨h, h'.not_gt⟩)
  obtain ⟨c, x₀, x₁, hcp', hct, hcc, -, hx₀, hx₁, h00, h01, -, -⟩ :=
    Floer.Heegaard.exists_segmentChart (o := standardOrientation 2) (A := R ∩ closedBall b r)
      (B := R \ ball b r) (Z := ∅) (R := U) (hR.inter isClosed_closedBall) hUo
      isPreconnected_connectedComponentIn
      (hAB.symm ▸ connectedComponentIn_subset _ _) (hAB.symm ▸ hUmax) hε' hcqp hcqt
      (fun z hz => ⟨⟨fun h => (hqR z hz).1 h.1, fun h => ⟨(hqR z hz).2 h,
        ball_subset_closedBall (hcqs hz).2⟩⟩, fun h => h.2 (hcqs hz).2, not_false⟩)
      hupq hε hcpp hcpt
      (fun z hz => ⟨⟨fun h => (hpR z hz).1 h.1, fun h => ⟨(hpR z hz).2 h,
        fun hb' => (hcps hz).2 (ball_subset_closedBall hb')⟩⟩, fun h => (hcps hz).2 h.2,
        not_false⟩)
      hupp (fun z hz => by
        rintro ⟨w, ⟨h0, hl, hu⟩, rfl⟩
        refine (hcps hz).2 (ball_subset_closedBall (hcqs (cq.map_target ?_)).2)
        rw [hcqt]
        exact ⟨h0.trans_lt (by linarith), abs_lt.2 ⟨by linarith, by linarith⟩⟩)
  have hcR : ∀ z ∈ c.source, z ∈ R ↔ c z 1 = 1 ∨ c z 1 = 0 := fun z hz => by
    obtain ⟨-, hA, hB⟩ := hcc z hz
    rw [← hA, ← hB]
    nth_rw 1 [← hAB]
    simp
  have hm₀ : (!₂[x₀, 0] : E2) ∈ cp.target := hcpt ▸ ⟨by simpa using hx₀, by simpa using hε⟩
  have hm₁ : (!₂[x₁, 0] : E2) ∈ cq.target := hcqt ▸ ⟨by simpa using hx₁, by simpa using hε'⟩
  -- the ends slid to the ends of the arc
  obtain ⟨Φ, hΦs, hΦs', hΦo, hΦi, hΦx⟩ := exists_axisSlide (x' := 0) hε
    (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hcpp.1))
    (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hcpp.1)) hcpt hx₀
    (by rwa [abs_zero])
  obtain ⟨Φ', hΦ's, hΦ's', hΦ'o, hΦ'i, hΦ'x⟩ := exists_axisSlide (x' := 0) hε'
    (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hcqp.1))
    (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hcqp.1)) hcqt hx₁
    (by rwa [abs_zero])
  have hdisj : ∀ z ∈ cp.source, z ∉ cq.source := fun z hz h =>
    (hcps hz).2 (ball_subset_closedBall (hcqs h).2)
  let Ω := Φ'.trans Φ
  have hΩp : ∀ z ∈ cp.source, Ω z ∈ cp.source ∧ cp (Ω z) 1 = cp z 1 := fun z hz => by
    show Φ (Φ' z) ∈ _ ∧ cp (Φ (Φ' z)) 1 = _
    rw [hΦ'o z (hdisj z hz)]
    exact hΦi z hz
  have hΩq : ∀ z ∈ cq.source, Ω z ∈ cq.source ∧ cq (Ω z) 1 = cq z 1 := fun z hz => by
    show Φ (Φ' z) ∈ _ ∧ cq (Φ (Φ' z)) 1 = _
    rw [hΦo _ fun h => hdisj _ h (hΦ'i z hz).1]
    exact hΦ'i z hz
  have hΩR : ∀ z, Ω z ∈ R ↔ z ∈ R := fun z => by
    by_cases hp : z ∈ cp.source
    · rw [hpR _ (hΩp z hp).1, hpR z hp, (hΩp z hp).2]
    by_cases hq : z ∈ cq.source
    · rw [hqR _ (hΩq z hq).1, hqR z hq, (hΩq z hq).2]
    show Φ (Φ' z) ∈ R ↔ _
    rw [hΦ'o z hq, hΦo z hp]
  have h0p : c.symm !₂[0, 0] ∈ cp.source := h00 ▸ cp.map_target hm₀
  have h1q : c.symm !₂[0, 1] ∈ cq.source := h01 ▸ cq.map_target hm₁
  have hz : (!₂[(0 : ℝ), 0] : E2) = 0 := by ext i; fin_cases i <;> simp
  refine ⟨Ω.toOpenPartialHomeomorph.symm ≫ₕ c,
    (Ω.toOpenPartialHomeomorph.symm ≫ₕ c).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hcp'.1).comp (hΦ's'.comp hΦs').contMDiff.contMDiffOn
        fun z hz => hz.2)
      ((hΦs.comp hΦ's).contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hcp'.1).mono inter_subset_left)),
    eq_univ_of_forall fun v => ⟨hct ▸ mem_univ v, mem_univ _⟩,
    fun z hz => ?_, ?_, ?_⟩
  · have h := hΩR (Ω.symm z)
    rw [Ω.apply_symm_apply] at h
    rw [h]
    exact (hcR _ hz.2).trans or_comm
  · show Φ (Φ' (c.symm !₂[0, 0])) = a
    rw [hΦ'o _ (hdisj _ h0p), h00, hΦx, hz, ← hcpa, cp.left_inv hap]
  · show Φ (Φ' (c.symm !₂[0, 1])) = b
    rw [h01, hΦ'x, hz, ← hcqb, cq.left_inv hbq, hΦo _ fun h => hdisj _ h hbq]
variable {F : Type*} [TopologicalSpace F] [ChartedSpace E2 F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
  {R : Set F} {a b : F} {e₀ e₁ : OpenPartialHomeomorph F E2}

/-- **The chart along an arc between two points of a curve.** -/
theorem exists_arcChart (hR : IsClosed R) (ha : a ∈ R) (hb : b ∈ R) (δ : Path a b)
    (hδ : Injective δ) (hδR : ∀ t, δ t ∈ R → t = 0 ∨ t = 1)
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ F) (hae : a ∈ e₀.source)
    (hR₀ : ∀ z ∈ e₀.source, z ∈ R ↔ e₀ z 1 = 0)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ F) (hbe : b ∈ e₁.source)
    (hR₁ : ∀ z ∈ e₁.source, z ∈ R ↔ e₁ z 1 = 0) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ F, c.target = univ ∧
      (∀ z ∈ c.source, z ∈ R ↔ c z 1 = 0 ∨ c z 1 = 1) ∧
      ∃ seg : Path a b, (∀ t : I, seg t = c.symm !₂[0, (t : ℝ)]) ∧ seg.Homotopic δ := by
  classical
  have hX : ∀ x : F, ∃ e : OpenPartialHomeomorph F ℂ, x ∈ e.source := fun x =>
    ⟨(chartAt E2 x).trans
        Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
      by simp⟩
  obtain ⟨g, hg, -, -, -, hseg⟩ := Surface.exists_segmentChart hX
    δ.continuous_extend.continuousOn (fun t ht t' ht' h => by
      rw [δ.extend_apply ht, δ.extend_apply ht'] at h
      exact congrArg Subtype.val (hδ h))
    isOpen_univ (mapsTo_univ _ _)
  let D : Opens F := ⟨range g, hg.isOpen_range⟩
  obtain ⟨φ⟩ : Nonempty (Diffeomorph (𝓡 2) (𝓡 2) E2 D ∞) := nonempty_diffeomorph_plane
    ⟨(hg.isEmbedding.toHomeomorph).symm.trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph⟩
  let Q : E2 → F := fun v => (φ v : F)
  have hQc : Continuous Q := continuous_subtype_val.comp φ.continuous
  have hQo : IsOpenEmbedding Q :=
    D.isOpen.isOpenEmbedding_subtypeVal.comp φ.toHomeomorph.isOpenEmbedding
  have hQr : range Q = range g := by
    show range (Subtype.val ∘ φ) = _
    rw [range_comp, show range φ = univ from φ.toEquiv.range_eq_univ, image_univ, Subtype.range_val]
    rfl
  have hQl : ∀ v, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ Q v := fun v =>
    (φ.isLocalDiffeomorph v).comp (K := 𝓡 2) (P := F) (D.isLocalDiffeomorph_val (φ v))
  let q := (hQo.toOpenPartialHomeomorph Q).symm
  have hqQ : ∀ v, q (Q v) = v := fun v =>
    (hQo.toOpenPartialHomeomorph Q).left_inv (mem_univ v)
  have hqs : ∀ z, z ∈ q.source ↔ z ∈ range Q := fun z => by
    simp [q]
  have hqsm : ∀ v, ContMDiffAt (𝓡 2) (𝓡 2) ∞ q (Q v) := fun v =>
    (hQl v).contMDiffAt_comp_iff_o.1 (contMDiffAt_id.congr_of_eventuallyEq
      (Eventually.of_forall hqQ))
  have hq : q ∈ IsManifold.maximalAtlas (𝓡 2) ∞ F := by
    refine q.mem_maximalAtlas_of_contMDiffOn (fun z hz => ?_)
      fun v _ => (hQl v).contMDiffAt.contMDiffWithinAt
    obtain ⟨v, rfl⟩ := (hqs z).1 hz
    exact (hqsm v).contMDiffWithinAt
  -- the arc and the charts in the plane
  have hδQ : ∀ t : I, δ t ∈ range Q := fun t => by
    rw [hQr]
    have h : δ.extend t ∈ δ.extend '' Icc (0 : ℝ) 1 := mem_image_of_mem _ t.2
    rw [← hseg, δ.extend_apply t.2] at h
    exact image_subset_range _ _ h
  obtain ⟨a', rfl⟩ : a ∈ range Q := δ.source ▸ hδQ 0
  obtain ⟨b', rfl⟩ : b ∈ range Q := δ.target ▸ hδQ 1
  let δ' : Path a' b' := ⟨⟨fun t => q (δ t), q.continuousOn.comp_continuous δ.continuous
      fun t => (hqs _).2 (hδQ t)⟩, by simp [hqQ], by simp [hqQ]⟩
  have hQδ : ∀ t, Q (δ' t) = δ t := fun t => by
    obtain ⟨v, hv⟩ := hδQ t
    show Q (q (δ t)) = δ t
    rw [← hv, hqQ]
  have hsm : ∀ {e : OpenPartialHomeomorph F E2}, e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ F →
      ContDiffOn ℝ ∞ (q.symm ≫ₕ e) (q.symm ≫ₕ e).source ∧
        ContDiffOn ℝ ∞ (q.symm ≫ₕ e).symm (q.symm ≫ₕ e).target := fun he =>
    ⟨contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas he).comp
        (fun v _ => (hQl v).contMDiffAt.contMDiffWithinAt) fun v hv => hv.2),
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hq).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left) fun v hv => hv.2)⟩
  obtain ⟨c, hc, hct, hcR, hc0, hc1⟩ := exists_arcChart_plane
    (R := Q ⁻¹' R) (hR.preimage hQc) ha hb δ'
    (fun t t' h => hδ (by rw [← hQδ, ← hQδ, h]))
    (fun t h => hδR t (hQδ t ▸ h))
    (e₀ := q.symm ≫ₕ e₀) (hsm he₀).1 (hsm he₀).2 ⟨mem_univ _, hae⟩ (fun v hv => hR₀ _ hv.2)
    (e₁ := q.symm ≫ₕ e₁) (hsm he₁).1 (hsm he₁).2 ⟨mem_univ _, hbe⟩ (fun v hv => hR₁ _ hv.2)
  have hcc : Continuous c.symm := continuousOn_univ.1 (hct ▸ c.continuousOn_symm)
  let seg' : Path a' b' :=
    ⟨⟨fun t : I => c.symm !₂[0, (t : ℝ)], by fun_prop⟩, by simpa using hc0, by simpa using hc1⟩
  refine ⟨q ≫ₕ c, (q ≫ₕ c).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hc).comp
        ((contMDiffOn_of_mem_maximalAtlas hq).mono inter_subset_left) fun z hz => hz.2)
      ((contMDiffOn_symm_of_mem_maximalAtlas hq).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left) fun z hz => hz.2), ?_,
    fun z hz => ?_, seg'.map hQc, fun t => rfl, ?_⟩
  · exact eq_univ_of_forall fun v => ⟨hct ▸ mem_univ v, by simp [q]⟩
  · obtain ⟨v, rfl⟩ := (hqs z).1 hz.1
    have hv : v ∈ c.source := hqQ v ▸ hz.2
    show Q v ∈ R ↔ c (q (Q v)) 1 = 0 ∨ c (q (Q v)) 1 = 1
    rw [hqQ]
    exact hcR v hv
  · have h := (SimplyConnectedSpace.paths_homotopic seg' δ').map (⟨Q, hQc⟩ : C(E2, F))
    have hm : δ'.map hQc = δ := Path.ext (funext hQδ)
    exact hm ▸ h

end Canon

end
