/-
The small triangles of a generator of the winding diagram and the discs confined to their bands.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandTriangle
import Canon.Lemmas.FloerAnalysis.SURG.LiftedTriangle
import Canon.Lemmas.FloerAnalysis.SURG.WindingEdges

/-!
# The triangles beside a generator

A generator `σ` of the knot's diagram and a number `k ≤ a + b` of full turns give a triangle in
the strip over each band, between the radius of the generator, the winding family and the core:
under the translate, or cut off by the winding curve, long when `k` is far from `a`.  A disc in
such a band with the edges on the three families and the right vertices is that triangle, however
often it winds round the band.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.diagLevel`, `diagHeight`: the upper vertex in each strip.
* `FloerAnalysis.Surgery.WindingFrame.windingEdge`, `diagTriangle`: the edge and the region.
* `FloerAnalysis.Surgery.WindingFrame.IsDiagTriangle`: its conformal triangle.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsDiagTriangle.eqOn_comp`: one component of a triangle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand IsLiftedTriangle mem_bandStrip mapsTo_cutTriangle mapsTo_graphTriangle
  cutTriangle graphTriangle)

/-- The right half of the circle is connected. -/
theorem isPreconnected_rightArc : IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} := by
  have h : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} =
      (fun y : ℝ => (⟨√(1 - y ^ 2), y⟩ : ℂ)) '' Icc (-1) 1 := by
    ext z
    constructor
    · rintro ⟨hn, hre⟩
      refine ⟨z.im, abs_le.1 (hn ▸ Complex.abs_im_le_norm z), Complex.ext ?_ rfl⟩
      have := Complex.sq_norm z
      rw [hn, Complex.normSq_apply] at this
      show √(1 - z.im ^ 2) = z.re
      rw [show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq hre]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, Real.sqrt_nonneg _⟩
      rw [Complex.norm_def, Complex.normSq_mk,
        Real.mul_self_sqrt (by nlinarith [hy.1, hy.2]), show 1 - y ^ 2 + y * y = 1 by ring,
        Real.sqrt_one]
  rw [h]
  refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The lower left quarter of the circle is connected. -/
theorem isPreconnected_lowerLeftArc :
    IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0} := by
  have h : {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0} =
      (fun y : ℝ => (⟨-√(1 - y ^ 2), y⟩ : ℂ)) '' Icc (-1) 0 := by
    ext z
    constructor
    · rintro ⟨hn, hre, him⟩
      refine ⟨z.im, ⟨(abs_le.1 (hn ▸ Complex.abs_im_le_norm z)).1, him⟩, Complex.ext ?_ rfl⟩
      have := Complex.sq_norm z
      rw [hn, Complex.normSq_apply] at this
      show -√(1 - z.im ^ 2) = z.re
      rw [show 1 - z.im ^ 2 = (-z.re) ^ 2 by linarith, Real.sqrt_sq (neg_nonneg.2 hre), neg_neg]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, neg_nonpos.2 (Real.sqrt_nonneg _), hy.2⟩
      rw [Complex.norm_def, Complex.normSq_mk, neg_mul_neg,
        Real.mul_self_sqrt (by nlinarith [hy.1, hy.2]), show 1 - y ^ 2 + y * y = 1 by ring,
        Real.sqrt_one]
  rw [h]
  refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)
  (a b : ℕ) (σ : Fin d → Circle) (k : ℕ)

/-- The angle of the generator in the strip of the band `j`: in the period of `(0, 2 π)`, or
`k` periods down from the one left of `s₀` for the meridian. -/
def diagLevel (j : Fin d) : ℝ :=
  if j = F.μ then coreLevel F.s₀ (σ j) - 2 * π * k
  else toIcoMod Real.two_pi_pos 0 (Complex.arg (σ j))

/-- The height of the crossing with the winding family over it. -/
def diagHeight (j : Fin d) : ℝ :=
  if j = F.μ then bandAngle (1 / 2) (1 / 4) a b F.s₀ (F.diagLevel σ k j)
  else translateHeight (F.diagLevel σ k j)

/-- The winding family in the strip of the band `j`. -/
def windingEdge (j : Fin d) : Set (ℝ × ℝ) :=
  if j = F.μ then {p | p.1 = F.windingLevel a b p.2} else {p | p.2 = translateHeight p.1}

/-- The angle of the third vertex. -/
def coreVertex (j : Fin d) : ℝ :=
  if j = F.μ then F.windingLevel a b 0 else π

/-- The triangle beside the generator in the strip of the band `j`. -/
def diagTriangle (j : Fin d) : Set (ℝ × ℝ) :=
  if j = F.μ then cutTriangle (F.windingLevel a b) (F.diagLevel σ k j) (F.diagHeight a b σ k j)
  else graphTriangle translateHeight (F.diagLevel σ k j)

/-- The map `Ψ` is the conformal triangle beside the generator over the band `j`. -/
def IsDiagTriangle (j : Fin d) (Ψ : ℂ → ℝ × ℝ) : Prop :=
  IsLiftedTriangle (F.band j) (F.diagTriangle a b σ k j) {p | p.1 = F.diagLevel σ k j}
    (F.windingEdge a b j) {p | p.2 = 0} Ψ (F.diagLevel σ k j, F.diagHeight a b σ k j)
    (F.coreVertex a b j, 0) (F.diagLevel σ k j, 0)

variable {a b σ k}

/-- The point of the radius on the core is the generator. -/
theorem band_diagLevel_zero (j : Fin d) :
    F.band j (F.diagLevel σ k j, 0) = F.core j (σ j) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Circle.exp (F.diagLevel σ k j + m * (2 * π)) = σ j := by
    rw [diagLevel]
    split_ifs with h
    · exact ⟨k, by rw [show coreLevel F.s₀ (σ j) - 2 * π * k + ((k : ℤ) : ℝ) * (2 * π) =
        coreLevel F.s₀ (σ j) by push_cast; ring, exp_coreLevel]⟩
    · refine ⟨toIcoDiv Real.two_pi_pos 0 (Complex.arg (σ j : ℂ)), ?_⟩
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul, Circle.exp_arg]
  rw [← hm, F.core_exp, (F.isBand j).periodic_int]

section Generator

variable (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)

include hσ

/-- The angle of the generator is a radius of its band. -/
theorem exists_diagLevel_mem (j : Fin d) : ∃ i, F.diagLevel σ k j ∈ F.level j i := by
  obtain ⟨p, hp⟩ := hσ
  exact ⟨p j, ((F.isRadial j).mem_iff (p j) (F.diagLevel σ k j, 0) (by simp)).1
    (F.band_diagLevel_zero j ▸ hp j)⟩

/-- In the other bands the angle lies in the period and is not `π`. -/
theorem diagLevel_mem_of_ne {j : Fin d} (hj : j ≠ F.μ) :
    F.diagLevel σ k j ∈ Ioo 0 (2 * π) ∧ F.diagLevel σ k j ≠ π := by
  obtain ⟨i, hi⟩ := F.exists_diagLevel_mem hσ (k := k) j
  have hI : F.diagLevel σ k j ∈ Ico 0 (2 * π) := by
    rw [diagLevel, if_neg hj]
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (σ j : ℂ))
  refine ⟨⟨hI.1.lt_of_ne fun h => F.zero_notMem j i 0 hj ?_, hI.2⟩, fun h =>
    F.zero_notMem j i 1 hj ?_⟩
  · simpa [← h] using hi
  · simpa [h] using hi

/-- In the band of the meridian it lies between the two ends of the winding, off the middle. -/
theorem diagLevel_mem_self (hk : k ≤ a + b) :
    F.diagLevel σ k F.μ ∈ Ioo (F.s₀ - 2 * π * (a + b + 1)) F.s₀ ∧
      F.diagLevel σ k F.μ ≠ F.windingLevel a b 0 := by
  obtain ⟨i, hi⟩ := F.exists_diagLevel_mem hσ (k := k) F.μ
  refine ⟨?_, fun h => F.level_ne i hi (-(2 * (a : ℤ) + 1)) ?_⟩
  · rw [diagLevel, if_pos rfl] at hi ⊢
    refine level_mem_Ioo ⟨(coreLevel_mem _ _).1.lt_of_ne fun h => ?_, (coreLevel_mem _ _).2⟩ hk
    exact F.level_ne i hi (-(2 + 2 * (k : ℤ))) (by rw [← h]; push_cast; ring)
  · rw [h, windingLevel_zero]
    push_cast
    ring

/-- The heights in the bands are non-zero and less than one. -/
theorem diagHeight_ne_zero (hk : k ≤ a + b) (j : Fin d) :
    F.diagHeight a b σ k j ≠ 0 ∧ |F.diagHeight a b σ k j| < 1 := by
  rw [diagHeight]
  split_ifs with hj
  · subst hj
    obtain ⟨hL, hL0⟩ := F.diagLevel_mem_self hσ (k := k) hk
    obtain ⟨h1, h2, -⟩ := F.windingLevel_eq_iff a b hL
    exact ⟨fun h => hL0 ((h2 0).2 h.symm).symm, h1.trans (by norm_num)⟩
  · obtain ⟨hL, hLπ⟩ := F.diagLevel_mem_of_ne hσ (k := k) hj
    refine ⟨?_, (translateHeight_spec.2.2 _).trans_lt (by norm_num)⟩
    rw [translateHeight, div_ne_zero_iff]
    refine ⟨fun h => ?_, by norm_num⟩
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    have h0 : (0 : ℝ) < n := by nlinarith [hL.1, Real.pi_pos]
    have h2 : (n : ℝ) < 2 := by nlinarith [hL.2, Real.pi_pos]
    have h0' : (0 : ℤ) < n := by exact_mod_cast h0
    have h2' : n < (2 : ℤ) := by exact_mod_cast h2
    exact hLπ (by rw [← hn, show n = 1 by omega]; simp)

variable [RiemannSurface S]

/-- **One component.**  A disc in the image of the triangle over a band, holomorphic inside, with
the edges on the three families and the two vertices on the radius, is the conformal triangle. -/
theorem IsDiagTriangle.eqOn_comp (hk : k ≤ a + b) {j : Fin d} {Ψ : ℂ → ℝ × ℝ}
    (hΨ : F.IsDiagTriangle a b σ k j Ψ) {f : ℂ → S} (hf : ContinuousOn f (closedBall 0 1))
    (hfK : MapsTo f (closedBall 0 1) (F.band j '' F.diagTriangle a b σ k j))
    (hfd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ circleSet F.lower)
    (hB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → f z ∈ circleSet (F.winding a b))
    (hC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → f z ∈ circleSet F.core)
    (hx : f (-Complex.I) = F.band j (F.diagLevel σ k j, F.diagHeight a b σ k j))
    (hv : f Complex.I = F.band j (F.diagLevel σ k j, 0)) :
    EqOn f (F.band j ∘ Ψ) (closedBall 0 1) := by
  set L := F.diagLevel σ k j
  obtain ⟨hθ0, hθ1⟩ := F.diagHeight_ne_zero hσ hk j
  have hG := F.isBand j
  have hcm : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hcp : Complex.I ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hcn : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  obtain ⟨w, hwc, hws, hwf, hwx⟩ := hG.exists_discLift hf
    (hfK.mono_right (image_mono hΨ.subset_strip)) hcm (mem_bandStrip.2 hθ1) hx.symm
  have hcirc : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun h =>
    mem_closedBall_zero_iff.2 h.le
  -- the three edges of the lift
  have hwA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (w z).1 = L := fun z hz hre => by
    have hs : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun z h => hcirc h.1
    rw [F.fst_eq_of_lower j isPreconnected_rightArc (hwc.mono hs) (hws.mono_left hs)
      (fun z h => hwf z (hs h) ▸ hA z h.1 h.2) (x := z) (y := -Complex.I) ⟨hz, hre⟩
      ⟨by simp, by simp⟩, hwx]
  have hwC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (w z).2 = 0 := fun z hz hre him =>
    F.snd_eq_zero_of_core j (hws (hcirc hz)) (hwf z (hcirc hz) ▸ hC z hz hre him)
  have hwB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → w z ∈ F.windingEdge a b j := by
    intro z hz hre him
    rw [windingEdge]
    split_ifs with hj
    · subst hj
      have hs : {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0} ⊆ closedBall (0 : ℂ) 1 :=
        fun z h => hcirc h.1
      have h := F.fst_eq_of_winding a b isPreconnected_lowerLeftArc (hwc.mono hs)
        (hws.mono_left hs) (fun z h => hwf z (hs h) ▸ hB z h.1 h.2.1 h.2.2) (x := z)
        (y := -Complex.I) ⟨hz, hre, him⟩ ⟨by simp, by simp, by simp⟩
      rw [hwx] at h
      obtain ⟨hL, -⟩ := F.diagLevel_mem_self hσ (a := a) (b := b) hk
      have hend : F.windingLevel a b (F.diagHeight a b σ k F.μ) = L := by
        rw [diagHeight, if_pos rfl]
        exact ((F.windingLevel_eq_iff a b hL).2.1 _).2 rfl
      rw [hend, sub_self, sub_eq_zero] at h
      exact h
    · exact F.snd_eq_of_winding a b hj (hws (hcirc hz)) (hwf z (hcirc hz) ▸ hB z hz hre him)
  have hwv : w Complex.I = (L, 0) :=
    Prod.ext (hwA _ (by simp) (by simp)) (hwC _ (by simp) (by simp) (by simp))
  have hne : F.band j (w (-Complex.I)) ≠ F.band j (w Complex.I) := by
    rw [hwx, hwv]
    exact fun h => hθ0 (hG.injective (L, _) (L, 0) hθ1 (by simp) h).1
  have hwd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F.band j ∘ w) z := fun z hz =>
    (hfd z hz).congr_of_eventuallyEq (mem_of_superset (closedBall_mem_nhds_of_mem hz) hwf)
  have hwT : MapsTo w (closedBall 0 1) (F.diagTriangle a b σ k j) ∧
      w (-1) = (F.coreVertex a b j, 0) := by
    have hy2 := hwC (-1) (by simp) (by simp) (by simp)
    have hy1 := hwB (-1) (by simp) (by simp) (by simp)
    rcases eq_or_ne j F.μ with rfl | hj
    · obtain ⟨hL, -⟩ := F.diagLevel_mem_self hσ (a := a) (b := b) hk
      obtain ⟨-, hiff, -⟩ := F.windingLevel_eq_iff a b hL
      rw [windingEdge, if_pos rfl, mem_ofPred_eq] at hy1
      rw [diagTriangle, if_pos rfl, coreVertex, if_pos rfl]
      refine ⟨mapsTo_cutTriangle (F.differentiable_windingLevel a b).continuous
        (F.antitone_windingLevel a b) (by rw [diagHeight, if_pos rfl]; exact hiff) hwc hws
        (hG.isOpen_image_lift hwc hws hwd hcm hcp hne) fun z hz => ?_,
        Prod.ext (by rw [hy1, hy2]) hy2⟩
      rcases le_total 0 z.re with hre | hre
      · exact Or.inl (hwA z hz hre)
      · rcases le_total 0 z.im with him | him
        · exact Or.inr (Or.inl (hwC z hz hre him))
        · have h := hwB z hz hre him
          rw [windingEdge, if_pos rfl] at h
          exact Or.inr (Or.inr h)
    · rw [windingEdge, if_neg hj, mem_ofPred_eq, hy2] at hy1
      rw [diagTriangle, if_neg hj, coreVertex, if_neg hj]
      obtain ⟨hL, -⟩ := F.diagLevel_mem_of_ne hσ (k := k) hj
      have hx0 : w (-Complex.I) ∈ graphTriangle translateHeight L := by
        rw [hwx, diagHeight, if_neg hj]
        exact ⟨left_mem_uIcc, right_mem_uIcc⟩
      have hT := mapsTo_graphTriangle (h := translateHeight) hL
        (convex_closedBall (0 : ℂ) 1).isPreconnected hwc (fun z hz => ?_) hcm hx0
      · refine ⟨hT, Prod.ext ?_ hy2⟩
        have hI := (hT hcn).1
        have hsub : uIcc L π ⊆ Ioo 0 (2 * π) :=
          ordConnected_Ioo.uIcc_subset hL ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1
          ((div_eq_zero_iff.1 (hy1.symm : translateHeight _ = 0)).resolve_right (by norm_num))
        have h0 : (0 : ℝ) < n := by nlinarith [(hsub hI).1, Real.pi_pos]
        have h2 : (n : ℝ) < 2 := by nlinarith [(hsub hI).2, Real.pi_pos]
        have h0' : (0 : ℤ) < n := by exact_mod_cast h0
        have h2' : n < (2 : ℤ) := by exact_mod_cast h2
        show (w (-1)).1 = π
        rw [← hn, show n = 1 by omega]
        simp
      · obtain ⟨p, hp, he⟩ := hfK hz
        obtain ⟨h2, n, hn⟩ := hG.injective p (w z) (mem_bandStrip.1 (hΨ.subset_strip hp))
          (mem_bandStrip.1 (hws hz)) (he.trans (hwf z hz).symm)
        refine ⟨n, ?_⟩
        rw [diagTriangle, if_neg hj] at hp
        convert hp using 1
        exact Prod.ext (by linarith) h2.symm
  have hwΨ := hΨ.eqOn w hwc hwT.1 hwd hwA (fun z hz hre => ?_) fun z hz => ?_
  · exact fun z hz => by rw [← hwf z hz, comp_apply, hwΨ hz]
  · rcases le_total 0 z.im with him | him
    · exact Or.inr (hwC z hz hre him)
    · exact Or.inl (hwB z hz hre him)
  · rcases hz with rfl | rfl | rfl
    · exact hwx.trans hΨ.apply_x.symm
    · exact hwT.2.trans hΨ.apply_y.symm
    · exact hwv.trans hΨ.apply_v.symm

end Generator

end WindingFrame

end FloerAnalysis.Surgery
