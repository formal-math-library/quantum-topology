/-
Coordinates along a strip map that are static at both ends.
-/
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartFrames
import Canon.Lemmas.FloerAnalysis.GLUA.TangentProjector
import Canon.Lemmas.FloerAnalysis.TR.StructureGauge
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Static coordinates along a strip map

Along a smooth map `g` of the strip whose edges lie in two sets that charts flatten to the real
vectors, and which converges to `x` and `y` at the ends, there are coordinates
`z ↦ F (p, z)` near `g p`: smooth, independent of the time beyond some `R`, with invertible
derivative along `g`, real on the sets over the edges, and equal beyond `R` at the end `y` to a
prescribed family of linear images of one chart.

## Main results

* `FloerAnalysis.GLUA.exists_discCoordinates`.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis.GLUA

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Coordinates along the strip map `g` from `x` to `y`, on the open set `O`, static beyond `R`. -/
structure IsDiscCoordinates (Tα Tβ : Set X) (x y : X) (g : ℝ × ℝ → X)
    (F : (ℝ × ℝ) × X → Fin d → ℂ) (O : Set ((ℝ × ℝ) × X)) (R : ℝ) : Prop where
  time_nonneg : 0 ≤ R
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ F O
  static_pos : ∀ (p : ℝ × ℝ) (z : X) (t : ℝ), R < p.2 → R < t → (p, z) ∈ O →
    ((p.1, t), z) ∈ O ∧ F (p, z) = F ((p.1, t), z)
  static_neg : ∀ (p : ℝ × ℝ) (z : X) (t : ℝ), p.2 < -R → t < -R → (p, z) ∈ O →
    ((p.1, t), z) ∈ O ∧ F (p, z) = F ((p.1, t), z)
  graph : ∀ p ∈ strip, (p, g p) ∈ O ∧
    Function.Bijective (coordDeriv (fun z => F (p, z)) (g p))
  end_pos : ∀ p ∈ strip, R < p.2 → (p, y) ∈ O ∧ F (p, y) = 0 ∧
    Function.Bijective (coordDeriv (fun z => F (p, z)) y)
  end_neg : ∀ p ∈ strip, p.2 < -R → (p, x) ∈ O ∧ F (p, x) = 0 ∧
    Function.Bijective (coordDeriv (fun z => F (p, z)) x)
  edge_zero : ∀ (t : ℝ) (z : X), ((0, t), z) ∈ O → z ∈ Tβ → F ((0, t), z) ∈ realVectors d
  edge_one : ∀ (t : ℝ) (z : X), ((1, t), z) ∈ O → z ∈ Tα → F ((1, t), z) ∈ realVectors d
  zero_pos : ∀ p : ℝ × ℝ, R < p.2 → (p, y) ∈ O ∧ F (p, y) = 0
  zero_neg : ∀ p : ℝ × ℝ, p.2 < -R → (p, x) ∈ O ∧ F (p, x) = 0

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y] {ι : Type*} {c : ι → OpenPartialHomeomorph Y E}

omit [IsManifold 𝓘(ℝ, E) ∞ Y] in
/-- The derivative of a function read through one of the charts. -/
theorem coordDeriv_eq_of_change (hc : AreSmoothCharts c) {k : ι} {z : Y} (hz : z ∈ (c k).source)
    {f : Y → E} {L : E →L[ℝ] E} (h : HasFDerivAt (f ∘ (c k).symm) L (c k z)) :
    coordDeriv f z = L.comp (coordDeriv (c k) z) := by
  have he : (f ∘ (c k).symm) ∘ c k =ᶠ[𝓝 z] f := by
    filter_upwards [(c k).open_source.mem_nhds hz] with y hy
    simp [(c k).left_inv hy]
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c k) z :=
    ((hc k).1.contMDiffAt ((c k).open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  rw [coordDeriv, coordDeriv, ← he.mfderiv_eq,
    mfderiv_comp z h.differentiableAt.mdifferentiableAt hd, mfderiv_eq_fderiv, h.fderiv]
  rfl

variable [Fintype ι]

/-- The derivative of weighted chart values followed by a linear map. -/
theorem coordDeriv_weighted (hc : AreSmoothCharts c) {k : ι} {z : Y} (hz : z ∈ (c k).source)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0 → z ∈ (c i).source) {f : Y → E} {L : (ι → E) →L[ℝ] E}
    {κ : ι → E} (hf : f =ᶠ[𝓝 z] fun y => L fun i => a i • c i y - κ i) (v : E) :
    coordDeriv f z v = L fun i => a i • coordDeriv (c i) z v := by
  have hcomp : ∀ i, HasFDerivAt (fun b => a i • c i ((c k).symm b) - κ i)
      (a i • coordChange c i k (c k z)) (c k z) := fun i => by
    rcases eq_or_ne (a i) 0 with h | h
    · simp [h, hasFDerivAt_const]
    · exact (((differentiableAt_change hc (ha i h) hz).hasFDerivAt).const_smul (a i)).sub_const _
  have hpi := L.hasFDerivAt.comp (c k z) (hasFDerivAt_pi.2 hcomp)
  have hev : (f ∘ (c k).symm) =ᶠ[𝓝 (c k z)] fun b => L fun i => a i • c i ((c k).symm b) - κ i :=
    hf.comp_tendsto (by
      simpa [(c k).left_inv hz] using
        ((c k).continuousAt_symm ((c k).map_source hz)).tendsto)
  rw [coordDeriv_eq_of_change hc hz (hpi.congr_of_eventuallyEq hev)]
  simp only [ContinuousLinearMap.comp_apply]
  refine congrArg L (funext fun i => ?_)
  rcases eq_or_ne (a i) 0 with h | h
  · simp [h]
  · simp only [ContinuousLinearMap.pi_apply, smul_apply]
    rw [coordChange_mfderiv hc (ha i h) hz]

omit [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y] in
/-- Where one weight is one and the others vanish the idempotent is a projection to that
component. -/
theorem tangentProjector_single [DecidableEq ι] {w : ι → ℝ × ℝ → ℝ}
    {g : ℝ × ℝ → Y} {p : ℝ × ℝ} {k : ι} (hk : w k p = 1) (h0 : ∀ j ≠ k, w j p = 0)
    (hsrc : g p ∈ (c k).source) (ξ : ι → E) :
    tangentProjector c w g p ξ = Pi.single k (ξ k) := by
  have hsum : ∑ l, w l p ^ 2 = 1 := by
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [h0 j hj]) (by simp), hk, one_pow]
  funext i
  rw [tangentProjector_apply]
  rcases eq_or_ne i k with rfl | hi
  · rw [Pi.single_eq_same, Finset.sum_eq_single i
      (fun j _ hj => by simp [dualWeight, h0 j hj]) (by simp)]
    have he : (c i ∘ (c i).symm) =ᶠ[𝓝 (c i (g p))] id := by
      filter_upwards [(c i).open_target.mem_nhds ((c i).map_source hsrc)] with a ha
      simp [(c i).right_inv ha]
    simp [dualWeight, hsum, hk, coordChange, he.fderiv_eq]
  · simp [Pi.single_eq_of_ne hi, h0 i hi]

end Charts

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {g : ℝ × ℝ → X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
open Classical in
/-- The value of a chart along `g`, cut off by a weight, extends smoothly to the plane. -/
theorem exists_extension_weighted (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g strip)
    {c : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hc : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source) {w : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) {C : Set (ℝ × ℝ)} (hC : IsClosed C) (hwC : tsupport w ⊆ C)
    (hgC : ∀ p ∈ C ∩ strip, g p ∈ c.source) :
    ∃ G : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ G ∧ ∀ p ∈ strip,
      G p = if g p ∈ c.source then w p • c (g p) else 0 := by
  classical
  have h : ContDiffOn ℝ ∞ (fun p => if g p ∈ c.source then w p • c (g p) else 0)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    intro p hp
    by_cases hpC : p ∈ C
    · have hgp := hgC p ⟨hpC, hp⟩
      have hnear : ∀ᶠ q in 𝓝[strip] p, g q ∈ c.source :=
        (hg p hp).continuousWithinAt.preimage_mem_nhdsWithin (c.open_source.mem_nhds hgp)
      refine (hw.contDiffWithinAt.smul (contMDiffWithinAt_iff_contDiffWithinAt.1
        ((hc.contMDiffAt (c.open_source.mem_nhds hgp)).comp_contMDiffWithinAt p (hg p hp))))
        |>.congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [hnear] with q hq
      simp [hq]
    · refine (contDiffWithinAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq_of_mem ?_ hp
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hpC] with q hq
      simp [image_eq_zero_of_notMem_tsupport fun hm => hq (hwC hm)]
  obtain ⟨G, hG, hGe⟩ := TR.exists_extension_strip h
  exact ⟨G, hG, fun p hp => (hGe p hp).1⟩

/-- Finitely many charts and weights summing to one on a compact set, adapted to `g` on `S`, such
that a chart whose weight is not zero at a point of one of finitely many disjoint closed pieces
flattens the set over that piece. -/
theorem exists_adapted_charts {κ : Type*} [Finite κ] {S K : Set (ℝ × ℝ)} (hg : ContinuousOn g S)
    (hK : IsCompact K) (hKS : K ⊆ S) (T : κ → Set X) (E : κ → Set (ℝ × ℝ))
    (hE : ∀ j, IsClosed (E j)) (hdisj : ∀ j j', j ≠ j' → Disjoint (E j) (E j'))
    (hgT : ∀ j, ∀ q ∈ K ∩ E j, g q ∈ T j)
    (hflat : ∀ j, ∀ z ∈ T j, ∃ c : OpenPartialHomeomorph X (Fin d → ℂ), z ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target ∧
      ∀ z' ∈ c.source, z' ∈ T j ↔ c z' ∈ realVectors d) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → OpenPartialHomeomorph X (Fin d → ℂ))
      (w : ι → ℝ × ℝ → ℝ), AreSmoothCharts c ∧ (∀ i, ContDiff ℝ ∞ (w i)) ∧
      (∀ p ∈ K, ∑ i, w i p = 1) ∧ (∀ i, ∀ p ∈ tsupport (w i) ∩ S, g p ∈ (c i).source) ∧
      ∀ i j, ∀ p ∈ E j, w i p ≠ 0 → ∀ z ∈ (c i).source, z ∈ T j ↔ c i z ∈ realVectors d := by
  classical
  have key : ∀ q ∈ K, ∃ (c : OpenPartialHomeomorph X (Fin d → ℂ)) (U : Set (ℝ × ℝ)),
      IsOpen U ∧ q ∈ U ∧ U ∩ S ⊆ g ⁻¹' c.source ∧
      (ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source ∧
        ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target) ∧
      ∀ j, ∀ p ∈ U ∩ E j, ∀ z ∈ c.source, z ∈ T j ↔ c z ∈ realVectors d := by
    intro q hq
    have hnear : ∀ c : OpenPartialHomeomorph X (Fin d → ℂ), g q ∈ c.source →
        ∃ U, IsOpen U ∧ q ∈ U ∧ U ∩ S ⊆ g ⁻¹' c.source := fun c hc =>
      mem_nhdsWithin.1 ((hg q (hKS hq)).preimage_mem_nhdsWithin (c.open_source.mem_nhds hc))
    by_cases h : ∃ j, q ∈ E j
    · obtain ⟨j, hj⟩ := h
      obtain ⟨c, hc, hs, hs', hT⟩ := hflat j (g q) (hgT j q ⟨hq, hj⟩)
      obtain ⟨U, hU, hqU, hUs⟩ := hnear c hc
      refine ⟨c, U ∩ ⋂ j' ∈ ({j}ᶜ : Set κ), (E j')ᶜ, hU.inter
        ((toFinite _).isOpen_biInter fun j' _ => (hE j').isOpen_compl),
        ⟨hqU, mem_iInter₂.2 fun j' hj' hq' => (hdisj j' j hj').le_bot ⟨hq', hj⟩⟩,
        fun p hp => hUs ⟨hp.1.1, hp.2⟩, ⟨hs, hs'⟩, fun j' p hp => ?_⟩
      obtain rfl : j' = j := by_contra fun h => mem_iInter₂.1 hp.1.2 j' h hp.2
      exact hT
    · push Not at h
      obtain ⟨U, hU, hqU, hUs⟩ := hnear (chartAt _ (g q)) (mem_chart_source _ _)
      exact ⟨chartAt _ (g q), U ∩ ⋂ j, (E j)ᶜ,
        hU.inter (isOpen_iInter_of_finite fun j => (hE j).isOpen_compl),
        ⟨hqU, mem_iInter.2 h⟩, fun p hp => hUs ⟨hp.1.1, hp.2⟩,
        ⟨contMDiffOn_chart, contMDiffOn_chart_symm⟩,
        fun j p hp => absurd hp.2 (mem_iInter.1 hp.1.2 j)⟩
  choose c U hU hqU hUs hsm hT using key
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun q : K => U q q.2) (fun q => hU q q.2)
    fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hqU q hq⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × ℝ) hK.isClosed
    (fun i : s => U i.1 i.1.2) (fun i => hU i.1 i.1.2) (fun q hq => by
      obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hs hq)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hqi⟩)
  refine ⟨s, inferInstance, fun i => c i.1 i.1.2, fun i => f i, fun i => hsm i.1 i.1.2,
    fun i => (f i).contMDiff.contDiff, fun p hp => ?_,
    fun i p hp => hUs i.1 i.1.2 ⟨hf i hp.1, hp.2⟩,
    fun i j p hp h => hT i.1 i.1.2 j p ⟨hf i (subset_tsupport _ h), hp⟩⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one hp

/-- Finitely many charts and weights summing to one on a compact part of the strip, adapted to
`g`, such that a chart whose weight is not zero on an edge flattens the set over that edge. -/
theorem exists_middle_charts {Tα Tβ : Set X}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g strip)
    (hg₀ : ∀ t, g (0, t) ∈ Tβ) (hg₁ : ∀ t, g (1, t) ∈ Tα)
    (hflat₀ : ∀ z ∈ Tβ, ∃ c : OpenPartialHomeomorph X (Fin d → ℂ), z ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target ∧
      ∀ z' ∈ c.source, z' ∈ Tβ ↔ c z' ∈ realVectors d)
    (hflat₁ : ∀ z ∈ Tα, ∃ c : OpenPartialHomeomorph X (Fin d → ℂ), z ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target ∧
      ∀ z' ∈ c.source, z' ∈ Tα ↔ c z' ∈ realVectors d) (r : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → OpenPartialHomeomorph X (Fin d → ℂ))
      (w : ι → ℝ × ℝ → ℝ), AreSmoothCharts c ∧ (∀ i, ContDiff ℝ ∞ (w i)) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-r) r, ∑ i, w i p = 1) ∧
      (∀ i, ∀ p ∈ tsupport (w i) ∩ strip, g p ∈ (c i).source) ∧
      (∀ i t, w i (0, t) ≠ 0 → ∀ z ∈ (c i).source, z ∈ Tβ ↔ c i z ∈ realVectors d) ∧
      ∀ i t, w i (1, t) ≠ 0 → ∀ z ∈ (c i).source, z ∈ Tα ↔ c i z ∈ realVectors d := by
  obtain ⟨ι, _, c, w, hc, hw, hsum, hsrc, hedge⟩ := exists_adapted_charts hg.continuousOn
    (isCompact_Icc.prod isCompact_Icc (s := Icc (0 : ℝ) 1) (t := Icc (-r) r))
    (prod_mono Subset.rfl (subset_univ _)) (fun j : Bool => bif j then Tα else Tβ)
    (fun j => {q | q.1 = bif j then (1 : ℝ) else 0})
    (fun j => isClosed_eq continuous_fst continuous_const)
    (fun j j' h => by
      rw [disjoint_left]
      intro q hq hq'
      cases j <;> cases j' <;> simp_all)
    (fun j q hq => by
      obtain ⟨s, t⟩ := q
      cases j <;> (obtain ⟨-, rfl⟩ := hq; simp_all))
    (fun j => by cases j <;> assumption)
  exact ⟨ι, inferInstance, c, w, hc, hw, hsum, hsrc, fun i t h => hedge i false (0, t) rfl h,
    fun i t h => hedge i true (1, t) rfl h⟩

/-- The cut-off `t ↦ smoothTransition (t - a)`. -/
def stepAfter (a t : ℝ) : ℝ :=
  Real.smoothTransition (t - a)

theorem contDiff_stepAfter (a : ℝ) : ContDiff ℝ ∞ (stepAfter a) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem stepAfter_eq_zero {a t : ℝ} (h : t ≤ a) : stepAfter a t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem stepAfter_eq_one {a t : ℝ} (h : a + 1 ≤ t) : stepAfter a t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stepAfter_mem (a t : ℝ) : 0 ≤ stepAfter a t ∧ stepAfter a t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The identity on `[-a, a]`, constant from `a + 1` on and up to `-a - 1`. -/
def clampTime (a t : ℝ) : ℝ :=
  t + stepAfter a t * (a - t) + stepAfter a (-t) * (-a - t)

theorem contDiff_clampTime (a : ℝ) : ContDiff ℝ ∞ (clampTime a) :=
  (contDiff_id.add ((contDiff_stepAfter a).mul (contDiff_const.sub contDiff_id))).add
    (((contDiff_stepAfter a).comp contDiff_neg).mul (contDiff_const.sub contDiff_id))

theorem clampTime_eq {a t : ℝ} (ha : 0 ≤ a) :
    (|t| ≤ a → clampTime a t = t) ∧ (a ≤ t → clampTime a t ∈ Icc a (a + 1)) ∧
      (a + 1 ≤ t → clampTime a t = a) ∧ (t ≤ -a → clampTime a t ∈ Icc (-a - 1) (-a)) ∧
      (t ≤ -(a + 1) → clampTime a t = -a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨h₁, h₂⟩ := abs_le.1 h
    simp [clampTime, stepAfter_eq_zero h₂, stepAfter_eq_zero (show -t ≤ a by linarith)]
  · obtain ⟨h₁, h₂⟩ := stepAfter_mem a t
    simp only [clampTime, stepAfter_eq_zero (show -t ≤ a by linarith), zero_mul, add_zero]
    rcases le_total t (a + 1) with h' | h'
    · constructor <;> nlinarith
    · rw [stepAfter_eq_one h']; constructor <;> linarith
  · simp [clampTime, stepAfter_eq_one h, stepAfter_eq_zero (show -t ≤ a by linarith)]
  · obtain ⟨h₁, h₂⟩ := stepAfter_mem a (-t)
    simp only [clampTime, stepAfter_eq_zero (show t ≤ a by linarith), zero_mul, add_zero]
    rcases le_total (-t) (a + 1) with h' | h'
    · constructor <;> nlinarith
    · rw [stepAfter_eq_one h']; constructor <;> linarith
  · simp [clampTime, stepAfter_eq_one (show a + 1 ≤ -t by linarith),
      stepAfter_eq_zero (show t ≤ a by linarith)]

/-- **Static coordinates along a strip map.**  The coordinates exist, and at the end `y` they can
be prescribed: a chart at `y` that flattens both sets, followed by injective linear maps carrying
the two subspaces to the real vectors. -/
theorem exists_discCoordinates {Tα Tβ : Set X}
    {x y : X} (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g strip)
    (hg₀ : ∀ t, g (0, t) ∈ Tβ) (hg₁ : ∀ t, g (1, t) ∈ Tα)
    (hy : ∀ U ∈ 𝓝 y, ∃ R, ∀ p ∈ strip, R ≤ p.2 → g p ∈ U)
    (hx : ∀ U ∈ 𝓝 x, ∃ R, ∀ p ∈ strip, p.2 ≤ -R → g p ∈ U)
    -- charts that flatten the two sets
    (hflat₀ : ∀ z ∈ Tβ, ∃ c : OpenPartialHomeomorph X (Fin d → ℂ), z ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target ∧
      ∀ z' ∈ c.source, z' ∈ Tβ ↔ c z' ∈ realVectors d)
    (hflat₁ : ∀ z ∈ Tα, ∃ c : OpenPartialHomeomorph X (Fin d → ℂ), z ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target ∧
      ∀ z' ∈ c.source, z' ∈ Tα ↔ c z' ∈ realVectors d)
    -- the charts at the two ends
    (ex ey : OpenPartialHomeomorph X (Fin d → ℂ))
    (hex : AreSmoothCharts fun _ : Unit => ex) (hey : AreSmoothCharts fun _ : Unit => ey)
    (hxe : x ∈ ex.source ∧ ex x = 0) (hye : y ∈ ey.source ∧ ey y = 0)
    {Sx₀ Sx₁ Sy₀ Sy₁ : Submodule ℝ (Fin d → ℂ)}
    (hxflat : ∀ z ∈ ex.source, (z ∈ Tβ ↔ ex z ∈ Sx₀) ∧ (z ∈ Tα ↔ ex z ∈ Sx₁))
    (hyflat : ∀ z ∈ ey.source, (z ∈ Tβ ↔ ey z ∈ Sy₀) ∧ (z ∈ Tα ↔ ey z ∈ Sy₁))
    {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContDiff ℝ ∞ A)
    (hAinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (A s))
    (hA₀ : MapsTo (A 0) Sy₀ (realVectors d)) (hA₁ : MapsTo (A 1) Sy₁ (realVectors d)) :
    ∃ F O R, IsDiscCoordinates Tα Tβ x y g F O R ∧
      ∀ p : ℝ × ℝ, R < p.2 → ∀ z : X, ((p, z) ∈ O ↔ z ∈ ey.source) ∧
        (z ∈ ey.source → F (p, z) = A p.1 (ey z)) := by
  classical
  obtain ⟨Ry, hRy⟩ := hy _ (ey.open_source.mem_nhds hye.1)
  obtain ⟨Rx, hRx⟩ := hx _ (ex.open_source.mem_nhds hxe.1)
  set R₁ : ℝ := max 0 (max Ry Rx) with hR₁def
  have hR₁ : 0 ≤ R₁ := le_max_left _ _
  have hgy : ∀ p ∈ strip, R₁ ≤ p.2 → g p ∈ ey.source := fun p hp h =>
    hRy p hp (((le_max_left Ry Rx).trans (le_max_right 0 _)).trans h)
  have hgx : ∀ p ∈ strip, p.2 ≤ -R₁ → g p ∈ ex.source := fun p hp h =>
    hRx p hp (h.trans (neg_le_neg ((le_max_right Ry Rx).trans (le_max_right 0 _))))
  obtain ⟨ι, _, c₀, w₀, hc₀, hw₀, hsum₀, hsrc₀, hedge₀, hedge₁⟩ :=
    exists_middle_charts hg hg₀ hg₁ hflat₀ hflat₁ (R₁ + 2)
  -- all charts, weights and the sets on which they are used
  let c : ι ⊕ Bool → OpenPartialHomeomorph X (Fin d → ℂ) :=
    Sum.elim c₀ fun k => bif k then ey else ex
  let θy : ℝ → ℝ := stepAfter (R₁ + 1)
  let θx : ℝ → ℝ := fun t => stepAfter (R₁ + 1) (-t)
  let w : ι ⊕ Bool → ℝ × ℝ → ℝ := Sum.elim (fun i p => w₀ i p * (1 - θx p.2 - θy p.2))
    fun k p => bif k then θy p.2 else θx p.2
  let C : ι ⊕ Bool → Set (ℝ × ℝ) := Sum.elim
    (fun i => tsupport (w₀ i) ∩ {p | |p.2| ≤ R₁ + 2})
    fun k => bif k then {p | R₁ + 1 ≤ p.2} else {p | p.2 ≤ -(R₁ + 1)}
  have hθy : ∀ t, (t ≤ R₁ + 1 → θy t = 0) ∧ (R₁ + 2 ≤ t → θy t = 1) := fun t =>
    ⟨stepAfter_eq_zero, fun h => stepAfter_eq_one (by linarith)⟩
  have hθx : ∀ t, (-(R₁ + 1) ≤ t → θx t = 0) ∧ (t ≤ -(R₁ + 2) → θx t = 1) := fun t =>
    ⟨fun h => stepAfter_eq_zero (by linarith), fun h => stepAfter_eq_one (by linarith)⟩
  have hc : AreSmoothCharts c := by
    rintro (i | _ | _)
    exacts [hc₀ i, hex (), hey ()]
  have hwsm : ∀ i, ContDiff ℝ ∞ (w i) := by
    have h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => θy p.2 :=
      (contDiff_stepAfter _).comp contDiff_snd
    have h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => θx p.2 :=
      (contDiff_stepAfter _).comp contDiff_snd.neg
    rintro (i | _ | _)
    exacts [(hw₀ i).mul ((contDiff_const.sub h₂).sub h₁), h₂, h₁]
  have hCclosed : ∀ i, IsClosed (C i) := by
    rintro (i | _ | _)
    exacts [(isClosed_tsupport _).inter (isClosed_le continuous_snd.abs continuous_const),
      isClosed_le continuous_snd continuous_const, isClosed_le continuous_const continuous_snd]
  have hwC : ∀ i, tsupport (w i) ⊆ C i := by
    intro i
    refine closure_minimal (fun p hp => ?_) (hCclosed i)
    rcases i with i | _ | _
    · refine ⟨subset_tsupport _ (left_ne_zero_of_mul hp), ?_⟩
      by_contra h
      refine right_ne_zero_of_mul hp ?_
      have h' : R₁ + 2 < |p.2| := lt_of_not_ge h
      rcases lt_abs.1 h' with h | h
      · rw [(hθy p.2).2 h.le, (hθx p.2).1 (by linarith)]; ring
      · rw [(hθx p.2).2 (by linarith), (hθy p.2).1 (by linarith)]; ring
    · show p.2 ≤ -(R₁ + 1)
      by_contra h
      exact hp ((hθx p.2).1 (not_le.1 h).le)
    · show R₁ + 1 ≤ p.2
      by_contra h
      exact hp ((hθy p.2).1 (not_le.1 h).le)
  have hgC : ∀ i, ∀ p ∈ C i ∩ strip, g p ∈ (c i).source := by
    rintro (i | _ | _) p ⟨hpC, hp⟩
    exacts [hsrc₀ i p ⟨hpC.1, hp⟩,
      hgx p hp (le_trans (hpC : p.2 ≤ -(R₁ + 1)) (by linarith)),
      hgy p hp (le_trans (by linarith : R₁ ≤ R₁ + 1) hpC)]
  have hsum : ∀ p ∈ strip, ∑ i, w i p = 1 := by
    intro p hp
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [w, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, ← Finset.sum_mul]
    by_cases h : |p.2| ≤ R₁ + 2
    · rw [hsum₀ p ⟨hp.1, abs_le.1 h⟩]; ring
    · rcases lt_abs.1 (not_le.1 h) with h | h
      · rw [(hθy p.2).2 h.le, (hθx p.2).1 (by linarith)]; ring
      · rw [(hθx p.2).2 (by linarith), (hθy p.2).1 (by linarith)]; ring
  have hend : ∀ (k : Bool) (p : ℝ × ℝ),
      (bif k then R₁ + 2 ≤ p.2 else p.2 ≤ -(R₁ + 2)) →
        w (.inr k) p = 1 ∧ ∀ j ≠ Sum.inr k, w j p = 0 := by
    intro k p hp
    cases k <;> simp only [cond_true, cond_false] at hp
    · refine ⟨(hθx p.2).2 hp, ?_⟩
      rintro (i | _ | _) hj
      exacts [by simp [w, (hθx p.2).2 hp, (hθy p.2).1 (by linarith)], absurd rfl hj,
        (hθy p.2).1 (by linarith)]
    · refine ⟨(hθy p.2).2 hp, ?_⟩
      rintro (i | _ | _) hj
      exacts [by simp [w, (hθy p.2).2 hp, (hθx p.2).1 (by linarith)],
        (hθx p.2).1 (by linarith), absurd rfl hj]
  -- the frame
  set N := tangentProjector c w g with hN
  have hNend : ∀ (k : Bool) (p : ℝ × ℝ), p ∈ strip →
      (bif k then R₁ + 2 ≤ p.2 else p.2 ≤ -(R₁ + 2)) → ∀ ξ,
        N p ξ = Pi.single (Sum.inr k) (ξ (Sum.inr k)) := fun k p hp h ξ => by
    refine tangentProjector_single (hend k p h).1 (hend k p h).2 ?_ ξ
    cases k
    · exact hgx p hp ((show p.2 ≤ -(R₁ + 2) from h).trans (by linarith))
    · exact hgy p hp (le_trans (by linarith : R₁ ≤ R₁ + 2) (show R₁ + 2 ≤ p.2 from h))
  let top : ℝ → (ι ⊕ Bool → Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s =>
    (A s).comp (ContinuousLinearMap.proj (Sum.inr true))
  have htop : ContDiff ℝ ∞ top := hA.clm_comp contDiff_const
  set b : ℝ := R₁ + 4 with hb
  obtain ⟨Λ, hΛ, hΛinj, hΛmaps, hΛfix⟩ := exists_frame
    (contDiffOn_tangentProjector hc hwC hgC hsum hCclosed hwsm hg)
    (fun p hp v => tangentProjector_idem hc hwC hgC hsum hp v) (a := -b) (b := b) htop
    fun s hs v hv h0 => by
      rw [← hN, hNend true _ ⟨hs, mem_univ _⟩ (by simp [hb]; linarith)] at hv
      rw [← hv, hAinj s hs (a₁ := v (Sum.inr true)) (a₂ := 0) (by simpa [top] using h0),
        Pi.single_zero]
  obtain ⟨Λ', hΛ', hΛe⟩ := TR.exists_extension_strip hΛ
  set a : ℝ := R₁ + 3 with ha
  have ha₀ : 0 ≤ a := by linarith
  let frame : ℝ × ℝ → (ι ⊕ Bool → Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    stepAfter a p.2 • top p.1 + (1 - stepAfter a p.2) • Λ' (p.1, clampTime a p.2)
  have hframe : ContDiff ℝ ∞ frame :=
    (((contDiff_stepAfter a).comp contDiff_snd).smul (htop.comp contDiff_fst)).add
      ((contDiff_const.sub ((contDiff_stepAfter a).comp contDiff_snd)).smul
        (hΛ'.comp (contDiff_fst.prodMk ((contDiff_clampTime a).comp contDiff_snd))))
  -- the values along `g`, extended
  have hext : ∀ i, ∃ G : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ G ∧ ∀ p ∈ strip,
      G p = if g p ∈ (c i).source then w i p • c i (g p) else 0 := fun i =>
    exists_extension_weighted hg (hc i).1 (hwsm i) (hCclosed i) (hwC i) (hgC i)
  choose G hG hGe using hext
  let κ : ℝ → ℝ := fun t => 1 - stepAfter a t - stepAfter a (-t)
  let ξ : (ℝ × ℝ) × X → ι ⊕ Bool → Fin d → ℂ := fun q i =>
    (if q.2 ∈ (c i).source then w i q.1 • c i q.2 else 0) - κ q.1.2 • G i q.1
  let F : (ℝ × ℝ) × X → Fin d → ℂ := fun q => frame q.1 (ξ q)
  let O : Set ((ℝ × ℝ) × X) := {q | ∀ i, q.1 ∈ C i → q.2 ∈ (c i).source}
  have hO : IsOpen O := by
    have he : O = ⋂ i, ((Prod.fst : (ℝ × ℝ) × X → ℝ × ℝ) ⁻¹' (C i)ᶜ ∪
        Prod.snd ⁻¹' (c i).source) := by
      ext q; simp [O, imp_iff_not_or]
    rw [he]
    exact isOpen_iInter_of_finite fun i =>
      ((hCclosed i).isOpen_compl.preimage continuous_fst).union
        ((c i).open_source.preimage continuous_snd)
  have hwsrc : ∀ {q : (ℝ × ℝ) × X}, q ∈ O → ∀ {i}, w i q.1 ≠ 0 → q.2 ∈ (c i).source :=
    fun hq i hi => hq i (hwC i (subset_tsupport _ hi))
  -- far out the data do not depend on the time
  have hκ : ∀ t, a + 1 ≤ |t| → κ t = 0 := fun t h => by
    rcases le_abs.1 h with h | h
    · simp [κ, stepAfter_eq_one h, stepAfter_eq_zero (show -t ≤ a by linarith)]
    · simp [κ, stepAfter_eq_one (show a + 1 ≤ -t from h),
        stepAfter_eq_zero (show t ≤ a by linarith)]
  have hCend : ∀ (k : Bool) (p : ℝ × ℝ),
      (bif k then R₁ + 2 < p.2 else p.2 < -(R₁ + 2)) → ∀ i, p ∈ C i ↔ i = Sum.inr k := by
    intro k p hp i
    rcases i with i | j
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      have h₂ : |p.2| ≤ R₁ + 2 := h.2
      cases k <;> simp only [cond_true, cond_false] at hp <;> linarith [abs_le.1 h₂]
    · cases k <;> cases j <;> simp only [cond_true, cond_false] at hp <;>
        simp [C] <;> linarith
  have hξend : ∀ (k : Bool) (q : (ℝ × ℝ) × X),
      (bif k then a + 1 < q.1.2 else q.1.2 < -(a + 1)) → q.2 ∈ (c (.inr k)).source →
        ξ q = Pi.single (Sum.inr k) (c (.inr k) q.2) := by
    intro k q hq hsrc
    have h₁ : a + 1 ≤ |q.1.2| := by
      cases k <;> simp only [cond_true, cond_false] at hq
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl hq.le)
    obtain ⟨e₁, e₂⟩ := hend k q.1 (by
      cases k <;> simp only [cond_true, cond_false] at hq ⊢ <;> linarith)
    funext i
    rcases eq_or_ne i (Sum.inr k) with rfl | hi
    · simp [ξ, hκ _ h₁, hsrc, e₁]
    · simp [ξ, hκ _ h₁, e₂ i hi, Pi.single_eq_of_ne hi]
  have hframe_top : ∀ p : ℝ × ℝ, a + 1 ≤ p.2 → frame p = top p.1 := fun p h => by
    simp [frame, stepAfter_eq_one h]
  have hframe_low : ∀ p : ℝ × ℝ, p.2 ≤ a → frame p = Λ' (p.1, clampTime a p.2) := fun p h => by
    refine ContinuousLinearMap.ext fun v => ?_
    show stepAfter a p.2 • top p.1 v + (1 - stepAfter a p.2) • Λ' (p.1, clampTime a p.2) v = _
    rw [stepAfter_eq_zero h]
    simp
  have hframe_bot : ∀ p : ℝ × ℝ, p.2 ≤ -(a + 1) → frame p = Λ' (p.1, -a) := fun p h => by
    rw [hframe_low p (by linarith), (clampTime_eq ha₀).2.2.2.2 h]
  -- the derivative in the point
  have hderiv : ∀ (p : ℝ × ℝ) (z : X), (p, z) ∈ O → ∀ k, z ∈ (c k).source → ∀ v,
      coordDeriv (fun z => F (p, z)) z v =
        frame p fun i => w i p • coordDeriv (c i) z v := by
    intro p z hz k hk v
    refine coordDeriv_weighted hc hk (fun i hi => hwsrc hz hi)
      (κ := fun i => κ p.2 • G i p) ?_ v
    have hev : ∀ᶠ y in 𝓝 z, ∀ i, w i p ≠ 0 → y ∈ (c i).source :=
      eventually_all.2 fun i => by
        by_cases hi : w i p = 0
        · exact Eventually.of_forall fun y h => absurd hi h
        · exact mem_of_superset ((c i).open_source.mem_nhds (hwsrc hz hi)) fun y hy _ => hy
    filter_upwards [hev] with y hy
    refine congrArg (frame p) (funext fun i => ?_)
    rcases eq_or_ne (w i p) 0 with hi | hi
    · simp [ξ, hi]
    · simp [ξ, hy i hi]
  -- injective derivatives
  have hbij : ∀ {p : ℝ × ℝ} {z : X}, (p, z) ∈ O → (∀ v, frame p (fun i => w i p •
      coordDeriv (c i) z v) = 0 → v = 0) → (∃ k, z ∈ (c k).source) →
        Function.Bijective (coordDeriv (fun z => F (p, z)) z) := by
    rintro p z hz hinj ⟨k, hk⟩
    have hi : Function.Injective (coordDeriv (fun z => F (p, z)) z) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => hinj v ?_
      rwa [hderiv p z hz k hk] at hv
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := ((coordDeriv (fun z => F (p, z)) z :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)))).1 hi⟩
  -- on the strip the frame sees the vectors of one end component
  have hΛ'e : ∀ p ∈ strip, Λ' p = Λ p := fun p hp => (hΛe p hp).1
  have hfix : ∀ (k : Bool) (p : ℝ × ℝ), p ∈ strip →
      (bif k then R₁ + 2 ≤ p.2 else p.2 ≤ -(R₁ + 2)) → ∀ u : Fin d → ℂ,
        frame p (Pi.single (Sum.inr k) u) = 0 → u = 0 := by
    intro k p hp hk u hu
    have hsingle : ∀ q ∈ strip, (bif k then R₁ + 2 ≤ q.2 else q.2 ≤ -(R₁ + 2)) →
        N q (Pi.single (Sum.inr k) u) = Pi.single (Sum.inr k) u := fun q hq h => by
      rw [hNend k q hq h, Pi.single_eq_same]
    cases k <;> simp only [cond_true, cond_false] at hk hsingle
    · have ht : clampTime a p.2 ∈ Icc (-b) (-(R₁ + 2)) := by
        rcases le_total p.2 (-a) with h | h
        · obtain ⟨l₁, l₂⟩ := (clampTime_eq ha₀).2.2.2.1 h
          exact ⟨by linarith, by linarith⟩
        · rw [(clampTime_eq ha₀).1 (abs_le.2 ⟨h, by linarith⟩)]
          exact ⟨by linarith, hk⟩
      have hq : ((p.1, clampTime a p.2) : ℝ × ℝ) ∈ strip := ⟨hp.1, mem_univ _⟩
      rw [hframe_low p (by linarith), hΛ'e _ hq] at hu
      simpa using congrFun (hΛinj p.1 hp.1 _ ⟨ht.1, by linarith [ht.2]⟩ _
        (hsingle _ hq ht.2) hu) (Sum.inr false)
    · have ht : clampTime a p.2 ∈ Icc (R₁ + 2) b := by
        rcases le_total a p.2 with h | h
        · obtain ⟨l₁, l₂⟩ := (clampTime_eq ha₀).2.1 h
          exact ⟨by linarith, by linarith⟩
        · rw [(clampTime_eq ha₀).1 (abs_le.2 ⟨by linarith, h⟩)]
          exact ⟨hk, by linarith⟩
      have hq : ((p.1, clampTime a p.2) : ℝ × ℝ) ∈ strip := ⟨hp.1, mem_univ _⟩
      have he := hΛfix p.1 (clampTime a p.2) (Pi.single (Sum.inr true) u) fun t' ht' => by
        rw [uIcc_of_le ht.2] at ht'
        exact hsingle _ ⟨hp.1, mem_univ _⟩ (ht.1.trans ht'.1)
      simp only [frame, add_apply, smul_apply,
        hΛ'e _ hq, he, ← add_smul, add_sub_cancel, one_smul] at hu
      exact hAinj p.1 hp.1 (by simpa [top] using hu)
  -- membership of the edges
  have hedge : ∀ (e : ℝ) (T : Set X) (S : ι ⊕ Bool → Submodule ℝ (Fin d → ℂ)),
      e ∈ Icc (0 : ℝ) 1 → (∀ t, g (e, t) ∈ T) →
      (∀ i t, w i (e, t) ≠ 0 → ∀ z ∈ (c i).source, z ∈ T ↔ c i z ∈ S i) →
      MapsTo (A e) (S (Sum.inr true)) (realVectors d) →
      ∀ (t : ℝ) (z : X), ((e, t), z) ∈ O → z ∈ T → F ((e, t), z) ∈ realVectors d := by
    intro e T S he hgT hflat hAe t z hz hzT
    set Wset : Set (ι ⊕ Bool → Fin d → ℂ) :=
      {η | ∀ i, (∃ t, w i (e, t) ≠ 0) → η i ∈ S i} with hWset
    have hN' : ∀ t, MapsTo (N (e, t)) Wset Wset := fun t η hη i _ => by
      rcases eq_or_ne (w i (e, t)) 0 with h | h
      · simp [hN, tangentProjector_apply, h]
      · exact mapsTo_tangentProjector hc hwC hgC ⟨he, mem_univ _⟩ (hgT t)
          (fun j hj => hflat j t hj) (fun j hj => hη j ⟨t, hj⟩) i h
    have hy₁ : w (.inr true) (e, R₁ + 2) ≠ 0 := by
      rw [(hend true (e, R₁ + 2) le_rfl).1]; exact one_ne_zero
    have hmtop : MapsTo (top e) Wset (CR.realSubspace d : Set (Fin d → ℂ)) := fun η hη =>
      hAe (hη _ ⟨_, hy₁⟩)
    have hmid := hΛmaps e (clampTime a t) Wset _ (fun t' _ => hN' t') hmtop
    have hξ : ξ ((e, t), z) ∈ Wset := fun i hi => by
      obtain ⟨t', ht'⟩ := hi
      refine (S i).sub_mem ?_ ((S i).smul_mem _ ?_)
      · by_cases hzs : z ∈ (c i).source
        · simp only [hzs, if_true]
          exact (S i).smul_mem _ ((hflat i t' ht' z hzs).1 hzT)
        · simp [hzs]
      · rw [hGe i _ ⟨he, mem_univ _⟩]
        split_ifs with h
        · exact (S i).smul_mem _ ((hflat i t' ht' _ h).1 (hgT t))
        · exact (S i).zero_mem
    show frame (e, t) _ ∈ CR.realSubspace d
    simp only [frame, add_apply, smul_apply,
      hΛ'e (e, clampTime a t) ⟨he, mem_univ _⟩]
    exact (CR.realSubspace d).add_mem ((CR.realSubspace d).smul_mem _ (hmtop hξ))
      ((CR.realSubspace d).smul_mem _ (hmid hξ))
  refine ⟨F, O, a + 1, ⟨by linarith, hO, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- smoothness
    intro q hq
    refine (ContMDiffAt.contMDiffWithinAt ?_)
    have hfr : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ))
        𝓘(ℝ, (ι ⊕ Bool → Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ∞
        (fun q : (ℝ × ℝ) × X => frame q.1) q :=
      hframe.contMDiff.contMDiffAt.comp q contMDiffAt_fst
    refine hfr.clm_apply (contMDiffAt_pi_space.2 fun i => ?_)
    refine ContMDiffAt.sub ?_ ?_
    · by_cases hi : q.1 ∈ C i
      · have hsrc := hq i hi
        refine (((hwsm i).contMDiff.contMDiffAt.comp q contMDiffAt_fst).smul
          (((hc i).1.contMDiffAt ((c i).open_source.mem_nhds hsrc)).comp q
            contMDiffAt_snd)).congr_of_eventuallyEq ?_
        filter_upwards [((c i).open_source.preimage continuous_snd).mem_nhds hsrc] with r hr
        simp [mem_preimage.1 hr]
      · refine (contMDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [((hCclosed i).isOpen_compl.preimage continuous_fst).mem_nhds hi]
          with r hr
        simp [image_eq_zero_of_notMem_tsupport fun hm => hr (hwC i hm)]
    · exact ((((contDiff_const.sub (contDiff_stepAfter a)).sub
          ((contDiff_stepAfter a).comp contDiff_neg)).comp contDiff_snd).smul
        (hG i)).contMDiff.contMDiffAt.comp q contMDiffAt_fst
  · -- static at the end `y`
    intro p z t hp ht hz
    have h₁ := hCend true p (show R₁ + 2 < p.2 by linarith)
    have h₂ := hCend true (p.1, t) (show R₁ + 2 < t by linarith)
    have hs : z ∈ ey.source := hz (.inr true) ((h₁ _).2 rfl)
    refine ⟨fun i hi => hz i ((h₁ i).2 ((h₂ i).1 hi)), ?_⟩
    show frame p (ξ (p, z)) = frame (p.1, t) (ξ ((p.1, t), z))
    rw [hframe_top p hp.le, hframe_top (p.1, t) ht.le, hξend true (p, z) hp hs,
      hξend true ((p.1, t), z) ht hs]
  · -- static at the end `x`
    intro p z t hp ht hz
    have h₁ := hCend false p (show p.2 < -(R₁ + 2) by linarith)
    have h₂ := hCend false (p.1, t) (show t < -(R₁ + 2) by linarith)
    have hs : z ∈ ex.source := hz (.inr false) ((h₁ _).2 rfl)
    refine ⟨fun i hi => hz i ((h₁ i).2 ((h₂ i).1 hi)), ?_⟩
    show frame p (ξ (p, z)) = frame (p.1, t) (ξ ((p.1, t), z))
    rw [hframe_bot p hp.le, hframe_bot (p.1, t) ht.le, hξend false (p, z) hp hs,
      hξend false ((p.1, t), z) ht hs]
  · -- along `g`
    intro p hp
    have hgO : (p, g p) ∈ O := fun i hi => hgC i p ⟨hi, hp⟩
    obtain ⟨k, hk⟩ : ∃ k, w k p ≠ 0 := by
      by_contra! h0
      simpa [h0] using hsum p hp
    refine ⟨hgO, hbij hgO (fun v hv => ?_) ⟨k, hwsrc hgO hk⟩⟩
    obtain ⟨hfixed, hzero⟩ := tangentProjector_embed hc hwC hgC hsum hp v
    refine hzero ?_
    by_cases hmid : |p.2| ≤ a
    · obtain ⟨h₁, h₂⟩ := abs_le.1 hmid
      have hfr : frame p = Λ p := by
        rw [hframe_low p h₂, (clampTime_eq ha₀).1 hmid, hΛ'e p hp]
      rw [hfr] at hv
      exact hΛinj p.1 hp.1 p.2 ⟨by linarith, by linarith⟩ _ hfixed hv
    · obtain ⟨k', hk'⟩ : ∃ k : Bool, bif k then R₁ + 2 ≤ p.2 else p.2 ≤ -(R₁ + 2) := by
        rcases lt_abs.1 (not_le.1 hmid) with h | h
        · exact ⟨true, show R₁ + 2 ≤ p.2 by linarith⟩
        · exact ⟨false, show p.2 ≤ -(R₁ + 2) by linarith⟩
      have hs : (fun i => w i p • coordDeriv (c i) (g p) v) =
          Pi.single (Sum.inr k') (coordDeriv (c (Sum.inr k')) (g p) v) := by
        funext i
        rcases eq_or_ne i (Sum.inr k') with rfl | hi
        · simp [(hend k' p hk').1]
        · simp [(hend k' p hk').2 i hi, Pi.single_eq_of_ne hi]
      rw [hs] at hv ⊢
      rw [hfix k' p hp hk' _ hv, Pi.single_zero]
  · -- the end `y`
    intro p hp hpt
    have hyO : (p, y) ∈ O := fun i hi => by
      rw [(hCend true p (show R₁ + 2 < p.2 by linarith) i).1 hi]; exact hye.1
    refine ⟨hyO, ?_, hbij hyO (fun v hv => ?_) ⟨.inr true, hye.1⟩⟩
    · show frame p (ξ (p, y)) = 0
      rw [hξend true (p, y) hpt hye.1]
      simp [c, hye.2]
    · have hk : R₁ + 2 ≤ p.2 := by linarith
      have hs : (fun i => w i p • coordDeriv (c i) y v) =
          Pi.single (Sum.inr true) (coordDeriv (c (Sum.inr true)) y v) := by
        funext i
        rcases eq_or_ne i (Sum.inr true) with rfl | hi
        · simp [(hend true p hk).1]
        · simp [(hend true p hk).2 i hi, Pi.single_eq_of_ne hi]
      rw [hs] at hv
      exact (map_eq_zero_iff _ (injective_mfderiv_chart hc hye.1)).1 (hfix true p hp hk _ hv)
  · -- the end `x`
    intro p hp hpt
    have hxO : (p, x) ∈ O := fun i hi => by
      rw [(hCend false p (show p.2 < -(R₁ + 2) by linarith) i).1 hi]; exact hxe.1
    refine ⟨hxO, ?_, hbij hxO (fun v hv => ?_) ⟨.inr false, hxe.1⟩⟩
    · show frame p (ξ (p, x)) = 0
      rw [hξend false (p, x) hpt hxe.1]
      simp [c, hxe.2]
    · have hk : p.2 ≤ -(R₁ + 2) := by linarith
      have hs : (fun i => w i p • coordDeriv (c i) x v) =
          Pi.single (Sum.inr false) (coordDeriv (c (Sum.inr false)) x v) := by
        funext i
        rcases eq_or_ne i (Sum.inr false) with rfl | hi
        · simp [(hend false p hk).1]
        · simp [(hend false p hk).2 i hi, Pi.single_eq_of_ne hi]
      rw [hs] at hv
      exact (map_eq_zero_iff _ (injective_mfderiv_chart hc hxe.1)).1 (hfix false p hp hk _ hv)
  · -- the edge `s = 0`
    refine hedge 0 Tβ (Sum.elim (fun _ => CR.realSubspace d) fun k => bif k then Sy₀ else Sx₀)
      (left_mem_Icc.2 zero_le_one) hg₀ ?_ hA₀
    rintro (i | _ | _) t h z hz
    exacts [hedge₀ i t (left_ne_zero_of_mul h) z hz, (hxflat z hz).1, (hyflat z hz).1]
  · -- the edge `s = 1`
    refine hedge 1 Tα (Sum.elim (fun _ => CR.realSubspace d) fun k => bif k then Sy₁ else Sx₁)
      (right_mem_Icc.2 zero_le_one) hg₁ ?_ hA₁
    rintro (i | _ | _) t h z hz
    exacts [hedge₁ i t (left_ne_zero_of_mul h) z hz, (hxflat z hz).2, (hyflat z hz).2]
  · -- zero at the end `y`, also off the strip
    intro p hpt
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [(hCend true p (show R₁ + 2 < p.2 by linarith) i).1 hi]
      exact hye.1
    · show frame p (ξ (p, y)) = 0
      rw [hξend true (p, y) hpt hye.1]
      simp [c, hye.2]
  · -- zero at the end `x`, also off the strip
    intro p hpt
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [(hCend false p (show p.2 < -(R₁ + 2) by linarith) i).1 hi]
      exact hxe.1
    · show frame p (ξ (p, x)) = 0
      rw [hξend false (p, x) hpt hxe.1]
      simp [c, hxe.2]
  · -- the prescribed end
    intro p hp z
    have h₁ := hCend true p (show R₁ + 2 < p.2 by linarith)
    refine ⟨⟨fun h => h (.inr true) ((h₁ _).2 rfl), fun h i hi => by rw [(h₁ i).1 hi]; exact h⟩,
      fun h => ?_⟩
    show frame p (ξ (p, z)) = _
    rw [hframe_top p hp.le, hξend true (p, z) hp h]
    simp [top, c]

end FloerAnalysis.GLUA
