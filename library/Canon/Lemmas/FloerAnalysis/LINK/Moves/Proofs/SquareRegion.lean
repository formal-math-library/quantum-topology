/-
Regions off axes of a surface and axes inside connected regions of the plane.
-/
import Canon.Lemmas.FloerAnalysis.BP.SqueezedSegment
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.Manifold.SupportedHomogeneity

/-!
# Regions off axes

An axis is the core of discs in any of its neighbourhoods, so a connected open set of a surface
stays connected without finitely many disjoint axes.  In a connected open set of the plane any two
points are joined by an axis which is a given straight segment near its one end.

## Main results

* `FloerAnalysis.Link.exists_axisDisc`: thin discs about an axis.
* `FloerAnalysis.Link.isPreconnected_diff_axisSet`: the complement of axes stays connected.
* `FloerAnalysis.Link.exists_straightEndAxis`: axes with a straight end in connected open sets of the plane.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- The axis is compact. -/
theorem isCompact_axisSeg : IsCompact axisSeg :=
  isCompact_Icc.image Complex.continuous_ofReal

/-- The axis is in the closed unit disc. -/
theorem axisSeg_subset_closedBall : axisSeg ⊆ closedBall (0 : ℂ) 1 := by
  rintro _ ⟨x, hx, rfl⟩
  simpa [Complex.norm_real] using abs_le.2 hx

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The axis of a disc is compact. -/
theorem isCompact_image_axisSeg {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O) (hO : axisSeg ⊆ O) :
    IsCompact (ψ '' axisSeg) :=
  isCompact_axisSeg.image_of_continuousOn (h.contMDiffOn.continuousOn.mono hO)

/-- Finitely many axes form a compact set. -/
theorem IsAxes.isCompact_axisSet {k : ℕ} {x y : Fin k → S} {A : Set S} {ξ : Fin k → ℂ → S}
    (h : IsAxes x y A ξ) : IsCompact (axisSet ξ) :=
  isCompact_iUnion fun i =>
    let ⟨_, hO, hs⟩ := h.isDisc i
    isCompact_image_axisSeg hO hs

/-- **Thin discs about an axis.**  In every neighbourhood of the axis of a disc there is the
closed disc of radius two of a disc with the same axis. -/
theorem exists_axisDisc [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O)
    (hO : axisSeg ⊆ O) {W : Set S} (hW : IsOpen W) (hψW : ψ '' axisSeg ⊆ W) :
    ∃ (φ : ℂ → S) (O' : Set ℂ), BP.IsDisc φ O' ∧ closedBall (0 : ℂ) 2 ⊆ O' ∧ φ (-1) = ψ (-1) ∧
      φ 1 = ψ 1 ∧ φ '' axisSeg = ψ '' axisSeg ∧ φ '' closedBall (0 : ℂ) 2 ⊆ W := by
  have hmem : ∀ x ∈ Icc (-1 : ℝ) 1, (x : ℂ) ∈ O := fun x hx => hO ⟨x, hx, rfl⟩
  obtain ⟨δ, hδ, hδ'⟩ := h.exists_tube (C := univ) (p := fun z => ψ z ∈ W) (by norm_num) hmem
    fun x hx => by
      filter_upwards [(h.contMDiffOn.continuousOn.continuousAt (h.isOpen.mem_nhds (hmem x hx))
        ).eventually_mem (hW.mem_nhds (hψW ⟨x, ⟨x, hx, rfl⟩, rfl⟩))] with z hz _ using hz
  have hmap : ∀ z ∈ closedBall (0 : ℂ) 2,
      BP.squeeze δ (δ / 2) z ∈ O ∧ ψ (BP.squeeze δ (δ / 2) z) ∈ W := fun z hz => by
    obtain ⟨h1, h2⟩ := BP.squeeze_mem_rect hδ le_rfl (half_pos hδ) (by linarith) hz
    obtain ⟨h3, h4⟩ := hδ' (BP.squeeze δ (δ / 2) z)
      ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩ h2
    exact ⟨h3, h4 trivial⟩
  refine ⟨ψ ∘ BP.squeeze δ (δ / 2), _, h.comp_squeeze hδ (half_pos hδ),
    fun z hz => (hmap z hz).1, ?_, ?_, ?_, ?_⟩
  · simpa [BP.segmentMap_neg_one hδ] using congrArg ψ (BP.squeeze_ofReal δ (δ / 2) (-1))
  · simpa [BP.segmentMap_one hδ] using congrArg ψ (BP.squeeze_ofReal δ (δ / 2) 1)
  · rw [image_comp]
    refine congrArg (ψ '' ·) (Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨BP.segmentMap δ x, ⟨?_, ?_⟩, (BP.squeeze_ofReal _ _ _).symm⟩
      · simpa [BP.segmentMap_neg_one hδ] using (BP.strictMono_segmentMap hδ).monotone hx.1
      · simpa [BP.segmentMap_one hδ] using (BP.strictMono_segmentMap hδ).monotone hx.2
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
        (BP.contDiff_segmentMap δ).continuous.continuousOn
        (show y ∈ Icc (BP.segmentMap δ (-1)) (BP.segmentMap δ 1) by
          rwa [BP.segmentMap_neg_one hδ, BP.segmentMap_one hδ])
      exact ⟨x, ⟨x, hx, rfl⟩, BP.squeeze_ofReal _ _ _⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hmap z hz).2

/-- An axis inside a connected open set does not cut it. -/
theorem isPreconnected_diff_image_axisSeg [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] {ψ : ℂ → S}
    {O : Set ℂ} (h : BP.IsDisc ψ O) (hO : axisSeg ⊆ O) {U : Set S} (hUo : IsOpen U)
    (hU : IsPreconnected U) (hψU : ψ '' axisSeg ⊆ U) :
    IsPreconnected (U \ ψ '' axisSeg) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨φ, O', hφ, hO', -, -, hax, hW⟩ := exists_axisDisc h hO
    (hUo.sdiff ((finite_singleton y).insert x).isClosed) fun p hp => ⟨hψU hp, by
      rintro (rfl | rfl)
      exacts [hx.2 hp, hy.2 hp]⟩
  have hb : closedBall (0 : ℂ) (3 / 2) ⊆ closedBall 0 2 := closedBall_subset_closedBall (by norm_num)
  refine ⟨U \ φ '' closedBall 0 (3 / 2), fun p hp => ⟨hp.1, fun hpA => hp.2 ?_⟩,
    ⟨hx.1, fun hm => (hW (image_mono hb hm)).2 (mem_insert _ _)⟩,
    ⟨hy.1, fun hm => (hW (image_mono hb hm)).2 (mem_insert_of_mem _ rfl)⟩,
    hφ.isPreconnected_diff_image_closedBall (by norm_num) (show (3 / 2 : ℝ) < 2 by norm_num)
      (ball_subset_closedBall.trans hO') hU
      ((image_mono ball_subset_closedBall).trans (hW.trans sdiff_subset))⟩
  rw [← hax] at hpA
  exact image_mono (axisSeg_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) hpA

/-- **Finitely many disjoint axes inside a connected open set do not cut it.** -/
theorem isPreconnected_diff_axisSet [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] {k : ℕ}
    {ξ : Fin k → ℂ → S} (s : Set (Fin k))
    (hξ : ∀ i ∈ s, ∃ O, BP.IsDisc (ξ i) O ∧ axisSeg ⊆ O)
    (hd : s.Pairwise fun i j => Disjoint (ξ i '' axisSeg) (ξ j '' axisSeg))
    {U : Set S} (hUo : IsOpen U) (hU : IsPreconnected U) (hξU : ∀ i ∈ s, ξ i '' axisSeg ⊆ U) :
    IsOpen (U \ ⋃ i ∈ s, ξ i '' axisSeg) ∧ IsPreconnected (U \ ⋃ i ∈ s, ξ i '' axisSeg) := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => simpa using ⟨hUo, hU⟩
  | @insert a t hat _ ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hξ i (mem_insert_of_mem _ hi))
      (hd.mono (subset_insert _ _)) fun i hi => hξU i (mem_insert_of_mem _ hi)
    obtain ⟨O, hO, hs⟩ := hξ a (mem_insert _ _)
    rw [biUnion_insert, union_comm, ← sdiff_sdiff]
    refine ⟨h1.sdiff (isCompact_image_axisSeg hO hs).isClosed,
      isPreconnected_diff_image_axisSeg hO hs h1 h2 fun p hp => ⟨hξU a (mem_insert _ _) hp, ?_⟩⟩
    simp only [mem_iUnion, not_exists]
    exact fun i hi hpi => disjoint_left.1 (hd (mem_insert a t) (mem_insert_of_mem _ hi)
      fun e => hat (e ▸ hi)) hp hpi

end Surface

/-- A non-constant complex affine map is a disc of the plane. -/
theorem isDisc_affine {b v : ℂ} (hv : v ≠ 0) : BP.IsDisc (fun z : ℂ => b + z * v) univ := by
  have hc : ContDiff ℝ ∞ fun z : ℂ => b + z * v := contDiff_const.add (contDiff_id.mul contDiff_const)
  refine ⟨isOpen_univ, hc.contMDiff.contMDiffOn,
    fun x _ y _ e => mul_right_cancel₀ hv (add_left_cancel e), fun z _ => ?_⟩
  have hd : HasDerivAt (fun z : ℂ => b + z * v) v z := by
    simpa using ((hasDerivAt_id z).mul_const v).const_add b
  refine BP.det_mfderiv_pos_of_complex hd.differentiableAt.mdifferentiableAt ?_
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  exact mul_left_injective₀ hv

/-- A disc of the plane moved by a stage of a supported family is a disc. -/
theorem isDisc_comp_family {Θ : ℝ → ℂ → ℂ} {U : Set ℂ} (h : Manifold.IsSupportedFamily U Θ)
    (t : ℝ) {β : ℂ → ℂ} {O : Set ℂ} (hβ : BP.IsDisc β O) : BP.IsDisc (Θ t ∘ β) O :=
  ⟨hβ.isOpen, (h.contDiff t).contMDiff.comp_contMDiffOn hβ.contMDiffOn,
    fun x hx y hy e => hβ.injOn hx hy ((h.bijective t).1 e), fun z hz =>
      BP.det_mfderiv_comp_pos (hβ.mdifferentiableAt hz)
        (mdifferentiableAt_iff_differentiableAt.2 ((h.contDiff t).differentiable (by simp) _))
        (hβ.det_pos z hz) (by rw [mfderiv_eq_fderiv]; exact h.det_fderiv_pos t _)⟩

/-- **An axis with a straight end.**  In a connected open set of the plane which holds the segment
from `q` to `b` there is an axis from any point `a` off it to `b` which runs straight on all of the
segment that is at least the proportion `(1 + m) / 2` of the way from `q`. -/
theorem exists_straightEndAxis {W : Set ℂ} (hWo : IsOpen W) (hW : IsPreconnected W) {a b q : ℂ} (hqb : q ≠ b)
    (hseg : segment ℝ q b ⊆ W) (haW : a ∈ W) (ha : a ∉ segment ℝ q b) {m : ℝ} (hm : -1 < m)
    (hm1 : m < 1) :
    ∃ β : ℂ → ℂ, BP.IsDisc β univ ∧ β (-1) = a ∧ β 1 = b ∧ β '' axisSeg ⊆ W ∧
      ∀ u ∈ Icc m 1, β u = b + ((u - 1) / 2 : ℝ) • (b - q) := by
  have hv : (b - q) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hqb.symm) two_ne_zero
  set L : ℂ → ℂ := fun z => b + (z - 1) * ((b - q) / 2) with hL
  have hLd : BP.IsDisc L univ := by
    have e : L = fun z => (b - (b - q) / 2) + z * ((b - q) / 2) := funext fun z => by
      simp only [hL]; ring
    rw [e]
    exact isDisc_affine hv
  have hLr : ∀ u : ℝ, L u = b + ((u - 1) / 2 : ℝ) • (b - q) := fun u => by
    simp only [hL, Complex.real_smul]; push_cast; ring
  have hLseg : ∀ u ∈ Icc (-1 : ℝ) 1, L u ∈ segment ℝ q b := fun u hu => by
    refine ⟨(1 - u) / 2, (1 + u) / 2, by linarith [hu.2], by linarith [hu.1], by ring, ?_⟩
    simp only [hL, Complex.real_smul]; push_cast; ring
  -- the straight end as an axis
  set R : ℂ → ℂ := fun z => L (((1 + m) / 2 : ℝ)) + z * (((1 - m) / 2 : ℝ) * ((b - q) / 2))
  have hR : R '' axisSeg = (fun u : ℝ => L u) '' Icc m 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨(1 + m) / 2 + (1 - m) / 2 * x,
        ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, ?_⟩
      simp only [R, hL]; push_cast; ring
    · rintro _ ⟨u, hu, rfl⟩
      have hne : (1 - m : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.2 hm1.ne')
      refine ⟨((2 * u - 1 - m) / (1 - m) : ℝ), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rw [le_div_iff₀ (by linarith)]; linarith [hu.1]
      · rw [div_le_iff₀ (by linarith)]; linarith [hu.2]
      · simp only [R, hL]; push_cast; field_simp; ring
  have hRd : BP.IsDisc R univ :=
    isDisc_affine (mul_ne_zero (by exact_mod_cast (div_pos (sub_pos.2 hm1) two_pos).ne') hv)
  have hRW : R '' axisSeg ⊆ W := by
    rw [hR]
    rintro _ ⟨u, hu, rfl⟩
    exact hseg (hLseg u ⟨by linarith [hu.1], hu.2⟩)
  have hWR : IsPreconnected (W \ R '' axisSeg) :=
    isPreconnected_diff_image_axisSeg hRd (subset_univ _) hWo hW hRW
  have hWRo : IsOpen (W \ R '' axisSeg) :=
    hWo.sdiff (isCompact_image_axisSeg hRd (subset_univ _)).isClosed
  have hq : q = L (-1) := by simp only [hL]; ring
  obtain ⟨Θ, hΘ, hΘq⟩ := Manifold.exists_isSupportedFamily_apply_eq hWRo hWR (x := q) (y := a)
    ⟨hseg (left_mem_segment ℝ q b), by
      rw [hR, hq]
      rintro ⟨u, hu, e⟩
      have := congrArg Complex.re (hLd.injOn (mem_univ _) (mem_univ _) e)
      simp at this
      linarith [hu.1]⟩
    ⟨haW, by
      rw [hR]
      rintro ⟨u, hu, e⟩
      exact ha (e ▸ hLseg u ⟨by linarith [hu.1], hu.2⟩)⟩
  have hfix : ∀ u ∈ Icc m 1, (Θ 1 ∘ L) u = b + ((u - 1) / 2 : ℝ) • (b - q) := fun u hu => by
    rw [comp_apply, hΘ.eq_of_notMem 1 fun h => h.2 (hR ▸ ⟨u, hu, rfl⟩), hLr]
  refine ⟨Θ 1 ∘ L, isDisc_comp_family hΘ 1 hLd, by rw [comp_apply, ← hq, hΘq], ?_, ?_, hfix⟩
  · simpa using hfix 1 ⟨hm1.le, le_rfl⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    by_cases hmem : L x ∈ R '' axisSeg
    · rw [comp_apply, hΘ.eq_of_notMem 1 fun h => h.2 hmem]
      exact hRW hmem
    · exact (hΘ.mapsTo 1 ⟨hseg (hLseg x hx), hmem⟩).1

end FloerAnalysis.Link

end
