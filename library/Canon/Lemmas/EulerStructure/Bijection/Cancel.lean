/-
Changing the zeros of a vector field in a chart ball.
-/
import Canon.Lemmas.EulerStructure.Bijection.ChartBall
import Canon.Lemmas.EulerStructure.Bijection.Dipole
import Canon.Lemmas.EulerStructure.Bijection.Hopf
import Canon.Lemmas.EulerStructure.Correspondence.Linked
import Canon.Lemmas.EulerStructure.Correspondence.Perturb

/-!
# Changing the zeros of a vector field in a chart ball

A regular vector field is changed on a compact part of a chart by changing the map which it is in
the chart.  So a pair of zeros with opposite indices can be created in a chart ball, at two given
points, and all zeros in the ball can be removed when their indices add up to zero.

## Main results

* `VectorFieldTrace.exists_regularOff_fieldIn_eq`: changing a regular field in a chart.
* `VectorFieldTrace.IsChartBall.exists_dipole`: creating two zeros.
* `VectorFieldTrace.IsChartBall.exists_cancel`: removing the zeros.
-/

universe u

open Set Filter Bundle Metric Module AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {g w₀ : ∀ x : M, TangentSpace I x} {C V : Set M} {c p q : M} {B K : Set E} {F : E → E}

/-- The zeros of a field in a chart. -/
theorem inter_preimage_fieldIn (hB : B ⊆ (extChartAt I c).target) :
    B ∩ fieldIn I c g ⁻¹' {0} = extChartAt I c ''
      ((extChartAt I c).source ∩ extChartAt I c ⁻¹' B ∩ {x | g x = 0}) := by
  ext y
  constructor
  · rintro ⟨hy, h0⟩
    have h1 := (extChartAt I c).map_target (hB hy)
    have h2 := (extChartAt I c).right_inv (hB hy)
    exact ⟨(extChartAt I c).symm y, ⟨⟨h1, mem_preimage.2 (by rwa [h2])⟩,
      (fieldIn_eq_zero_iff h1).1 (by rwa [h2])⟩, h2⟩
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨hx.2, (fieldIn_eq_zero_iff hx.1).2 h0⟩

variable [IsManifold I ∞ M]

/-- A vector function of a chart which is smooth at a point is a smooth field there. -/
theorem contMDiffAt_chartField {x : M} (hx : x ∈ (extChartAt I c).source)
    (hF : ContDiffAt ℝ ∞ F (extChartAt I c x)) :
    ContMDiffAt I I.tangent ∞ (fun x => (⟨x, chartField I c F x⟩ : TangentBundle I M)) x := by
  have hs : x ∈ (trivializationAt E (TangentSpace I) c).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  refine ((trivializationAt E (TangentSpace I) c).contMDiffAt_section_iff hs).2
    ((hF.contMDiffAt.comp x (contMDiffAt_extChartAt'
      (extChartAt_source I c ▸ hx))).congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_extChartAt_source (I := I) c).mem_nhds hx] with z hz
  exact tangentCoordChange_chartField hz

/-- A regular field read in a chart is smooth over the interior. -/
theorem IsRegular.contDiffOn_fieldIn (hg : IsRegular I g)
    (hB : B ⊆ interior (extChartAt I c).target) : ContDiffOn ℝ ∞ (fieldIn I c g) B := fun y hy => by
  have h1 := (extChartAt I c).map_target (interior_subset (hB hy))
  have h2 := (extChartAt I c).right_inv (interior_subset (hB hy))
  have := hg.contDiffAt h1 ((isInteriorPoint_iff_extChartAt I h1).2 (h2.symm ▸ hB hy))
  exact (h2 ▸ this).contDiffWithinAt

/-- The signed number of zeros in a chart is the sum of the indices. -/
theorem IsRegular.finsum_sign_fieldIn (hg : IsRegular I g) (hB : B ⊆ (extChartAt I c).target) :
    ∑ᶠ y ∈ B ∩ fieldIn I c g ⁻¹' {0}, (SignType.sign (fderiv ℝ (fieldIn I c g) y).det : ℤ) =
      ∑ᶠ x ∈ (extChartAt I c).source ∩ extChartAt I c ⁻¹' B, index I g x := by
  rw [inter_preimage_fieldIn hB,
    finsum_mem_image ((extChartAt I c).injOn.mono fun x hx => hx.1.1),
    finsum_mem_congr rfl fun x hx => (hg.index_eq_sign hx.1.1 hx.2).symm]
  refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩,
    fun hx => ⟨⟨hx.1, ?_⟩, hx.2⟩⟩)
  by_contra h0
  exact hx.2 (index_eq_zero h0)

variable [T2Space M]

/-- **Changing a regular field in a chart.**  The map which the field is in the chart is changed on
a compact set, with nondegenerate zeros there. -/
theorem exists_regularOff_fieldIn_eq (hB : IsOpen B) (hBc : B ⊆ (extChartAt I c).target)
    (hBC : (extChartAt I c).source ∩ extChartAt I c ⁻¹' B ⊆ C) (hg : g ∈ regularOff w₀ C)
    (hF : ContDiffOn ℝ ∞ F B) (hK : IsCompact K) (hKB : K ⊆ B)
    (h : ∀ y ∉ K, F y = fieldIn I c g y) (hdet : ∀ y ∈ K, F y = 0 → (fderiv ℝ F y).det ≠ 0) :
    ∃ g' ∈ regularOff w₀ C, IsCompact ((extChartAt I c).source ∩ extChartAt I c ⁻¹' K) ∧
      (∀ x ∉ (extChartAt I c).source ∩ extChartAt I c ⁻¹' K, g' x = g x) ∧
      ∀ x ∈ (extChartAt I c).source, fieldIn I c g' (extChartAt I c x) = F (extChartAt I c x) := by
  classical
  set e := extChartAt I c with he
  set L := e.source ∩ e ⁻¹' K with hL
  have hLc : IsCompact L := by
    rw [hL, ← e.symm_image_eq_source_inter_preimage (hKB.trans hBc)]
    exact hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono (hKB.trans hBc))
  let g' : ∀ x : M, TangentSpace I x := fun x => if x ∈ L then chartField I c F x else g x
  have hoff : ∀ x ∉ L, g' x = g x := fun x hx => if_neg hx
  have hfield : ∀ x ∈ e.source, fieldIn I c g' (e x) = F (e x) := fun x hx => by
    by_cases hxL : x ∈ L
    · rw [fieldIn_extChartAt hx, show g' x = _ from if_pos hxL, tangentCoordChange_chartField hx]
    · rw [h _ fun hK' => hxL ⟨hx, hK'⟩, fieldIn_extChartAt hx, fieldIn_extChartAt hx, hoff x hxL]
  have hin : ∀ x ∈ e.source, g' x = chartField I c F x := fun x hx =>
    tangentCoordChange_injective ⟨mem_extChartAt_source x, hx⟩ ((fieldIn_extChartAt hx).symm.trans
      ((hfield x hx).trans (tangentCoordChange_chartField hx).symm))
  have hLi : ∀ x ∈ L, I.IsInteriorPoint x := fun x hx =>
    (isInteriorPoint_iff_extChartAt I hx.1).2 (interior_maximal hBc hB (hKB hx.2))
  refine ⟨g', ⟨⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩, hLc, hoff, hfield⟩
  · by_cases hx : x ∈ L
    · refine (contMDiffAt_chartField hx.1
        (hF.contDiffAt (hB.mem_nhds (hKB hx.2)))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source (I := I) c).mem_nhds hx.1] with z hz
      rw [hin z hz]
    · refine (hg.1.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds hx] with z hz
      rw [hoff z hz]
  · by_cases hxL : x ∈ L
    · exact hLi x hxL
    · exact hg.1.isInteriorPoint x ((hoff x hxL).symm.trans hx)
  · by_cases hxL : x ∈ L
    · have h3 : fieldIn I c g' =ᶠ[𝓝 (e x)] F := by
        filter_upwards [hB.mem_nhds (hKB hxL.2)] with z hz
        have := hfield _ (e.map_target (hBc hz))
        rwa [e.right_inv (hBc hz)] at this
      have h4 := (hF.contDiffAt (hB.mem_nhds (hKB hxL.2))).differentiableAt (by simp)
      rw [index_eq_sign hxL.1 (hLi x hxL) hx (h4.congr_of_eventuallyEq h3), h3.fderiv_eq]
      exact coe_sign_ne_zero (hdet _ hxL.2
        ((hfield x hxL.1).symm.trans ((fieldIn_eq_zero_iff hxL.1).2 hx)))
    · rw [index_congr (w' := g)]
      · exact hg.1.index_ne_zero x ((hoff x hxL).symm.trans hx)
      · filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds hxL] with z hz using hoff z hz
  · exact (hoff x fun hxL => hx (hBC ⟨hxL.1, hKB hxL.2⟩)).trans (hg.2 x hx)

variable [FiniteDimensional ℝ E] [CompactSpace M]

omit [T2Space M] in
/-- A regular field on a compact manifold has finitely many zeros in a chart. -/
theorem IsRegular.finite_inter_preimage_fieldIn (hg : IsRegular I g)
    (hB : B ⊆ (extChartAt I c).target) : (B ∩ fieldIn I c g ⁻¹' {0}).Finite := by
  rw [inter_preimage_fieldIn hB]
  exact (hg.finite_zeros.subset inter_subset_right).image _

/-- **Hopf's theorem in a chart ball.**  The zeros of a regular field in a chart ball are removed
when their indices add up to zero. -/
theorem IsChartBall.exists_cancel (hV : IsChartBall I V) (hVC : V ⊆ C) (hg : g ∈ regularOff w₀ C)
    (h : ∑ᶠ x ∈ V, index I g x = 0) :
    ∃ g' ∈ regularOff w₀ C, (∃ K ⊆ V, IsCompact K ∧ ∀ x ∉ K, g' x = g x) ∧
      ∀ x ∈ V, g' x ≠ 0 := by
  obtain ⟨c, y, r, hr, hy, rfl⟩ := hV
  have hB := ball_subset_closedBall.trans hy
  have hBt := hB.trans interior_subset
  obtain ⟨F, K, hK, hKB, hF, hFK, hF0⟩ := EulerVect.exists_contDiffOn_forall_ne_zero isOpen_ball
    (convex_ball y r) (hg.1.contDiffOn_fieldIn hB) (hg.1.finite_inter_preimage_fieldIn hBt)
    (fun z hz h0 => by
      obtain ⟨x, hx, rfl⟩ := (inter_preimage_fieldIn (g := g) hBt).le ⟨hz, h0⟩
      exact hg.1.det_ne_zero hx.1.1 hx.2) ((hg.1.finsum_sign_fieldIn hBt).trans h)
  obtain ⟨g', hg', hL, hg'g, hg'F⟩ := exists_regularOff_fieldIn_eq isOpen_ball hBt hVC hg hF hK hKB
    hFK fun z hz h0 => (hF0 z (hKB hz) h0).elim
  exact ⟨g', hg', ⟨_, inter_subset_inter_right _ (preimage_mono hKB), hL, hg'g⟩,
    fun x hx h0 => hF0 _ hx.2 ((hg'F _ hx.1).symm.trans ((fieldIn_eq_zero_iff hx.1).2 h0))⟩

/-- **New zeros.**  A regular field can be changed in a chart ball so as to have two more zeros, at
given points, with opposite indices. -/
theorem IsChartBall.exists_dipole (hE : 1 < finrank ℝ E) (hV : IsChartBall I V) (hVC : V ⊆ C)
    (hg : g ∈ regularOff w₀ C) (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q) (hgp : g p ≠ 0)
    (hgq : g q ≠ 0) :
    ∃ g' ∈ regularOff w₀ C, (∃ K ⊆ V, IsCompact K ∧ ∀ x ∉ K, g' x = g x) ∧
      (∀ x, g' x = 0 ↔ g x = 0 ∨ x = p ∨ x = q) ∧
      zeroChain I g' = zeroChain I g + pointChain q - pointChain p := by
  classical
  obtain ⟨c, y, r, hr, hy, rfl⟩ := hV
  have hB := ball_subset_closedBall.trans hy
  have hBt := hB.trans interior_subset
  set e := extChartAt I c
  obtain ⟨F, K, hK, hKB, hK0, hF, hFK, hpK, hqK, hF0, hFp, hFq⟩ := EulerVect.exists_dipole hE
    isOpen_ball (convex_ball y r).isPreconnected (hg.1.contDiffOn_fieldIn hB)
    (hg.1.finite_inter_preimage_fieldIn hBt)
    (fun h => hpq (e.injOn hp.1 hq.1 h)) hp.2 hq.2
    (fun h => hgp ((fieldIn_eq_zero_iff hp.1).1 h)) fun h => hgq ((fieldIn_eq_zero_iff hq.1).1 h)
  obtain ⟨g', hg', hL, hg'g, hg'F⟩ := exists_regularOff_fieldIn_eq isOpen_ball hBt hVC hg hF hK hKB
    hFK fun z hz h0 => by
      rcases (hF0 z hz).1 h0 with rfl | rfl
      exacts [hFp.ne, hFq.ne']
  have hpL : p ∈ e.source ∩ e ⁻¹' K := ⟨hp.1, interior_subset (s := K) hpK⟩
  have hqL : q ∈ e.source ∩ e ⁻¹' K := ⟨hq.1, interior_subset (s := K) hqK⟩
  have hgL : ∀ x ∈ e.source ∩ e ⁻¹' K, g x ≠ 0 := fun x hx h =>
    hK0 _ hx.2 ((fieldIn_eq_zero_iff hx.1).2 h)
  have hg'L : ∀ x ∈ e.source ∩ e ⁻¹' K, g' x = 0 ↔ x = p ∨ x = q := fun x hx => by
    rw [← fieldIn_eq_zero_iff hx.1, hg'F x hx.1, hF0 _ hx.2]
    exact or_congr (e.injOn.eq_iff hx.1 hp.1) (e.injOn.eq_iff hx.1 hq.1)
  have hsign : ∀ x ∈ e.source ∩ e ⁻¹' K, g' x = 0 →
      index I g' x = SignType.sign (fderiv ℝ F (e x)).det := fun x hx h0 => by
    rw [hg'.1.index_eq_sign hx.1 h0]
    have : fieldIn I c g' =ᶠ[𝓝 (e x)] F := by
      filter_upwards [isOpen_ball.mem_nhds (hKB hx.2)] with z hz
      have := hg'F _ (e.map_target (hBt hz))
      rwa [e.right_inv (hBt hz)] at this
    rw [this.fderiv_eq]
  refine ⟨g', hg', ⟨_, inter_subset_inter_right _ (preimage_mono hKB), hL, hg'g⟩, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ e.source ∩ e ⁻¹' K
    · rw [hg'L x hx, or_iff_right (hgL x hx)]
    · rw [hg'g x hx, or_iff_left]
      rintro (rfl | rfl)
      exacts [hx hpL, hx hqL]
  · have hfin : ∀ w : ∀ x : M, TangentSpace I x, IsRegular I w →
        (Function.support fun x => index I w x • pointChain x).Finite := fun w hw =>
      hw.finite_zeros.subset fun x hx => by_contra fun h0 => hx (by
        simp only [index_eq_zero h0, zero_smul])
    rw [add_sub_assoc, ← sub_eq_iff_eq_add', zeroChain, zeroChain,
      ← finsum_sub_distrib (hfin g' hg'.1) (hfin g hg.1),
      finsum_eq_sum_of_support_subset (s := {p, q}) _ fun x hx => ?_, Finset.sum_pair hpq,
      index_eq_zero hgp, index_eq_zero hgq, hsign p hpL ((hg'L p hpL).2 (Or.inl rfl)),
      hsign q hqL ((hg'L q hqL).2 (Or.inr rfl)), sign_neg hFp, sign_pos hFq]
    · simp [sub_eq_neg_add]
    · by_contra h
      refine hx ?_
      by_cases hxL : x ∈ e.source ∩ e ⁻¹' K
      · have h1 : g' x ≠ 0 := fun h0 => h (by simpa using (hg'L x hxL).1 h0)
        simp only [index_eq_zero h1, index_eq_zero (hgL x hxL), sub_self]
      · have h1 : index I g' x = index I g x := index_congr (by
          filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with z hz using hg'g z hz)
        simp only [h1, sub_self]

end VectorFieldTrace
