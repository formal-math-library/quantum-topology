import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimLine
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Subdivide

/-!
# A new vertex slides along its edge

Near every inner point of an edge, at a bend too, the edge is straight in some disc and has a
straight stretch. Along a straight stretch the value of a local function at the subdivided graph
does not depend on the place of the new vertex.

## Main results

* `BordismPresentation.StringNets.exists_isStraightStretch`: straight stretches.
* `BordismPresentation.StringNets.exists_isStraightStretch_of_mem`: one through every point.
* `BordismPresentation.StringNets.IsLocalIn.subdivide_eq_of_stretch`: sliding along one.
* `BordismPresentation.StringNets.IsLocalIn.subdivide_eq`: sliding along the whole edge.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u

section Stretch

/-- A line can be bent at a point by any angle less than a half turn, with a change of speed. -/
theorem exists_isPositiveConeMap_bent {p q : ℂ} (hp : p ≠ 0) (hq : ∀ c : ℝ, 0 ≤ c → q ≠ -(c • p)) :
    ∃ F, IsPositiveConeMap F ∧ (∀ s : ℝ, s ≤ 0 → F ⟨0, s⟩ = s • p) ∧
      ∀ s : ℝ, 0 ≤ s → F ⟨0, s⟩ = s • q := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, 0 < (q / p).re + t * (q / p).im := by
    by_cases h : (q / p).im = 0
    · refine ⟨0, ?_⟩
      by_contra hr
      refine hq (-(q / p).re) (by linarith) ?_
      rw [neg_smul, neg_neg, Complex.real_smul, show (((q / p).re : ℝ) : ℂ) = q / p from
        Complex.ext (by simp) (by simp [h]), div_mul_cancel₀ _ hp]
    · exact ⟨(1 - (q / p).re) / (q / p).im, by rw [div_mul_cancel₀ _ h]; norm_num⟩
  let ℓ : ℂ →ₗ[ℝ] ℝ := Complex.reLm + t • Complex.imLm
  have hF := (IsPositiveConeMap.mul_left hp).comp ((IsPositiveConeMap.bend ℓ (q / p - 1)
    (by simp [ℓ]; linarith)).comp (IsPositiveConeMap.mul_left (neg_ne_zero.2 Complex.I_ne_zero)))
  have hI : ∀ s : ℝ, -Complex.I * (⟨0, s⟩ : ℂ) = (s : ℂ) := fun s => by
    apply Complex.ext <;> simp
  refine ⟨_, hF, fun s hs => ?_, fun s hs => ?_⟩ <;> simp only [Function.comp_apply, hI]
  · simp [ℓ, hs, mul_comm]
  · simp [ℓ, hs]
    field_simp
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U W : Set S} {h : ℂ → S}

/-- Every point of an edge near which the edge is, in a disc, the image of a vertical line under a
map that turns rays lies on a straight stretch. -/
theorem exists_isStraightStretch_of_coneMap (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ W h)
    {e : Fin G.numEdges} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {F : ℂ → ℂ} (hF : IsPositiveConeMap F)
    {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hline : ∀ t, |t - τ| ≤ δ → G.edge e t = h (z₀ + F ⟨0, t - τ⟩)) (hz : z₀ ∈ openUnitSquare) :
    ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ W g ∧ IsStraightStretch G.toGraphData g e a b ∧
      τ ∈ Ioo a b := by
  have hF0 : F ⟨0, τ - τ⟩ = 0 := by
    rw [sub_self, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
    simpa using hF.smul 0 le_rfl 0
  have hvert : Continuous fun t : ℝ => (⟨0, t - τ⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk (continuous_id.sub continuous_const))
  obtain ⟨δ', hδ', hsq⟩ : ∃ δ' > 0, ∀ t, |t - τ| < δ' → z₀ + F ⟨0, t - τ⟩ ∈ openUnitSquare := by
    obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.1
      (((continuous_const.add (hF.continuous.comp hvert)).tendsto' τ z₀
        ((congrArg (z₀ + ·) hF0).trans (add_zero z₀))).eventually
          (isOpen_openUnitSquare.eventually_mem hz))
    exact ⟨δ', hδ', fun t ht => hball (by rwa [Real.dist_eq])⟩
  obtain ⟨ε, hε, hεδ, hεδ', hε0, hε1⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε ≤ δ' ∧ ε < τ ∧ τ + ε < 1 := by
    refine ⟨min (min δ δ') (min (τ / 2) ((1 - τ) / 2)),
      lt_min (lt_min hδ hδ') (lt_min (half_pos hτ.1) (half_pos (sub_pos.2 hτ.2))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · linarith [(min_le_right (min δ δ') _).trans (min_le_left (τ / 2) ((1 - τ) / 2)), hτ.1]
    · linarith [(min_le_right (min δ δ') _).trans (min_le_right (τ / 2) ((1 - τ) / 2)), hτ.2]
  have hxτ : G.edge e τ = h z₀ := by
    rw [hline τ (by simpa using hδ.le), hF0, add_zero]
  -- the graph away from the stretch
  set J : Fin G.numEdges → Set ℝ := fun i =>
    if i = e then Icc 0 (τ - ε) ∪ Icc (τ + ε) 1 else Icc 0 1 with hJ
  set K : Set S := range G.vertex ∪ ⋃ i, G.edge i '' J i with hK
  have hJI : ∀ i, J i ⊆ Icc 0 1 := fun i => by
    simp only [hJ]
    split_ifs
    · exact union_subset (Icc_subset_Icc_right (by linarith [hτ.2]))
        (Icc_subset_Icc_left (by linarith [hτ.1]))
    · exact subset_rfl
  have hKc : IsCompact K := (finite_range _).isCompact.union (isCompact_iUnion fun i =>
    IsCompact.image_of_continuousOn (by simp only [hJ]; split_ifs
                                        · exact isCompact_Icc.union isCompact_Icc
                                        · exact isCompact_Icc)
      ((continuousOn_graph_edge G i).mono (hJI i)))
  have hxK : h z₀ ∉ K := by
    rintro (⟨v, hv⟩ | hx)
    · exact (G.edge_mem e τ hτ).2 ⟨v, hv.trans hxτ.symm⟩
    · obtain ⟨i, t, ht, he⟩ := mem_iUnion.1 hx
      obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ (hJI i ht) (hxτ.trans he.symm)
      simp only [hJ, if_true, mem_union, mem_Icc] at ht
      rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  -- a small square along the edge
  have hev : ∀ᶠ x in 𝓝 z₀, x ∈ openUnitSquare ∧ h x ∉ K := by
    refine (isOpen_openUnitSquare.eventually_mem hz).and ?_
    exact (((continuousOn_disc hd).mono openUnitSquare_subset).continuousAt
      (isOpen_openUnitSquare.mem_nhds hz)).eventually (hKc.isClosed.isOpen_compl.mem_nhds hxK)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨m, hm⟩ := ((isCompact_unitSquare).image (hF.continuous.comp
    (continuous_id.sub (continuous_const (y := squareCentre))))).isBounded.exists_norm_le
  obtain ⟨k, hk, hkr, hkε⟩ : ∃ k : ℝ, 0 < k ∧ k * (|m| + 1) < r ∧ k ≤ ε := by
    refine ⟨min ε (r / (2 * (|m| + 1))), lt_min hε (by positivity), ?_, min_le_left _ _⟩
    calc min ε (r / (2 * (|m| + 1))) * (|m| + 1) ≤ r / (2 * (|m| + 1)) * (|m| + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < r := by field_simp; linarith
  set R : ℂ → ℂ := fun w => z₀ + k • F (w - squareCentre) with hR
  have hRs : ∀ w ∈ unitSquare, R w ∈ openUnitSquare ∧ h (R w) ∉ K := fun w hw => by
    refine hball ?_
    rw [dist_eq_norm, hR, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left ((hm _ (mem_image_of_mem _ hw)).trans
      ((le_abs_self m).trans (le_add_of_nonneg_right zero_le_one))) hk.le).trans_lt hkr
  have hRi : Injective R := fun w w' h => sub_left_injective (hF.injective
    (smul_right_injective ℂ hk.ne' (add_right_injective z₀ h)))
  have hg : IsEmbeddedDisc σ W (h ∘ R) := isEmbeddedDisc_comp hd
    (continuous_const.add ((hF.continuous.comp (continuous_id.sub continuous_const)).const_smul k))
    hRi (fun w hw => openUnitSquare_subset (hRs w hw).1)
    (fun w hw => (hRs w (openUnitSquare_subset hw)).1)
    (isSignedAffineSelectionAt_coneMap hF hk z₀ squareCentre)
  have hRline : ∀ s : ℝ, R ⟨1 / 2, s⟩ = z₀ + F ⟨0, τ + k * (s - 1 / 2) - τ⟩ := fun s => by
    rw [hR]
    simp only
    rw [← hF.smul k hk.le]
    congr 2
    apply Complex.ext <;> simp [squareCentre]
  refine ⟨h ∘ R, τ - k / 2, τ + k / 2, hg,
    ⟨by linarith, by linarith, by linarith, fun s hs => ?_, fun v hv => ?_, fun i t ht hit => ?_⟩,
    by constructor <;> linarith⟩
  · rw [Function.comp_apply, hRline, hline _ (abs_le.2 ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)]
    congr 4
    ring
  · obtain ⟨w, hw, hwv⟩ := hv
    exact (hRs w hw).2 (.inl ⟨v, hwv.symm⟩)
  · obtain ⟨w, hw, hwt⟩ := hit
    have hn : G.edge i t ∉ K := hwt ▸ (hRs w hw).2
    obtain rfl : i = e := by
      by_contra hne
      exact hn (.inr (mem_iUnion.2 ⟨i, t, by simpa [hJ, hne] using ht, rfl⟩))
    have htε : |t - τ| < ε := by
      by_contra hle
      refine hn (.inr (mem_iUnion.2 ⟨i, t, ?_, rfl⟩))
      simp only [hJ, if_true, mem_union, mem_Icc]
      rcases le_total t τ with h' | h'
      · rw [abs_of_nonpos (sub_nonpos.2 h')] at hle
        exact .inl ⟨ht.1, by linarith⟩
      · rw [abs_of_nonneg (sub_nonneg.2 h')] at hle
        exact .inr ⟨by linarith, ht.2⟩
    have hw' : z₀ + F ⟨0, t - τ⟩ = R w :=
      hd.injOn (openUnitSquare_subset (hsq t (htε.trans_le hεδ')))
        (openUnitSquare_subset (hRs w hw).1) ((hline t (htε.le.trans hεδ)).symm.trans hwt.symm)
    set s := (t - τ) / k + 1 / 2 with hs
    have hts : τ + k * (s - 1 / 2) = t := by rw [hs]; field_simp; ring
    have hws : w = ⟨1 / 2, s⟩ := hRi (by rw [hRline, hts, hw'])
    exact ⟨s, by simpa [hws] using hw.2, by rw [← hwt, hws]⟩

/-- Every point of an edge near which the edge is straight in a disc lies on a straight stretch. -/
theorem exists_isStraightStretch (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ W h)
    {e : Fin G.numEdges} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {p q : ℂ} (hq : q ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (hline : ∀ t, |t - τ| ≤ δ → G.edge e t = h (p + t • q))
    (hz : p + τ • q ∈ openUnitSquare) :
    ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ W g ∧ IsStraightStretch G.toGraphData g e a b ∧
      τ ∈ Ioo a b := by
  refine exists_isStraightStretch_of_coneMap G hd hτ
    (IsPositiveConeMap.mul_left (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hq))) hδ
    (fun t ht => (hline t ht).trans (congrArg h ?_)) hz
  apply Complex.ext <;> simp <;> ring

/-- **Every inner point of an edge that lies in an open disc lies on a straight stretch.** -/
theorem exists_isStraightStretch_of_mem (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ W h)
    {e : Fin G.numEdges} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (he : G.edge e τ ∈ h '' openUnitSquare) :
    ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ W g ∧ IsStraightStretch G.toGraphData g e a b ∧
      τ ∈ Ioo a b := by
  obtain ⟨z₀, hz, hzτ⟩ := he
  have hin : ∀ᶠ t in 𝓝 τ, G.edge e t ∈ h '' openUnitSquare :=
    ((continuousOn_graph_edge G e).continuousAt (Icc_mem_nhds hτ.1 hτ.2)).eventually
      ((isOpen_image_disc hd isOpen_openUnitSquare subset_rfl).mem_nhds ⟨z₀, hz, hzτ⟩)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hin
  -- the edge on either side
  have side : ∀ d : ℝ, d ≠ 0 → uIcc τ (τ + d) ⊆ Icc 0 1 → ∃ q : ℂ, ∃ ε > 0, ∀ t, |t - τ| ≤ ε →
      0 ≤ (t - τ) * d → G.edge e t = h (z₀ + (t - τ) • q) := by
    intro d hd0 hsub
    obtain ⟨ε, hε, hp⟩ := exists_isTamePiece hd (G.isPLPath e) hd0 hsub
    have habs : 0 < |d| := abs_pos.2 hd0
    rcases hp with hout | ⟨p, q, hpq⟩
    · exfalso
      obtain ⟨s, hs, hsε, hsδ⟩ : ∃ s : ℝ, 0 < s ∧ s < ε ∧ s * |d| < δ₀ := by
        refine ⟨min (ε / 2) (δ₀ / (2 * |d|)), lt_min (half_pos hε.1) (by positivity),
          (min_le_left _ _).trans_lt (half_lt_self hε.1), ?_⟩
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) habs.le).trans_lt ?_
        field_simp
        linarith
      refine hout (τ + s * d) ?_ (image_mono openUnitSquare_subset (hball ?_))
      · rcases lt_or_gt_of_ne hd0 with h' | h'
        · rw [min_eq_right (by nlinarith [hε.1]), max_eq_left (by nlinarith [hε.1])]
          constructor <;> nlinarith
        · rw [min_eq_left (by nlinarith [hε.1]), max_eq_right (by nlinarith [hε.1])]
          constructor <;> nlinarith
      · rwa [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hs]
    · have hτ' := hpq τ ⟨min_le_left _ _, le_max_left _ _⟩
      have hz₀ : p + τ • q = z₀ :=
        hd.injOn hτ'.1 (openUnitSquare_subset hz) (hτ'.2.symm.trans hzτ.symm)
      refine ⟨q, ε * |d|, mul_pos hε.1 habs, fun t ht htd => ?_⟩
      rw [(hpq t ?_).2, ← hz₀]
      · congr 1
        module
      · obtain ⟨h1, h2⟩ := abs_le.1 ht
        rcases lt_or_gt_of_ne hd0 with h' | h'
        · rw [min_eq_right (by nlinarith [hε.1]), max_eq_left (by nlinarith [hε.1])]
          rw [abs_of_neg h'] at h1
          exact ⟨by linarith, by nlinarith⟩
        · rw [min_eq_left (by nlinarith [hε.1]), max_eq_right (by nlinarith [hε.1])]
          rw [abs_of_pos h'] at h2
          exact ⟨by nlinarith, by linarith⟩
  obtain ⟨q, ε, hε, hq⟩ := side (1 - τ) (by linarith [hτ.2]) (by
    rw [add_sub_cancel, uIcc_of_le hτ.2.le]; exact Icc_subset_Icc_left hτ.1.le)
  obtain ⟨p, ε', hε', hp⟩ := side (-τ) (by linarith [hτ.1]) (by
    rw [add_neg_cancel, uIcc_of_ge hτ.1.le]; exact Icc_subset_Icc_right hτ.2.le)
  obtain ⟨δ, hδ, hδε, hδε', h0, h1⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ ε' ∧ δ < τ ∧ τ + δ < 1 := by
    refine ⟨min (min ε ε') (min (τ / 2) ((1 - τ) / 2)),
      lt_min (lt_min hε hε') (lt_min (half_pos hτ.1) (half_pos (sub_pos.2 hτ.2))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · linarith [(min_le_right (min ε ε') _).trans (min_le_left (τ / 2) ((1 - τ) / 2)), hτ.1]
    · linarith [(min_le_right (min ε ε') _).trans (min_le_right (τ / 2) ((1 - τ) / 2)), hτ.2]
  have hright : ∀ s ∈ Icc 0 δ, G.edge e (τ + s) = h (z₀ + s • q) := fun s hs => by
    have := hq (τ + s) (by rw [add_sub_cancel_left, abs_of_nonneg hs.1]; exact hs.2.trans hδε)
      (by rw [add_sub_cancel_left]; exact mul_nonneg hs.1 (by linarith [hτ.2]))
    rwa [add_sub_cancel_left] at this
  have hleft : ∀ s ∈ Icc 0 δ, G.edge e (τ - s) = h (z₀ - s • p) := fun s hs => by
    have := hp (τ - s)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hs.1]; exact hs.2.trans hδε')
      (by rw [sub_sub_cancel_left, neg_mul_neg]; exact mul_nonneg hs.1 hτ.1.le)
    rwa [sub_sub_cancel_left, neg_smul, ← sub_eq_add_neg] at this
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := hleft δ ⟨hδ.le, le_rfl⟩
    rw [smul_zero, sub_zero, hzτ] at this
    have := G.edge_injOn e ⟨by linarith, by linarith [hτ.2]⟩ hτ this
    linarith
  obtain ⟨F, hF, hFp, hFq⟩ := exists_isPositiveConeMap_bent hp0 (q := q) fun c hc hqc => by
    have hs : δ / (1 + c) ∈ Icc 0 δ := ⟨by positivity, div_le_self hδ.le (by linarith)⟩
    have hsc : δ / (1 + c) * c ∈ Icc 0 δ := ⟨by positivity, by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩
    have := G.edge_injOn e ⟨by linarith [hs.1, hτ.1], by linarith [hs.2]⟩
      ⟨by linarith [hsc.2], by linarith [hsc.1, hτ.2]⟩
      ((hright _ hs).trans (Eq.trans (by rw [hqc]; congr 1; module) (hleft _ hsc).symm))
    have : 0 < δ / (1 + c) := by positivity
    linarith [hsc.1]
  refine exists_isStraightStretch_of_coneMap G hd hτ hF hδ (fun t ht => ?_) hz
  rcases le_total t τ with h' | h'
  · rw [hFp _ (sub_nonpos.2 h'), hp t (ht.trans hδε') (by nlinarith [hτ.1])]
  · rw [hFq _ (sub_nonneg.2 h'), hq t (ht.trans hδε) (by nlinarith [hτ.2])]

end Stretch

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}

/-- Subdivisions of one graph at two times of a stretch agree outside its disc. -/
theorem occursOutside_subdivData (G : ColouredGraph C σ U) {e₀ : Fin G.numEdges} {a b τ τ' : ℝ}
    (H : IsStraightStretch G.toGraphData g e₀ a b) (hτ : τ ∈ Ioo a b) (hτ' : τ' ∈ Ioo a b)
    (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2))) :
    (subdivData G.toGraphData e₀ τ col c).OccursOutside (subdivData G.toGraphData e₀ τ' col c)
      (g '' unitSquare) := by
  have hI : τ ∈ Ioo (0 : ℝ) 1 := ⟨H.zero_lt.trans hτ.1, hτ.2.trans H.lt_one⟩
  have hI' : τ' ∈ Ioo (0 : ℝ) 1 := ⟨H.zero_lt.trans hτ'.1, hτ'.2.trans H.lt_one⟩
  refine ⟨fun j α hα β hβ hαβ hn => ?_, fun v hv => ?_⟩
  · obtain ⟨p, q, r⟩ := subdivInterval (e₀ := e₀) hI j
    obtain ⟨p', q', r'⟩ := subdivInterval (e₀ := e₀) hI' j
    set lo := subdivLo τ j with hlo
    set hi := subdivHi e₀ τ j with hhi
    set lo' := subdivLo τ' j with hlo'
    set hi' := subdivHi e₀ τ' j with hhi'
    have hd := sub_pos.2 q
    have hd' := sub_pos.2 q'
    -- the stretch is not among the times of the piece
    have havoid : subdivEdge e₀ j = e₀ →
        ∀ t ∈ Icc α β, lo + (hi - lo) * t ∉ Icc a b := fun he t ht hab => by
      refine hn t ht ⟨⟨1 / 2, (lo + (hi - lo) * t - a) / (b - a)⟩, ⟨⟨by norm_num, by norm_num⟩,
        div_nonneg (by linarith [hab.1]) (sub_pos.2 H.lt).le,
        (div_le_one (sub_pos.2 H.lt)).2 (by linarith [hab.2])⟩, ?_⟩
      rw [← H.line _ ⟨div_nonneg (by linarith [hab.1]) (sub_pos.2 H.lt).le,
        (div_le_one (sub_pos.2 H.lt)).2 (by linarith [hab.2])⟩]
      show G.edge e₀ _ = G.edge (subdivEdge e₀ j) _
      rw [he, mul_div_cancel₀ _ (sub_pos.2 H.lt).ne', add_sub_cancel]
    have hsub : lo' ≤ lo + (hi - lo) * α ∧ lo + (hi - lo) * β ≤ hi' := by
      rw [hlo, hhi, hlo', hhi'] at *
      induction j using Fin.lastCases with
      | last =>
        simp only [subdivLo, subdivHi, Fin.lastCases_last, subdivEdge_last, true_implies] at *
        refine ⟨?_, by nlinarith [hβ.2, hI.2]⟩
        by_contra hle
        have hge : τ ≤ τ + (1 - τ) * α := by nlinarith [hα.1, hI.2]
        exact havoid α ⟨le_rfl, hαβ.le⟩ ⟨by linarith [hτ.1], by linarith [hτ'.2]⟩
      | cast i =>
        rcases eq_or_ne i e₀ with rfl | hne
        · simp only [subdivLo, subdivHi, Fin.lastCases_castSucc, subdivEdge_castSucc, if_true,
            true_implies] at *
          refine ⟨by nlinarith [hα.1, hI.1], ?_⟩
          by_contra hle
          have hge : 0 + (τ - 0) * β ≤ τ := by nlinarith [hβ.2, hI.1]
          exact havoid β ⟨hαβ.le, le_rfl⟩ ⟨by linarith [hτ'.1], by linarith [hτ.2]⟩
        · simp only [subdivLo, subdivHi, Fin.lastCases_castSucc, if_neg hne] at *
          exact ⟨by linarith [hα.1], by linarith [hβ.2]⟩
    refine ⟨j, fun t => (lo + (hi - lo) * t - lo') / (hi' - lo'), rfl,
      fun s _ t _ hst => div_lt_div_of_pos_right (by nlinarith) hd', by fun_prop,
      fun t ht => ⟨div_nonneg (by nlinarith [ht.1, hsub.1]) hd'.le,
        (div_le_one hd').2 (by nlinarith [ht.2, hsub.2])⟩, fun t _ => ?_⟩
    show G.edge _ (lo' + (hi' - lo') * _) = G.edge _ (lo + (hi - lo) * t)
    rw [mul_div_cancel₀ _ hd'.ne', add_sub_cancel]
  · induction v using Fin.lastCases with
    | last =>
      refine absurd ?_ hv
      rw [(H.isStar_subdivData hτ col c).2.2.2.1]
      exact mem_image_of_mem g (interior_subset (H.isStar_subdivData hτ col c).1)
    | cast v =>
      refine ⟨v.castSucc, by simp [subdivData], rfl, by simp [subdivData], fun i x hx => ?_⟩
      refine ⟨x, hx, ?_⟩
      simp only [subdivData, subdivHalves, Fin.lastCases_castSucc] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
      obtain ⟨p, q, r⟩ := subdivInterval (e₀ := e₀) hI (subdivHalf e₀ y).1
      obtain ⟨p', q', r'⟩ := subdivInterval (e₀ := e₀) hI' (subdivHalf e₀ y).1
      have hd := sub_pos.2 q
      have hd' := sub_pos.2 q'
      -- the half-edge starts at the same old time
      have hend : cond (subdivHalf e₀ y).2
          (subdivLo τ (subdivHalf e₀ y).1 = subdivLo τ' (subdivHalf e₀ y).1)
          (subdivHi e₀ τ (subdivHalf e₀ y).1 = subdivHi e₀ τ' (subdivHalf e₀ y).1) := by
        unfold subdivHalf
        split_ifs with hy
        · simp [subdivHi]
        · obtain ⟨i, _ | _⟩ := y
          · have : i ≠ e₀ := fun h => hy (by rw [h])
            simp [subdivHi, this]
          · simp [subdivLo]
      set L := subdivLo τ (subdivHalf e₀ y).1
      set R := subdivHi e₀ τ (subdivHalf e₀ y).1
      set L' := subdivLo τ' (subdivHalf e₀ y).1
      set R' := subdivHi e₀ τ' (subdivHalf e₀ y).1
      refine ⟨min 1 ((R' - L') / (R - L)), ⟨lt_min one_pos (div_pos hd' hd), min_le_left _ _⟩,
        fun t => t * ((R - L) / (R' - L')), by simp,
        (strictMono_mul_right_of_pos (div_pos hd hd')).strictMonoOn _, by fun_prop,
        fun t ht => ⟨mul_nonneg ht.1 (div_nonneg hd.le hd'.le), ?_⟩, fun t _ => ?_⟩
      · rw [← le_div_iff₀ (div_pos hd hd'), one_div_div]
        exact ht.2.trans (min_le_right _ _)
      · show G.edge _ (L' + (R' - L') * _) = G.edge _ (L + (R - L) * _)
        congr 1
        revert hend
        cases (subdivHalf e₀ y).2 <;> intro hend <;> simp only [cond_true, cond_false] at hend ⊢ <;>
          (rw [hend]; field_simp [hd'.ne']; try ring)

variable {k : Type z} [Ring k] [Preadditive C] [Linear k C] [PivotalCategoryB C] {W : Set S}
  {M : Type w} [AddCommGroup M] [Module k M] {F : ColouredGraph C σ U → M}

/-- **The new vertex slides along a stretch.** -/
theorem IsLocalIn.subdivide_eq_of_stretch (hF : IsLocalIn k W F) (G : ColouredGraph C σ U)
    {e₀ : Fin G.numEdges} (hg : IsEmbeddedDisc σ W g) {a b τ τ' : ℝ}
    (H : IsStraightStretch G.toGraphData g e₀ a b) (hτ : τ ∈ Ioo a b) (hτ' : τ' ∈ Ioo a b)
    (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2)))
    (G₁ G₂ : ColouredGraph C σ U) (h₁ : G₁.toGraphData = subdivData G.toGraphData e₀ τ col c)
    (h₂ : G₂.toGraphData = subdivData G.toGraphData e₀ τ' col c) : F G₁ = F G₂ := by
  let L : List (Leg C) := [⟨⟨1 / 2, 0⟩, (col e₀.castSucc, false)⟩,
    ⟨⟨1 / 2, 1⟩, (col (Fin.last G.numEdges), true)⟩]
  have hp : L.map Leg.point = verticalEnds := rfl
  have he : ∀ τ₀, (subdivData G.toGraphData e₀ τ₀ col c).ends (Fin.last G.numVertices) =
      L.map Leg.colour := fun τ₀ => by
    simp [GraphData.ends, subdivData, subdivHalves, L]
  refine hF.eq_of_hasValue hg (L := L) (c := c (Fin.last G.numVertices) ≫ castLine (he τ))
    ?_ ?_ ?_
  · rw [h₁]
    exact .vertex (G := subdivData G.toGraphData e₀ τ col c) _ _ (he τ)
      (hp ▸ H.isStar_subdivData hτ col c)
  · rw [h₂]
    exact .vertex (G := subdivData G.toGraphData e₀ τ' col c) _ _ (he τ')
      (hp ▸ H.isStar_subdivData hτ' col c)
  · rw [h₁, h₂]
    exact ⟨occursOutside_subdivData G H hτ hτ' col c, occursOutside_subdivData G H hτ' hτ col c⟩

/-- **The new vertex slides along the whole edge**, when every inner point lies on a stretch. -/
theorem IsLocalIn.subdivide_eq [T2Space S] (hF : IsLocalIn k W F) (hW : W ⊆ U)
    (G : ColouredGraph C σ U) {e₀ : Fin G.numEdges}
    (hs : ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ W g ∧
      IsStraightStretch G.toGraphData g e₀ a b ∧ τ ∈ Ioo a b)
    (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2)))
    {τ₁ τ₂ : ℝ} (h₁ : τ₁ ∈ Ioo (0 : ℝ) 1) (h₂ : τ₂ ∈ Ioo (0 : ℝ) 1)
    (G₁ G₂ : ColouredGraph C σ U) (e₁ : G₁.toGraphData = subdivData G.toGraphData e₀ τ₁ col c)
    (e₂ : G₂.toGraphData = subdivData G.toGraphData e₀ τ₂ col c) : F G₁ = F G₂ := by
  set T : Set ℝ := {τ | ∀ G' : ColouredGraph C σ U,
    G'.toGraphData = subdivData G.toGraphData e₀ τ col c → F G' = F G₁}
  have hnear : ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ᶠ τ' in 𝓝 τ, τ' ∈ T ↔ τ ∈ T := fun τ hτ => by
    obtain ⟨g, a, b, hg, H, hab⟩ := hs τ hτ
    filter_upwards [Ioo_mem_nhds hab.1 hab.2] with τ' hτ'
    refine ⟨fun h G' hG' => ?_, fun h G' hG' => ?_⟩
    · exact (hF.subdivide_eq_of_stretch G hg H hab hτ' col c G'
        (subdivide G (hg.mono hW) H hτ' col c) hG' rfl).trans (h _ rfl)
    · exact (hF.subdivide_eq_of_stretch G hg H hτ' hab col c G'
        (subdivide G (hg.mono hW) H hab col c) hG' rfl).trans (h _ rfl)
  have hsub : Ioo (0 : ℝ) 1 ⊆ interior T := by
    refine isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior
      (v := interior Tᶜ) isOpen_interior
      (disjoint_left.2 fun x hx hx' => interior_subset hx' (interior_subset hx)) (fun x hx => ?_)
      ⟨τ₁, h₁, mem_interior_iff_mem_nhds.2 ((hnear τ₁ h₁).mono fun x hx => hx.2 fun G' hG' => ?_)⟩
    · by_cases hT : x ∈ T
      · exact .inl (mem_interior_iff_mem_nhds.2 ((hnear x hx).mono fun y hy => hy.2 hT))
      · exact .inr (mem_interior_iff_mem_nhds.2 ((hnear x hx).mono fun y hy hy' => hT (hy.1 hy')))
    · rw [colouredGraph_ext (hG'.trans e₁.symm)]
  exact (interior_subset (hsub h₂) G₂ e₂).symm

end Slide

end BordismPresentation.StringNets
