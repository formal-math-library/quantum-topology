import Canon.Lemmas.BordismPresentation.StringNet.Local.PathInDisc
import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants
import Canon.Lemmas.BordismPresentation.StringNet.Value.Segmented

/-!
# Straight stretches of a graph in a disc

A coloured graph is straight in every embedded disc.  Its finitely many cuts give finitely many
bad points of the square, and a line through none of these and none of the points of the graph
on the frontier of a piece in general position cuts it into two pieces in general position.

## Main definitions

* `BordismPresentation.StringNets.IsGap`: two consecutive times of a finite set.
* `BordismPresentation.StringNets.IsCuts`: times that cut the edges into straight stretches.
* `BordismPresentation.StringNets.badPoints`: the vertices and cuts read in the disc.

## Main results

* `BordismPresentation.StringNets.exists_isCuts`: a coloured graph is straight in a disc.
* `BordismPresentation.StringNets.isTransverse_of_hasLegs`: pieces with legs are in general
  position.
* `BordismPresentation.StringNets.IsTransverse.inter_lowerSide`: generic lines keep that.
* `BordismPresentation.StringNets.exists_badPoints`: finitely many points to be avoided.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- `a < b` are consecutive times of `T`. -/
def IsGap (T : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ T ∧ b ∈ T ∧ a < b ∧ ∀ c ∈ T, c ∉ Ioo a b

/-- A time between the least and the greatest of `T` is one of them or in a gap. -/
theorem exists_isGap {T : Finset ℝ} (h0 : (0 : ℝ) ∈ T) (h1 : (1 : ℝ) ∈ T) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτT : τ ∉ T) : ∃ a b, IsGap T a b ∧ τ ∈ Ioo a b := by
  classical
  have hl : (T.filter (· < τ)).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨h0, hτ.1.lt_of_ne fun e => hτT (e ▸ h0)⟩⟩
  have hr : (T.filter (τ < ·)).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨h1, hτ.2.lt_of_ne fun e => hτT (e ▸ h1)⟩⟩
  obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hl)
  obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hr)
  refine ⟨_, _, ⟨ha, hb, ha'.trans hb', fun c hc hcI => ?_⟩, ha', hb'⟩
  rcases lt_or_gt_of_ne (fun e => hτT (e ▸ hc) : c ≠ τ) with h | h
  · exact hcI.1.not_ge (Finset.le_max' _ c (Finset.mem_filter.2 ⟨hc, h⟩))
  · exact hcI.2.not_ge (Finset.min'_le _ c (Finset.mem_filter.2 ⟨hc, h⟩))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The times `T` cut each edge into stretches that avoid the disc or are straight segments
of it. -/
def IsCuts (G : GraphData C S) (h : ℂ → S) (T : Fin G.numEdges → Finset ℝ) : Prop :=
  ∀ e, ((T e : Set ℝ) ⊆ Icc 0 1) ∧ (0 : ℝ) ∈ T e ∧ (1 : ℝ) ∈ T e ∧ ∀ a b, IsGap (T e) a b →
    (∀ t ∈ Ioo a b, G.edge e t ∉ h '' unitSquare) ∨
      ∃ p q : ℂ, ∀ x ∈ Icc a b, p + x • q ∈ unitSquare ∧ G.edge e x = h (p + x • q)

/-- The points of the square at vertices and at cuts. -/
def badPoints (G : GraphData C S) (h : ℂ → S) (T : Fin G.numEdges → Finset ℝ) : Set ℂ :=
  {z ∈ unitSquare | h z ∈ range G.vertex ∪ ⋃ e, G.edge e '' (T e : Set ℝ)}

theorem finite_badPoints {G : GraphData C S} {h : ℂ → S} (hinj : InjOn h unitSquare)
    (T : Fin G.numEdges → Finset ℝ) : (badPoints G h T).Finite :=
  Set.Finite.of_injOn (fun _ hz => hz.2) (hinj.mono fun _ hz => hz.1)
    ((finite_range _).union (finite_iUnion fun e => (T e).finite_toSet.image _))

variable [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ} {n : ℂ} {b : ℝ}

variable [T2Space S]

/-- **Every edge is cut at finitely many times into straight stretches.** -/
theorem exists_isCuts (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) :
    ∃ T, IsCuts G.toGraphData h T := by
  choose T hT using fun e => exists_isTamePiece_partition hd (G.isPLPath e)
  exact ⟨T, fun e => ⟨(hT e).1, (hT e).2.1, (hT e).2.2.1, fun a b hab =>
    (hT e).2.2.2 a hab.1 b hab.2.1 hab.2.2.1 hab.2.2.2⟩⟩

omit [T2Space S] in
/-- At a point of the open square off the bad points an edge runs along a straight stretch. -/
theorem exists_stretch_through (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T) {z : ℂ}
    (hz : z ∈ openUnitSquare) (hzB : z ∉ badPoints G.toGraphData h T) {e : Fin G.numEdges} {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (he : G.edge e τ = h z) :
    ∃ a c, IsGap (T e) a c ∧ τ ∈ Ioo a c ∧ ∃ p q : ℂ, q ≠ 0 ∧ p + τ • q = z ∧
      ∀ x ∈ Icc a c, p + x • q ∈ unitSquare ∧ G.edge e x = h (p + x • q) := by
  obtain ⟨hsub, h0, h1, hgap⟩ := hT e
  obtain ⟨a, c, hac, hτac⟩ := exists_isGap h0 h1 hτ fun hτT =>
    hzB ⟨openUnitSquare_subset hz, .inr (mem_iUnion.2 ⟨e, τ, hτT, he⟩)⟩
  rcases hgap a c hac with hout | ⟨p, q, hpq⟩
  · exact absurd ⟨z, openUnitSquare_subset hz, he.symm⟩ (hout τ hτac)
  have hτ' := Ioo_subset_Icc_self hτac
  refine ⟨a, c, hac, hτac, p, q, fun hq => ?_,
    hd.injOn (hpq τ hτ').1 (openUnitSquare_subset hz) ((hpq τ hτ').2.symm.trans he), hpq⟩
  have ha : a ∈ Icc (0 : ℝ) 1 := hsub hac.1
  have hc : c ∈ Icc (0 : ℝ) 1 := hsub hac.2.1
  have hm : (a + τ) / 2 ∈ Icc a c := ⟨by linarith [hτac.1], by linarith [hτac.1, hτac.2]⟩
  have := G.edge_injOn e (x₁ := (a + τ) / 2) (x₂ := τ)
    ⟨by linarith [hτac.1, ha.1], by linarith [hτac.1, hτac.2, hc.2]⟩
    ⟨by linarith [hτac.1, ha.1], by linarith [hτac.2, hc.2]⟩
    (by rw [(hpq _ hm).2, (hpq τ hτ').2, hq, smul_zero, smul_zero])
  linarith [hτac.1]

/-- **A piece with legs is in general position.** -/
theorem isTransverse_of_hasLegs (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) (hi : (interior Q).Nonempty) {L : List (Leg C)}
    (H : HasLegs G.toGraphData h Q L) : IsTransverse G.toGraphData h Q := by
  refine ⟨hi, H.vertex_ne, fun e τ hτ z hz he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := H.exists_leg z hz
    (.inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, he⟩))
  obtain ⟨e', τ', hτ', he', -, hev⟩ := H.isLegAt x hx
  obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ (Ioo_subset_Icc_self hτ') (he.trans he'.symm)
  -- the side of the edge inside the piece
  obtain ⟨ς, hς, hsign⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧
      ∀ s : ℝ, 0 < s → ((τ' + ς * s < τ' ↔ x.colour.2 = true) ∧
        ¬ (τ' - ς * s < τ' ↔ x.colour.2 = true)) := by
    cases x.colour.2
    · exact ⟨1, .inl rfl, fun s hs => by simp [hs, hs.le]⟩
    · exact ⟨-1, .inr rfl, fun s hs => by simp [hs, hs.le]⟩
  obtain ⟨D, hD, hDτ⟩ : ∃ D : ℝ, 0 < D ∧ Icc (τ' - D) (τ' + D) ⊆ Icc 0 1 :=
    ⟨min τ' (1 - τ'), lt_min hτ'.1 (sub_pos.2 hτ'.2), Icc_subset_Icc
      (by linarith [min_le_left τ' (1 - τ')]) (by linarith [min_le_right τ' (1 - τ')])⟩
  obtain ⟨ε, hε, htame⟩ := exists_isTamePiece hd (G.isPLPath e') (t := τ') (d := ς * D)
    (mul_ne_zero (by rcases hς with rfl | rfl <;> norm_num) hD.ne') (by
      refine Subset.trans ?_ hDτ
      rcases hς with rfl | rfl <;>
        exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have hto : ∀ c : ℝ, Tendsto (fun s => τ' + c * s) (𝓝[>] 0) (𝓝 τ') := fun c =>
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' _ _ (by simp))
  have hne : ∀ c : ℝ, c ≠ 0 → Tendsto (fun s => τ' + c * s) (𝓝[>] 0) (𝓝[≠] τ') := fun c hc =>
    tendsto_nhdsWithin_iff.2 ⟨hto c, eventually_nhdsWithin_of_forall fun s hs e =>
      (mul_ne_zero hc (mem_Ioi.1 hs).ne') (by simpa using e)⟩
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  have hin : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ), G.edge e' (τ' + ς * s) ∈ h '' Q ∧
      G.edge e' (τ' - ς * s) ∉ h '' Q := by
    filter_upwards [(hne ς hς0).eventually hev, (hne (-ς) (neg_ne_zero.2 hς0)).eventually hev,
      self_mem_nhdsWithin] with s h1 h2 hs
    rw [neg_mul, ← sub_eq_add_neg] at h2
    exact ⟨h1.2 (hsign s hs).1, fun h3 => (hsign s hs).2 (h2.1 h3)⟩
  -- times in the tame piece
  have hεD : 0 < ε * D := mul_pos hε.1 hD
  have hpiece : ∀ s ∈ Ioo (0 : ℝ) (ε * D), τ' + ς * s ∈
      Ioo (min τ' (τ' + ε * (ς * D))) (max τ' (τ' + ε * (ς * D))) := by
    intro s hs
    rcases hς with rfl | rfl
    · exact ⟨(min_le_left _ _).trans_lt (by linarith [hs.1]),
        lt_max_of_lt_right (by linarith [hs.2])⟩
    · exact ⟨(min_le_right _ _).trans_lt (by linarith [hs.2]),
        lt_max_of_lt_left (by linarith [hs.1])⟩
  rcases htame with hout | ⟨p, q, hpq⟩
  · obtain ⟨s, ⟨hs, -⟩, hsI⟩ := (hin.and (Ioo_mem_nhdsGT hεD)).exists
    exact absurd (image_mono hQ.subset hs) (hout _ (hpiece s hsI))
  have hz0 : p + τ' • q = x.point :=
    hd.injOn (hpq τ' ⟨min_le_left _ _, le_max_left _ _⟩).1 (hQ.subset (hQ.frontier_subset hz))
      (((hpq τ' ⟨min_le_left _ _, le_max_left _ _⟩).2).symm.trans he')
  have hpt : ∀ s : ℝ, x.point + (s : ℂ) * (ς • q) = p + (τ' + ς * s) • q := fun s => by
    rw [← hz0, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul]
    ring
  -- near the leg there is no other leg
  have hq : q ≠ 0 := by
    intro hq
    obtain ⟨s, ⟨-, hsI⟩, hs⟩ := ((hin.and (Ioo_mem_nhdsGT hεD)).and
      ((hto ς).eventually (Ioo_mem_nhds hτ'.1 hτ'.2))).exists
    have := G.edge_injOn e' hs hτ' (by
      rw [(hpq _ (Ioo_subset_Icc_self (hpiece s hsI))).2,
        (hpq τ' ⟨min_le_left _ _, le_max_left _ _⟩).2, hq, smul_zero, smul_zero])
    exact mul_ne_zero hς0 hsI.1.ne' (by linarith)
  have hlegs : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ), ∀ y ∈ L, x.point + (s : ℂ) * (ς • q) ≠ y.point := by
    refine (Filter.eventually_all_finite L.finite_toSet).2 fun y _ => ?_
    by_cases hy : x.point = y.point
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hy, Ne, add_eq_left, mul_eq_zero, not_or, Complex.ofReal_eq_zero, smul_eq_zero]
      exact ⟨(mem_Ioi.1 hs).ne', not_or.2 ⟨hς0, hq⟩⟩
    · exact ((by fun_prop : Continuous fun s : ℝ => x.point + (s : ℂ) * (ς • q)).tendsto'
        0 x.point (by simp) |>.mono_left nhdsWithin_le_nhds).eventually_ne hy
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hin.and hlegs).and (Ioo_mem_nhdsGT hεD))
  refine ⟨ς • q, ς, u / 2, half_pos hu, hς, fun s hs => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hsub (show s ∈ Ioo 0 u from
    ⟨hs.1, hs.2.trans_lt (half_lt_self hu)⟩)
  obtain ⟨hmem, heq⟩ := hpq _ (Ioo_subset_Icc_self (hpiece s h4))
  obtain ⟨w, hw, hwe⟩ := h1
  obtain rfl : w = p + (τ' + ς * s) • q := hd.injOn (hQ.subset hw) hmem (hwe.trans heq)
  rw [hpt]
  refine ⟨?_, heq, h2⟩
  by_contra hni
  have htime : τ' + ς * s ∈ Icc (0 : ℝ) 1 := hDτ (by
    have hsD : s ≤ D := h4.2.le.trans (mul_le_of_le_one_left hD.le hε.2)
    rcases hς with rfl | rfl <;> exact ⟨by linarith [h4.1], by linarith [h4.1]⟩)
  obtain ⟨y, hy, hyw⟩ := H.exists_leg _ ⟨subset_closure hw, hni⟩
    (.inr (mem_iUnion.2 ⟨e', _, htime, heq⟩))
  exact h3 y hy (hpt s ▸ hyw.symm)

omit [T2Space S] in
/-- **A generic line keeps general position**, on its lower side. -/
theorem IsTransverse.inter_lowerSide (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T) (hQ : IsPiece Q)
    (ht : IsTransverse G.toGraphData h Q) (hn : n ≠ 0)
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b)
    (hB : ∀ z ∈ badPoints G.toGraphData h T, (conj n * z).re ≠ b)
    (hfr : ∀ z ∈ frontier Q, h z ∈ G.support → (conj n * z).re ≠ b) :
    IsTransverse G.toGraphData h (Q ∩ lowerSide n b) := by
  obtain ⟨-, hv, hedge⟩ := ht
  obtain ⟨m, hm, hmb⟩ := hl
  have hint : interior (Q ∩ lowerSide n b) = interior Q ∩ {z | (conj n * z).re < b} := by
    rw [interior_inter, interior_lowerSide hn]
  refine ⟨?_, fun z hz v hvz => ?_, fun e τ hτ z hz he => ?_⟩
  · have hcont : Tendsto (fun s : ℝ => m - (s : ℂ) * n) (𝓝[>] 0) (𝓝 m) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun s : ℝ => m - (s : ℂ) * n).tendsto' _ _ (by simp))
    obtain ⟨s, hs1, hs⟩ := ((hcont.eventually (isOpen_interior.mem_nhds hm)).and
      self_mem_nhdsWithin).exists
    refine ⟨m - (s : ℂ) * n, ?_⟩
    rw [hint]
    refine ⟨hs1, ?_⟩
    show (conj n * (m - (s : ℂ) * n)).re < b
    rw [mul_sub, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.sub_re, hmb,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact sub_lt_self b (mul_pos (mem_Ioi.1 hs) (Complex.normSq_pos.2 hn))
  · rcases mem_frontier_of_frontier_inter_lowerSide hn hz with ⟨h1, -⟩ | h1
    · exact hv z h1 v hvz
    · exact hB z ⟨hQ.subset ((hQ.inter_lowerSide n b).frontier_subset hz).1, .inl ⟨v, hvz⟩⟩ h1
  have hsupp : h z ∈ G.support := .inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, he⟩)
  rcases mem_frontier_of_frontier_inter_lowerSide hn hz with ⟨h1, h2⟩ | h2
  · obtain ⟨d, ς, ε, hε, hς, hgerm⟩ := hedge e τ hτ z h1 he
    have hlt : (conj n * z).re < b := h2.lt_of_ne (hfr z h1 hsupp)
    have hev : ∀ᶠ (s : ℝ) in 𝓝 (0 : ℝ), (conj n * (z + (s : ℂ) * d)).re < b :=
      ((by fun_prop : Continuous fun s : ℝ => (conj n * (z + (s : ℂ) * d)).re).tendsto' 0 _
        (by simp)).eventually (eventually_lt_nhds hlt)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨d, ς, min ε (δ / 2), lt_min hε (half_pos hδ), hς, fun s hs => ?_⟩
    obtain ⟨g1, g2, g3⟩ := hgerm s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    refine ⟨?_, g2, fun g => g3 (image_mono inter_subset_left g)⟩
    rw [hint]
    refine ⟨g1, hball ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]
    exact (hs.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hzQ : z ∈ Q := ((hQ.inter_lowerSide n b).frontier_subset hz).1
  have hzi : z ∈ interior Q := by_contra fun hn' => hfr z ⟨subset_closure hzQ, hn'⟩ hsupp h2
  have hzB : z ∉ badPoints G.toGraphData h T := fun hzB => hB z hzB h2
  obtain ⟨a, c, hac, hτac, p, q, hq, hpz, hpq⟩ := exists_stretch_through G hd hT
    (hQ.interior_subset_openUnitSquare hzi) hzB (Ioo_subset_Icc_self hτ) he
  have hbad : ∀ x ∈ Icc a c, x ∈ T e → (conj n * (p + x • q)).re ≠ b := fun x hx hxT =>
    hB _ ⟨(hpq x hx).1, .inr (mem_iUnion.2 ⟨e, x, hxT, (hpq x hx).2⟩)⟩
  have hslope : (conj n * q).re ≠ 0 := fun e0 => hbad a (left_mem_Icc.2 hac.2.2.1.le) hac.1 (by
    rw [← h2, ← hpz]
    simp only [Complex.real_smul, mul_add, mul_left_comm (conj n), Complex.add_re,
      Complex.re_ofReal_mul, e0, mul_zero])
  obtain ⟨ς, hς, hneg⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ς * (conj n * q).re < 0 := by
    rcases lt_or_gt_of_ne hslope with hl | hg
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hpt : ∀ s : ℝ, z + (s : ℂ) * (ς • q) = p + (τ + ς * s) • q := fun s => by
    rw [← hpz, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul]
    ring
  have hre : ∀ s : ℝ, (conj n * (z + (s : ℂ) * (ς • q))).re = b + s * (ς * (conj n * q).re) :=
    fun s => by
      simp only [Complex.real_smul, mul_add, mul_left_comm (conj n), Complex.add_re,
        Complex.re_ofReal_mul, h2]
  have hev : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ), z + (s : ℂ) * (ς • q) ∈ interior Q ∧
      τ + ς * s ∈ Ioo a c ∧ τ - ς * s ∈ Ioo a c := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((((by fun_prop : Continuous fun s : ℝ => z + (s : ℂ) * (ς • q)).tendsto' 0 z
        (by simp)).eventually (isOpen_interior.mem_nhds hzi)).and ?_)
    exact (((by fun_prop : Continuous fun s : ℝ => τ + ς * s).tendsto' 0 τ (by simp)).eventually
      (Ioo_mem_nhds hτac.1 hτac.2)).and
      (((by fun_prop : Continuous fun s : ℝ => τ - ς * s).tendsto' 0 τ (by simp)).eventually
        (Ioo_mem_nhds hτac.1 hτac.2))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨ς • q, ς, u / 2, half_pos hu, hς, fun s hs => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hsub (show s ∈ Ioo 0 u from ⟨hs.1, hs.2.trans_lt (half_lt_self hu)⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [hint]
    refine ⟨g1, ?_⟩
    show (conj n * _).re < b
    rw [hre]
    exact add_lt_iff_neg_left.2 (mul_neg_of_pos_of_neg hs.1 hneg)
  · rw [hpt]
    exact (hpq _ (Ioo_subset_Icc_self g2)).2
  · rintro ⟨w, ⟨hw, hwb⟩, hwe⟩
    obtain ⟨g4, g5⟩ := hpq _ (Ioo_subset_Icc_self g3)
    rw [hd.injOn (hQ.subset hw) g4 (hwe.trans g5), show p + (τ - ς * s) • q =
      z + ((-s : ℝ) : ℂ) * (ς • q) by rw [hpt]; congr 2; ring] at hwb
    replace hwb : (conj n * (z + ((-s : ℝ) : ℂ) * (ς • q))).re ≤ b := hwb
    rw [hre] at hwb
    nlinarith [mul_neg_of_pos_of_neg hs.1 hneg]

omit [T2Space S] in
/-- **A generic line keeps general position**, on its upper side. -/
theorem IsTransverse.inter_upperSide (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T) (hQ : IsPiece Q)
    (ht : IsTransverse G.toGraphData h Q) (hn : n ≠ 0)
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b)
    (hB : ∀ z ∈ badPoints G.toGraphData h T, (conj n * z).re ≠ b)
    (hfr : ∀ z ∈ frontier Q, h z ∈ G.support → (conj n * z).re ≠ b) :
    IsTransverse G.toGraphData h (Q ∩ upperSide n b) := by
  rw [upperSide_eq_lowerSide]
  refine ht.inter_lowerSide G hd hT hQ (neg_ne_zero.2 hn) ?_ ?_ ?_ <;>
    simp only [map_neg, neg_mul, Complex.neg_re, ne_eq, neg_inj] <;> assumption

/-- **Finitely many points to be avoided**: a line through none of them and through no point of
the graph on the frontier cuts a piece in general position into two such pieces. -/
theorem exists_badPoints (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ Q, IsPiece Q → IsTransverse G.toGraphData h Q →
      ∀ n : ℂ, ∀ b : ℝ, n ≠ 0 → (∃ m ∈ interior Q, (conj n * m).re = b) →
        (∀ z ∈ B, (conj n * z).re ≠ b) →
        (∀ z ∈ frontier Q, h z ∈ G.support → (conj n * z).re ≠ b) →
        IsTransverse G.toGraphData h (Q ∩ lowerSide n b) ∧
          IsTransverse G.toGraphData h (Q ∩ upperSide n b) := by
  obtain ⟨T, hT⟩ := exists_isCuts G hd
  exact ⟨_, finite_badPoints hd.injOn T, fun Q hQ ht n b hn hl hB hfr =>
    ⟨ht.inter_lowerSide G hd hT hQ hn hl hB hfr, ht.inter_upperSide G hd hT hQ hn hl hB hfr⟩⟩

end BordismPresentation.StringNets
