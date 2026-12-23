import Canon.Lemmas.BordismPresentation.StringNet.Value.Straight
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# The stretches through a piece

In a piece in general position the graph meets the frontier in finitely many points, and every
point of the graph in the piece off the bad interior points is on a stretch through the interior.
Such a stretch is a straight segment in the piece.  Two disjoint compact convex parts of the
piece that reach its interior are separated by lines that avoid any finite set.

## Main definitions

* `BordismPresentation.StringNets.crossing`: the stretches that run through the interior.
* `BordismPresentation.StringNets.stretchPart`: the part of the piece on a stretch.

## Main results

* `BordismPresentation.StringNets.finite_frontier_support`: finitely many frontier points.
* `BordismPresentation.StringNets.exists_crossing_of_mem`: a stretch through a point of the graph.
* `BordismPresentation.StringNets.exists_crossing_data`: a stretch in the piece is a segment.
* `BordismPresentation.StringNets.exists_cutting_line`: separating lines.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- Two gaps with a common point inside one of them are equal. -/
theorem IsGap.eq_of_mem {T : Finset ℝ} {a c a' c' t : ℝ} (h : IsGap T a c) (h' : IsGap T a' c')
    (ht : t ∈ Ioo a c) (ht' : t ∈ Icc a' c') : a' = a ∧ c' = c := by
  have h1 : a' ≤ a := not_lt.1 fun hl => h.2.2.2 a' h'.1 ⟨hl, ht'.1.trans_lt ht.2⟩
  have h2 : c ≤ c' := not_lt.1 fun hl => h.2.2.2 c' h'.2.1 ⟨ht.1.trans_le ht'.2, hl⟩
  exact ⟨h1.antisymm (not_lt.1 fun hl => h'.2.2.2 a h.1 ⟨hl, h.2.2.1.trans_le h2⟩),
    le_antisymm (not_lt.1 fun hl => h'.2.2.2 c h.2.1 ⟨h1.trans_lt h.2.2.1, hl⟩) h2⟩

/-- Two gaps with one upper end are equal. -/
theorem IsGap.eq_left {T : Finset ℝ} {a a' c : ℝ} (h : IsGap T a c) (h' : IsGap T a' c) :
    a' = a := by
  rcases le_total a a' with hle | hle
  · exact (h.eq_of_mem h' (t := (a' + c) / 2) ⟨by linarith [h'.2.2.1], by linarith [h'.2.2.1]⟩
      ⟨by linarith [h'.2.2.1], by linarith [h'.2.2.1]⟩).1
  · exact (h.eq_of_mem h' (t := (a + c) / 2) ⟨by linarith [h.2.2.1], by linarith [h.2.2.1]⟩
      ⟨by linarith [h.2.2.1], by linarith [h.2.2.1]⟩).1

/-- Two gaps with one lower end are equal. -/
theorem IsGap.eq_right {T : Finset ℝ} {a c c' : ℝ} (h : IsGap T a c) (h' : IsGap T a c') :
    c' = c := by
  rcases le_total c c' with hle | hle
  · exact (h.eq_of_mem h' (t := (a + c) / 2) ⟨by linarith [h.2.2.1], by linarith [h.2.2.1]⟩
      ⟨by linarith [h.2.2.1], by linarith [h.2.2.1]⟩).2
  · exact (h.eq_of_mem h' (t := (a + c') / 2) ⟨by linarith [h'.2.2.1], by linarith [h'.2.2.1]⟩
      ⟨by linarith [h'.2.2.1], by linarith [h'.2.2.1]⟩).2

/-- **Separating lines**: two disjoint compact convex sets that meet the interior of a convex set
are strictly separated by a line through the interior avoiding finitely many points. -/
theorem exists_cutting_line {Q K₁ K₂ X : Set ℂ} (hQ : Convex ℝ Q) (hK₁ : IsCompact K₁)
    (hK₁c : Convex ℝ K₁) (hK₂ : IsCompact K₂) (hK₂c : Convex ℝ K₂) (hd : Disjoint K₁ K₂)
    (h₁ : (K₁ ∩ interior Q).Nonempty) (h₂ : (K₂ ∩ interior Q).Nonempty) (hX : X.Finite) :
    ∃ (n : ℂ) (b : ℝ), n ≠ 0 ∧ (∃ m ∈ interior Q, (conj n * m).re = b) ∧
      (∀ z ∈ X, (conj n * z).re ≠ b) ∧ (∀ z ∈ K₁, (conj n * z).re < b) ∧
      ∀ z ∈ K₂, b < (conj n * z).re := by
  obtain ⟨f, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_compact_closed hK₁c hK₁ hK₂c hK₂.isClosed hd
  set n : ℂ := ⟨f 1, f Complex.I⟩ with hn
  have hf : ∀ z : ℂ, (conj n * z).re = f z := fun z => by
    conv_rhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by simp, map_add,
      map_smul, map_smul]
    simp [hn, mul_comm]
  obtain ⟨z₁, hz₁, hi₁⟩ := h₁
  obtain ⟨z₂, hz₂, hi₂⟩ := h₂
  obtain ⟨b, hb, hbX⟩ := ((Ioo_infinite huv).sdiff (hX.image f)).nonempty
  refine ⟨n, b, fun h0 => ?_, ?_, fun z hz e => hbX ⟨z, hz, hf z ▸ e⟩,
    fun z hz => hf z ▸ (hu z hz).trans hb.1, fun z hz => hf z ▸ hb.2.trans (hv z hz)⟩
  · have h1 := hf z₁
    have h2 := hf z₂
    rw [h0, map_zero, zero_mul, Complex.zero_re] at h1 h2
    linarith [hu z₁ hz₁, hv z₂ hz₂]
  · obtain ⟨m, hm, hmb⟩ := hQ.interior.isPreconnected.intermediate_value hi₁ hi₂
      f.continuous.continuousOn
      (show b ∈ Icc (f z₁) (f z₂) from ⟨((hu z₁ hz₁).trans hb.1).le, (hb.2.trans (hv z₂ hz₂)).le⟩)
    exact ⟨m, hm, (hf m).trans hmb⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The stretches that run through the interior of the piece, by edge and end times. -/
def crossing (G : GraphData C S) (h : ℂ → S) (T : Fin G.numEdges → Finset ℝ) (Q : Set ℂ) :
    Set (Fin G.numEdges × ℝ × ℝ) :=
  {w | IsGap (T w.1) w.2.1 w.2.2 ∧ ∃ t ∈ Ioo w.2.1 w.2.2, G.edge w.1 t ∈ h '' interior Q}

theorem finite_crossing (G : GraphData C S) (h : ℂ → S) (T : Fin G.numEdges → Finset ℝ)
    (Q : Set ℂ) : (crossing G h T Q).Finite :=
  (finite_iUnion fun e =>
    (finite_singleton e).prod ((T e).finite_toSet.prod (T e).finite_toSet)).subset fun w hw =>
      mem_iUnion.2 ⟨w.1, rfl, hw.1.1, hw.1.2.1⟩

theorem crossing_mono (G : GraphData C S) (h : ℂ → S) (T : Fin G.numEdges → Finset ℝ)
    {Q R : Set ℂ} (hR : R ⊆ Q) : crossing G h T R ⊆ crossing G h T Q :=
  fun _ hw => ⟨hw.1, hw.2.imp fun _ ht => ⟨ht.1, image_mono (interior_mono hR) ht.2⟩⟩

/-- The points of the piece on a stretch. -/
def stretchPart (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (w : Fin G.numEdges × ℝ × ℝ) :
    Set ℂ :=
  {z ∈ Q | h z ∈ G.edge w.1 '' Icc w.2.1 w.2.2}

/-- A stretch through the interior of a part reaches that part. -/
theorem stretchPart_inter_nonempty {G : GraphData C S} {h : ℂ → S}
    {T : Fin G.numEdges → Finset ℝ} {Q R : Set ℂ} {w : Fin G.numEdges × ℝ × ℝ}
    (hw : w ∈ crossing G h T R) (hR : R ⊆ Q) :
    (stretchPart G h Q w ∩ interior R).Nonempty := by
  obtain ⟨-, t, ht, z, hz, hzt⟩ := hw
  exact ⟨z, ⟨hR (interior_subset hz), t, Ioo_subset_Icc_self ht, hzt.symm⟩, hz⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ}

/-- An inner time off the cuts gives no bad point. -/
theorem notMem_badPoints (G : ColouredGraph C σ U') {T : Fin G.numEdges → Finset ℝ}
    (hT : IsCuts G.toGraphData h T) {e : Fin G.numEdges} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (htT : t ∉ T e) {z : ℂ} (hz : G.edge e t = h z) : z ∉ badPoints G.toGraphData h T := by
  rintro ⟨-, ⟨v, hv⟩ | hb⟩
  · exact (G.edge_mem e t ht).2 ⟨v, hv.trans hz.symm⟩
  · obtain ⟨e', t', ht', he'⟩ := mem_iUnion.1 hb
    obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G ht ((hT e').1 ht') (hz.trans he'.symm)
    exact htT ht'

variable [T2Space S]

omit [T2Space S] in
/-- Near an interior point of the piece on the graph every nearby time is in the interior. -/
theorem eventually_mem_image_interior (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {e : Fin G.numEdges} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ interior Q) (he : G.edge e t = h z) :
    ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] t, G.edge e x ∈ h '' interior Q :=
  (continuousOn_graph_edge G e t ht).eventually
    (he ▸ (isOpen_image_disc hd isOpen_interior hQ.interior_subset_openUnitSquare).mem_nhds
      (mem_image_of_mem h hz))

/-- The frontier of a piece in general position meets the graph in finitely many points. -/
theorem finite_frontier_support (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) (ht : IsTransverse G.toGraphData h Q) :
    {z ∈ frontier Q | h z ∈ G.support}.Finite := by
  classical
  obtain ⟨-, hv, hedge⟩ := ht
  have hclosed : IsClosed (h '' frontier Q) :=
    (hQ.isCompact.of_isClosed_subset isClosed_frontier hQ.frontier_subset).image_of_continuousOn
      ((continuousOn_disc hd).mono (hQ.frontier_subset.trans hQ.subset)) |>.isClosed
  let K : Fin G.numEdges → Set ℝ := fun e => Icc (0 : ℝ) 1 ∩ G.edge e ⁻¹' (h '' frontier Q)
  have hKfin : ∀ e, (K e).Finite := by
    intro e
    have hKc : IsCompact (K e) := isCompact_Icc.of_isClosed_subset
      ((continuousOn_graph_edge G e).preimage_isClosed_of_isClosed isClosed_Icc hclosed)
      inter_subset_left
    have hiso : ∀ t ∈ K e, ∃ V ∈ 𝓝 t, V ∩ K e ⊆ {t} := by
      rintro t ⟨htI, z, hz, hzt⟩
      obtain ⟨d, ς, ε, hε, hς, hg⟩ := hedge e t
        (mem_Ioo_of_edge_eq G htI hzt.symm (hv z hz)) z hz hzt.symm
      refine ⟨Ioo (t - ε) (t + ε), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
      rintro x ⟨hx, -, y, hy, hyx⟩
      by_contra hne
      obtain ⟨g1, g2, g3⟩ := hg |x - t| ⟨abs_pos.2 (sub_ne_zero.2 hne),
        (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩).le⟩
      by_cases hside : x = t + ς * |x - t|
      · rw [← hside] at g2
        obtain rfl := hd.injOn (hQ.subset (hQ.frontier_subset hy))
          (hQ.subset (interior_subset g1)) (hyx.trans g2)
        exact hy.2 g1
      · have hx' : x = t - ς * |x - t| := by
          rcases hς with rfl | rfl <;> rcases abs_choice (x - t) with e | e <;>
            rw [e] at hside ⊢ <;> first
              | linarith
              | exact absurd (by ring) hside
        rw [← hx'] at g3
        exact g3 ⟨y, hQ.frontier_subset hy, hyx⟩
    choose! V hV hV' using hiso
    obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover V hV
    exact (t.finite_toSet).subset fun x hx => by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov hx)
      rwa [show x = c from hV' c (htK c hc) ⟨hxc, hx⟩]
  refine Set.Finite.of_injOn (f := h) (t := ⋃ e, G.edge e '' K e) (fun z hz => ?_)
    (hd.injOn.mono fun z hz => hQ.subset (hQ.frontier_subset hz.1))
    (finite_iUnion fun e => (hKfin e).image _)
  rcases hz.2 with ⟨v, hvz⟩ | hz'
  · exact absurd hvz (hv z hz.1 v)
  · obtain ⟨e, t, ht, hte⟩ := mem_iUnion.1 hz'
    exact mem_iUnion.2 ⟨e, t, ⟨ht, z, hz.1, hte.symm⟩, hte⟩

omit [T2Space S] in
/-- **A point of the graph in the piece is on a stretch through the interior**, unless it is a bad
interior point. -/
theorem exists_crossing_of_mem (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T)
    (ht : IsTransverse G.toGraphData h Q) {e : Fin G.numEdges} {t : ℝ}
    (htI : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Q) (he : G.edge e t = h z)
    (hzB : z ∈ interior Q → z ∉ badPoints G.toGraphData h T) :
    ∃ a c, (e, a, c) ∈ crossing G.toGraphData h T Q ∧ t ∈ Icc a c := by
  classical
  by_cases hzi : z ∈ interior Q
  · obtain ⟨a, c, hac, htac, -⟩ := exists_stretch_through G hd hT
      (hQ.interior_subset_openUnitSquare hzi) (hzB hzi) htI he
    exact ⟨a, c, ⟨hac, t, htac, z, hzi, he.symm⟩, Ioo_subset_Icc_self htac⟩
  have hzf : z ∈ frontier Q := ⟨subset_closure hz, hzi⟩
  have hτ := mem_Ioo_of_edge_eq G htI he (ht.2.1 z hzf)
  obtain ⟨d, ς, ε, hε, hς, hg⟩ := ht.2.2 e t hτ z hzf he
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  have hto : Tendsto (fun s => t + ς * s) (𝓝[>] 0) (𝓝 t) := tendsto_nhdsWithin_of_tendsto_nhds
    ((by fun_prop : Continuous fun s => t + ς * s).tendsto' 0 t (by simp))
  -- no cut lies strictly between `t` and a nearby time on the inner side
  have hfar : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ), ∀ x ∈ T e, x ≠ t → s < |x - t| :=
    (Finset.eventually_all _).2 fun x _ => by
      by_cases hx : x = t
      · exact .of_forall fun _ h => absurd hx h
      · exact ((eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hx))).filter_mono
          nhdsWithin_le_nhds).mono fun _ h _ => h
  obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩ :=
    ((((eventually_mem_nhdsWithin.and (Ioc_mem_nhdsGT hε)).and hfar).and
      (hto.eventually (Ioo_mem_nhds hτ.1 hτ.2)))).exists
  obtain ⟨g1, g2, -⟩ := hg s hs2
  have hne : t + ς * s ∉ T e := fun hx => by
    have := hs3 _ hx (by simpa using mul_ne_zero hς0 (mem_Ioi.1 hs1).ne')
    rcases hς with rfl | rfl <;> simp [abs_of_pos (mem_Ioi.1 hs1)] at this
  obtain ⟨a, c, hac, htac, -⟩ := exists_stretch_through G hd hT
    (hQ.interior_subset_openUnitSquare g1) (notMem_badPoints G hT hs4 hne g2)
    (Ioo_subset_Icc_self hs4) g2
  refine ⟨a, c, ⟨hac, _, htac, _, g1, g2.symm⟩, ?_⟩
  constructor <;> by_contra hlt
  · have := hs3 a hac.1 (ne_of_gt (not_le.1 hlt))
    rw [abs_of_pos (sub_pos.2 (not_le.1 hlt))] at this
    rcases hς with rfl | rfl <;> linarith [htac.1, mem_Ioi.1 hs1, not_le.1 hlt]
  · have := hs3 c hac.2.1 (ne_of_lt (not_le.1 hlt))
    rw [abs_of_neg (sub_neg.2 (not_le.1 hlt))] at this
    rcases hς with rfl | rfl <;> linarith [htac.2, mem_Ioi.1 hs1, not_le.1 hlt]

/-- An end in the interior of the times of a stretch in the piece is an end of the stretch, and
is there a bad point. -/
theorem end_mem_frontier_or {a c x₀ : ℝ} {p q : ℂ}
    (hx₀ : x₀ ∈ Icc a c) (hmin : ∀ x ∈ Icc a c, p + x • q ∈ Q → x₀ ≤ x)
    (hmem : p + x₀ • q ∈ Q) :
    p + x₀ • q ∈ frontier Q ∨ (x₀ = a ∧ p + x₀ • q ∈ interior Q) := by
  by_cases hi : p + x₀ • q ∈ interior Q
  · refine .inr ⟨hx₀.1.antisymm' (not_lt.1 fun hlt => ?_), hi⟩
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (((by fun_prop : Continuous fun x : ℝ => p + x • q).continuousAt
      (x := x₀) |>.eventually (isOpen_interior.mem_nhds hi)).filter_mono
        (nhdsWithin_le_nhds (s := Iio x₀)) |>.and
      (Ioo_mem_nhdsLT hlt)).exists.imp fun x hx => (⟨⟨hx.1, hx.2⟩, hx.2.2⟩ :
        (p + x • q ∈ interior Q ∧ x ∈ Ioo a x₀) ∧ x < x₀)
    exact (hmin x ⟨hx2.1.le, (hx2.2.trans_le hx₀.2).le⟩ (interior_subset hx1)).not_gt hx3
  · exact .inl ⟨subset_closure hmem, hi⟩

omit [T2Space S] in
/-- **A stretch through the interior is a segment in the piece**: it is straight, and its times
in the piece form an interval whose ends are on the frontier or are bad points inside. -/
theorem exists_crossing_data (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T)
    {e : Fin G.numEdges} {a c : ℝ} (hw : (e, a, c) ∈ crossing G.toGraphData h T Q) :
    ∃ (p q : ℂ) (x₀ x₁ : ℝ), q ≠ 0 ∧ a ≤ x₀ ∧ x₀ < x₁ ∧ x₁ ≤ c ∧
      (∀ x ∈ Icc a c, p + x • q ∈ unitSquare ∧ G.edge e x = h (p + x • q)) ∧
      (∀ x ∈ Icc a c, (p + x • q ∈ Q ↔ x ∈ Icc x₀ x₁)) ∧
      (∀ x ∈ Ioo x₀ x₁, p + x • q ∈ interior Q) ∧
      (p + x₀ • q ∈ frontier Q ∨
        (x₀ = a ∧ p + x₀ • q ∈ interior Q ∧ p + x₀ • q ∈ badPoints G.toGraphData h T)) ∧
      (p + x₁ • q ∈ frontier Q ∨
        (x₁ = c ∧ p + x₁ • q ∈ interior Q ∧ p + x₁ • q ∈ badPoints G.toGraphData h T)) := by
  obtain ⟨hac, t, ht, z, hz, hzt⟩ := hw
  obtain ⟨hsub, -, -, hgap⟩ := hT e
  obtain ⟨p, q, hpq⟩ := (hgap a c hac).resolve_left fun hout =>
    hout t ht ⟨z, hQ.subset (interior_subset hz), hzt⟩
  have htz : p + t • q ∈ interior Q :=
    hd.injOn (hQ.subset (interior_subset hz)) (hpq t (Ioo_subset_Icc_self ht)).1
      (hzt.trans (hpq t (Ioo_subset_Icc_self ht)).2) ▸ hz
  have hq : q ≠ 0 := fun h0 => by
    have h1 := (hsub hac.1).1
    have h2 := (hsub hac.2.1).2
    have := G.edge_injOn e (x₁ := (a + t) / 2) (x₂ := t)
      ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by rw [(hpq _ ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩).2,
        (hpq t (Ioo_subset_Icc_self ht)).2, h0, smul_zero, smul_zero])
    linarith [ht.1]
  set X := Icc a c ∩ (fun x : ℝ => p + x • q) ⁻¹' Q with hX
  have hXc : IsCompact X := isCompact_Icc.inter_right (hQ.isClosed.preimage (by fun_prop))
  have htX : t ∈ X := ⟨Ioo_subset_Icc_self ht, (interior_subset htz : p + t • q ∈ Q)⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hXc.exists_isLeast ⟨t, htX⟩
  obtain ⟨x₁, hx₁, hmax⟩ := hXc.exists_isGreatest ⟨t, htX⟩
  have hlt₀ : x₀ < t := by
    obtain ⟨x, hx1, hx2⟩ := (((by fun_prop : Continuous fun x : ℝ => p + x • q).continuousAt
      (x := t) |>.eventually (isOpen_interior.mem_nhds htz)).filter_mono
        (nhdsWithin_le_nhds (s := Iio t)) |>.and (Ioo_mem_nhdsLT ht.1)).exists
    exact (hmin ⟨⟨hx2.1.le, hx2.2.le.trans ht.2.le⟩,
      (interior_subset hx1 : p + x • q ∈ Q)⟩).trans_lt hx2.2
  have hlt₁ : t < x₁ := by
    obtain ⟨x, hx1, hx2⟩ := (((by fun_prop : Continuous fun x : ℝ => p + x • q).continuousAt
      (x := t) |>.eventually (isOpen_interior.mem_nhds htz)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi t)) |>.and (Ioo_mem_nhdsGT ht.2)).exists
    exact hx2.1.trans_le (hmax ⟨⟨ht.1.le.trans hx2.1.le, hx2.2.le⟩,
      (interior_subset hx1 : p + x • q ∈ Q)⟩)
  have hint : ∀ x ∈ Ioo x₀ x₁, p + x • q ∈ interior Q := by
    intro x hx
    rcases lt_trichotomy x t with hlt | rfl | hgt
    · refine hQ.convex.openSegment_interior_closure_subset_interior htz (subset_closure hx₀.2)
        ⟨(x - x₀) / (t - x₀), (t - x) / (t - x₀), div_pos (sub_pos.2 hx.1) (sub_pos.2 hlt₀),
          div_pos (sub_pos.2 hlt) (sub_pos.2 hlt₀), by field_simp [(sub_pos.2 hlt₀).ne']; ring, ?_⟩
      have : t - x₀ ≠ 0 := (sub_pos.2 hlt₀).ne'
      match_scalars <;> field_simp <;> ring
    · exact htz
    · refine hQ.convex.openSegment_interior_closure_subset_interior htz (subset_closure hx₁.2)
        ⟨(x₁ - x) / (x₁ - t), (x - t) / (x₁ - t), div_pos (sub_pos.2 hx.2) (sub_pos.2 hlt₁),
          div_pos (sub_pos.2 hgt) (sub_pos.2 hlt₁), by field_simp [(sub_pos.2 hlt₁).ne']; ring, ?_⟩
      have : x₁ - t ≠ 0 := (sub_pos.2 hlt₁).ne'
      match_scalars <;> field_simp <;> ring
  have hbad : ∀ x ∈ Icc a c, x ∈ T e → p + x • q ∈ badPoints G.toGraphData h T := fun x hx hxT =>
    ⟨(hpq x hx).1, .inr (mem_iUnion.2 ⟨e, x, hxT, (hpq x hx).2⟩)⟩
  refine ⟨p, q, x₀, x₁, hq, hx₀.1.1, hlt₀.trans hlt₁, hx₁.1.2, hpq, fun x hx => ?_, hint, ?_, ?_⟩
  · refine ⟨fun hxQ => ⟨hmin ⟨hx, hxQ⟩, hmax ⟨hx, hxQ⟩⟩, fun hxI => ?_⟩
    rcases hxI.1.eq_or_lt with rfl | h0
    · exact hx₀.2
    rcases hxI.2.eq_or_lt with rfl | h1
    · exact hx₁.2
    · exact interior_subset (hint x ⟨h0, h1⟩)
  · exact (end_mem_frontier_or hx₀.1 (fun x hx hxQ => hmin ⟨hx, hxQ⟩) hx₀.2).imp_right
      fun ⟨h1, h2⟩ => ⟨h1, h2, hbad x₀ hx₀.1 (h1 ▸ hac.1)⟩
  · by_cases hi : p + x₁ • q ∈ interior Q
    · have h1 : x₁ = c := hx₁.1.2.antisymm (not_lt.1 fun hlt => by
        obtain ⟨x, hx1, hx2⟩ := (((by fun_prop : Continuous fun x : ℝ => p + x • q).continuousAt
          (x := x₁) |>.eventually (isOpen_interior.mem_nhds hi)).filter_mono
            (nhdsWithin_le_nhds (s := Ioi x₁)) |>.and (Ioo_mem_nhdsGT hlt)).exists
        exact (hmax ⟨⟨hx₁.1.1.trans hx2.1.le, hx2.2.le⟩,
          (interior_subset hx1 : p + x • q ∈ Q)⟩).not_gt hx2.1)
      exact .inr ⟨h1, hi, hbad x₁ hx₁.1 (h1 ▸ hac.2.1)⟩
    · exact .inl ⟨subset_closure hx₁.2, hi⟩

omit [T2Space S] in
/-- The part of the piece on a stretch through it is compact and convex. -/
theorem isCompact_convex_stretchPart (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T)
    {w : Fin G.numEdges × ℝ × ℝ} (hw : w ∈ crossing G.toGraphData h T Q) :
    IsCompact (stretchPart G.toGraphData h Q w) ∧ Convex ℝ (stretchPart G.toGraphData h Q w) := by
  obtain ⟨p, q, x₀, x₁, -, hax, -, hxc, hpq, hiff, -⟩ :=
    exists_crossing_data G hd hQ hT (e := w.1) (a := w.2.1) (c := w.2.2) hw
  have heq : stretchPart G.toGraphData h Q w =
      (AffineMap.lineMap p (p + q) : ℝ →ᵃ[ℝ] ℂ) '' Icc x₀ x₁ := by
    have hlm : ∀ x : ℝ, (AffineMap.lineMap p (p + q) : ℝ →ᵃ[ℝ] ℂ) x = p + x • q := fun x => by
      simp [AffineMap.lineMap_apply, add_comm]
    ext z
    simp only [mem_image, hlm]
    constructor
    · rintro ⟨hz, x, hx, hxz⟩
      obtain rfl := hd.injOn (hQ.subset hz) (hpq x hx).1 (hxz.symm.trans (hpq x hx).2)
      exact ⟨x, (hiff x hx).1 hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Icc w.2.1 w.2.2 := Icc_subset_Icc hax hxc hx
      exact ⟨(hiff x hx').2 hx, x, hx', (hpq x hx').2⟩
  rw [heq]
  exact ⟨isCompact_Icc.image
      (AffineMap.lineMap p (p + q) : ℝ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional,
    (convex_Icc x₀ x₁).affine_image _⟩

end BordismPresentation.StringNets
