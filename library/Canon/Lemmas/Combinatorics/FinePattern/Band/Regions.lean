/-
The band of a drawn surface and the regions in it.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Shrink
import Canon.Lemmas.Combinatorics.FinePattern.Band.Strip
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Regions

/-!
# The band of a drawn surface

The band of a drawn surface is what the push off the boundary leaves: the squares below the level
one half, read along each line as a strip of height one.  It is closed, locally finite, and meets
the pushed surface in the pushed boundary edges only.  An open part of a strip is a region of what
its frontier cuts, and so are a triangle of the pushed
surface with drawn sides and two triangles on an inner side that is not drawn.

## Main definitions and results

* `FinePattern.Drawing.bandChart`: the chart of the band along a line.
* `FinePattern.Drawing.band`, `FinePattern.Drawing.isClosed_band`.
* `FinePattern.Drawing.LocallyFiniteCells.shrink`: the pushed drawing is locally finite.
* `FinePattern.Drawing.mem_band_inter_shrink`: where the band meets the pushed surface.
* `FinePattern.Drawing.connectedComponentIn_bandChart`: **regions in the band**.
* `FinePattern.Drawing.connectedComponentIn_shrink_triangle`,
  `FinePattern.Drawing.connectedComponentIn_shrink_square`: **regions inside**.
-/

universe u w

noncomputable section

open Set Topology

namespace FinePattern

/-- **A connected set that a closed set cuts off from the rest is a component.** -/
theorem connectedComponentIn_eq_of_subset_union {W : Type*} [TopologicalSpace W] {A R T : Set W}
    (hR : IsPreconnected R) (hRA : R ⊆ A) (hcl : closure R ∩ A ⊆ R) (hT : IsClosed T)
    (hdisj : Disjoint R T) (hcover : A ⊆ closure R ∪ T) {z : W} (hz : z ∈ R) :
    connectedComponentIn A z = R := by
  refine (hR.subset_connectedComponentIn hz hRA).antisymm' fun y hy => ?_
  have hC := connectedComponentIn_subset A z
  by_contra hn
  obtain ⟨v, hv, hv₁, hv₂⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    _ _ isClosed_closure hT (hC.trans hcover)
    ⟨z, mem_connectedComponentIn (hRA hz), subset_closure hz⟩
    ⟨y, hy, (hcover (hC hy)).resolve_left fun hyc => hn (hcl ⟨hyc, hC hy⟩)⟩
  exact hdisj.notMem_of_mem_left (hcl ⟨hv₁, hC hv⟩) hv₂

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {X : Type w} {b : X → V}
  {σ : Equiv.Perm X}

/-- The simplices at a vertex of the boundary are finitely many. -/
theorem Collar.finite_simplices_mem (B : Collar G b σ) (x : X) :
    {t ∈ simplices (cliques G) | b x ∈ t}.Finite := by
  refine ((Finset.range ((B.fan x).len + 1)).image (B.fan x).vertex ∪ {b x}).powerset.finite_toSet
    |>.subset fun t ⟨ht, hx⟩ => Finset.mem_powerset.2 fun v hv => ?_
  rcases eq_or_ne v (b x) with rfl | hne
  · simp
  rcases ht with ht | ht
  · obtain ⟨i, hi, rfl⟩ := ((B.fan x).mem_iff v).1 (ht.2 hx hv hne.symm)
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)
  · exact absurd (Finset.card_le_one.1 ht.le v hv _ hx) hne

namespace Drawing

variable {W : Type*} [TopologicalSpace W] (D : Drawing (cliques G) W) (B : Collar G b σ)

/-- The chart of the band along the line of a position. -/
def bandChart (x : X) (z : ℝ × ℝ) : W := D.map (B.strip x (z.1, z.2 / 2))

/-- The band. -/
def band : Set W := ⋃ x, D.bandChart B x '' (Icc 0 1 ×ˢ Icc (0 : ℝ) 1)

/-- A drawing is continuous along each square. -/
theorem continuousOn_map_square (x : X) :
    ContinuousOn (D.map ∘ B.square x) (Icc 0 1 ×ˢ Icc (0 : ℝ) 1) := by
  set S := {s ∈ ((B.squareVertices x).powerset : Set (Finset V)) | s ∈ simplices (cliques G)}
  have := ((Finset.finite_toSet _).subset (show S ⊆ _ from fun s hs => hs.1)).to_subtype
  refine ((locallyFinite_of_finite fun s : S => weights (s : Finset V)).continuousOn_iUnion
    (fun s => isClosed_weights _) fun s => D.continuousOn _ s.2.2).comp (B.continuousOn_square x)
    fun z hz => ?_
  obtain ⟨s, hs, hsub, hm⟩ := B.square_carrier x hz
  exact mem_iUnion.2 ⟨⟨s, Finset.mem_powerset.2 hsub, hs⟩, hm⟩

/-- **The squares are locally finite.** -/
theorem LocallyFiniteCells.squares {D : Drawing (cliques G) W} (h : D.LocallyFiniteCells) :
    LocallyFinite fun x => (D.map ∘ B.square x) '' (Icc 0 1 ×ˢ Icc (0 : ℝ) 1) := fun w => by
  obtain ⟨U, hU, hfin⟩ := h w
  have hX : ∀ t : Finset V, {x | b x ∈ t ∨ b (σ x) ∈ t}.Finite := fun t =>
    (t.finite_toSet.preimage B.induced.injective.injOn).union
      ((t.finite_toSet.preimage B.induced.injective.injOn).preimage σ.injective.injOn)
  refine ⟨U, hU, (hfin.biUnion fun t _ => hX t.1).subset ?_⟩
  rintro x ⟨_, ⟨z, hz, rfl⟩, hzU⟩
  obtain ⟨t, ht, -, hm⟩ := B.square_carrier x hz
  exact mem_iUnion₂.2 ⟨⟨t, ht⟩, ⟨_, ⟨_, hm, rfl⟩, hzU⟩, B.end_mem_of_square_mem x hz hm⟩

/-- **The pushed drawing is locally finite.** -/
theorem LocallyFiniteCells.shrink {D : Drawing (cliques G) W} (h : D.LocallyFiniteCells) :
    (D.shrink B).LocallyFiniteCells := fun w => by
  obtain ⟨U, hU, hfin⟩ := h w
  obtain ⟨U', hU', hfin'⟩ := h.squares B w
  refine ⟨U ∩ U', Filter.inter_mem hU hU', Finite.of_finite_image
    (((hfin.image Subtype.val).union (hfin'.biUnion fun x _ =>
      (B.finite_simplices_mem x).union (B.finite_simplices_mem (σ x)))).subset ?_)
    Subtype.val_injective.injOn⟩
  rintro _ ⟨⟨t, ht⟩, ⟨_, ⟨y, hy, rfl⟩, hyU⟩, rfl⟩
  rcases B.shrink_cases (weights_subset_body ht hy) with ⟨x, z, hz, rfl, e⟩ | ⟨-, e⟩
  · refine .inr (mem_iUnion₂.2 ⟨x, ⟨_, ⟨pushLevel z, pushLevel_mem hz, ?_⟩, hyU.2⟩, ?_⟩)
    · exact congrArg D.map e.symm
    · exact (B.end_mem_of_square_mem x hz hy).imp (fun h => ⟨ht, h⟩) fun h => ⟨ht, h⟩
  · refine .inl ⟨⟨t, ht⟩, ⟨_, ⟨y, hy, ?_⟩, hyU.1⟩, rfl⟩
    exact congrArg D.map e.symm

theorem bandChart_eq_square {x : X} {n : ℤ} {z : ℝ × ℝ} (h : z.1 ∈ Icc (n : ℝ) (n + 1))
    (hs : z.2 ∈ Icc (0 : ℝ) 1) :
    D.bandChart B x z = D.map (B.square ((σ ^ n) x) (z.1 - n, z.2 / 2)) :=
  congrArg D.map (B.strip_of_mem x h ⟨by linarith [hs.1], by linarith [hs.2]⟩)

/-- Over one edge the chart is the lower half of the square. -/
theorem bandChart_eq_map {x : X} {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    D.bandChart B x z = D.map (B.square x (z.1, z.2 / 2)) :=
  congrArg D.map (B.square_eq_strip x (z := (z.1, z.2 / 2))
    ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩).symm

/-- The chart from a later position is the chart moved. -/
theorem bandChart_shift (x : X) (n : ℤ) (r s : ℝ) :
    D.bandChart B ((σ ^ n) x) (r, s) = D.bandChart B x (r + n, s) :=
  congrArg D.map (B.strip_shift x n r (s / 2))

/-- The chart is continuous. -/
theorem continuousOn_bandChart (x : X) :
    ContinuousOn (D.bandChart B x) (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hmap : ∀ n : ℤ, ContinuousOn (D.bandChart B x) (Icc (n : ℝ) (n + 1) ×ˢ Icc (0 : ℝ) 1) :=
    fun n => ((D.continuousOn_map_square B ((σ ^ n) x)).comp
      (Continuous.continuousOn (f := fun z : ℝ × ℝ => (z.1 - n, z.2 / 2)) (by fun_prop))
      fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
        by linarith [hz.2.2]⟩).congr fun z hz => D.bandChart_eq_square B hz.1 hz.2
  rintro ⟨r, s⟩ ⟨-, hs⟩
  have h₁ := Int.floor_le r
  have h₂ := Int.lt_floor_add_one r
  refine ((hmap (⌊r⌋ - 1)).union_of_isClosed (hmap ⌊r⌋) (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc) (r, s) (.inr ⟨⟨h₁, h₂.le⟩, hs⟩)).mono_of_mem_nhdsWithin ?_
  refine Filter.mem_of_superset (inter_mem_nhdsWithin _
    (prod_mem_nhds (Ioo_mem_nhds (show (⌊r⌋ : ℝ) - 1 < r by linarith) h₂) Filter.univ_mem)) ?_
  rintro ⟨r', s'⟩ ⟨⟨-, hs'⟩, ⟨h₃, h₄⟩, -⟩
  rcases le_total r' (⌊r⌋ : ℝ) with h | h
  · exact .inl ⟨⟨by push_cast; exact h₃.le, by push_cast; linarith⟩, hs'⟩
  · exact .inr ⟨⟨h, h₄.le⟩, hs'⟩

/-- The chart lies in the band. -/
theorem bandChart_mem_band (x : X) {z : ℝ × ℝ} (hs : z.2 ∈ Icc (0 : ℝ) 1) :
    D.bandChart B x z ∈ D.band B := by
  refine mem_iUnion.2 ⟨(σ ^ ⌊z.1⌋) x, (z.1 - ⌊z.1⌋, z.2), ?_, ?_⟩
  · exact ⟨⟨by linarith [Int.floor_le z.1], by linarith [Int.lt_floor_add_one z.1]⟩, hs⟩
  · rw [D.bandChart_shift]
    simp

/-- The band is drawn. -/
theorem band_subset_support : D.band B ⊆ D.support := iUnion_subset fun x => by
  rintro _ ⟨z, hz, rfl⟩
  rw [D.bandChart_eq_map B hz]
  exact mem_image_of_mem _ (B.square_mem_body x ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩)

/-- **The drawn surface is the pushed surface and the band.** -/
theorem support_subset_shrink_union_band :
    D.support ⊆ (D.shrink B).support ∪ D.band B := by
  rintro _ ⟨y, hy, rfl⟩
  rcases B.mem_image_shrink_or_band hy with ⟨y', hy', rfl⟩ | ⟨x, z, hz, hz2, rfl⟩
  · exact .inl ⟨y', hy', rfl⟩
  · refine .inr (mem_iUnion.2 ⟨x, (z.1, 2 * z.2), ⟨hz.1, by linarith [hz.2.1], by linarith⟩, ?_⟩)
    have h2 : 2 * z.2 / 2 = z.2 := by ring
    rw [bandChart, h2, B.square_eq_strip x hz]

/-- The band is below the pushed surface. -/
theorem bandChart_notMem_shrink {x : X} {z : ℝ × ℝ} (hs : z.2 ∈ Ico (0 : ℝ) 1) :
    D.bandChart B x z ∉ (D.shrink B).support := by
  rintro ⟨y, hy, he⟩
  have hz : (Int.fract z.1, z.2 / 2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by linarith [hs.1], by linarith [hs.2]⟩
  have h := D.injOn (B.mapsTo_shrink hy) (B.square_mem_body _ hz) he
  have hb : boundaryWeight b (B.shrink y) ≤ 3 / 4 :=
    (B.image_shrink_body.subset (mem_image_of_mem _ hy)).2
  rw [h, B.boundaryWeight_square _ hz] at hb
  linarith [hs.2]

/-- **The band meets the pushed surface in pushed boundary edges only.** -/
theorem mem_band_inter_shrink {p : W} (hp : p ∈ D.band B) (hp' : p ∈ (D.shrink B).support) :
    ∃ x, p ∈ (D.shrink B).cell {b x, b (σ x)} := by
  obtain ⟨x, z, hz, rfl⟩ := mem_iUnion.1 hp |>.imp fun x hx => hx
  have h1 : z.2 = 1 := by
    by_contra h
    exact D.bandChart_notMem_shrink B ⟨hz.2.1, lt_of_le_of_ne hz.2.2 h⟩ hp'
  refine ⟨x, (1 - z.1) • Pi.single (b x) 1 + z.1 • Pi.single (b (σ x)) 1,
    convex_weights _ (single_mem_weights (by simp)) (single_mem_weights (by simp))
      (by linarith [hz.1.2]) hz.1.1 (by ring), ?_⟩
  show D.map (B.shrink _) = _
  rw [← B.square_bottom x hz.1, B.shrink_square (z := (z.1, 0)) ⟨hz.1, le_rfl, zero_le_one⟩,
    D.bandChart_eq_map B hz]
  simp [pushLevel, h1]

variable [T2Space W]

/-- The band is closed. -/
theorem isClosed_band (h : D.LocallyFiniteCells) : IsClosed (D.band B) :=
  ((h.squares B).subset fun x => by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(z.1, z.2 / 2), ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, ?_⟩
    rw [D.bandChart_eq_map B hz, Function.comp_apply]).isClosed_iUnion fun x =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((D.continuousOn_bandChart B x).mono (prod_mono_left (subset_univ _)))).isClosed

/-- The pushed surface is closed. -/
theorem isClosed_support_shrink (h : D.LocallyFiniteCells) : IsClosed (D.shrink B).support := by
  rw [(D.shrink B).support_eq]
  exact (h.shrink B).isClosed_biUnion subset_rfl

/-- **The closure of an open part of a strip.** -/
theorem closure_image_bandChart (x : X) {Q : Set (ℝ × ℝ)} (hQ : Q ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    (hQc : IsCompact (closure Q)) :
    closure (D.bandChart B x '' Q) = D.bandChart B x '' closure Q := by
  have hsub : closure Q ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
    closure_minimal hQ (isClosed_univ.prod isClosed_Icc)
  have hc := (D.continuousOn_bandChart B x).mono hsub
  exact (closure_minimal (image_mono subset_closure) (hQc.image_of_continuousOn hc).isClosed
    ).antisymm hc.image_closure

/-- **A part of a strip open in it is cut off from the rest of the drawn surface** by a closed
set, below the top. -/
theorem exists_isClosed_rest (h : D.LocallyFiniteCells) (x : X) {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q) :
    ∃ T : Set W, IsClosed T ∧
      Disjoint (D.bandChart B x '' (Q ∩ univ ×ˢ Ico (0 : ℝ) 1)) T ∧
      D.support ⊆ D.bandChart B x '' (Q ∩ univ ×ˢ Icc (0 : ℝ) 1) ∪ T := by
  -- the points of a square over the part
  let S : X → Set (ℝ × ℝ) := fun y =>
    ⋃ n ∈ {n : ℤ | (σ ^ n) x = y}, (fun q : ℝ × ℝ => (q.1 + n, q.2)) ⁻¹' Q
  let rest : X → Set W := fun y => D.bandChart B y '' ((Icc 0 1 ×ˢ Icc (0 : ℝ) 1) \ S y)
  have hrest : IsClosed (⋃ y, rest y) := by
    refine ((h.squares B).subset fun y => ?_).isClosed_iUnion fun y => ?_
    · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
      refine ⟨(q.1, q.2 / 2), ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩, ?_⟩
      rw [D.bandChart_eq_map B hq, Function.comp_apply]
    · exact ((IsCompact.diff (isCompact_Icc.prod isCompact_Icc) (isOpen_biUnion fun n _ =>
        hQ.preimage (by fun_prop))).image_of_continuousOn ((D.continuousOn_bandChart B y).mono
          (sdiff_subset.trans (prod_mono_left (subset_univ _))))).isClosed
  refine ⟨(D.shrink B).support ∪ ⋃ y, rest y, (D.isClosed_support_shrink B h).union hrest,
    disjoint_union_right.2 ⟨disjoint_left.2 ?_, disjoint_left.2 ?_⟩, fun v hv => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact D.bandChart_notMem_shrink B hq.2.2
  · rintro _ ⟨q, hq, rfl⟩ hr
    obtain ⟨y, q', ⟨hq', hS⟩, he⟩ := mem_iUnion.1 hr |>.imp fun y hy => hy
    have hbody : ∀ (v : X) (r : ℝ × ℝ), r.2 ∈ Icc (0 : ℝ) 1 →
        B.strip v (r.1, r.2 / 2) ∈ body (cliques G) := fun v r hr => B.square_mem_body _
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨hσ, hf, hs⟩ := (B.strip_eq_iff y
      (z := (q'.1, q'.2 / 2)) (z' := (q.1, q.2 / 2))
      ⟨by linarith [hq'.2.1], by linarith [hq'.2.2]⟩
      ⟨by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩).1
        (D.injOn (hbody y q' hq'.2) (hbody x q (Ico_subset_Icc_self hq.2.2)) he)
    refine hS (mem_iUnion₂.2 ⟨⌊q.1⌋ - ⌊q'.1⌋, ?_, ?_⟩)
    · show (σ ^ (⌊q.1⌋ - ⌊q'.1⌋)) x = y
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ← hσ, ← Equiv.Perm.mul_apply,
        ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    · show (q'.1 + ((⌊q.1⌋ - ⌊q'.1⌋ : ℤ) : ℝ), q'.2) ∈ Q
      convert hq.1 using 1
      refine Prod.ext ?_ (by simpa using hs)
      push_cast
      linarith [Int.floor_add_fract q.1, Int.floor_add_fract q'.1]
  rcases D.support_subset_shrink_union_band B hv with hv | hv
  · exact .inr (.inl hv)
  obtain ⟨y, q, hq, rfl⟩ := mem_iUnion.1 hv |>.imp fun y hy => hy
  by_cases hS : q ∈ S y
  · obtain ⟨n, hn, hnq⟩ := mem_iUnion₂.1 hS
    exact .inl ⟨_, ⟨hnq, trivial, hq.2⟩, by rw [← D.bandChart_shift, hn]⟩
  · exact .inr (.inr (mem_iUnion.2 ⟨y, q, ⟨hq, hS⟩, rfl⟩))

/-- **Near a point of an open part, top excluded, the drawn surface is that part.** -/
theorem eventually_mem_bandChart (h : D.LocallyFiniteCells) (x : X) {Q : Set (ℝ × ℝ)}
    (hQ : IsOpen Q) {z : W} (hz : z ∈ D.bandChart B x '' (Q ∩ univ ×ˢ Ico (0 : ℝ) 1)) :
    ∀ᶠ v in 𝓝 z, v ∈ D.support → v ∈ D.bandChart B x '' (Q ∩ univ ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨T, hT, hd, hcover⟩ := D.exists_isClosed_rest B h x hQ
  filter_upwards [hT.isOpen_compl.mem_nhds (hd.notMem_of_mem_left hz)] with v hv hvs
  exact (hcover hvs).resolve_right hv

variable {A O w : Set W}

/-- **An open part of a strip whose frontier is drawn is a region.** -/
theorem connectedComponentIn_bandChart (h : D.LocallyFiniteCells) (hA : D.support ⊆ A)
    (hcover : A ⊆ D.support ∪ O) (hO : IsClosed O) (x : X) {Q : Set (ℝ × ℝ)}
    (hQ : IsOpen Q) (hQs : Q ⊆ univ ×ˢ Ioo (0 : ℝ) 1) (hQp : IsPreconnected Q)
    (hQc : IsCompact (closure Q)) (hQO : Disjoint (D.bandChart B x '' Q) O)
    (hQw : Disjoint (D.bandChart B x '' Q) w)
    (hfront : D.bandChart B x '' (closure Q \ Q) ⊆ w) {z : W}
    (hz : z ∈ D.bandChart B x '' Q) :
    connectedComponentIn (A \ w) z = D.bandChart B x '' Q := by
  have hQ' : Q ⊆ univ ×ˢ Icc (0 : ℝ) 1 := hQs.trans (prod_mono_right Ioo_subset_Icc_self)
  set R := D.bandChart B x '' Q
  obtain ⟨T, hT, hTd, hTc⟩ := D.exists_isClosed_rest B h x hQ
  have hQI : Q ⊆ Q ∩ univ ×ˢ Ico (0 : ℝ) 1 := subset_inter subset_rfl
    (hQs.trans (prod_mono_right Ioo_subset_Ico_self))
  have hdisj : Disjoint R (T ∪ O) :=
    disjoint_union_right.2 ⟨hTd.mono_left (image_mono hQI), hQO⟩
  refine connectedComponentIn_eq_of_subset_union
    (hQp.image _ ((D.continuousOn_bandChart B x).mono hQ')) ?_ ?_ (hT.union hO) hdisj ?_ hz
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hA (D.band_subset_support B (D.bandChart_mem_band B x (hQ' hq).2)),
      hQw.notMem_of_mem_left ⟨q, hq, rfl⟩⟩
  · rintro v ⟨hv, hvA⟩
    rw [D.closure_image_bandChart B x hQ' hQc] at hv
    obtain ⟨q, hq, rfl⟩ := hv
    exact ⟨q, by_contra fun hn => hvA.2 (hfront ⟨q, ⟨hq, hn⟩, rfl⟩), rfl⟩
  · rintro v ⟨hv, -⟩
    rcases hcover hv with hv | hv
    · rcases hTc hv with hv | hv
      exacts [.inl (subset_closure (image_mono inter_subset_left hv)), .inr (.inl hv)]
    · exact .inr (.inr hv)

omit [T2Space W] in
/-- An open cell that is no part of a boundary edge misses the band. -/
theorem disjoint_openCell_band {s : Finset V} (hs : s ∈ simplices (cliques G))
    (hne : ∀ x, ¬ s ⊆ {b x, b (σ x)}) : Disjoint ((D.shrink B).openCell s) (D.band B) :=
  disjoint_left.2 fun v hv hvb => by
    obtain ⟨x, hx⟩ := D.mem_band_inter_shrink B hvb
      ((D.shrink B).cell_subset_support hs ((D.shrink B).openCell_subset s hv))
    exact hne x ((D.shrink B).subset_of_openCell_inter_cell hs
      (.inl (B.induced.toIsBoundary_cliques.edge_mem x)) hv hx)

omit [T2Space W] in
/-- No triangle is part of a boundary edge. -/
theorem not_subset_boundary_edge {t : Finset V} (h3 : t.card = 3) (x : X) :
    ¬ t ⊆ {b x, b (σ x)} := fun h => by
  have := Finset.card_le_card h
  have := Finset.card_le_two (a := b x) (b := b (σ x))
  omega

omit [DecidableEq V] in
/-- Simplices of a graph complex have at most three vertices. -/
theorem card_le_three {s : Finset V} (hs : s ∈ simplices (cliques G)) : s.card ≤ 3 := by
  rcases hs with hs | hs
  exacts [hs.1, by omega]

omit [T2Space W] in
/-- The pushed surface is in the surface, which is in the pushed surface, the band and the rest. -/
theorem shrink_cover (hA : D.support ⊆ A) (hcover : A ⊆ D.support ∪ O) :
    (D.shrink B).support ⊆ A ∧ A ⊆ (D.shrink B).support ∪ (D.band B ∪ O) := by
  refine ⟨Subset.trans ?_ hA, fun v hv => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_image_of_mem _ (B.mapsTo_shrink hy)
  rcases hcover hv with hv | hv
  · rcases D.support_subset_shrink_union_band B hv with hv | hv
    exacts [.inl hv, .inr (.inl hv)]
  · exact .inr (.inr hv)

/-- **A triangle of the pushed surface with drawn sides is a region.** -/
theorem connectedComponentIn_shrink_triangle (h : D.LocallyFiniteCells) (hA : D.support ⊆ A)
    (hcover : A ⊆ D.support ∪ O) (hO : IsClosed O) {t : Finset V}
    (ht : t ∈ cliques G) (h3 : t.card = 3) (htO : Disjoint ((D.shrink B).openCell t) O)
    (htw : Disjoint ((D.shrink B).openCell t) w)
    (hsides : ∀ s ⊆ t, s.Nonempty → s ≠ t → (D.shrink B).openCell s ⊆ w) {z : W}
    (hz : z ∈ (D.shrink B).openCell t) :
    connectedComponentIn (A \ w) z = (D.shrink B).openCell t :=
  (D.shrink B).connectedComponentIn_triangle (h.shrink B) (fun _ => card_le_three)
    (D.shrink_cover B hA hcover).1 (D.shrink_cover B hA hcover).2
    ((D.isClosed_band B h).union hO) (.inl ht) h3
    (disjoint_union_right.2
      ⟨D.disjoint_openCell_band B (.inl ht) (not_subset_boundary_edge h3), htO⟩)
    htw hsides hz

/-- **Two triangles of the pushed surface on an inner side that is not drawn are one region.** -/
theorem connectedComponentIn_shrink_square (h : D.LocallyFiniteCells) (hA : D.support ⊆ A)
    (hcover : A ⊆ D.support ∪ O) (hO : IsClosed O) {e t t' : Finset V} (he : e ∈ cliques G)
    (ht : t ∈ cliques G) (ht' : t' ∈ cliques G) (he2 : e.card = 2) (h3 : t.card = 3)
    (h3' : t'.card = 3) (het : e ⊆ t) (het' : e ⊆ t') (hin : ∀ x, ¬ e ⊆ {b x, b (σ x)})
    (honly : ∀ u ∈ simplices (cliques G), e ⊆ u → u = e ∨ u = t ∨ u = t')
    (hSO : ∀ s ∈ ({t, t', e} : Set (Finset V)), Disjoint ((D.shrink B).openCell s) O)
    (hSw : ∀ s ∈ ({t, t', e} : Set (Finset V)), Disjoint ((D.shrink B).openCell s) w)
    (hsides : ∀ s, (s ⊆ t ∨ s ⊆ t') → s.Nonempty → s ≠ t → s ≠ t' → s ≠ e →
      (D.shrink B).openCell s ⊆ w)
    {z : W} (hz : z ∈ (D.shrink B).openCells {t, t', e}) :
    connectedComponentIn (A \ w) z = (D.shrink B).openCells {t, t', e} := by
  refine (D.shrink B).connectedComponentIn_square (h.shrink B) (fun _ => card_le_three)
    (D.shrink_cover B hA hcover).1 (D.shrink_cover B hA hcover).2
    ((D.isClosed_band B h).union hO) (.inl he) (.inl ht) (.inl ht') he2 h3 h3' het het' honly
    (fun s hs => disjoint_union_right.2 ⟨D.disjoint_openCell_band B ?_ ?_, hSO s hs⟩) hSw hsides
    ?_ hz
  · rcases hs with rfl | rfl | rfl
    exacts [.inl ht, .inl ht', .inl he]
  · rcases hs with rfl | rfl | rfl
    exacts [not_subset_boundary_edge h3, not_subset_boundary_edge h3', hin]
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he2
    have huw : ((1 / 2 : ℝ) • Pi.single u 1 + (1 / 2 : ℝ) • Pi.single v 1 : V → ℝ) ∈
        openWeights ({u, v} : Finset V) := by
      refine ⟨convex_weights _ (single_mem_weights (by simp)) (single_mem_weights (by simp))
        (by norm_num) (by norm_num) (by norm_num), fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · simp [huv]
      · obtain rfl := Finset.mem_singleton.1 ha
        simp [huv.symm]
    exact ⟨_, mem_image_of_mem _ huw⟩

end Drawing

end FinePattern

end
