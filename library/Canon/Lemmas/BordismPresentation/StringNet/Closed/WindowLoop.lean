import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopAddition
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowFrame
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowValue
import Canon.Lemmas.BordismPresentation.StringNet.Value.Splits

/-!
# The loop round the centre beside a bent strand

To a graph that is in the square one strand with a bend on the right a loop round the centre is
added inside the bend, along the rim of a smaller square.  Here are the points of the graph so
obtained and the strands that it has: pieces of the old strand away from the loop, and pieces of
the loop.  On the left four strands remain, with a band in which the loop runs down.

## Main definitions and results

* `BordismPresentation.StringNets.IsLeftWindow`: the four strands and the band.
* `BordismPresentation.StringNets.isLeftWindow_loop`: the left of the graph with the loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- The part of the square on the right of the loop. -/
abbrev rightPart : Set ℂ := Icc (9 / 16) 1 ×ℂ Icc 0 1

/-- The part of the band on the left of the right part. -/
abbrev leftBand : Set ℂ := Icc 0 (9 / 16) ×ℂ Icc (7 / 16) (9 / 16)

/-- A point of a segment from its coordinates. -/
theorem mem_segment_of_coords {p q z : ℂ} (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1)
    (hre : z.re = (1 - l) * p.re + l * q.re) (him : z.im = (1 - l) * p.im + l * q.im) :
    z ∈ segment ℝ p q :=
  mem_segment_iff_exists.2 ⟨l, hl, Complex.ext (by simp [hre]) (by simp [him])⟩

/-- The chart of the loop square in the disc. -/
noncomputable abbrev loopChart : ℂ →ᵃ[ℝ] ℂ := similarity (Complex.I / 4) ⟨5 / 8, 3 / 8⟩

theorem loopChart_apply (z : ℂ) : loopChart z = ⟨5 / 8 - z.im / 4, 3 / 8 + z.re / 4⟩ := by
  apply Complex.ext <;> simp <;> ring

/-- The loop square is in the square. -/
theorem mapsTo_loopChart : MapsTo loopChart unitSquare unitSquare := fun z hz => by
  rw [loopChart_apply]
  exact ⟨⟨by simp; linarith [hz.2.1, hz.2.2], by simp; linarith [hz.2.1, hz.2.2]⟩,
    by simp; linarith [hz.1.1, hz.1.2], by simp; linarith [hz.1.1, hz.1.2]⟩

/-- The four sides of the loop. -/
theorem loopChart_rim {t : ℝ} :
    (t ≤ 1 / 4 → loopChart (rim t) = ⟨5 / 8, 3 / 8 + t⟩) ∧
      (1 / 4 ≤ t → t ≤ 1 / 2 → loopChart (rim t) = ⟨7 / 8 - t, 5 / 8⟩) ∧
      (1 / 2 ≤ t → t ≤ 3 / 4 → loopChart (rim t) = ⟨3 / 8, 9 / 8 - t⟩) ∧
      (3 / 4 ≤ t → loopChart (rim t) = ⟨t - 3 / 8, 3 / 8⟩) := by
  rw [loopChart_apply, rim]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩ <;>
    split_ifs <;> apply Complex.ext <;> simp <;> linarith

/-- Where a strand with a bend on the right and the loop are. -/
def IsOnWindow (z : ℂ) : Prop :=
  (z.re = 1 / 2 + 3 / 4 * z.im ∧ z.im ≤ 1 / 2) ∨
    (z.re = 5 / 4 - 3 / 4 * z.im ∧ 1 / 2 ≤ z.im) ∨
    (z.re = 5 / 8 ∧ 3 / 8 ≤ z.im ∧ z.im ≤ 5 / 8) ∨
    (z.im = 5 / 8 ∧ 3 / 8 ≤ z.re ∧ z.re ≤ 5 / 8) ∨
    (z.re = 3 / 8 ∧ 3 / 8 ≤ z.im ∧ z.im ≤ 5 / 8) ∨
    (z.im = 3 / 8 ∧ 3 / 8 ≤ z.re ∧ z.re ≤ 5 / 8)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- On the left of the right part the graph is a strand coloured `a` above and one below, and
between them a strand coloured `i` that runs down on the left of the centre. -/
structure IsLeftWindow (H : GraphData C S) (h : ℂ → S) (a : C × Bool) (i : C) : Prop where
  strand_top : IsStrand H h (Icc 0 (9 / 16) ×ℂ Icc (3 / 4) 1)
    (cond a.2 (⟨9 / 16, 11 / 12⟩ : ℂ) ⟨1 / 2, 1⟩) ⟨17 / 32, 23 / 24⟩
    (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨9 / 16, 11 / 12⟩) a.1
  loop_top : IsStrand H h (Icc 0 (9 / 16) ×ℂ Icc (9 / 16) (3 / 4))
    ⟨9 / 16, 5 / 8⟩ ⟨3 / 8, 5 / 8⟩ ⟨3 / 8, 9 / 16⟩ i
  loop_bottom : IsStrand H h (Icc 0 (9 / 16) ×ℂ Icc (1 / 4) (7 / 16))
    ⟨3 / 8, 7 / 16⟩ ⟨3 / 8, 3 / 8⟩ ⟨9 / 16, 3 / 8⟩ i
  strand_bottom : IsStrand H h (Icc 0 (9 / 16) ×ℂ Icc 0 (1 / 4))
    (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨9 / 16, 1 / 12⟩) ⟨17 / 32, 1 / 24⟩
    (cond a.2 (⟨9 / 16, 1 / 12⟩ : ℂ) ⟨1 / 2, 0⟩) a.1
  band : H.support ∩ h '' leftBand ⊆ h '' segment ℝ (⟨3 / 8, 7 / 16⟩ : ℂ) ⟨3 / 8, 9 / 16⟩
  disjoint_band : Disjoint (range H.vertex) (h '' leftBand)
  run : IsRun H h ⟨3 / 8, 5 / 8⟩ ⟨3 / 8, 3 / 8⟩ i

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- Where a strand with a bend on the right is. -/
theorem IsStrand.mem_coords {G : GraphData C S} {a : C × Bool} (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩) ⟨7 / 8, 1 / 2⟩
      (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1) {z : ℂ} (hz : z ∈ unitSquare)
    (hzs : h z ∈ G.support) :
    (z.re = 1 / 2 + 3 / 4 * z.im ∧ z.im ≤ 1 / 2) ∨
      (z.re = 5 / 4 - 3 / 4 * z.im ∧ 1 / 2 ≤ z.im) := by
  obtain ⟨y, hy, e⟩ := hs.support_subset ⟨hzs, mem_image_of_mem h hz⟩
  have hyq : y ∈ unitSquare :=
    isPiece_unitSquare.subset (hs.segments_subset isPiece_unitSquare hy)
  obtain rfl := hd.injOn hyq hz e
  obtain ⟨Y, d⟩ := a
  cases d <;> rcases hy with hy | hy <;>
    obtain ⟨l, ⟨h0, h1⟩, rfl⟩ := mem_segment_iff_exists.1 hy <;> simp <;>
    first
      | exact .inl ⟨by ring, by linarith⟩
      | exact .inr ⟨by ring, by linarith⟩

section Loop

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [RigidCategory D] [PivotalCategoryB D]
  [T2Space S] {G G₁ : ColouredGraph D σ U} {a : D × Bool} {i : D}

omit [T2Space S] in
/-- The points of the graph with the loop. -/
theorem isOnWindow_of_loop (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) {z : ℂ}
    (hz : z ∈ unitSquare) (hzs : h z ∈ G₁.support) : IsOnWindow z := by
  rw [show G₁.toGraphData.support = _ from congrArg GraphData.support hdata,
    support_loopData] at hzs
  rcases hzs with hzs | ⟨t, ht, e⟩
  · rcases hs.mem_coords hd hz hzs with h1 | h1
    exacts [.inl h1, .inr (.inl h1)]
  obtain rfl := hd.injOn (mapsTo_loopChart (RimLoop.rim_mem ht)) hz e
  rcases le_total t (1 / 4) with h1 | h1
  · rw [loopChart_rim.1 h1]
    exact .inr (.inr (.inl ⟨rfl, by linarith [ht.1], by linarith⟩))
  rcases le_total t (1 / 2) with h2 | h2
  · rw [loopChart_rim.2.1 h1 h2]
    exact .inr (.inr (.inr (.inl ⟨rfl, by linarith, by linarith⟩)))
  rcases le_total t (3 / 4) with h3 | h3
  · rw [loopChart_rim.2.2.1 h2 h3]
    exact .inr (.inr (.inr (.inr (.inl ⟨rfl, by linarith, by linarith⟩))))
  · rw [loopChart_rim.2.2.2 h3]
    exact .inr (.inr (.inr (.inr (.inr ⟨rfl, by linarith, by linarith [ht.2]⟩))))

omit [T2Space S] in
/-- The one vertex of the graph with the loop in the square. -/
theorem eq_of_vertex_loop (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) {z : ℂ}
    (hz : z ∈ unitSquare) (hzv : h z ∈ range G₁.vertex) : z = ⟨5 / 8, 3 / 8⟩ := by
  obtain ⟨H, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := G₁
  obtain rfl : H = _ := hdata
  obtain ⟨v, hv⟩ := hzv
  induction v using Fin.lastCases with
  | last =>
    refine hd.injOn hz (by constructor <;> constructor <;> norm_num) ?_
    simp only [Fin.snoc_last, comp_apply] at hv
    rw [← hv]
    refine congrArg h ((loopChart_rim.1 (by norm_num)).trans ?_)
    norm_num
  | cast v =>
    simp only [Fin.snoc_castSucc] at hv
    exact absurd (mem_image_of_mem h hz) (disjoint_left.1 hs.disjoint_vertex ⟨v, hv⟩)

/-- A strand of the old graph away from the loop is one of the graph with the loop. -/
theorem isStrand_addLoop (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i)
    {Q : Set ℂ} {p m q : ℂ} (hQ : IsPiece Q) (hst : IsStrand G.toGraphData h Q p m q a.1)
    (hoff : ∀ z ∈ segment ℝ p m ∪ segment ℝ m q,
      ¬ (3 / 8 ≤ z.re ∧ z.re ≤ 5 / 8 ∧ 3 / 8 ≤ z.im ∧ z.im ≤ 5 / 8))
    (hsub : ∀ z ∈ Q, IsOnWindow z → z ∈ segment ℝ p m ∪ segment ℝ m q)
    (hvQ : (⟨5 / 8, 3 / 8⟩ : ℂ) ∉ Q) : IsStrand G₁.toGraphData h Q p m q a.1 := by
  have hag : G.AgreeOutside G₁.toGraphData (((h ∘ loopChart) ∘ rim) '' Icc 0 1) := by
    rw [hdata]
    exact agreeOutside_loopData _ _ i (mapsTo_image _ _)
  refine hst.transfer G G₁ hQ hag.1 (fun z hz _ _ => ?_) ?_ (disjoint_left.2 ?_)
  · rintro ⟨t, ht, e⟩
    obtain rfl := hd.injOn (mapsTo_loopChart (RimLoop.rim_mem ht))
      (hQ.subset (hst.segments_subset hQ hz)) e
    refine hoff _ hz ?_
    obtain ⟨⟨r1, r2⟩, r3, r4⟩ := RimLoop.rim_mem ht
    simp only [loopChart_apply]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro _ ⟨hzs, z, hz, rfl⟩
    exact mem_image_of_mem h
      (hsub z hz (isOnWindow_of_loop hd hs hdata (hQ.subset hz) hzs))
  · rintro _ hv ⟨z, hz, rfl⟩
    exact hvQ (eq_of_vertex_loop hd hs hdata (hQ.subset hz) hv ▸ hz)

omit [T2Space S] in
/-- A part of the loop is a strand of the graph with the loop. -/
theorem isStrand_loop (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i)
    {Q : Set ℂ} {p m q : ℂ} (τ₀ τ₁ τ₂ : ℝ) (h0 : 0 ≤ τ₀) (h1 : τ₀ < τ₁) (h2 : τ₁ < τ₂)
    (h3 : τ₂ ≤ 1) (hm : m ∈ interior Q) (hp : p ∈ frontier Q) (hq : q ∈ frontier Q)
    (hQ : Q ⊆ unitSquare)
    (hon : ∀ t ∈ Icc (0 : ℝ) 1, loopChart (rim ((1 - t) * τ₀ + t * τ₁)) =
        ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * m ∧
      loopChart (rim ((1 - t) * τ₁ + t * τ₂)) = ((1 - t : ℝ) : ℂ) * m + (t : ℂ) * q)
    (hsub : ∀ z ∈ Q, IsOnWindow z → z ∈ segment ℝ p m ∪ segment ℝ m q)
    (hvQ : (⟨5 / 8, 3 / 8⟩ : ℂ) ∉ Q) : IsStrand G₁.toGraphData h Q p m q i := by
  have hsupp := fun z (hz : z ∈ Q) => isOnWindow_of_loop hd hs hdata (z := z) (hQ hz)
  have hvert := fun z (hz : z ∈ Q) => eq_of_vertex_loop hd hs hdata (z := z) (hQ hz)
  obtain ⟨H, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := G₁
  obtain rfl : H = _ := hdata
  obtain ⟨hA, hAm⟩ := lineTime_spec h0 h1 (h2.le.trans h3)
  obtain ⟨hB, hBm⟩ := lineTime_spec (h0.trans h1.le) h2 h3
  refine ⟨hm, hp, hq, ⟨Fin.last _, fun t => (1 - t) * τ₀ + t * τ₁,
    fun t => (1 - t) * τ₁ + t * τ₂, by simp, by simp, hAm.strictMonoOn _, by fun_prop, hA,
    hBm.strictMonoOn _, by fun_prop, hB, fun t ht => ?_⟩, ?_, disjoint_left.2 ?_⟩
  · simp only [Fin.snoc_last, comp_apply]
    exact ⟨congrArg h (hon t ht).1, congrArg h (hon t ht).2⟩
  · rintro _ ⟨hzs, z, hz, rfl⟩
    exact mem_image_of_mem h (hsub z hz (hsupp z hz hzs))
  · rintro _ hv ⟨z, hz, rfl⟩
    exact hvQ (hvert z hz hv ▸ hz)

/-- The strand above on the left. -/
theorem isStrand_top (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) :
    IsStrand G₁.toGraphData h (Icc 0 (9 / 16) ×ℂ Icc (3 / 4) 1)
      (cond a.2 (⟨9 / 16, 11 / 12⟩ : ℂ) ⟨1 / 2, 1⟩) ⟨17 / 32, 23 / 24⟩
      (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨9 / 16, 11 / 12⟩) a.1 := by
  have hQ₁ : IsPiece (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (3 / 4 : ℝ) 1) :=
    isPiece_box le_rfl (by norm_num) (by norm_num) le_rfl
  refine isStrand_addLoop hd hs hdata hQ₁
    (hs.restrictAfter isPiece_unitSquare hd.injOn hQ₁.subset (a := 5 / 6)
    (b := 11 / 12) (c := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by apply Complex.ext <;> norm_num) (by apply Complex.ext <;> norm_num)
    (by apply Complex.ext <;> norm_num) (by rw [interior_box]; constructor <;> norm_num)
    (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
    (mem_frontier_box (by norm_num) (by norm_num) (by norm_num)) ?_)
      ?_ ?_ (fun hv => by norm_num [Complex.mem_reProdIm] at hv)
  · rintro z ⟨hz | hz, ⟨h1, h2⟩, h3, h4⟩ <;>
      obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;> simp at h1 h2 h3 h4
    · linarith
    rcases le_total l (11 / 12) with hl | hl
    · exact .inl (mem_segment_of_coords (12 * l - 10) ⟨by linarith, by linarith⟩
        (by simp; ring) (by simp; ring))
    · exact .inr (mem_segment_of_coords (12 * l - 11) ⟨by linarith, by linarith⟩
        (by simp; ring) (by simp; ring))
  · obtain ⟨Y, d⟩ := a
    rintro z hz ⟨-, -, hz3, hz4⟩
    have : 11 / 12 ≤ z.im := by
      cases d <;> rcases hz with hz | hz <;>
        obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;> simp <;> linarith
    linarith
  · rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩) <;>
        try linarith
    obtain ⟨Y, d⟩ := a
    cases d <;> rcases le_total z.im (23 / 24) with hl | hl
    · exact .inr (mem_segment_of_coords (23 - 24 * z.im) ⟨by linarith, by linarith⟩
        (by simp; linarith) (by simp; ring))
    · exact .inl (mem_segment_of_coords (24 - 24 * z.im) ⟨by linarith, by linarith⟩
        (by simp; linarith) (by simp; ring))
    · exact .inl (mem_segment_of_coords (24 * z.im - 22) ⟨by linarith, by linarith⟩
        (by simp; linarith) (by simp; ring))
    · exact .inr (mem_segment_of_coords (24 * z.im - 23) ⟨by linarith, by linarith⟩
        (by simp; linarith) (by simp; ring))

/-- The strand below on the left. -/
theorem isStrand_bottom (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) :
    IsStrand G₁.toGraphData h (Icc 0 (9 / 16) ×ℂ Icc 0 (1 / 4))
      (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨9 / 16, 1 / 12⟩) ⟨17 / 32, 1 / 24⟩
      (cond a.2 (⟨9 / 16, 1 / 12⟩ : ℂ) ⟨1 / 2, 0⟩) a.1 := by
  have hQ₄ : IsPiece (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (0 : ℝ) (1 / 4)) :=
    isPiece_box le_rfl (by norm_num) le_rfl (by norm_num)
  refine isStrand_addLoop hd hs hdata hQ₄
    (hs.restrictBefore isPiece_unitSquare hd.injOn hQ₄.subset (a := 0)
    (b := 1 / 12) (c := 1 / 6) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by apply Complex.ext <;> norm_num) (by apply Complex.ext <;> norm_num)
    (by apply Complex.ext <;> norm_num) (by rw [interior_box]; constructor <;> norm_num)
    (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
    (mem_frontier_box (by norm_num) (by norm_num) (by norm_num)) ?_)
      ?_ ?_ (fun hv => by norm_num [Complex.mem_reProdIm] at hv)
  · rintro z ⟨hz | hz, ⟨h1, h2⟩, h3, h4⟩ <;>
      obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;> simp at h1 h2 h3 h4
    swap
    · linarith
    rcases le_total l (1 / 12) with hl | hl
    · exact .inl (mem_segment_of_coords (12 * l) ⟨by linarith, by linarith⟩
        (by simp; ring) (by simp; ring))
    · exact .inr (mem_segment_of_coords (12 * l - 1) ⟨by linarith, by linarith⟩
        (by simp; ring) (by simp; ring))
  · obtain ⟨Y, d⟩ := a
    rintro z hz ⟨-, -, hz3, hz4⟩
    have : z.im ≤ 1 / 12 := by
      cases d <;> rcases hz with hz | hz <;>
        obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;> simp <;> linarith
    linarith
  · rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩) <;>
        try linarith
    obtain ⟨Y, d⟩ := a
    cases d <;> rcases le_total z.im (1 / 24) with hl | hl
    · exact .inr (mem_segment_of_coords (1 - 24 * z.im) ⟨by linarith, by linarith⟩
        (by simp; linarith) (by simp; ring))
    · exact .inl (mem_segment_of_coords (2 - 24 * z.im) ⟨by linarith, by linarith⟩
        (by simp; linarith) (by simp; ring))
    · exact .inl (mem_segment_of_coords (24 * z.im) ⟨by linarith, by linarith⟩
        (by simp; linarith) (by simp; ring))
    · exact .inr (mem_segment_of_coords (24 * z.im - 1) ⟨by linarith, by linarith⟩
        (by simp; linarith) (by simp; ring))

/-- **The left of the graph with the loop**: four strands and the band. -/
theorem isLeftWindow_loop (hd : IsEmbeddedDisc σ univ h)
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1)
    (hdata : G₁.toGraphData = loopData G.toGraphData ((h ∘ loopChart) ∘ rim) i) :
    IsLeftWindow G₁.toGraphData h a i := by
  refine ⟨isStrand_top hd hs hdata, ?_, ?_, isStrand_bottom hd hs hdata, ?_, ?_, ?_⟩
  · -- the loop above on the left
    have hQ : IsPiece (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (9 / 16 : ℝ) (3 / 4)) :=
      isPiece_box le_rfl (by norm_num) (by norm_num) (by norm_num)
    refine isStrand_loop hd hs hdata (5 / 16) (1 / 2) (9 / 16) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [interior_box]; constructor <;> norm_num)
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num)) hQ.subset
      (fun t ⟨t0, t1⟩ => ⟨?_, ?_⟩) ?_ (fun hv => by norm_num [Complex.mem_reProdIm] at hv)
    · rw [loopChart_rim.2.1 (by linarith) (by linarith)]
      apply Complex.ext <;> simp <;> ring
    · rw [loopChart_rim.2.2.1 (by linarith) (by linarith)]
      apply Complex.ext <;> simp <;> ring
    · rintro z ⟨⟨h1, h2⟩, h3, h4⟩
        (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩) <;>
          try linarith
      · exact .inl (mem_segment_of_coords ((9 / 16 - z.re) * (16 / 3))
          ⟨by linarith, by linarith⟩ (by simp; linarith) (by simp; linarith))
      · exact .inr (mem_segment_of_coords ((5 / 8 - z.im) * 16)
          ⟨by linarith, by linarith⟩ (by simp; linarith) (by simp; linarith))
  · -- the loop below on the left
    have hQ : IsPiece (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (1 / 4 : ℝ) (7 / 16)) :=
      isPiece_box le_rfl (by norm_num) (by norm_num) (by norm_num)
    refine isStrand_loop hd hs hdata (11 / 16) (3 / 4) (15 / 16) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [interior_box]; constructor <;> norm_num)
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num)) hQ.subset
      (fun t ⟨t0, t1⟩ => ⟨?_, ?_⟩) ?_ (fun hv => by norm_num [Complex.mem_reProdIm] at hv)
    · rw [loopChart_rim.2.2.1 (by linarith) (by linarith)]
      apply Complex.ext <;> simp <;> ring
    · rw [loopChart_rim.2.2.2 (by linarith)]
      apply Complex.ext <;> simp <;> ring
    · rintro z ⟨⟨h1, h2⟩, h3, h4⟩
        (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩) <;>
          try linarith
      · exact .inl (mem_segment_of_coords ((7 / 16 - z.im) * 16)
          ⟨by linarith, by linarith⟩ (by simp; linarith) (by simp; linarith))
      · exact .inr (mem_segment_of_coords ((z.re - 3 / 8) * (16 / 3))
          ⟨by linarith, by linarith⟩ (by simp; linarith) (by simp; linarith))
  · -- the band
    rintro _ ⟨hzs, z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    rcases isOnWindow_of_loop hd hs hdata ⟨⟨h1, h2.trans (by norm_num)⟩, by linarith,
      by linarith⟩ hzs with
      ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
        try linarith
    exact mem_image_of_mem h (mem_segment_of_coords (8 * z.im - 7 / 2)
      ⟨by linarith, by linarith⟩ (by simp; linarith) (by simp; ring))
  · refine disjoint_left.2 ?_
    rintro _ hv ⟨z, hz, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    obtain rfl := eq_of_vertex_loop hd hs hdata
      ⟨⟨h1, h2.trans (by norm_num)⟩, by linarith, by linarith⟩ hv
    norm_num at h2
  · -- the run on the left
    obtain ⟨H, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := G₁
    obtain rfl : H = _ := hdata
    intro s u hs' hsu hu
    refine ⟨Fin.last _, fun t => 1 / 2 + t / 4, by simp, fun x _ y _ hxy => by simp only; linarith,
      by fun_prop, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
    simp only [Fin.snoc_last, comp_apply]
    refine congrArg h ?_
    rw [loopChart_rim.2.2.1 (by linarith [ht.1]) (by linarith [ht.2])]
    apply Complex.ext <;> simp <;> ring

end Loop

end BordismPresentation.StringNets
