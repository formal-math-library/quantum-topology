/-
The regions inside a drawn fine pattern with deleted inner edges.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Stage
import Canon.Lemmas.Combinatorics.FinePattern.Connected
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Edge
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Regions
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Rim

/-!
# Regions inside a fine pattern

A fine complex is drawn, what lies about it is closed and meets it at the boundary edges only, and
a sparse set of inner edges is not drawn.  A point of it off the drawn graph is then in a triangle
with drawn sides or in the two triangles on a deleted edge, and this is its region, the one of a
triangle or square of the graph left.

## Main results

* `Manifold3.Pattern.IsCell.eq_of_subset`: no cell is part of another.
* `Manifold3.Pattern.exists_isCellRegion_inner`: the region of a point inside.
* `Manifold3.Pattern.exists_region_inner`: every cell has one.
* `Manifold3.Pattern.component_eq_of_cell`: and only one.

This file contains auxiliary lemmas only.
-/

universe u w

noncomputable section

open Set FinePattern

namespace Manifold3.Pattern

/-- No cell is part of another. -/
theorem IsCell.eq_of_subset {F : Type} {D : SimpleGraph F} {s t : Set F} (hs : IsCell D s)
    (ht : IsCell D t) (h : s ⊆ t) : s = t := by
  rcases hs with ⟨a, b, c, hab, hbc, hca, rfl⟩ | ⟨a, b, c, d, hsq, rfl⟩ <;>
    rcases ht with ⟨a', b', c', hab', hbc', hca', rfl⟩ | ⟨a', b', c', d', hsq', rfl⟩
  · have ha := h (show a ∈ ({a, b, c} : Set F) by simp)
    have hb := h (show b ∈ ({a, b, c} : Set F) by simp)
    have hc := h (show c ∈ ({a, b, c} : Set F) by simp)
    have := hab.ne
    have := hbc.ne
    have := hca.ne
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    grind
  · obtain ⟨-, -, -, -, -, -, n₁, n₂⟩ := hsq'
    have ha := h (show a ∈ ({a, b, c} : Set F) by simp)
    have hb := h (show b ∈ ({a, b, c} : Set F) by simp)
    have hc := h (show c ∈ ({a, b, c} : Set F) by simp)
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc
    grind [SimpleGraph.Adj.ne, SimpleGraph.Adj.symm]
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -, -⟩ := hsq
    have ha := h (show a ∈ ({a, b, c, d} : Set F) by simp)
    have hb := h (show b ∈ ({a, b, c, d} : Set F) by simp)
    have hc := h (show c ∈ ({a, b, c, d} : Set F) by simp)
    have hd := h (show d ∈ ({a, b, c, d} : Set F) by simp)
    have := h₁.ne
    have := h₂.ne
    have := h₃.ne
    have := h₄.ne
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc hd
    grind
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -, -⟩ := hsq
    have ha := h (show a ∈ ({a, b, c, d} : Set F) by simp)
    have hb := h (show b ∈ ({a, b, c, d} : Set F) by simp)
    have hc := h (show c ∈ ({a, b, c, d} : Set F) by simp)
    have hd := h (show d ∈ ({a, b, c, d} : Set F) by simp)
    have := h₁.ne
    have := h₂.ne
    have := h₃.ne
    have := h₄.ne
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc hd
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    grind

variable {V : Type} [DecidableEq V] {K : Set (Finset V)} {W : Type} [TopologicalSpace W]
  {X : Type w} {b : X → FineVertex K} {σ : Equiv.Perm X}
  (D : Drawing (cliques (fineGraph K)) W) (E : Set (Sym2 (FineVertex K)))

omit [TopologicalSpace W] in
/-- The point of a vertex is its open cell. -/
private theorem openWeights_single {v : FineVertex K} {y : FineVertex K → ℝ}
    (hy : y ∈ openWeights ({v} : Finset (FineVertex K))) : y = Pi.single v 1 := by
  funext x
  rcases eq_or_ne x v with rfl | hx
  · simpa using hy.1.2.2
  · rw [Pi.single_eq_of_ne hx]
    exact hy.1.2.1 x (by simpa using hx)

variable {A Z w : Set W} (hA : D.support ⊆ A) (hcover : A ⊆ D.support ∪ Z) (hZ : IsClosed Z)
  (h : D.LocallyFiniteCells) (hb : IsBoundary (cliques (fineGraph K)) b σ)
  (hbn : ∀ x t a, (b x).1 ≠ .inner t a) (hZD : Z ∩ D.support ⊆ D.rim b σ)
  (hw : w ∩ D.support ⊆ web ((fineGraph K).deleteEdges E) (fun v => {D.point v})
    (fun v v' => D.cell {v, v'}) univ)
  (hweb : web ((fineGraph K).deleteEdges E) (fun v => {D.point v})
    (fun v v' => D.cell {v, v'}) univ ⊆ w)

include hZD hb in
/-- An open cell that is part of no boundary edge misses what lies about the drawing. -/
private theorem disjoint_openCell_outside {s : Finset (FineVertex K)}
    (hs : s ∈ simplices (cliques (fineGraph K))) (hne : ∀ x, ¬ s ⊆ {b x, b (σ x)}) :
    Disjoint (D.openCell s) Z :=
  disjoint_left.2 fun _ hz hzZ => (D.disjoint_openCell_rim hb hs hne).notMem_of_mem_left hz
    (hZD ⟨hzZ, D.cell_subset_support hs (D.openCell_subset s hz)⟩)

include hw in
/-- An open cell that is no vertex and no drawn edge misses the web. -/
private theorem disjoint_openCell_web {s : Finset (FineVertex K)}
    (hs : s ∈ simplices (cliques (fineGraph K))) (h1 : 2 ≤ s.card)
    (hne : ∀ p q, ((fineGraph K).deleteEdges E).Adj p q → s ≠ {p, q}) :
    Disjoint (D.openCell s) w := by
  refine disjoint_left.2 fun z hz hzw => ?_
  rcases hw ⟨hzw, D.cell_subset_support hs (D.openCell_subset s hz)⟩ with hv | he
  · obtain ⟨v, -, hv⟩ := mem_iUnion₂.1 hv
    have := Finset.card_le_card (D.subset_of_openCell_inter_cell hs (t := {v})
      (.inr (Finset.card_singleton v)) hz
      (show z ∈ D.cell {v} from ⟨_, single_mem_weights (Finset.mem_singleton_self v), hv.symm⟩))
    rw [Finset.card_singleton] at this
    omega
  · simp only [mem_iUnion] at he
    obtain ⟨p, -, q, -, hpq, he⟩ := he
    have hpq' : ({p, q} : Finset (FineVertex K)) ∈ cliques (fineGraph K) :=
      pair_mem_cliques (SimpleGraph.deleteEdges_le _ hpq)
    exact hne p q hpq (Finset.eq_of_subset_of_card_le
      (D.subset_of_openCell_inter_cell hs (.inl hpq') hz he)
      (by rw [Finset.card_pair hpq.ne]; exact h1))

include hweb in
/-- A vertex, or an edge that is left, is in the web. -/
private theorem openCell_subset_web {s : Finset (FineVertex K)}
    (hs : (∃ v, s = {v}) ∨ ∃ p q, ((fineGraph K).deleteEdges E).Adj p q ∧ s = {p, q}) :
    D.openCell s ⊆ w := by
  refine Subset.trans ?_ hweb
  rcases hs with ⟨v, rfl⟩ | ⟨p, q, hpq, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine .inl (mem_biUnion (mem_univ v) ?_)
    rw [openWeights_single hy]
    rfl
  · intro z hz
    exact .inr (mem_biUnion (mem_univ p) (mem_biUnion (mem_univ q)
      (mem_iUnion.2 ⟨hpq, D.openCell_subset _ hz⟩)))

omit [TopologicalSpace W] in
/-- The proper faces of a triangle. -/
private theorem face_cases {t s : Finset (FineVertex K)} (h3 : t.card = 3) (hs : s ⊆ t)
    (h0 : s.Nonempty) (hne : s ≠ t) :
    (∃ v, s = {v}) ∨ ∃ p q, p ∈ t ∧ q ∈ t ∧ p ≠ q ∧ s = {p, q} := by
  have h1 := Finset.card_pos.2 h0
  have h2 := Finset.card_lt_card (hs.ssubset_of_ne hne)
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with e | e
  · exact .inl (Finset.card_eq_one.1 e)
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 e
    exact .inr ⟨p, q, hs (by simp), hs (by simp), hpq, rfl⟩

variable [T2Space W]

include hA hcover hZ h hb hZD hw hweb in
/-- **A triangle without deleted sides is a region.** -/
private theorem region_triangle {p q r : FineVertex K}
    (hpq : ((fineGraph K).deleteEdges E).Adj p q) (hqr : ((fineGraph K).deleteEdges E).Adj q r)
    (hrp : ((fineGraph K).deleteEdges E).Adj r p) {z : W} (hz : z ∈ D.openCell {p, q, r}) :
    connectedComponentIn (A \ w) z = D.openCell {p, q, r} ∧
      IsCellRegion ((fineGraph K).deleteEdges E) (fun v => {D.point v})
        (fun v v' => D.cell {v, v'}) {p, q, r} (D.openCell {p, q, r}) ∧
      ∀ v, D.point v ∈ closure (D.openCell {p, q, r}) → v ∈ ({p, q, r} : Set (FineVertex K)) := by
  set t : Finset (FineVertex K) := {p, q, r} with ht'
  have h3 : t.card = 3 := Finset.card_eq_three.2 ⟨p, q, r, hpq.ne, hrp.ne', hqr.ne, rfl⟩
  have hadj : ∀ {a c}, a ∈ t → c ∈ t → a ≠ c → ((fineGraph K).deleteEdges E).Adj a c := by
    intro a c ha hc hne
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at ha hc
    rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | assumption
        | exact SimpleGraph.Adj.symm (by assumption)
  have ht : t ∈ cliques (fineGraph K) := ⟨h3.le, fun a ha c hc hne =>
    SimpleGraph.deleteEdges_le _ (hadj ha hc hne)⟩
  have hts : t ∈ simplices (cliques (fineGraph K)) := .inl ht
  have hsides : ∀ s ⊆ t, s.Nonempty → s ≠ t → D.openCell s ⊆ w := fun s hs h0 hne =>
    openCell_subset_web D E hweb ((face_cases h3 hs h0 hne).imp id
      fun ⟨a, c, ha, hc, hac, e⟩ => ⟨a, c, hadj ha hc hac, e⟩)
  have hnb : ∀ x, ¬ t ⊆ {b x, b (σ x)} := fun x hx => by
    have := Finset.card_le_card hx
    have := Finset.card_le_two (a := b x) (b := b (σ x))
    omega
  refine ⟨D.connectedComponentIn_triangle h (fun u hu => ?_) hA hcover hZ hts h3
    (disjoint_openCell_outside D hb hZD hts hnb)
    (disjoint_openCell_web D E hw hts (by omega) fun a c hac e => by
      rw [e, Finset.card_pair hac.ne] at h3
      omega) hsides hz, ?_, ?_⟩
  · rcases hu with hu | hu
    exacts [hu.1, by omega]
  · have hcl := D.closure_openCell hts
    refine ⟨hcl ▸ D.isCompact_cell hts, ?_, ?_, ?_⟩
    · rintro y ⟨hy, hn⟩
      rw [hcl] at hy
      obtain ⟨s, hst, hys⟩ := D.exists_openCell hy
      rcases eq_or_ne s t with rfl | hne
      · exact absurd hys hn
      have h0 : s.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by
        obtain ⟨x, hx, -⟩ := hys
        simp [e, openWeights, weights] at hx
      rcases face_cases h3 hst h0 hne with ⟨v, rfl⟩ | ⟨a, c, ha, hc, hac, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := hys
        refine .inl (mem_biUnion (x := v) ?_ (by rw [openWeights_single hx]; rfl))
        simpa [t] using hst (Finset.mem_singleton_self v)
      · exact .inr (mem_biUnion (x := a) (by simpa [t] using ha) (mem_biUnion (x := c)
          (by simpa [t] using hc) (mem_iUnion.2 ⟨hadj ha hc hac, D.openCell_subset _ hys⟩)))
    · intro v hv
      refine ⟨D.point v, ?_, rfl⟩
      rw [hcl]
      exact mem_image_of_mem _ (single_mem_weights (by simpa [t] using hv))
    · intro a ha c hc _
      rw [hcl]
      exact D.cell_mono (Finset.insert_subset (by simpa [t] using ha)
        (Finset.singleton_subset_iff.2 (by simpa [t] using hc)))
  · intro v hv
    rw [D.closure_openCell hts] at hv
    have := D.subset_of_openCell_inter_cell (s := {v}) (.inr (Finset.card_singleton v)) hts
      (w := D.point v) ⟨Pi.single v 1, ⟨single_mem_weights (Finset.mem_singleton_self v),
        fun x hx => by simp [Finset.mem_singleton.1 hx]⟩, rfl⟩ hv
    simpa [t] using this (Finset.mem_singleton_self v)

variable (hE : IsSparse E) (hK : IsClosedComplex K)

include hE in
omit [TopologicalSpace W] [T2Space W] [DecidableEq V] in
/-- An edge with an end that is no inner vertex is not deleted. -/
private theorem keep {x y : FineVertex K} (hx : ∀ t a, x.1 ≠ .inner t a)
    (hxy : (fineGraph K).Adj x y) : ((fineGraph K).deleteEdges E).Adj x y :=
  SimpleGraph.deleteEdges_adj.2 ⟨hxy, fun hmem => by
    obtain ⟨p, q, t, a, c, e, hp, hq, -⟩ := hE.1 _ hmem
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hx _ _ hp, hx _ _ hq]⟩

include hE in
omit [TopologicalSpace W] [T2Space W] [DecidableEq V] in
/-- A deleted edge is an edge. -/
private theorem adj_of_mem {x y : FineVertex K} (hxy : s(x, y) ∈ E) : (fineGraph K).Adj x y := by
  obtain ⟨p, q, t, a, c, e, hp, hq, hac⟩ := hE.1 _ hxy
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [fineGraph_adj, hp, hq]; exact ⟨rfl, hac⟩
  · simp only [fineGraph_adj, hp, hq]; exact ⟨rfl, hac.symm⟩

include hA hcover hZ h hb hbn hZD hw hweb hE hK in
/-- **The two triangles on a deleted edge are a region.** -/
private theorem region_square {p q : FineVertex K} (hpq : s(p, q) ∈ E) :
    ∃ r r', IsSquare ((fineGraph K).deleteEdges E) p r q r' ∧
      (∀ x, (fineGraph K).Adj p x → (fineGraph K).Adj q x → x = r ∨ x = r') ∧
      ¬ (fineGraph K).Adj r r' ∧
      IsCellRegion ((fineGraph K).deleteEdges E) (fun v => {D.point v})
        (fun v v' => D.cell {v, v'}) {p, r, q, r'}
        (D.openCells {{p, q, r}, {p, q, r'}, {p, q}}) ∧
      (∀ v, D.point v ∈ closure (D.openCells {{p, q, r}, {p, q, r'}, {p, q}}) →
        v ∈ ({p, r, q, r'} : Set (FineVertex K))) ∧
      ∀ z ∈ D.openCells {{p, q, r}, {p, q, r'}, {p, q}},
        connectedComponentIn (A \ w) z = D.openCells {{p, q, r}, {p, q, r'}, {p, q}} := by
  obtain ⟨p', q', t, a, c, he, hp', hq', hac'⟩ := hE.1 _ hpq
  obtain ⟨a, c, hp, hq, hac⟩ : ∃ a c, p.1 = .inner t a ∧ q.1 = .inner t c ∧ a ≠ c := by
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨a, c, hp', hq', hac'⟩, ⟨c, a, hq', hp', hac'.symm⟩]
  obtain ⟨ht, h3, hat⟩ : Node.IsValid K (.inner t a) := hp ▸ p.2
  obtain ⟨-, -, hct⟩ : Node.IsValid K (.inner t c) := hq ▸ q.2
  obtain ⟨d, hdt, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, c} : Finset V).card < t.card by rw [Finset.card_pair hac, h3]; decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  have hsub : ({a, c} : Finset V) ⊆ t :=
    Finset.insert_subset hat (Finset.singleton_subset_iff.2 hct)
  set r : FineVertex K := ⟨.inner t d, ht, h3, hdt⟩ with hr
  set r' : FineVertex K :=
    ⟨.mid {a, c}, hK t ht h3 _ hsub (Finset.card_pair hac), Finset.card_pair hac⟩ with hr'
  have hne : ∀ {x : FineVertex K} {e}, x.1 = .inner t e → e ≠ d → x ≠ r := fun hx hne e =>
    hne (Node.inner.inj (hx.symm.trans (congrArg Subtype.val e))).2
  have hr'n : ∀ u e, r'.1 ≠ .inner u e := fun u e h => by cases h
  have hpr : ((fineGraph K).deleteEdges E).Adj p r := SimpleGraph.deleteEdges_adj.2
    ⟨by simp only [fineGraph_adj, hp]; exact ⟨rfl, Ne.symm hd.1⟩,
      fun hm => hne hq (Ne.symm hd.2) (hE.2 p q r hpq hm)⟩
  have hqr : ((fineGraph K).deleteEdges E).Adj q r := SimpleGraph.deleteEdges_adj.2
    ⟨by simp only [fineGraph_adj, hq]; exact ⟨rfl, Ne.symm hd.2⟩,
      fun hm => hne hp (Ne.symm hd.1) (hE.2 q p r (Sym2.eq_swap ▸ hpq) hm)⟩
  have hpr' : ((fineGraph K).deleteEdges E).Adj p r' := (keep E hE hr'n
    (by simp only [fineGraph_adj, hp]; exact ⟨hsub, by simp⟩)).symm
  have hqr' : ((fineGraph K).deleteEdges E).Adj q r' := (keep E hE hr'n
    (by simp only [fineGraph_adj, hq]; exact ⟨hsub, by simp⟩)).symm
  have honlyv : ∀ x, (fineGraph K).Adj p x → (fineGraph K).Adj q x → x = r ∨ x = r' := by
    intro x hx hx'
    rcases common_neighbour_inner hp hq hac hx hx' with ⟨e, hxe, hea, hec⟩ | ⟨e, hxe, ha, hc⟩
    · refine .inl (Subtype.ext (hxe.trans ?_))
      have het : e ∈ t := (show Node.IsValid K (.inner t e) from hxe ▸ x.2).2.2
      have h4 : ({a, c, d, e} : Finset V) ⊆ t :=
        Finset.insert_subset hat (Finset.insert_subset hct
          (Finset.insert_subset hdt (Finset.singleton_subset_iff.2 het)))
      rcases eq_or_ne e d with rfl | hed
      · rfl
      · have := Finset.card_le_card h4
        rw [h3, Finset.card_insert_of_notMem (by simp [hac, Ne.symm hd.1, Ne.symm hea]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hd.2, Ne.symm hec]),
          Finset.card_pair hed.symm] at this
        omega
    · refine .inr (Subtype.ext (hxe.trans (congrArg Node.mid ?_)))
      have h2 : e.card = 2 := (show Node.IsValid K (.mid e) from hxe ▸ x.2).2
      exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset ha
        (Finset.singleton_subset_iff.2 hc)) (by rw [h2, Finset.card_pair hac])).symm
  have hadj : (fineGraph K).Adj p q := by
    simp only [fineGraph_adj, hp, hq]
    exact ⟨rfl, hac⟩
  have hnpq : ¬ ((fineGraph K).deleteEdges E).Adj p q := fun e =>
    (SimpleGraph.deleteEdges_adj.1 e).2 hpq
  have hnrr : ¬ (fineGraph K).Adj r r' := fun e => by
    have e' : ({a, c} : Finset V) ⊆ t ∧ d ∈ ({a, c} : Finset V) := by
      simpa [fineGraph_adj, r, r', Node.Adjacent] using e
    simpa [hd.1, hd.2] using e'.2
  have hrr : r ≠ r' := fun e => hr'n t d (congrArg Subtype.val e).symm
  have c1 : ∀ {x}, ((fineGraph K).deleteEdges E).Adj p x → ((fineGraph K).deleteEdges E).Adj q x →
      ({p, q, x} : Finset (FineVertex K)).card = 3 ∧
        ({p, q, x} : Finset (FineVertex K)) ∈ cliques (fineGraph K) := fun hx hx' => by
    have h3' : ({p, q, _} : Finset (FineVertex K)).card = 3 :=
      Finset.card_eq_three.2 ⟨p, q, _, hadj.ne, hx.ne, hx'.ne, rfl⟩
    refine ⟨h3', h3'.le, ?_⟩
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    simp [SimpleGraph.isClique_insert, hadj, SimpleGraph.deleteEdges_le _ hx,
      SimpleGraph.deleteEdges_le _ hx']
  obtain ⟨h1, ht1⟩ := c1 hpr hqr
  obtain ⟨h2, ht2⟩ := c1 hpr' hqr'
  have he2 : ({p, q} : Finset (FineVertex K)).card = 2 := Finset.card_pair hadj.ne
  have he : ({p, q} : Finset (FineVertex K)) ∈ cliques (fineGraph K) := pair_mem_cliques hadj
  set S : Set (Finset (FineVertex K)) := {{p, q, r}, {p, q, r'}, {p, q}}
  have hS : S ⊆ simplices (cliques (fineGraph K)) := by
    rintro s (rfl | rfl | rfl)
    exacts [.inl ht1, .inl ht2, .inl he]
  have hin : ∀ s ∈ S, p ∈ s := by rintro s (rfl | rfl | rfl) <;> simp
  have honly : ∀ u ∈ simplices (cliques (fineGraph K)), ({p, q} : Finset (FineVertex K)) ⊆ u →
      u = {p, q} ∨ u = {p, q, r} ∨ u = {p, q, r'} := by
    intro u hu hsu
    by_cases hcard : u.card ≤ 2
    · exact .inl (Finset.eq_of_subset_of_card_le hsu (by rw [he2]; exact hcard)).symm
    have hu' : u ∈ cliques (fineGraph K) := hu.resolve_right (by omega)
    obtain ⟨x, hxu, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({p, q} : Finset (FineVertex K)).card < u.card by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hxu' : u = {p, q, x} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · exact Finset.insert_subset (hsu (by simp)) (Finset.insert_subset (hsu (by simp))
          (Finset.singleton_subset_iff.2 hxu))
      · rw [Finset.card_eq_three.2 ⟨p, q, x, hadj.ne, Ne.symm hx.1, Ne.symm hx.2, rfl⟩]
        exact hu'.1
    rcases honlyv x (hu'.2 (hsu (by simp)) hxu (Ne.symm hx.1))
      (hu'.2 (hsu (by simp)) hxu (Ne.symm hx.2)) with rfl | rfl
    exacts [.inr (.inl hxu'), .inr (.inr hxu')]
  -- the faces outside the region
  have hsides : ∀ s, (s ⊆ {p, q, r} ∨ s ⊆ {p, q, r'}) → s.Nonempty → s ∉ S →
      (∃ v, v ∈ ({p, r, q, r'} : Set (FineVertex K)) ∧ s = {v}) ∨
        ∃ x y, x ∈ ({p, r, q, r'} : Set (FineVertex K)) ∧ y ∈ ({p, r, q, r'} : Set (FineVertex K)) ∧
          ((fineGraph K).deleteEdges E).Adj x y ∧ s = {x, y} := by
    intro s hs h0 hsS
    simp only [S, mem_insert_iff, mem_singleton_iff, not_or] at hsS
    have key : ∀ {x}, (x = r ∨ x = r') → ((fineGraph K).deleteEdges E).Adj p x →
        ((fineGraph K).deleteEdges E).Adj q x → s ⊆ {p, q, x} →
        s ≠ ({p, q, x} : Finset (FineVertex K)) →
        (∃ v, v ∈ ({p, r, q, r'} : Set (FineVertex K)) ∧ s = {v}) ∨
        ∃ x y, x ∈ ({p, r, q, r'} : Set (FineVertex K)) ∧
          y ∈ ({p, r, q, r'} : Set (FineVertex K)) ∧
          ((fineGraph K).deleteEdges E).Adj x y ∧ s = {x, y} := by
      intro x hx hx₁ hx₂ hsx hne'
      have hmem : ∀ v ∈ ({p, q, x} : Finset (FineVertex K)),
          v ∈ ({p, r, q, r'} : Set (FineVertex K)) := fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with e | e | e
        · simp [e]
        · simp [e]
        · rcases hx with e' | e' <;> simp [e, e']
      rcases face_cases (c1 hx₁ hx₂).1 hsx h0 hne' with ⟨v, rfl⟩ | ⟨y, y', hy, hy', hyy, rfl⟩
      · exact .inl ⟨v, hmem v (hsx (Finset.mem_singleton_self v)), rfl⟩
      · refine .inr ⟨y, y', hmem y hy, hmem y' hy', ?_, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy hy'
        rcases hy with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
          first
            | exact absurd rfl hyy
            | exact absurd rfl hsS.2.2
            | exact absurd (Finset.pair_comm _ _) hsS.2.2
            | assumption
            | exact SimpleGraph.Adj.symm (by assumption)
    exact hs.elim (fun h => key (.inl rfl) hpr hqr h hsS.1)
      fun h => key (.inr rfl) hpr' hqr' h hsS.2.1
  have hcl := D.closure_openCells h hS
  have hsq : IsSquare ((fineGraph K).deleteEdges E) p r q r' :=
    ⟨hpr, hqr.symm, hqr', hpr'.symm, hadj.ne, hrr, hnpq,
      fun e => hnrr (SimpleGraph.deleteEdges_le _ e)⟩
  refine ⟨r, r', hsq, honlyv, hnrr, ⟨?_, ?_, ?_, ?_⟩, ?_, fun z hz => ?_⟩
  · rw [hcl]
    have hfin : S.Finite := by simp [S]
    exact hfin.isCompact_biUnion fun s hs => D.isCompact_cell (hS hs)
  · rintro y ⟨hy, hn⟩
    rw [hcl] at hy
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hy
    obtain ⟨s, hsu, hys⟩ := D.exists_openCell hyu
    have hsS : s ∉ S := fun hs => hn (mem_biUnion hs hys)
    have h0 : s.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by
      obtain ⟨x, hx, -⟩ := hys
      simp [e, openWeights, weights] at hx
    have hor : s ⊆ {p, q, r} ∨ s ⊆ {p, q, r'} := by
      rcases hu with rfl | rfl | rfl
      exacts [.inl hsu, .inr hsu, .inl (hsu.trans (by intro v hv; simp at hv ⊢; tauto))]
    rcases hsides s hor h0 hsS with ⟨v, hv, rfl⟩ | ⟨x, x', hx, hx', hxx, rfl⟩
    · obtain ⟨yw, hyw, rfl⟩ := hys
      exact .inl (mem_biUnion hv (by rw [openWeights_single hyw]; rfl))
    · exact .inr (mem_biUnion hx (mem_biUnion hx'
        (mem_iUnion.2 ⟨hxx, D.openCell_subset _ hys⟩)))
  · intro v hv
    refine ⟨D.point v, ?_, rfl⟩
    rw [hcl]
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases (show v ∈ ({p, q, r} : Finset _) ∨ v ∈ ({p, q, r'} : Finset _) by
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) with e | e
    · exact mem_biUnion (show ({p, q, r} : Finset _) ∈ S from .inl rfl)
        (mem_image_of_mem _ (single_mem_weights e))
    · exact mem_biUnion (show ({p, q, r'} : Finset _) ∈ S from .inr (.inl rfl))
        (mem_image_of_mem _ (single_mem_weights e))
  · intro x hx y hy hxy
    rw [hcl]
    simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    have hcase : ({x, y} : Finset (FineVertex K)) ⊆ {p, q, r} ∨
        ({x, y} : Finset (FineVertex K)) ⊆ {p, q, r'} := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton]
      have h' : ¬(x = r ∧ y = r') := fun ⟨e, e'⟩ =>
        hnrr (e ▸ e' ▸ SimpleGraph.deleteEdges_le _ hxy)
      have h'' : ¬(x = r' ∧ y = r) := fun ⟨e, e'⟩ =>
        hnrr (e ▸ e' ▸ (SimpleGraph.deleteEdges_le _ hxy).symm)
      by_cases hor : x = r' ∨ y = r'
      · right
        rcases hor with e | e
        · rcases hy with e' | e' | e' | e'
          exacts [⟨.inr (.inr e), .inl e'⟩, absurd ⟨e, e'⟩ h'', ⟨.inr (.inr e), .inr (.inl e')⟩,
            absurd (e.trans e'.symm) hxy.ne]
        · rcases hx with e' | e' | e' | e'
          exacts [⟨.inl e', .inr (.inr e)⟩, absurd ⟨e', e⟩ h', ⟨.inr (.inl e'), .inr (.inr e)⟩,
            absurd (e'.trans e.symm) hxy.ne]
      · rw [not_or] at hor
        left
        constructor
        · rcases hx with e' | e' | e' | e'
          exacts [.inl e', .inr (.inr e'), .inr (.inl e'), absurd e' hor.1]
        · rcases hy with e' | e' | e' | e'
          exacts [.inl e', .inr (.inr e'), .inr (.inl e'), absurd e' hor.2]
    exact hcase.elim
      (fun e => (D.cell_mono e).trans (subset_biUnion_of_mem (u := D.cell)
        (show ({p, q, r} : Finset _) ∈ S from .inl rfl)))
      fun e => (D.cell_mono e).trans (subset_biUnion_of_mem (u := D.cell)
        (show ({p, q, r'} : Finset _) ∈ S from .inr (.inl rfl)))
  · intro v hv
    rw [hcl] at hv
    obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 hv
    have := D.subset_of_openCell_inter_cell (s := {v}) (.inr (Finset.card_singleton v)) (hS hu)
      (w := D.point v) ⟨Pi.single v 1, ⟨single_mem_weights (Finset.mem_singleton_self v),
        fun x hx => by simp [Finset.mem_singleton.1 hx]⟩, rfl⟩ hvu (Finset.mem_singleton_self v)
    rcases hu with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at this <;>
      rcases this with rfl | rfl | rfl <;> simp
  · have hnb : ∀ s ∈ S, ∀ x, ¬ s ⊆ {b x, b (σ x)} := fun s hs x hx => by
      rcases Finset.mem_insert.1 (hx (hin s hs)) with e | e
      · exact hbn x t a (e ▸ hp)
      · exact hbn (σ x) t a (Finset.mem_singleton.1 e ▸ hp)
    refine D.connectedComponentIn_square h (fun u hu => ?_) hA hcover hZ (.inl he) (.inl ht1)
      (.inl ht2) he2 h1 h2 (fun v hv => by simp at hv ⊢; tauto) (fun v hv => by simp at hv ⊢; tauto)
      honly (fun s hs => disjoint_openCell_outside D hb hZD (hS hs) (hnb s hs))
      (fun s hs => disjoint_openCell_web D E hw (hS hs) ?_ ?_) ?_ ?_ hz
    · rcases hu with hu | hu
      exacts [hu.1, by omega]
    · rcases hs with rfl | rfl | rfl <;> omega
    · intro x y hxy e
      have hxy2 := Finset.card_pair hxy.ne
      rcases hs with rfl | rfl | rfl
      · rw [e, hxy2] at h1
        omega
      · rw [e, hxy2] at h2
        omega
      · have hx : x ∈ ({p, q} : Finset _) := e ▸ Finset.mem_insert_self _ _
        have hy : y ∈ ({p, q} : Finset _) :=
          e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first
            | exact hxy.ne rfl
            | exact hnpq hxy
            | exact hnpq hxy.symm
    · intro s hs h0 hn₁ hn₂ hn₃
      exact openCell_subset_web D E hweb ((hsides s hs h0 (by simp [S, hn₁, hn₂, hn₃])).imp
        (fun ⟨v, _, e⟩ => ⟨v, e⟩) fun ⟨x, y, _, _, hxy, e⟩ => ⟨x, y, hxy, e⟩)
    · refine ⟨_, ⟨(1 / 2 : ℝ) • Pi.single p 1 + (1 / 2 : ℝ) • Pi.single q 1,
        ⟨convex_weights _ (single_mem_weights (by simp)) (single_mem_weights (by simp))
          (by norm_num) (by norm_num) (by norm_num), fun v hv => ?_⟩, rfl⟩⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simp [hadj.ne]
      · rw [Finset.mem_singleton.1 hv]
        simp [hadj.ne']

include hA hcover hZ h hb hbn hZD hw hweb hE hK in
/-- A point inside is in a triangle that is left, or in the two at a deleted edge. -/
private theorem inner_cases {z : W} (hz : z ∈ D.support) (hzw : z ∉ w) :
    (∃ p q r, ((fineGraph K).deleteEdges E).Adj p q ∧ ((fineGraph K).deleteEdges E).Adj q r ∧
      ((fineGraph K).deleteEdges E).Adj r p ∧ z ∈ D.openCell {p, q, r}) ∨
    ∃ p q r r', s(p, q) ∈ E ∧ IsSquare ((fineGraph K).deleteEdges E) p r q r' ∧
      ¬ (fineGraph K).Adj r r' ∧
      IsCellRegion ((fineGraph K).deleteEdges E) (fun v => {D.point v})
        (fun v v' => D.cell {v, v'}) {p, r, q, r'}
        (D.openCells {{p, q, r}, {p, q, r'}, {p, q}}) ∧
      (∀ v, D.point v ∈ closure (D.openCells {{p, q, r}, {p, q, r'}, {p, q}}) →
        v ∈ ({p, r, q, r'} : Set (FineVertex K))) ∧
      (∀ x ∈ D.openCells {{p, q, r}, {p, q, r'}, {p, q}},
        connectedComponentIn (A \ w) x = D.openCells {{p, q, r}, {p, q, r'}, {p, q}}) ∧
      z ∈ D.openCells {{p, q, r}, {p, q, r'}, {p, q}} := by
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨t₀, ht₀, hyt₀⟩ := mem_iUnion₂.1 hy
  obtain ⟨t, htsub, hyt⟩ := exists_openWeights hyt₀
  have hmem : D.map y ∈ D.openCell t := mem_image_of_mem _ hyt
  have h0 : t.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by
    simp [e, openWeights, weights] at hyt
  have hcl : ∀ u v, u ∈ t → v ∈ t → u ≠ v → (fineGraph K).Adj u v := fun u v hu hv hne => by
    rcases ht₀ with ht₀ | ht₀
    · exact ht₀.2 (htsub hu) (htsub hv) hne
    · exact absurd (Finset.card_le_one.1 ht₀.le _ (htsub hu) _ (htsub hv)) hne
  have h3' : t.card ≤ 3 := (Finset.card_le_card htsub).trans
    (ht₀.elim (fun h => h.1) fun h => by omega)
  by_cases hdel : ∃ p q, p ∈ t ∧ q ∈ t ∧ s(p, q) ∈ E
  · obtain ⟨p, q, hpt, hqt, hpq⟩ := hdel
    obtain ⟨r, r', hsq, honly, hrr, hcr, hpts, hreg⟩ :=
      region_square D E hA hcover hZ h hb hbn hZD hw hweb hE hK hpq
    have hpq' : p ≠ q := hsq.2.2.2.2.1
    refine .inr ⟨p, q, r, r', hpq, hsq, hrr, hcr, hpts, hreg, mem_biUnion ?_ hmem⟩
    by_cases hc : t.card ≤ 2
    · exact .inr (.inr (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hpt (Finset.singleton_subset_iff.2 hqt))
        (by rw [Finset.card_pair hpq']; exact hc)).symm)
    obtain ⟨x, hxt, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({p, q} : Finset (FineVertex K)).card < t.card by
        rw [Finset.card_pair hpq']; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have htx : t = {p, q, x} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hpt (Finset.insert_subset hqt
        (Finset.singleton_subset_iff.2 hxt))) ?_).symm
      rw [Finset.card_eq_three.2 ⟨p, q, x, hpq', Ne.symm hx.1, Ne.symm hx.2, rfl⟩]
      exact h3'
    rcases honly x (hcl p x hpt hxt (Ne.symm hx.1)) (hcl q x hqt hxt (Ne.symm hx.2)) with
      rfl | rfl
    exacts [.inl htx, .inr (.inl htx)]
  · push Not at hdel
    have hadj : ∀ u v, u ∈ t → v ∈ t → u ≠ v → ((fineGraph K).deleteEdges E).Adj u v :=
      fun u v hu hv hne => SimpleGraph.deleteEdges_adj.2 ⟨hcl u v hu hv hne, hdel u v hu hv⟩
    have hc1 := Finset.card_pos.2 h0
    rcases (show t.card = 1 ∨ t.card = 2 ∨ t.card = 3 by omega) with e | e | e
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 e
      exact absurd (openCell_subset_web D E hweb (.inl ⟨v, rfl⟩) hmem) hzw
    · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 e
      exact absurd (openCell_subset_web D E hweb
        (.inr ⟨p, q, hadj p q (by simp) (by simp) hpq, rfl⟩) hmem) hzw
    · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 e
      exact .inl ⟨p, q, r, hadj p q (by simp) (by simp) hpq, hadj q r (by simp) (by simp) hqr,
        hadj r p (by simp) (by simp) hpr.symm, hmem⟩

include hA hcover hZ h hb hbn hZD hw hweb hE hK in
/-- **The region of a point inside** is that of a cell of the graph left. -/
theorem exists_isCellRegion_inner {z : W} (hz : z ∈ D.support) (hzw : z ∉ w) :
    ∃ s, IsCell ((fineGraph K).deleteEdges E) s ∧
      IsCellRegion ((fineGraph K).deleteEdges E) (fun v => {D.point v})
        (fun v v' => D.cell {v, v'}) s (connectedComponentIn (A \ w) z) ∧
      connectedComponentIn (A \ w) z ⊆ D.support ∧
      ∀ v, D.point v ∈ closure (connectedComponentIn (A \ w) z) → v ∈ s := by
  have tri : ∀ {p q r : FineVertex K}, (fineGraph K).Adj p q → (fineGraph K).Adj q r →
      (fineGraph K).Adj r p → D.openCell {p, q, r} ⊆ D.support := fun hpq hqr hrp =>
    (D.openCell_subset _).trans (D.cell_subset_support (.inl ⟨Finset.card_le_three, by
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
      simp [SimpleGraph.isClique_insert, hpq, hqr, hrp.symm]⟩))
  rcases inner_cases D E hA hcover hZ h hb hbn hZD hw hweb hE hK hz hzw with
    ⟨p, q, r, h₁, h₂, h₃, hm⟩ | ⟨p, q, r, r', hpq, hsq, -, hcr, hpts, hreg, hm⟩
  · obtain ⟨hreg, hcr, hpts⟩ :=
      region_triangle D E hA hcover hZ h hb hZD hw hweb h₁ h₂ h₃ hm
    refine ⟨_, .inl ⟨p, q, r, h₁, h₂, h₃, rfl⟩, ?_⟩
    rw [hreg]
    exact ⟨hcr, tri (SimpleGraph.deleteEdges_le _ h₁) (SimpleGraph.deleteEdges_le _ h₂)
      (SimpleGraph.deleteEdges_le _ h₃), hpts⟩
  · refine ⟨_, .inr ⟨p, r, q, r', hsq, rfl⟩, ?_⟩
    rw [hreg _ hm]
    have hadj := adj_of_mem E hE hpq
    refine ⟨hcr, iUnion₂_subset fun s hs => ?_, hpts⟩
    rcases hs with rfl | rfl | rfl
    · exact tri hadj (SimpleGraph.deleteEdges_le _ hsq.2.1).symm
        (SimpleGraph.deleteEdges_le _ hsq.1).symm
    · exact tri hadj (SimpleGraph.deleteEdges_le _ hsq.2.2.1)
        (SimpleGraph.deleteEdges_le _ hsq.2.2.2.1)
    · exact (D.openCell_subset _).trans (D.cell_subset_support (.inl (pair_mem_cliques hadj)))

include hA hcover hZ h hb hbn hZD hw hweb hE hK in
/-- **Every cell of the graph left has a region.** -/
theorem exists_region_inner {s : Set (FineVertex K)} (hs : IsCell ((fineGraph K).deleteEdges E) s) :
    ∃ z ∈ D.support, z ∉ w ∧
      IsCellRegion ((fineGraph K).deleteEdges E) (fun v => {D.point v})
        (fun v v' => D.cell {v, v'}) s (connectedComponentIn (A \ w) z) := by
  rcases hs with ⟨p, q, r, h₁, h₂, h₃, rfl⟩ | ⟨a, b', c, d, hsq, rfl⟩
  · obtain ⟨y, hy⟩ : (openWeights ({p, q, r} : Finset (FineVertex K))).Nonempty := by
      have hh := weights_subset_closure_openWeights ({p, q, r} : Finset (FineVertex K))
        (single_mem_weights (Finset.mem_insert_self p _))
      exact closure_nonempty_iff.1 ⟨_, hh⟩
    have hmem : D.map y ∈ D.openCell {p, q, r} := mem_image_of_mem _ hy
    have h3 : ({p, q, r} : Finset (FineVertex K)).card = 3 :=
      Finset.card_eq_three.2 ⟨p, q, r, h₁.ne, h₃.ne', h₂.ne, rfl⟩
    have ht : ({p, q, r} : Finset (FineVertex K)) ∈ simplices (cliques (fineGraph K)) := by
      refine .inl ⟨h3.le, ?_⟩
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
      simp [SimpleGraph.isClique_insert, SimpleGraph.deleteEdges_le _ h₁,
        SimpleGraph.deleteEdges_le _ h₂, (SimpleGraph.deleteEdges_le _ h₃).symm]
    refine ⟨_, D.cell_subset_support ht (D.openCell_subset _ hmem), fun hwy => ?_, ?_⟩
    · exact (disjoint_openCell_web D E hw ht (by omega) fun a c hac e => by
        rw [e, Finset.card_pair hac.ne] at h3
        omega).notMem_of_mem_left hmem hwy
    · obtain ⟨hreg, hcr, -⟩ := region_triangle D E hA hcover hZ h hb hZD hw hweb h₁ h₂ h₃ hmem
      exact hreg.symm ▸ hcr
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hsq
    wlog hdel : s(a, c) ∈ E generalizing a b' c d with H
    · have e : ({a, b', c, d} : Set (FineVertex K)) = {b', c, d, a} := by
        ext x
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      rw [e]
      exact H b' c d a h₂ h₃ h₄ h₁ h₆ h₅.symm h₈ (fun e => h₇ e.symm)
        ((deleteEdges_square h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).resolve_left hdel)
    obtain ⟨r, r', hsq', honly, -, hcr, -, hreg⟩ :=
      region_square D E hA hcover hZ h hb hbn hZD hw hweb hE hK hdel
    have hset : ({a, b', c, d} : Set (FineVertex K)) = {a, r, c, r'} := by
      rcases honly b' (SimpleGraph.deleteEdges_le _ h₁) (SimpleGraph.deleteEdges_le _ h₂).symm
        with rfl | rfl <;>
      rcases honly d (SimpleGraph.deleteEdges_le _ h₄).symm (SimpleGraph.deleteEdges_le _ h₃)
        with rfl | rfl <;>
      first
        | exact absurd rfl h₆
        | rfl
        | (ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
    have hadj : (fineGraph K).Adj a c := adj_of_mem E hE hdel
    have he : ({a, c} : Finset (FineVertex K)) ∈ simplices (cliques (fineGraph K)) :=
      .inl (pair_mem_cliques hadj)
    obtain ⟨y, hy⟩ : (openWeights ({a, c} : Finset (FineVertex K))).Nonempty := by
      have hh := weights_subset_closure_openWeights ({a, c} : Finset (FineVertex K))
        (single_mem_weights (Finset.mem_insert_self a _))
      exact closure_nonempty_iff.1 ⟨_, hh⟩
    have hmem : D.map y ∈ D.openCell {a, c} := mem_image_of_mem _ hy
    refine ⟨_, D.cell_subset_support he (D.openCell_subset _ hmem), fun hwy => ?_, ?_⟩
    · exact (disjoint_openCell_web D E hw he (by rw [Finset.card_pair hadj.ne]) fun x x' hxx e => by
        have : x ∈ ({a, c} : Finset (FineVertex K)) := e ▸ Finset.mem_insert_self _ _
        have : x' ∈ ({a, c} : Finset (FineVertex K)) :=
          e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at *
        have := hxx.ne
        rcases ‹x = a ∨ x = c› with rfl | rfl <;> rcases ‹x' = _ ∨ x' = _› with rfl | rfl <;>
          first
            | contradiction
            | exact h₇ hxx.symm).notMem_of_mem_left hmem hwy
    · rw [hset, hreg _ (mem_biUnion (.inr (.inr rfl)) hmem)]
      exact hcr

include hA hcover hZ h hb hbn hZD hw hweb hE hK in
/-- **A cell has only one region inside.** -/
theorem component_eq_of_cell {s : Set (FineVertex K)}
    (hs : IsCell ((fineGraph K).deleteEdges E) s) {z z' : W} (hz : z ∈ D.support) (hzw : z ∉ w)
    (hz' : z' ∈ D.support) (hzw' : z' ∉ w)
    (hzs : ∀ v, D.point v ∈ closure (connectedComponentIn (A \ w) z) → v ∈ s)
    (hzs' : ∀ v, D.point v ∈ closure (connectedComponentIn (A \ w) z') → v ∈ s) :
    connectedComponentIn (A \ w) z = connectedComponentIn (A \ w) z' := by
  -- the cell decides an open cell of the component
  have key : ∀ {z}, z ∈ D.support → z ∉ w →
      (∀ v, D.point v ∈ closure (connectedComponentIn (A \ w) z) → v ∈ s) →
      ∃ t : Finset (FineVertex K), (D.openCell t).Nonempty ∧
        (∀ u ∈ D.openCell t, connectedComponentIn (A \ w) u = connectedComponentIn (A \ w) z) ∧
        ((↑t = s ∧ ∀ x ∈ s, ∀ y ∈ s, s(x, y) ∉ E) ∨
          ∃ x y, t = {x, y} ∧ x ∈ s ∧ y ∈ s ∧ s(x, y) ∈ E ∧
            ∀ x' ∈ s, ∀ y' ∈ s, s(x', y') ∈ E → s(x', y') = s(x, y)) := by
    intro z hz hzw hzs
    have hne : ∀ t : Finset (FineVertex K), t.Nonempty → (D.openCell t).Nonempty := fun t ht =>
      (closure_nonempty_iff.1 ⟨_, weights_subset_closure_openWeights t
        (single_mem_weights ht.choose_spec)⟩).image _
    rcases inner_cases D E hA hcover hZ h hb hbn hZD hw hweb hE hK hz hzw with
      ⟨p, q, r, h₁, h₂, h₃, hm⟩ | ⟨p, q, r, r', hpq, hsq, hrr, hcr, hpts, hreg, hm⟩
    · obtain ⟨hreg, hcr, -⟩ :=
        region_triangle D E hA hcover hZ h hb hZD hw hweb h₁ h₂ h₃ hm
      have e : ({p, q, r} : Set (FineVertex K)) = s := by
        refine IsCell.eq_of_subset (.inl ⟨p, q, r, h₁, h₂, h₃, rfl⟩) hs fun v hv => hzs v ?_
        obtain ⟨_, hv', rfl⟩ := hcr.meets_place v hv
        exact hreg ▸ hv'
      refine ⟨{p, q, r}, hne _ (Finset.insert_nonempty p _), fun u hu => ?_, .inl ⟨?_, ?_⟩⟩
      · obtain ⟨hreg', -, -⟩ :=
          region_triangle D E hA hcover hZ h hb hZD hw hweb h₁ h₂ h₃ hu
        rw [hreg, hreg']
      · rw [← e]
        simp
      · subst e
        intro x hx y hy hxy
        have hne' : x ≠ y := (adj_of_mem E hE hxy).ne
        simp only [mem_insert_iff, mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first
            | exact hne' rfl
            | exact (SimpleGraph.deleteEdges_adj.1 h₁).2 hxy
            | exact (SimpleGraph.deleteEdges_adj.1 h₂).2 hxy
            | exact (SimpleGraph.deleteEdges_adj.1 h₃).2 hxy
            | exact (SimpleGraph.deleteEdges_adj.1 h₁.symm).2 hxy
            | exact (SimpleGraph.deleteEdges_adj.1 h₂.symm).2 hxy
            | exact (SimpleGraph.deleteEdges_adj.1 h₃.symm).2 hxy
    · have e : ({p, r, q, r'} : Set (FineVertex K)) = s := by
        refine IsCell.eq_of_subset (.inr ⟨p, r, q, r', hsq, rfl⟩) hs fun v hv => hzs v ?_
        obtain ⟨_, hv', rfl⟩ := hcr.meets_place v hv
        exact (hreg z hm).symm ▸ hv'
      refine ⟨{p, q}, hne _ (Finset.insert_nonempty p _), fun u hu => ?_,
        .inr ⟨p, q, rfl, by simp [← e], by simp [← e], hpq, ?_⟩⟩
      · rw [hreg z hm, hreg u (mem_biUnion (.inr (.inr rfl)) hu)]
      · subst e
        intro x hx y hy hxy
        have hadj := adj_of_mem E hE hxy
        have hdel : ¬ ((fineGraph K).deleteEdges E).Adj x y := fun h =>
          (SimpleGraph.deleteEdges_adj.1 h).2 hxy
        obtain ⟨g₁, g₂, g₃, g₄, -⟩ := hsq
        simp only [mem_insert_iff, mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first
            | rfl
            | exact Sym2.eq_swap
            | exact absurd rfl hadj.ne
            | exact absurd hadj hrr
            | exact absurd hadj.symm hrr
            | exact absurd g₁ hdel
            | exact absurd g₁.symm hdel
            | exact absurd g₂ hdel
            | exact absurd g₂.symm hdel
            | exact absurd g₃ hdel
            | exact absurd g₃.symm hdel
            | exact absurd g₄ hdel
            | exact absurd g₄.symm hdel
  obtain ⟨t, ⟨u, hu⟩, hcomp, ht⟩ := key hz hzw hzs
  obtain ⟨t', -, hcomp', ht'⟩ := key hz' hzw' hzs'
  suffices e : t = t' from (hcomp u hu).symm.trans (hcomp' u (e ▸ hu))
  rcases ht with ⟨e, hoff⟩ | ⟨x, y, rfl, hx, hy, hxy, honly⟩ <;>
    rcases ht' with ⟨e', hoff'⟩ | ⟨x', y', rfl, hx', hy', hxy', honly'⟩
  · exact Finset.coe_inj.1 (e.trans e'.symm)
  · exact absurd hxy' (hoff x' hx' y' hy')
  · exact absurd hxy (hoff' x hx y hy)
  · rcases Sym2.eq_iff.1 (honly x' hx' y' hy' hxy') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, Finset.pair_comm _ _]

end Manifold3.Pattern

end
