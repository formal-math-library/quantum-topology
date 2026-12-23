/-
The incidence graph of a graph clasper, and the count of the leaves of a connected graph clasper.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.StdTube
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The incidence graph of a graph clasper

The constituents of a graph clasper (leaves, disk-leaves, nodes) and its edges form a graph: two
different constituents are adjacent when an edge has an end at each of them.  If the surface of
the clasper is connected, in a Hausdorff manifold, this graph is connected; so it has at least
as many edges as vertices but one, and counting the ends of the edges gives a bound for the
number of leaves.

## Main results

* `Clasper.isCompact_stdDisc`, `Clasper.isCompact_stdAnnulus`, `Clasper.isCompact_stdBand`: the
  standard pieces are compact.
* `Clasper.IsAtlas.iUnion_image_stdStar`: the surface is the union of the images of the stars
  of the constituents, each the standard piece with the bands at its slots.
* `Clasper.IsAtlas.connected_incidenceGraph`: the incidence graph of a connected surface is
  connected.
* `Clasper.GraphClasper.numLeaves_add_numDiskLeaves_le`: a connected graph clasper has at most
  two leaves and disk-leaves more than it has nodes.
* `Clasper.GraphClasper.numEdges_eq_one_of_numNodes_eq_zero`: a connected graph clasper without
  nodes has one edge and two leaves or disk-leaves.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

/-! ### The standard pieces are compact and lie in the chart domains -/

/-- The standard disc is compact. -/
theorem isCompact_stdDisc : IsCompact stdDisc := by
  have hsub : stdDisc ⊆ ({0} : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) (29 / 10) := fun p hp =>
    ⟨hp.1, by simpa using hp.2.1⟩
  refine (isCompact_singleton.prod (isCompact_closedBall _ _)).of_isClosed_subset ?_ hsub
  have h : stdDisc = {p : ℝ × ℂ | p.1 = 0} ∩ {p | ‖p.2‖ ≤ 29 / 10} ∩
      ⋂ k : Fin 3, {p | ((starRingEnd ℂ) (slotDir k) * p.2).re ≤ 2} := by
    ext p
    simp [stdDisc, and_assoc]
  rw [h]
  exact ((isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)).inter
    (isClosed_iInter fun k => isClosed_le
      (Complex.continuous_re.comp (continuous_const.mul continuous_snd)) continuous_const)

/-- The standard annulus is compact. -/
theorem isCompact_stdAnnulus : IsCompact stdAnnulus := by
  have h : stdAnnulus = stdDisc ∩ {p : ℝ × ℂ | 1 / 2 ≤ ‖p.2‖} := rfl
  rw [h]
  exact isCompact_stdDisc.inter_right
    (isClosed_le continuous_const (continuous_norm.comp continuous_snd))

/-- The standard band is compact. -/
theorem isCompact_stdBand : IsCompact stdBand := by
  have hsub : stdBand ⊆ ({0} : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 6 := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    have h1 : ‖p.2‖ ≤ |p.2.re| + |p.2.im| := Complex.norm_le_abs_re_add_abs_im p.2
    have h2 : |p.2.re| ≤ 16 / 5 := abs_le.2 ⟨by linarith [hp.2.1], hp.2.2.1⟩
    have h3 := hp.2.2.2
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  refine (isCompact_singleton.prod (isCompact_closedBall _ _)).of_isClosed_subset ?_ hsub
  have h : stdBand = {p : ℝ × ℂ | p.1 = 0} ∩ {p | 2 ≤ p.2.re} ∩ {p | p.2.re ≤ 16 / 5} ∩
      {p | |p.2.im| ≤ 21 / 10} := by
    ext p
    simp [stdBand, and_assoc]
  rw [h]
  have hre : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun p : ℝ × ℂ => p.2.im := Complex.continuous_im.comp continuous_snd
  exact (((isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_const hre)).inter (isClosed_le hre continuous_const)).inter
    (isClosed_le him.abs continuous_const)

/-- The standard piece of a constituent: the standard annulus for a leaf, the standard disc for
a disk-leaf and for a node. -/
def stdPiece {nl nd nn : ℕ} : Fin nl ⊕ Fin nd ⊕ Fin nn → Set (ℝ × ℂ) :=
  Sum.elim (fun _ => stdAnnulus) (fun _ => stdDisc)

/-- The standard piece of a constituent is compact. -/
theorem isCompact_stdPiece {nl nd nn : ℕ} (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    IsCompact (stdPiece c) := by
  rcases c with l | d | v
  · exact isCompact_stdAnnulus
  · exact isCompact_stdDisc
  · exact isCompact_stdDisc

/-- The standard piece of a constituent lies in the domain of its star chart. -/
theorem stdPiece_subset_chartDomain {nl nd nn : ℕ} (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    stdPiece c ⊆ chartDomain c := by
  have hD : ∀ p ∈ stdDisc, |p.1| < 1 ∧ ‖p.2‖ < 3 := fun p hp =>
    ⟨by rw [hp.1]; simp, lt_of_le_of_lt hp.2.1 (by norm_num)⟩
  rcases c with l | d | v
  · exact fun p hp => ⟨Or.inl (hD p hp.1), lt_of_lt_of_le (by norm_num) hp.2⟩
  · exact fun p hp => Or.inl (hD p hp)
  · exact fun p hp => Or.inl (hD p hp)

/-- The standard band at the slot of a place lies in the domain of the star chart of the
constituent at that place. -/
theorem slotRot_image_stdBand_subset_chartDomain {nl nd nn : ℕ}
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    slotRot (endSlot x) '' stdBand ⊆ chartDomain (endConstituent x) := by
  have hS : stdBand ⊆ stdStrip := fun p hp =>
    ⟨by rw [hp.1]; simp, by linarith [hp.2.1], by linarith [hp.2.2.1],
      lt_of_le_of_lt hp.2.2.2 (by norm_num)⟩
  have h0 : ∀ p : ℝ × ℂ, slotRot 0 p = p := fun p => by simp [slotRot, slotDir]
  rintro _ ⟨p, hp, rfl⟩
  rcases x with l | d | ⟨v, k⟩
  · change slotRot 0 p ∈ leafDomain
    rw [h0]
    refine ⟨Or.inr (hS hp), ?_⟩
    have h1 : p.2.re ≤ ‖p.2‖ := Complex.re_le_norm p.2
    linarith [hp.2.1]
  · change slotRot 0 p ∈ diskLeafDomain
    rw [h0]
    exact Or.inr (hS hp)
  · change slotRot k p ∈ nodeDomain
    exact Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ (hS hp)⟩)

section Count

variable {nl nd nn ne : ℕ}

/-- The star of a constituent in the standard model: its standard piece together with the
standard bands at the slots of its places. -/
def stdStar (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : Set (ℝ × ℂ) :=
  stdPiece c ∪ ⋃ x : {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 // endConstituent x = c},
    slotRot (endSlot x.1) '' stdBand

/-- The standard star of a constituent is compact. -/
theorem isCompact_stdStar (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : IsCompact (stdStar c) :=
  (isCompact_stdPiece c).union
    (isCompact_iUnion fun _ => isCompact_stdBand.image (contDiff_slotRot _).continuous)

/-- The standard star of a constituent lies in the domain of its star chart. -/
theorem stdStar_subset_chartDomain (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    stdStar c ⊆ chartDomain c := by
  rintro p (hp | hp)
  · exact stdPiece_subset_chartDomain c hp
  · obtain ⟨⟨x, rfl⟩, hx⟩ := mem_iUnion.1 hp
    exact slotRot_image_stdBand_subset_chartDomain x hx

/-- The graph of the incidences `ends`: its vertices are the constituents, and two different
constituents are adjacent when an edge has an end at each of them. -/
def incidenceGraph (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) :
    SimpleGraph (Fin nl ⊕ Fin nd ⊕ Fin nn) where
  Adj c c' := c ≠ c' ∧ ∃ x y, endConstituent x = c ∧ endConstituent y = c' ∧
    (ends x).1 = (ends y).1
  symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, hxy⟩ => ⟨hne.symm, y, x, hy, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph of the incidences has at most as many edges as there are edges. -/
theorem card_edgeSet_incidenceGraph_le
    (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) :
    Nat.card (incidenceGraph ends).edgeSet ≤ ne := by
  classical
  let g : Fin ne → Sym2 (Fin nl ⊕ Fin nd ⊕ Fin nn) := fun e =>
    s(endConstituent (ends.symm (e, false)), endConstituent (ends.symm (e, true)))
  have hsub : (incidenceGraph ends).edgeSet ⊆ range g := by
    intro z hz
    induction z using Sym2.ind with
    | _ c c' =>
      rw [SimpleGraph.mem_edgeSet] at hz
      obtain ⟨hne, x, y, rfl, rfl, hxy⟩ := hz
      have hxy' : x ≠ y := fun h => hne (by rw [h])
      have h2 : (ends x).2 ≠ (ends y).2 := fun h =>
        hxy' (ends.injective (Prod.ext hxy h))
      refine ⟨(ends x).1, ?_⟩
      rcases hb : (ends x).2 with _ | _
      · have hb' : (ends y).2 = true := by
          rcases hb2 : (ends y).2 with _ | _
          · exact absurd (hb.trans hb2.symm) h2
          · rfl
        have e1 : ends.symm ((ends x).1, false) = x := by
          rw [← hb, Prod.mk.eta, Equiv.symm_apply_apply]
        have e2 : ends.symm ((ends x).1, true) = y := by
          rw [hxy, ← hb', Prod.mk.eta, Equiv.symm_apply_apply]
        simp only [g, e1, e2]
      · have hb' : (ends y).2 = false := by
          rcases hb2 : (ends y).2 with _ | _
          · rfl
          · exact absurd (hb.trans hb2.symm) h2
        have e1 : ends.symm ((ends x).1, true) = x := by
          rw [← hb, Prod.mk.eta, Equiv.symm_apply_apply]
        have e2 : ends.symm ((ends x).1, false) = y := by
          rw [hxy, ← hb', Prod.mk.eta, Equiv.symm_apply_apply]
        simp only [g, e1, e2]
        exact Sym2.eq_swap
  calc Nat.card (incidenceGraph ends).edgeSet
      = (incidenceGraph ends).edgeSet.ncard := (Nat.card_coe_set_eq _)
    _ ≤ (range g).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = (g '' univ).ncard := by rw [image_univ]
    _ ≤ (univ : Set (Fin ne)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = ne := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end Count

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The surface with an atlas of star charts is the union of the images of the standard stars
of the constituents. -/
theorem IsAtlas.iUnion_image_stdStar (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    (⋃ c, χ c '' stdStar c) =
      (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e := by
  obtain ⟨-, -, h3, h4, h5, h6, -⟩ := h
  apply Subset.antisymm
  · intro y hy
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    rcases hp with hp | hp
    · rcases c with l | d | v
      · exact Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨l, by rw [h3 l]; exact mem_image_of_mem _ hp⟩)))
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d, by rw [h4 d]; exact mem_image_of_mem _ hp⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨v, by rw [h5 v]; exact mem_image_of_mem _ hp⟩))
    · obtain ⟨⟨x, rfl⟩, hx⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨(ends x).1, by rw [h6 x]; exact mem_image_of_mem _ hx⟩)
  · rintro y (((hy | hy) | hy) | hy)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hy
      rw [h3 l] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      exact mem_iUnion.2 ⟨Sum.inl l, p, Or.inl hp, rfl⟩
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hy
      rw [h4 d] at hd
      obtain ⟨p, hp, rfl⟩ := hd
      exact mem_iUnion.2 ⟨Sum.inr (Sum.inl d), p, Or.inl hp, rfl⟩
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hy
      rw [h5 v] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      exact mem_iUnion.2 ⟨Sum.inr (Sum.inr v), p, Or.inl hp, rfl⟩
    · obtain ⟨e, he⟩ := mem_iUnion.1 hy
      have h6' := h6 (ends.symm (e, false))
      rw [Equiv.apply_symm_apply] at h6'
      rw [h6'] at he
      obtain ⟨p, hp, rfl⟩ := he
      exact mem_iUnion.2 ⟨endConstituent (ends.symm (e, false)), p,
        Or.inr (mem_iUnion.2 ⟨⟨_, rfl⟩, hp⟩), rfl⟩

/-- If the surface with an atlas of star charts is connected, in a Hausdorff manifold, then the
graph of the incidences is connected. -/
theorem IsAtlas.connected_incidenceGraph [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hc : IsConnected ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e)) :
    (incidenceGraph ends).Connected := by
  rw [← h.iUnion_image_stdStar] at hc
  obtain ⟨y₀, hy₀⟩ := hc.nonempty
  obtain ⟨u, -⟩ := mem_iUnion.1 hy₀
  have hnon : Nonempty (Fin nl ⊕ Fin nd ⊕ Fin nn) := ⟨u⟩
  refine ⟨fun a b => ?_⟩
  by_contra hab
  set A : Set (Fin nl ⊕ Fin nd ⊕ Fin nn) := {v | (incidenceGraph ends).Reachable a v} with hA
  have hcomp : ∀ c, IsCompact (χ c '' stdStar c) := fun c =>
    (isCompact_stdStar c).image_of_continuousOn
      ((h.1 c).continuousOn.mono (stdStar_subset_chartDomain c))
  have hne : ∀ c, (χ c '' stdStar c).Nonempty := by
    intro c
    refine ⟨χ c (0, 1), mem_image_of_mem _ (Or.inl ?_)⟩
    rcases c with l | d | v
    · exact zero_one_mem_stdAnnulus
    · exact zero_one_mem_stdDisc
    · exact zero_one_mem_stdDisc
  have hX : IsClosed (⋃ c ∈ A, χ c '' stdStar c) :=
    (Set.toFinite A).isClosed_biUnion fun c _ => (hcomp c).isClosed
  have hY : IsClosed (⋃ c ∈ Aᶜ, χ c '' stdStar c) :=
    (Set.toFinite Aᶜ).isClosed_biUnion fun c _ => (hcomp c).isClosed
  have hcov : (⋃ c, χ c '' stdStar c) ⊆
      (⋃ c ∈ A, χ c '' stdStar c) ∪ ⋃ c ∈ Aᶜ, χ c '' stdStar c := by
    intro y hy
    obtain ⟨c, hc'⟩ := mem_iUnion.1 hy
    by_cases hcA : c ∈ A
    · exact Or.inl (mem_iUnion₂.2 ⟨c, hcA, hc'⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨c, hcA, hc'⟩)
  have hXne : ((⋃ c, χ c '' stdStar c) ∩ ⋃ c ∈ A, χ c '' stdStar c).Nonempty := by
    obtain ⟨y, hy⟩ := hne a
    exact ⟨y, mem_iUnion.2 ⟨a, hy⟩, mem_iUnion₂.2 ⟨a, SimpleGraph.Reachable.refl a, hy⟩⟩
  have hYne : ((⋃ c, χ c '' stdStar c) ∩ ⋃ c ∈ Aᶜ, χ c '' stdStar c).Nonempty := by
    obtain ⟨y, hy⟩ := hne b
    exact ⟨y, mem_iUnion.2 ⟨b, hy⟩, mem_iUnion₂.2 ⟨b, hab, hy⟩⟩
  obtain ⟨y, -, hyX, hyY⟩ :=
    isPreconnected_closed_iff.1 hc.isPreconnected _ _ hX hY hcov hXne hYne
  obtain ⟨c, hcA, p, hp, rfl⟩ := mem_iUnion₂.1 hyX
  obtain ⟨c', hcA', p', hp', hpp'⟩ := mem_iUnion₂.1 hyY
  have hcc' : c ≠ c' := fun heq => hcA' (heq ▸ hcA)
  rcases (h.2.2.2.2.2.2.1 c' c p' p (stdStar_subset_chartDomain c' hp')
    (stdStar_subset_chartDomain c hp)).1 hpp' with ⟨heq, -⟩ | ⟨x, y, -, hxy, hx, hy, -⟩
  · exact hcc' heq.symm
  · have hadj : (incidenceGraph ends).Adj c c' := ⟨hcc', y, x, hy, hx, hxy.symm⟩
    exact hcA' (SimpleGraph.Reachable.trans hcA hadj.reachable)

/-- A connected surface with an atlas of star charts, in a Hausdorff manifold, has at most one
constituent more than it has edges. -/
theorem IsAtlas.card_le [T2Space M] (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hc : IsConnected ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e)) :
    nl + nd + nn ≤ ne + 1 := by
  have h1 := (h.connected_incidenceGraph hc).card_vert_le_card_edgeSet_add_one
  have h2 := card_edgeSet_incidenceGraph_le ends
  rw [Nat.card_eq_fintype_card] at h1
  simp only [Fintype.card_sum, Fintype.card_fin] at h1
  omega

namespace GraphClasper

/-- A connected graph clasper in a Hausdorff manifold has at most two leaves and disk-leaves
more than it has nodes. -/
theorem numLeaves_add_numDiskLeaves_le [T2Space M] (G : GraphClasper o γ)
    (hc : IsConnected G.carrier) : G.numLeaves + G.numDiskLeaves ≤ G.numNodes + 2 := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have h1 := h.card_le hc
  have h2 := Fintype.card_congr ends
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
  omega

/-- A connected graph clasper without nodes, in a Hausdorff manifold, is a basic clasper: it has
one edge, and two leaves or disk-leaves. -/
theorem numEdges_eq_one_of_numNodes_eq_zero [T2Space M] (G : GraphClasper o γ)
    (hc : IsConnected G.carrier) (h0 : G.numNodes = 0) :
    G.numLeaves + G.numDiskLeaves = 2 ∧ G.numEdges = 1 := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have h1 := h.card_le hc
  have h2 := Fintype.card_congr ends
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
  have hne : G.numEdges ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := hc.nonempty
    rcases hx with ((hx | hx) | hx) | hx
    · obtain ⟨l, -⟩ := mem_iUnion.1 hx
      have := l.pos
      omega
    · obtain ⟨d, -⟩ := mem_iUnion.1 hx
      have := d.pos
      omega
    · obtain ⟨v, -⟩ := mem_iUnion.1 hx
      have := v.pos
      omega
    · obtain ⟨e, -⟩ := mem_iUnion.1 hx
      have := e.pos
      omega
  omega

end GraphClasper

end Atlas

end Clasper
