/-
The small colourings of a lollipop tree against the coloured trees of its bracketing.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombLevel
import Canon.Bridge.Proofs.GilmerMasbaum.TreeBasis
import Canon.Bridge.Proofs.GilmerMasbaum.TreeShape
import Canon.Lemmas.WRT.LollipopShape
import Mathlib.Data.List.GetD

/-!
# Small colourings and coloured trees

The colourings that a graph-like element uses satisfy at every vertex the conditions under which
a coloured skein exists and is unique, so the element exists and is unique.  At `p = 2 m + 1` the
small colourings of a lollipop tree of genus at least two are the pairs of loops below `m`, in the
order of the leaves of the two trees of an edge, and of colourings of their bracketing at level
`2 m - 1` with root `0` that are admissible at the loops; the sticks are the colours of the leaves.

## Main results

* `WRT.existsUnique_isGraphLikeElement`: the clause of existence and uniqueness;
* `Canon.LollipopIncidence.exists_treeColourings`: the equivalence;
* `WRT.exists_treeColourings_one`: the same for a single loop;
* `WRT.halfStickColouring_mem`: halving the loops to their sticks gives a small colouring.
-/

noncomputable section

open scoped Manifold ContDiff
open Finset
open Canon.TL (truncatedCG)

namespace Canon

/-- Loops below `m` and a colouring of the bracketing with root `0`, admissible at the loops. -/
abbrev BHMVPlanar.TreeColouring (τ : Bracketing) (m g : ℕ) : Type :=
  {x : (Fin g → Fin m) × ColourTree // x.2 ∈ τ.colourings (2 * m - 1) x.2.leafColour 0 ∧
    ∀ t < g, truncatedCG (2 * m - 1) (BHMVPlanar.loopsExt x.1 t) (BHMVPlanar.loopsExt x.1 t)
      (x.2.leafColour t) = 1}

end Canon

namespace WRT

open Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : _root_.Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- The colours at the vertex are each at most the sum of the others and their sum is even. -/
def IsVertexColour (G : _root_.Skein.StripGraph F nV nE) (colour : Fin nE → ℕ) (v : Fin nV) :
    Prop :=
  (∀ h ∈ G.halfEdges v, 2 * colour h.1 ≤ ∑ k ∈ G.halfEdges v, colour k.1) ∧
    Even (∑ k ∈ G.halfEdges v, colour k.1)

/-- Three different members of a set of three are all of it. -/
theorem eq_of_three {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.card = 3) {a b c : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    S = {a, b, c} := by
  refine (eq_of_subset_of_card_le ?_ ?_).symm
  · simp [insert_subset_iff, ha, hb, hc]
  · rw [hS, card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hbc]

variable (hG : IsClosedLollipopShape G loop)
include hG

/-- Both ends of a loop are at one vertex. -/
theorem ends_loop_eq (i : Fin g) (b : Bool) : G.ends (loop i) b = G.ends (loop i) false := by
  cases b
  · rfl
  · exact ((hG.2.1 _).2 ⟨i, rfl⟩).symm

/-- The ends of a loop are half-edges at its vertex. -/
theorem mem_halfEdges_loop (i : Fin g) (b : Bool) :
    (loop i, b) ∈ G.halfEdges (G.ends (loop i) false) :=
  mem_filter.2 ⟨mem_univ _, ends_loop_eq hG i b⟩

/-- The other edges at the vertex of a loop are not loops. -/
theorem notMem_range_of_ne {i : Fin g} {h : Fin nE × Bool}
    (hv : h ∈ G.halfEdges (G.ends (loop i) false)) (hne : h.1 ≠ loop i) :
    h.1 ∉ Set.range loop := by
  rintro ⟨j, hj⟩
  rcases hG.2.2 with ⟨rfl, -, -⟩ | ⟨-, h3⟩
  · exact hne (by rw [← hj, Subsingleton.elim j i])
  · classical
    have hji : j ≠ i := fun e => hne (by rw [← hj, e])
    have hjv : G.ends (loop j) false = G.ends (loop i) false := by
      rw [← ends_loop_eq hG j h.2, hj]
      exact (mem_filter.1 hv).2
    have hsub : ({(loop j, false), (loop j, true), (loop i, false), (loop i, true)} :
        Finset (Fin nE × Bool)) ⊆ G.halfEdges (G.ends (loop i) false) := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_halfEdges_loop hG, and_true]
      exact ⟨hjv ▸ mem_halfEdges_loop hG j false, hjv ▸ mem_halfEdges_loop hG j true⟩
    have := card_le_card hsub
    rw [h3, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton] at this
    · omega
    all_goals simp [hG.1.eq_iff, hji]

/-- The colours at the vertex of a loop add up to twice the loop and the stick. -/
theorem sum_halfEdges_loop (colour : Fin nE → ℕ) (i : Fin g) :
    ∑ h ∈ G.halfEdges (G.ends (loop i) false), colour h.1 =
      2 * colour (loop i) + stickColour G loop colour i := by
  classical
  have h2 : (G.halfEdges (G.ends (loop i) false)).filter (fun h => h.1 = loop i) =
      {(loop i, false), (loop i, true)} := by
    ext ⟨e, b⟩
    simp only [mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, rfl⟩
      cases b <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨mem_halfEdges_loop hG i _, rfl⟩
  rw [← sum_filter_add_sum_filter_not (G.halfEdges (G.ends (loop i) false))
    (fun h => h.1 = loop i), h2, sum_pair (by simp), two_mul]
  rfl

/-- A stick is the sum over edges that are not loops. -/
theorem stickColour_congr {σ σ' : Fin nE → ℕ} (h : ∀ e ∉ Set.range loop, σ e = σ' e)
    (i : Fin g) : stickColour G loop σ i = stickColour G loop σ' i :=
  sum_congr rfl fun _ hk => h _ (notMem_range_of_ne hG (mem_filter.1 hk).1 (mem_filter.1 hk).2)

omit hG in
/-- Halving changes only the loops. -/
theorem halfStickColouring_of_notMem (σ : Fin nE → ℕ) {e : Fin nE} (he : e ∉ Set.range loop) :
    halfStickColouring G loop σ e = σ e := by
  rw [halfStickColouring]
  exact dif_neg fun ⟨i, hi⟩ => he ⟨i, hi⟩

/-- A halved loop has half the colour of its stick. -/
theorem halfStickColouring_loop (σ : Fin nE → ℕ) (i : Fin g) :
    halfStickColouring G loop σ (loop i) = stickColour G loop σ i / 2 := by
  classical
  rw [halfStickColouring, dif_pos ⟨i, rfl⟩]
  have h : ∃ j, loop j = loop i := ⟨i, rfl⟩
  rw [hG.1 h.choose_spec]

/-- Halving keeps the sticks. -/
theorem stickColour_halfStickColouring (σ : Fin nE → ℕ) (i : Fin g) :
    stickColour G loop (halfStickColouring G loop σ) i = stickColour G loop σ i :=
  stickColour_congr hG (fun _ he => halfStickColouring_of_notMem σ he) i

/-- A vertex that no loop is at has three edges. -/
theorem card_halfEdges_of_ne {v : Fin nV} (hv : ∀ i, v ≠ G.ends (loop i) false) :
    (G.halfEdges v).card = 3 := by
  rcases hG.2.2 with ⟨rfl, rfl, -⟩ | ⟨-, h3⟩
  · exact absurd (Subsingleton.elim v _) (hv 0)
  · exact h3 v

/-- The edges at a vertex without a loop are not loops. -/
theorem notMem_range_of_vertex {v : Fin nV} (hv : ∀ i, v ≠ G.ends (loop i) false)
    {h : Fin nE × Bool} (hh : h ∈ G.halfEdges v) : h.1 ∉ Set.range loop := fun ⟨i, hi⟩ =>
  hv i (by rw [← (mem_filter.1 hh).2, ← hi, ends_loop_eq hG])

/-- At the vertex of a loop the conditions say that the stick is even and at most twice the
loop. -/
theorem isVertexColour_loop {colour : Fin nE → ℕ} {i : Fin g}
    (he : Even (stickColour G loop colour i))
    (hle : stickColour G loop colour i ≤ 2 * colour (loop i)) :
    IsVertexColour G colour (G.ends (loop i) false) := by
  refine ⟨fun h hh => ?_, ?_⟩
  · rw [sum_halfEdges_loop hG]
    by_cases e : h.1 = loop i
    · rw [e]
      omega
    · have : colour h.1 ≤ stickColour G loop colour i :=
        single_le_sum (f := fun k : Fin nE × Bool => colour k.1) (fun _ _ => Nat.zero_le _)
          (mem_filter.2 ⟨hh, e⟩)
      omega
  · rw [sum_halfEdges_loop hG]
    exact Even.add (even_two_mul _) he

/-- One loop coloured `1` satisfies the conditions at every vertex. -/
theorem isVertexColour_single (i : Fin g) (v : Fin nV) :
    IsVertexColour G (Pi.single (loop i) 1) v := by
  classical
  by_cases hv : ∃ j, v = G.ends (loop j) false
  · obtain ⟨j, rfl⟩ := hv
    have h0 : stickColour G loop (Pi.single (loop i) 1) j = 0 := sum_eq_zero fun h hh =>
      Pi.single_eq_of_ne (fun e : h.1 = loop i =>
        notMem_range_of_ne hG (mem_filter.1 hh).1 (mem_filter.1 hh).2 ⟨i, e.symm⟩) 1
    exact isVertexColour_loop hG (by simp [h0]) (by simp [h0])
  · push Not at hv
    have hz : ∀ h ∈ G.halfEdges v, (Pi.single (loop i) 1 : Fin nE → ℕ) h.1 = 0 := fun h hh =>
      Pi.single_eq_of_ne (fun e : h.1 = loop i => notMem_range_of_vertex hG hv hh ⟨i, e.symm⟩) 1
    exact ⟨fun h hh => by simp [hz h hh], by rw [sum_eq_zero hz]; exact Even.zero⟩

variable {p : ℕ}

/-- The colouring with the halved sticks on the loops satisfies the conditions at every vertex. -/
theorem isVertexColour_halfStickColouring {σ : Fin nE → ℕ}
    (hσ : σ ∈ lollipopColourings G loop p) (v : Fin nV) :
    IsVertexColour G (halfStickColouring G loop σ) v := by
  classical
  by_cases hv : ∃ j, v = G.ends (loop j) false
  · obtain ⟨j, rfl⟩ := hv
    obtain ⟨c, hc, -, -⟩ := hσ.1 j
    refine isVertexColour_loop hG ?_ ?_
    · rw [stickColour_halfStickColouring hG, hc]
      exact even_two_mul c
    · rw [stickColour_halfStickColouring hG, halfStickColouring_loop hG, hc]
      omega
  · push Not at hv
    have h3 := card_halfEdges_of_ne hG hv
    obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := card_eq_three.1 h3
    obtain ⟨-, -, -, t1, t2, t3, he, -⟩ :=
      hσ.2.2 v h3 a (by simp [hS]) b (by simp [hS]) c (by simp [hS]) hab hbc hac.symm
    have heq : ∀ h ∈ G.halfEdges v, halfStickColouring G loop σ h.1 = σ h.1 := fun h hh =>
      halfStickColouring_of_notMem σ (notMem_range_of_vertex hG hv hh)
    have hsum : ∑ k ∈ G.halfEdges v, halfStickColouring G loop σ k.1 =
        σ a.1 + σ b.1 + σ c.1 := by
      rw [sum_congr rfl heq, hS, sum_insert (by simp [hab, hac]), sum_pair hbc, add_assoc]
    refine ⟨fun h hh => ?_, ?_⟩
    · rw [hsum, heq h hh]
      rw [hS, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> omega
    · rw [hsum]
      exact he

include hG in
/-- A closed lollipop shape has no univalent vertex. -/
theorem card_halfEdges_ne_one (v : Fin nV) : (G.halfEdges v).card ≠ 1 := by
  rcases hG.2.2 with ⟨rfl, rfl, rfl⟩ | ⟨-, h3⟩
  · intro hv
    have hu : G.halfEdges v = Finset.univ := Finset.filter_true_of_mem fun _ _ =>
      Subsingleton.elim _ _
    rw [hu] at hv
    simp at hv
  · have := h3 v
    omega

/-- Halving the loops to their sticks keeps a colouring small. -/
theorem halfStickColouring_mem {σ : Fin nE → ℕ} (hσ : σ ∈ lollipopColourings G loop p) :
    halfStickColouring G loop σ ∈ lollipopColourings G loop p := by
  classical
  refine ⟨fun i => ?_, fun v hv => absurd hv (card_halfEdges_ne_one hG v),
    fun v h3 a ha b hb c hc hab hbc hca => ?_⟩
  · obtain ⟨c, hc, hc1, hc2⟩ := hσ.1 i
    refine ⟨c, by rw [stickColour_halfStickColouring hG, hc], ?_⟩
    rw [halfStickColouring_loop hG, hc]
    omega
  · obtain ⟨i1, i2, i3, -, -, -, -, i8⟩ := hσ.2.2 v h3 a ha b hb c hc hab hbc hca
    obtain ⟨hle, hev⟩ := isVertexColour_halfStickColouring hG hσ v
    have hS := eq_of_three h3 ha hb hc hab hbc hca
    have hsum : ∀ f : Fin nE → ℕ, ∑ k ∈ G.halfEdges v, f k.1 = f a.1 + f b.1 + f c.1 := fun f => by
      rw [hS, sum_insert (by simp [hab, hca.symm]), sum_pair hbc, add_assoc]
    have hle' : ∀ e : Fin nE, halfStickColouring G loop σ e ≤ σ e := fun e => by
      by_cases he : e ∈ Set.range loop
      · obtain ⟨i, rfl⟩ := he
        obtain ⟨d, hd, hd1, -⟩ := hσ.1 i
        rw [halfStickColouring_loop hG, hd]
        omega
      · rw [halfStickColouring_of_notMem σ he]
    have := hle a ha; have := hle b hb; have := hle c hc
    have := hle' a.1; have := hle' b.1; have := hle' c.1
    rw [hsum] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hev, by omega⟩

/-- **Existence and uniqueness of graph-like elements**, given existence and uniqueness of the
skeins of coloured graphs. -/
theorem existsUnique_isGraphLikeElement [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ)
    (hU : ∀ colour, (∀ v, IsVertexColour G colour v) →
      ∃! x, G.IsColouredSkein o A colour x)
    (hT : IsLollipopTree G loop) {σ : Fin nE → ℕ} (hσ : σ ∈ lollipopColourings G loop p) :
    ∃! x, IsGraphLikeElement G loop o A σ x := by
  choose z hz hz' using fun i => hU _ (isVertexColour_single hG i)
  obtain ⟨y, hy, hy'⟩ := hU _ (isVertexColour_halfStickColouring hG hσ)
  refine ⟨_, ⟨hT, z, y, hz, hy, rfl⟩, ?_⟩
  rintro _ ⟨-, z₁, y₁, hz₁, hy₁, rfl⟩
  obtain rfl : z₁ = z := funext fun i => hz' i _ (hz₁ i)
  obtain rfl : y₁ = y := hy' _ hy₁
  rfl

/-- The incidences of a lollipop tree of genus at least two whose other edges are a tree. -/
theorem lollipopIncidence (hg : 2 ≤ g) {slot : Fin nE → Bool → Fin 3}
    (hslot : ∀ h h' : Fin nE × Bool, G.ends h.1 h.2 = G.ends h'.1 h'.2 →
      slot h.1 h.2 = slot h'.1 h'.2 → h = h')
    (hcon : ∀ v w, Relation.ReflTransGen (fun a b => ∃ e ∉ Set.range loop,
      (G.ends e false = a ∧ G.ends e true = b) ∨ G.ends e false = b ∧ G.ends e true = a) v w)
    (hcard : Nat.card {e // e ∉ Set.range loop} + 1 = nV) :
    LollipopIncidence G.ends loop slot where
  loop_injective := hG.1
  ends_eq_iff := hG.2.1
  card_ends v := (hG.2.2.resolve_left fun h => by omega).2 v
  slot_injective := hslot
  connected v w := Relation.ReflTransGen.mono (fun a b ⟨e, he, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e, he, false, h1, h2⟩
    · exact ⟨e, he, true, h2, h1⟩) _ _ (hcon v w)
  card_edges := hcard

end WRT

namespace Canon

namespace EdgeTree

variable {nE g : ℕ}

/-- Two colourings agree on a tree when they agree on its edges. -/
theorem colour_eq_colour : ∀ {T : EdgeTree nE g} {σ σ' : Fin nE → ℕ},
    T.colour σ = T.colour σ' ↔ ∀ e ∈ T.edges, σ e = σ' e
  | .leaf h i, σ, σ' => by simp [colour, edges]
  | .node h l r, σ, σ' => by
    simp only [colour, ColourTree.node.injEq, edges, List.forall_mem_cons, List.forall_mem_append,
      colour_eq_colour (T := l), colour_eq_colour (T := r)]

/-- A tree without repeated edges takes every colouring of its bracketing, with any colours on
the other edges. -/
theorem exists_colour_eq : ∀ {T : EdgeTree nE g}, T.edges.Nodup → ∀ {C : ColourTree},
    C.shape = T.shape → ∀ f : Fin nE → ℕ,
      ∃ σ, T.colour σ = C ∧ ∀ e ∉ T.edges, σ e = f e
  | .leaf h i, _, .leaf c, _, f => by
    classical
    exact ⟨Function.update f h.1 c, by simp [colour],
      fun e he => Function.update_of_ne (by simpa [edges] using he) _ _⟩
  | .leaf h i, _, .node _ _ _, e, _ => by simp [ColourTree.shape, shape] at e
  | .node _ _ _, _, .leaf _, e, _ => by simp [ColourTree.shape, shape] at e
  | .node h l r, hnd, .node c CL CR, hs, f => by
    classical
    simp only [ColourTree.shape, shape, Bracketing.node.injEq] at hs
    simp only [edges, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
    obtain ⟨⟨hhl, hhr⟩, hl, hr, hd⟩ := hnd
    obtain ⟨σl, hσl, hσl'⟩ := exists_colour_eq hl hs.1 f
    obtain ⟨σr, hσr, hσr'⟩ := exists_colour_eq hr hs.2 σl
    refine ⟨Function.update σr h.1 c, ?_, fun e he => ?_⟩
    · simp only [colour, Function.update_self, ColourTree.node.injEq, true_and]
      refine ⟨hσl ▸ colour_eq_colour.2 fun e he => ?_, hσr ▸ colour_eq_colour.2 fun e he => ?_⟩
      · have hne : e ≠ h.1 := fun e' => hhl (by rw [← e']; exact he)
        rw [Function.update_of_ne hne, hσr' e fun he' => hd e he e he' rfl]
      · have hne : e ≠ h.1 := fun e' => hhr (by rw [← e']; exact he)
        rw [Function.update_of_ne hne]
    · simp only [edges, List.mem_cons, List.mem_append, not_or] at he
      rw [Function.update_of_ne he.1, hσr' e he.2.2, hσl' e he.2.1]

end EdgeTree

namespace LollipopIncidence

open _root_.WRT

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g m p : ℕ} {G : _root_.Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {slot : Fin nE → Bool → Fin 3} (hG : IsClosedLollipopShape G loop)
  (hI : LollipopIncidence G.ends loop slot)
include hI

/-- The stick at a leaf is the edge of the leaf. -/
theorem stickColour_leaf {h : Fin nE × Bool} {i : Fin g}
    (hT : (EdgeTree.leaf h i).Hangs G.ends loop slot) (σ : Fin nE → ℕ) :
    stickColour G loop σ i = σ h.1 := by
  classical
  rw [stickColour]
  refine (sum_eq_single_of_mem h (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hT.2⟩,
    fun e => hT.1 ⟨i, e.symm⟩⟩) fun k hk hne => ?_).trans rfl
  exact absurd (hI.eq_or_loop hT.1 hT.2 ((mem_filter.1 (mem_filter.1 hk).1).2.trans hT.2.symm))
    (by simpa [hne] using (mem_filter.1 hk).2)

/-- The colours of the leaves are the sticks of their loops. -/
theorem leafColour_colour (σ : Fin nE → ℕ) : ∀ {T : EdgeTree nE g}, T.Hangs G.ends loop slot →
    ∀ t, (T.colour σ).leafColour t = (T.leaves.map (stickColour G loop σ)).getD t 0
  | .leaf h i, hT, t => by
    rw [EdgeTree.colour, ColourTree.leafColour, EdgeTree.leaves, ← hI.stickColour_leaf hT σ]
    cases t <;> simp
  | .node h l r, hT, t => by
    rw [EdgeTree.colour, ColourTree.leafColour, EdgeTree.shape_colour, EdgeTree.size_shape,
      EdgeTree.leaves, List.map_append, leafColour_colour σ hT.2.1,
      leafColour_colour σ hT.2.2.1]
    split_ifs with ht
    · rw [List.getD_append _ _ _ _ (by simpa using ht)]
    · rw [List.getD_append_right _ _ _ _ (by simpa using ht), List.length_map]

/-- The colours of a vertex with two children add up. -/
theorem sum_halfEdges_node {h : Fin nE × Bool} {l r : EdgeTree nE g}
    (hT : (EdgeTree.node h l r).Hangs G.ends loop slot) (σ : Fin nE → ℕ) :
    ∑ k ∈ G.halfEdges (G.ends h.1 h.2), σ k.1 = σ h.1 + σ l.label.1 + σ r.label.1 := by
  classical
  obtain ⟨n1, n2, n3⟩ := hI.node_ne hT
  obtain ⟨-, -, -, hlv, hrv, -, -⟩ := id hT
  have hab : h ≠ (l.label.1, !l.label.2) := fun e => n1 (Prod.ext_iff.1 e).1
  have hbc : (l.label.1, !l.label.2) ≠ (r.label.1, !r.label.2) := fun e =>
    n3 (Prod.ext_iff.1 e).1
  have hca : (r.label.1, !r.label.2) ≠ h := fun e => n2 (Prod.ext_iff.1 e).1.symm
  rw [eq_of_three (S := G.halfEdges (G.ends h.1 h.2)) (hI.card_ends _)
      (a := h) (b := (l.label.1, !l.label.2)) (c := (r.label.1, !r.label.2))
      (mem_filter.2 ⟨mem_univ _, rfl⟩) (mem_filter.2 ⟨mem_univ _, hlv⟩)
      (mem_filter.2 ⟨mem_univ _, hrv⟩) hab hbc hca,
    sum_insert (by simp [hab, hca.symm]), sum_pair hbc, add_assoc]

/-- A small colouring colours a hanging tree admissibly. -/
theorem isAdmissible_colour (hp : p = 2 * m + 1) {σ : Fin nE → ℕ}
    (hσ : σ ∈ lollipopColourings G loop p) : ∀ {T : EdgeTree nE g}, T.Hangs G.ends loop slot →
    (T.colour σ).IsAdmissible (2 * m - 1)
  | .leaf h i, hT => by
    obtain ⟨c, hc, hc1, hc2⟩ := hσ.1 i
    rw [EdgeTree.colour, ColourTree.IsAdmissible, ← hI.stickColour_leaf hT σ]
    omega
  | .node h l r, hT => by
    refine ⟨?_, isAdmissible_colour hp hσ hT.2.1, isAdmissible_colour hp hσ hT.2.2.1⟩
    obtain ⟨n1, n2, n3⟩ := hI.node_ne hT
    obtain ⟨-, -, -, hlv, hrv, -, -⟩ := id hT
    obtain ⟨i1, i2, i3, i4, i5, i6, he, i8⟩ := hσ.2.2 _ (hI.card_ends _)
      (l.label.1, !l.label.2) (mem_filter.2 ⟨mem_univ _, hlv⟩)
      (r.label.1, !r.label.2) (mem_filter.2 ⟨mem_univ _, hrv⟩) h (mem_filter.2 ⟨mem_univ _, rfl⟩)
      (fun e => n3 (Prod.ext_iff.1 e).1) (fun e => n2 (Prod.ext_iff.1 e).1.symm)
      (fun e => n1 (Prod.ext_iff.1 e).1)
    rw [EdgeTree.root_colour, EdgeTree.root_colour, TL.truncatedCG_eq_one_iff]
    rw [Nat.even_iff] at he
    dsimp only at i1 i2 i3 i4 i5 i6 he i8
    omega

/-- An admissibly coloured hanging tree gives the conditions at its vertices. -/
theorem vertex_of_admissible (σ : Fin nE → ℕ) {k : ℕ} : ∀ {T : EdgeTree nE g},
    T.Hangs G.ends loop slot → (T.colour σ).IsAdmissible k → ∀ {x : Fin nV},
    EdgeTree.Side G.ends loop T.label x → (∀ i, x ≠ G.ends (loop i) false) →
      IsVertexColour G σ x ∧ ∑ h ∈ G.halfEdges x, σ h.1 ≤ 2 * k
  | .leaf h i, hT, _, x, hx, hne => absurd ((hI.side_leaf hT hx).trans hT.2) (hne i)
  | .node h l r, hT, ⟨hv, hl, hr⟩, x, hx, hne => by
    rcases hI.side_node hT hx with rfl | hxl | hxr
    · rw [EdgeTree.root_colour, EdgeTree.root_colour, TL.truncatedCG_eq_one_iff] at hv
      rw [IsVertexColour, hI.sum_halfEdges_node hT, Nat.even_iff]
      refine ⟨⟨fun k hk => ?_, by omega⟩, by omega⟩
      rcases hI.eq_of_node hT (mem_filter.1 hk).2 with rfl | rfl | rfl <;>
        (try dsimp only) <;> omega
    · exact vertex_of_admissible σ hT.2.1 hl hxl hne
    · exact vertex_of_admissible σ hT.2.2.1 hr hxr hne

/-- The loops in the order of the leaves of the two trees of an edge. -/
theorem exists_leafOrder {L R : EdgeTree nE g} (hL : L.Hangs G.ends loop slot)
    (hR : R.Hangs G.ends loop slot) (hLR : R.label = (L.label.1, !L.label.2)) :
    ∃ π : Fin g ≃ Fin g, L.leaves ++ R.leaves = List.ofFn π ∧
      (Bracketing.node L.shape R.shape).size = g := by
  classical
  have hnd := hI.leaves_nodup hL hR hLR
  have hall := hI.mem_leaves hL hR hLR
  have hlen : (L.leaves ++ R.leaves).length = g := by
    rw [← List.toFinset_card_of_nodup hnd, eq_univ_of_forall fun i => List.mem_toFinset.2 (hall i),
      card_univ, Fintype.card_fin]
  refine ⟨(finCongr hlen.symm).trans (hnd.getEquivOfForallMemList _ hall), ?_, ?_⟩
  · refine List.ext_getElem (by simp [hlen]) fun t h1 h2 => ?_
    simp [List.Nodup.getEquivOfForallMemList]
  · rwa [Bracketing.size, EdgeTree.size_shape, EdgeTree.size_shape, ← List.length_append]

include hG in
/-- **Small colourings are coloured trees.**  Loop `t` of a coloured tree is the loop at the leaf
`t` of the two trees of an edge, the tree joins their colours by a root of colour `0`, and its
leaves are the sticks. -/
theorem exists_treeColourings (hm : 1 ≤ m) (hp : p = 2 * m + 1) {L R : EdgeTree nE g}
    (hL : L.Hangs G.ends loop slot) (hR : R.Hangs G.ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) {π : Fin g ≃ Fin g}
    (hπ : L.leaves ++ R.leaves = List.ofFn π) :
    ∃ E : lollipopColourings G loop p ≃
        BHMVPlanar.TreeColouring (Bracketing.node L.shape R.shape) m g,
      ∀ σ : lollipopColourings G loop p,
        (∀ t : Fin g, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t))) ∧
        (E σ).1.2 = .node 0 (L.colour σ.1) (R.colour σ.1) ∧
        ∀ t : Fin g, (E σ).1.2.leafColour t = stickColour G loop σ.1 (π t) := by
  classical
  have hleaf : ∀ (σ : Fin nE → ℕ) (t : Fin g),
      (ColourTree.node 0 (L.colour σ) (R.colour σ)).leafColour t =
        stickColour G loop σ (π t) := fun σ t => by
    have h0 : (ColourTree.node 0 (L.colour σ) (R.colour σ)).leafColour t =
        ((L.leaves ++ R.leaves).map (stickColour G loop σ)).getD t 0 := by
      rw [ColourTree.leafColour, EdgeTree.shape_colour, EdgeTree.size_shape,
        hI.leafColour_colour σ hL, hI.leafColour_colour σ hR, List.map_append]
      split_ifs with ht
      · rw [List.getD_append _ _ _ _ (by simpa using ht)]
      · rw [List.getD_append_right _ _ _ _ (by simpa using ht), List.length_map]
    rw [h0, hπ, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_ofFn]
  have hroot : R.label.1 = L.label.1 := by rw [hLR]
  have hfwd : ∀ σ : lollipopColourings G loop p,
      ∃ x : BHMVPlanar.TreeColouring (Bracketing.node L.shape R.shape) m g,
        (∀ t : Fin g, (x.1.1 t : ℕ) = σ.1 (loop (π t))) ∧
        x.1.2 = .node 0 (L.colour σ.1) (R.colour σ.1) ∧
        ∀ t : Fin g, x.1.2.leafColour t = stickColour G loop σ.1 (π t) := fun σ => by
    have ha : ∀ t, σ.1 (loop (π t)) < m := fun t => by
      obtain ⟨c, -, hc1, hc2⟩ := σ.2.1 (π t)
      omega
    refine ⟨⟨(fun t => ⟨_, ha t⟩, .node 0 (L.colour σ.1) (R.colour σ.1)), ?_, ?_⟩,
      fun t => rfl, rfl, hleaf σ.1⟩
    · have hL' := hI.isAdmissible_colour hp σ.2 hL
      have hle := hL'.root_le
      rw [Bracketing.mem_colourings]
      refine ⟨?_, rfl, ⟨?_, hL', hI.isAdmissible_colour hp σ.2 hR⟩, fun _ _ => rfl⟩
      · simp [ColourTree.shape, EdgeTree.shape_colour]
      · rw [EdgeTree.root_colour] at hle
        rw [EdgeTree.root_colour, EdgeTree.root_colour, hroot, TL.truncatedCG_eq_one_iff]
        omega
    · intro t ht
      obtain ⟨c, hc, hc1, hc2⟩ := σ.2.1 (π ⟨t, ht⟩)
      have hl := hleaf σ.1 ⟨t, ht⟩
      simp only at hl ⊢
      rw [BHMVPlanar.loopsExt, dif_pos ht, TL.truncatedCG_eq_one_iff, hl, hc]
      simp only
      omega
  choose f hf1 hf2 hf3 using hfwd
  have hinj : Function.Injective f := fun σ σ' e => by
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ Set.range loop
    · obtain ⟨i, rfl⟩ := hx
      have h1 := hf1 σ (π.symm i)
      have h2 := hf1 σ' (π.symm i)
      rw [π.apply_symm_apply] at h1 h2
      rw [← h1, ← h2, e]
    · have := (hf2 σ).symm.trans ((congrArg (fun y => y.1.2) e).trans (hf2 σ'))
      simp only [ColourTree.node.injEq, true_and, EdgeTree.colour_eq_colour] at this
      exact (hI.mem_edges_or hL hR hLR hx).elim (this.1 x) (this.2 x)
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨⟨a, T⟩, hT, hs⟩ := y
    obtain ⟨hsh, h0, hadm, -⟩ := Bracketing.mem_colourings.1 hT
    match T, hsh, h0, hadm with
    | .node c CL CR, hsh, h0, ⟨hv, hCL, hCR⟩ =>
      simp only [ColourTree.root] at h0
      subst h0
      simp only [ColourTree.shape, Bracketing.node.injEq] at hsh
      obtain ⟨σL, hσL, -⟩ := EdgeTree.exists_colour_eq (hI.nodup hL).1 hsh.1 0
      obtain ⟨σR, hσR, hσR'⟩ := EdgeTree.exists_colour_eq (hI.nodup hR).1 hsh.2 σL
      rw [TL.truncatedCG_eq_one_iff, ← hσL, ← hσR, EdgeTree.root_colour,
        EdgeTree.root_colour,
        hroot] at hv
      let σ : Fin nE → ℕ := fun x =>
        if h : x ∈ Set.range loop then (a (π.symm h.choose) : ℕ) else σR x
      have hσn : ∀ x ∉ Set.range loop, σ x = σR x := fun x hx => dif_neg hx
      have hσl : ∀ i, σ (loop i) = a (π.symm i) := fun i => by
        simp only [σ]
        rw [dif_pos ⟨i, rfl⟩]
        have h : ∃ j, loop j = loop i := ⟨i, rfl⟩
        rw [hG.1 h.choose_spec]
      have hnL : ∀ x ∈ L.edges, x ∉ Set.range loop ∧ σR x = σL x := fun x hx => by
        refine ⟨?_, ?_⟩
        · exact LollipopIncidence.notMem_of_mem_edges hL hx
        · by_cases hxR : x ∈ R.edges
          · obtain rfl := hI.eq_of_mem_edges hL hR hLR hx hxR
            omega
          · exact hσR' x hxR
      have hCL' : L.colour σ = CL := by
        rw [← hσL]
        exact EdgeTree.colour_eq_colour.2 fun x hx => (hσn x (hnL x hx).1).trans (hnL x hx).2
      have hCR' : R.colour σ = CR := by
        rw [← hσR]
        exact EdgeTree.colour_eq_colour.2 fun x hx =>
          hσn x (LollipopIncidence.notMem_of_mem_edges hR hx)
      have hst : ∀ i, (ColourTree.node 0 CL CR).leafColour (π.symm i) =
          stickColour G loop σ i := fun i => by
        rw [← hCL', ← hCR', hleaf, π.apply_symm_apply]
      have hstick : ∀ i, Even (stickColour G loop σ i) ∧
          stickColour G loop σ i ≤ 2 * σ (loop i) ∧ σ (loop i) < m := fun i => by
        have := hs _ (π.symm i).isLt
        rw [BHMVPlanar.loopsExt, dif_pos (π.symm i).isLt,
          TL.truncatedCG_eq_one_iff] at this
        simp only [hst, Fin.eta] at this
        rw [hσl, Nat.even_iff]
        have := (a (π.symm i)).isLt
        omega
      have hmem : σ ∈ lollipopColourings G loop p := by
        refine ⟨fun i => ?_, fun v hv => absurd hv (card_halfEdges_ne_one hG v),
          fun v h3 u hu w hw z hz huw hwz hzu => ?_⟩
        · obtain ⟨he, hle, hlt⟩ := hstick i
          obtain ⟨d, hd⟩ := he
          exact ⟨d, by omega, by omega, by omega⟩
        · have hvc : IsVertexColour G σ v ∧
              ∑ h ∈ G.halfEdges v, σ h.1 ≤ 2 * (2 * m - 1) := by
            by_cases hv' : ∃ i, v = G.ends (loop i) false
            · obtain ⟨i, rfl⟩ := hv'
              obtain ⟨he, hle, hlt⟩ := hstick i
              refine ⟨isVertexColour_loop hG he hle, ?_⟩
              rw [sum_halfEdges_loop hG]
              omega
            · push Not at hv'
              rcases hI.side_or hL.label_notMem L.label.2 v with hx | hx
              · exact hI.vertex_of_admissible σ hL (hCL' ▸ hCL) hx hv'
              · exact hI.vertex_of_admissible σ hR (hCR' ▸ hCR) (hLR ▸ hx) hv'
          obtain ⟨⟨hle, hev⟩, hbd⟩ := hvc
          have h1 := hle u hu
          have h2 := hle w hw
          have h3' := hle z hz
          rw [eq_of_three h3 hu hw hz huw hwz hzu, sum_insert (by simp [huw, hzu.symm]),
            sum_pair hwz] at h1 h2 h3' hev hbd
          rw [Nat.even_iff] at hev
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Nat.even_iff.2 ?_, ?_⟩ <;> omega
      refine ⟨⟨σ, hmem⟩, Subtype.ext (Prod.ext (funext fun t => Fin.ext ?_) ?_)⟩
      · rw [hf1]
        exact (hσl (π t)).trans (by rw [π.symm_apply_apply])
      · rw [hf2, hCL', hCR']
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun σ => ⟨hf1 σ, hf2 σ, hf3 σ⟩⟩

omit hI in
/-- Halving the loops changes no hanging tree. -/
theorem colour_halfStickColouring (σ : Fin nE → ℕ) {T : EdgeTree nE g}
    (hT : T.Hangs G.ends loop slot) : T.colour (halfStickColouring G loop σ) = T.colour σ :=
  EdgeTree.colour_eq_colour.2 fun _ he =>
    halfStickColouring_of_notMem σ (LollipopIncidence.notMem_of_mem_edges hT he)

end LollipopIncidence

open _root_.WRT in
/-- **The exponent.**  A comb with the loops and the sticks of a colouring, in the order of the
leaves, has the exponent of its graph-like element. -/
theorem BHMVPlanar.LollipopPath.exponent_eq_of_order {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE g k m : ℕ}
    {G : _root_.Skein.StripGraph F nV nE} {loop : Fin g → Fin nE} (σ : Fin nE → ℕ)
    (π : Fin g ≃ Fin g) (x : LollipopPath k m g)
    (ha : ∀ t : Fin g, (x.1.1 t : ℕ) = σ (loop (π t)))
    (hs : ∀ t : Fin g, x.sticks t = stickColour G loop σ (π t)) :
    x.exponent = ∑ i, (σ (loop i) - stickColour G loop σ i / 2) +
      (∑ i, stickColour G loop σ i / 2) / 2 := by
  have hs' : ∀ t : Fin g, (x.1.2.1 t : ℕ) = stickColour G loop σ (π t) := fun t => by
    rw [← hs t, LollipopPath.sticks, dif_pos t.isLt]
  simp only [LollipopPath.exponent, LollipopPath.stickLevel, ha, hs']
  rw [Equiv.sum_comp π fun i => σ (loop i) - stickColour G loop σ i / 2,
    Equiv.sum_comp π fun i => stickColour G loop σ i / 2]

end Canon

namespace WRT

open Canon

/-- The small colourings of a single loop are the colours below `m` on a single leaf of colour
`0`. -/
theorem exists_treeColourings_one {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE m p : ℕ}
    {G : _root_.Skein.StripGraph F nV nE} {loop : Fin 1 → Fin nE} (hG : IsClosedLollipopShape G loop)
    (hp : p = 2 * m + 1) :
    ∃ E : lollipopColourings G loop p ≃ BHMVPlanar.TreeColouring .leaf m 1,
      ∀ σ : lollipopColourings G loop p,
        ((E σ).1.1 0 : ℕ) = σ.1 (loop 0) ∧ (E σ).1.2 = .leaf 0 ∧
        stickColour G loop σ.1 0 = 0 := by
  obtain ⟨-, -, rfl⟩ : 1 = 1 ∧ nV = 1 ∧ nE = 1 := by
    rcases hG.2.2 with h | ⟨h, -⟩
    · exact h
    · omega
  have hst : ∀ (σ : Fin 1 → ℕ) (i : Fin 1), stickColour G loop σ i = 0 := fun σ i =>
    sum_eq_zero fun h hh => absurd (Subsingleton.elim h.1 (loop i)) (mem_filter.1 hh).2
  have hlt : ∀ σ : lollipopColourings G loop p, σ.1 (loop 0) < m := fun σ => by
    obtain ⟨c, -, -, h⟩ := σ.2.1 0
    omega
  have hval : ∀ σ : lollipopColourings G loop p,
      ((fun _ => ⟨_, hlt σ⟩, .leaf 0) : (Fin 1 → Fin m) × ColourTree).2 ∈
        Bracketing.leaf.colourings (2 * m - 1) (ColourTree.leaf 0).leafColour 0 := fun σ => by
    simp [Bracketing.colourings, ColourTree.leafColour]
  refine ⟨{
    toFun := fun σ => ⟨(fun _ => ⟨_, hlt σ⟩, .leaf 0), hval σ, fun t ht => ?_⟩
    invFun := fun y => ⟨fun _ => y.1.1 0, fun i => ⟨0, hst _ i, Nat.zero_le _, ?_⟩,
      fun v hv => absurd hv (card_halfEdges_ne_one hG v), fun v h3 => ?_⟩
    left_inv := fun σ => Subtype.ext (funext fun e => by rw [Subsingleton.elim e (loop 0)])
    right_inv := fun y => ?_ }, fun σ => ⟨rfl, rfl, hst _ _⟩⟩
  · have := hlt σ
    rw [BHMVPlanar.loopsExt, dif_pos ht, TL.truncatedCG_eq_one_iff]
    simp only [ColourTree.leafColour, show t = 0 by omega, if_true]
    omega
  · have := (y.1.1 0).isLt
    simp only
    omega
  · have := card_le_univ (G.halfEdges v)
    simp [h3] at this
  · obtain ⟨⟨a, T⟩, hT, -⟩ := y
    obtain ⟨h1, h2, -, -⟩ := Bracketing.mem_colourings.1 hT
    refine Subtype.ext (Prod.ext (funext fun i => Fin.ext (by simp [Subsingleton.elim i 0])) ?_)
    cases T with
    | node => simp [ColourTree.shape] at h1
    | leaf c =>
      obtain rfl : c = 0 := h2
      rfl

end WRT

end
