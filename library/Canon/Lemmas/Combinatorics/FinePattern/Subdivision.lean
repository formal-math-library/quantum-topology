/-
Fine subdivisions of two-dimensional complexes: no empty square.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Image

/-!
# The fine subdivision of a two-dimensional complex

A two-dimensional complex is given by the set `K` of its edges and triangles, finite sets of two
and three vertices. The fine subdivision keeps the vertices, halves every edge and puts into
every triangle a small triangle with one vertex at each corner, joined to that corner and to the
middles of the two edges there. Its graph has no induced square and no four pairwise adjacent
vertices, and each of its triangles is one of the ten small triangles of a triangle of `K`. No
hypothesis on `K` is needed, so the construction is natural for all maps of complexes that are
injective on vertices, in particular for a group of automorphisms.

In dual terms this is a fine right-angled pattern of faces on a surface: three faces meet only at
a corner of the pattern and no four faces form a circuit.

## Main results

* `SimpleGraph.SquareFree`: no induced square.
* `FinePattern.fineGraph_cliqueFree_four`, `FinePattern.fineGraph_squareFree`.
* `FinePattern.isSmallTriangle_of_adj`: the triangles of the fine graph.
* `FinePattern.fineMap`: naturality.
-/

universe u v

/-- A graph has no induced square: every circuit of four edges on four vertices has a diagonal. -/
def SimpleGraph.SquareFree {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d →
    G.Adj a c ∨ G.Adj b d

namespace FinePattern

variable {V : Type u} {W : Type v}

/-- The possible vertices of the fine subdivision: a vertex, the middle of a pair, the inner
vertex of a triple at one of its members. -/
inductive Node (V : Type u) where
  /-- An old vertex. -/
  | old (a : V)
  /-- The middle of an edge. -/
  | mid (e : Finset V)
  /-- The inner vertex of a triangle at a corner. -/
  | inner (t : Finset V) (a : V)
  deriving DecidableEq

namespace Node

variable (K : Set (Finset V))

/-- The nodes that occur in the subdivision of `K`. -/
def IsValid : Node V → Prop
  | old _ => True
  | mid e => e ∈ K ∧ e.card = 2
  | inner t a => t ∈ K ∧ t.card = 3 ∧ a ∈ t

/-- Adjacency of nodes. -/
def Adjacent : Node V → Node V → Prop
  | old _, old _ => False
  | old a, mid e => a ∈ e
  | old a, inner _ b => a = b
  | mid e, old a => a ∈ e
  | mid _, mid _ => False
  | mid e, inner t a => e ⊆ t ∧ a ∈ e
  | inner _ b, old a => a = b
  | inner t a, mid e => e ⊆ t ∧ a ∈ e
  | inner t a, inner s b => t = s ∧ a ≠ b

theorem adjacent_comm {x y : Node V} : Adjacent x y → Adjacent y x := by
  cases x <;> cases y <;> simp only [Adjacent, imp_self]
  exact fun h => ⟨h.1.symm, h.2.symm⟩

/-- The node that a map of vertices sends a node to. -/
def map [DecidableEq W] (f : V → W) : Node V → Node W
  | old a => old (f a)
  | mid e => mid (e.image f)
  | inner t a => inner (t.image f) (f a)

end Node

/-- The vertices of the fine subdivision of `K`. -/
abbrev FineVertex (K : Set (Finset V)) : Type u :=
  {x : Node V // x.IsValid K}

/-- The graph of the fine subdivision of `K`. -/
def fineGraph (K : Set (Finset V)) : SimpleGraph (FineVertex K) where
  Adj x y := x.1.Adjacent y.1
  symm := ⟨fun _ _ h => Node.adjacent_comm h⟩
  loopless := ⟨fun x h => by
    rcases x with ⟨_ | _ | _, _⟩ <;> simp [Node.Adjacent] at h⟩

theorem fineGraph_adj {K : Set (Finset V)} {x y : FineVertex K} :
    (fineGraph K).Adj x y ↔ x.1.Adjacent y.1 := Iff.rfl

/-- The cliques of at most three vertices of a graph, as a complex to subdivide again. -/
def cliques (G : SimpleGraph V) : Set (Finset V) :=
  {s | s.card ≤ 3 ∧ G.IsClique (s : Set V)}

theorem pair_mem_cliques [DecidableEq V] {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    ({a, b} : Finset V) ∈ cliques G := by
  refine ⟨(Finset.card_le_two).trans (by decide), ?_⟩
  simpa using SimpleGraph.isClique_pair.2 fun _ => h

theorem adj_of_pair_mem_cliques [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (h : ({a, b} : Finset V) ∈ cliques G) (hne : a ≠ b) : G.Adj a b :=
  h.2 (by simp) (by simp) hne

variable {K : Set (Finset V)}

/-- Two members of a pair are determined by it. -/
theorem eq_of_mem_pair {e : Finset V} (he : e.card = 2) {a b c : V} (ha : a ∈ e) (hb : b ∈ e)
    (hc : c ∈ e) (hab : a ≠ b) : c = a ∨ c = b := by
  classical
  obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1 he
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  grind

/-- Pairs with two common members are equal. -/
theorem pair_eq_of_mem {e f : Finset V} (he : e.card = 2) (hf : f.card = 2) {a b : V}
    (hab : a ≠ b) (hae : a ∈ e) (hbe : b ∈ e) (haf : a ∈ f) (hbf : b ∈ f) : e = f := by
  ext x
  exact ⟨fun hx => (eq_of_mem_pair he hae hbe hx hab).elim (· ▸ haf) (· ▸ hbf),
    fun hx => (eq_of_mem_pair hf haf hbf hx hab).elim (· ▸ hae) (· ▸ hbe)⟩

/-- Two triangles that contain two distinct edges through a common vertex are equal. -/
theorem triangle_eq_of_subset {e f t s : Finset V} (he : e.card = 2) (hf : f.card = 2)
    (hef : e ≠ f) (ht : t.card = 3) (hs : s.card = 3) (het : e ⊆ t) (hft : f ⊆ t) (hes : e ⊆ s)
    (hfs : f ⊆ s) : t = s := by
  classical
  have key : ∀ {r : Finset V}, r.card = 3 → e ⊆ r → f ⊆ r → e ∪ f = r := fun {r} hr her hfr => by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset her hfr)
    by_contra hlt
    have h₁ : e = e ∪ f := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    exact hef (Finset.eq_of_subset_of_card_le (h₁ ▸ Finset.subset_union_right)
      (by omega)).symm
  exact (key ht het hft).symm.trans (key hs hes hfs)


/-- The fine graph has no four pairwise adjacent vertices. -/
theorem fineGraph_cliqueFree_four : (fineGraph K).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 hs.2
  have h : ∀ x ∈ ({a, b, c, d} : Finset (FineVertex K)), ∀ y ∈ ({a, b, c, d} : Finset _),
      x ≠ y → x.1.Adjacent y.1 := fun x hx y hy hne => hs.1 hx hy hne
  have h₁ := h a (by simp) b (by simp) hab
  have h₂ := h a (by simp) c (by simp) hac
  have h₃ := h a (by simp) d (by simp) had
  have h₄ := h b (by simp) c (by simp) hbc
  have h₅ := h b (by simp) d (by simp) hbd
  have h₆ := h c (by simp) d (by simp) hcd
  obtain ⟨a, va⟩ := a
  obtain ⟨b, vb⟩ := b
  obtain ⟨c, vc⟩ := c
  obtain ⟨d, vd⟩ := d
  cases a <;> cases b <;> simp only [Node.Adjacent] at h₁ <;>
    cases c <;> simp only [Node.Adjacent] at h₂ h₄ <;>
    cases d <;> simp only [Node.Adjacent] at h₃ h₅ h₆ <;>
    simp only [Node.IsValid] at va vb vc vd <;>
    first
      | (obtain ⟨rfl, h₁⟩ := h₁; grind)
      | grind [eq_of_mem_pair, Finset.card_eq_three, Finset.card_eq_two]

/-- The fine graph has no induced square. -/
theorem fineGraph_squareFree : (fineGraph K).SquareFree := by
  rintro ⟨a, va⟩ ⟨b, vb⟩ ⟨c, vc⟩ ⟨d, vd⟩ h₁ h₂ h₃ h₄ hac hbd
  simp only [fineGraph_adj, ne_eq, Subtype.mk.injEq] at *
  cases a <;> cases b <;> simp only [Node.Adjacent] at h₁ <;>
    cases c <;> simp only [Node.Adjacent] at h₂ <;>
    cases d <;> simp only [Node.Adjacent] at h₃ h₄ <;>
    simp only [Node.IsValid] at va vb vc vd <;>
    simp only [Node.Adjacent, Node.old.injEq, Node.mid.injEq, Node.inner.injEq] at * <;>
    grind [eq_of_mem_pair, pair_eq_of_mem, triangle_eq_of_subset]

/-- A triangle of the fine graph: the corner triangle of an old vertex, an edge at it and the
inner vertex there; a middle with the two inner vertices on its edge; or three inner vertices. -/
inductive IsSmallTriangle : Node V → Node V → Node V → Prop
  /-- Old vertex, middle and inner vertex of one corner. -/
  | corner (a : V) (e t : Finset V) (ha : a ∈ e) (he : e ⊆ t) :
      IsSmallTriangle (.old a) (.mid e) (.inner t a)
  /-- A middle and the two inner vertices at the ends of its edge. -/
  | side (e t : Finset V) (a b : V) (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) (he : e ⊆ t) :
      IsSmallTriangle (.mid e) (.inner t a) (.inner t b)
  /-- The small triangle in the middle. -/
  | middle (t : Finset V) (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      IsSmallTriangle (.inner t a) (.inner t b) (.inner t c)
  /-- The order does not matter. -/
  | rotate {x y z : Node V} (h : IsSmallTriangle x y z) : IsSmallTriangle y z x
  /-- Nor does the sense. -/
  | swap {x y z : Node V} (h : IsSmallTriangle x y z) : IsSmallTriangle y x z

/-- Three pairwise adjacent vertices of the fine graph form a small triangle of a triangle of the
complex. -/
theorem isSmallTriangle_of_adj {x y z : FineVertex K} (hxy : (fineGraph K).Adj x y)
    (hyz : (fineGraph K).Adj y z) (hxz : (fineGraph K).Adj x z) :
    IsSmallTriangle x.1 y.1 z.1 := by
  obtain ⟨x, vx⟩ := x
  obtain ⟨y, vy⟩ := y
  obtain ⟨z, vz⟩ := z
  simp only [fineGraph_adj] at *
  cases x <;> cases y <;> simp only [Node.Adjacent] at hxy <;>
    cases z <;> simp only [Node.Adjacent] at hyz hxz
  case old.mid.inner => subst hxz; exact .corner _ _ _ hxy hyz.1
  case old.inner.mid => subst hxy; exact (IsSmallTriangle.corner _ _ _ hxz hyz.1).rotate.rotate.swap
  case old.inner.inner => grind
  case mid.old.inner => subst hyz; exact (IsSmallTriangle.corner _ _ _ hxy hxz.1).swap
  case mid.inner.old => subst hyz; exact (IsSmallTriangle.corner _ _ _ hxz hxy.1).rotate
  case mid.inner.inner =>
    obtain ⟨rfl, h⟩ := hyz
    exact .side _ _ _ _ h hxy.2 hxz.2 hxy.1
  case inner.old.mid => subst hxy; exact (IsSmallTriangle.corner _ _ _ hyz hxz.1).rotate.rotate
  case inner.old.inner => grind
  case inner.mid.old => subst hxz; exact (IsSmallTriangle.corner _ _ _ hyz hxy.1).rotate.swap
  case inner.mid.inner =>
    obtain ⟨rfl, h⟩ := hxz
    exact (IsSmallTriangle.side _ _ _ _ h hxy.2 hyz.2 hxy.1).swap
  case inner.inner.old => grind
  case inner.inner.mid =>
    obtain ⟨rfl, h⟩ := hxy
    exact (IsSmallTriangle.side _ _ _ _ h hxz.2 hyz.2 hxz.1).rotate
  case inner.inner.inner =>
    obtain ⟨rfl, h₁⟩ := hxy
    obtain ⟨rfl, h₂⟩ := hyz
    exact .middle _ _ _ _ h₁ hxz.2 h₂

section Naturality

variable [DecidableEq W] {K' : Set (Finset W)} (f : V ↪ W)
  (hf : ∀ s ∈ K, s.image f ∈ K')

/-- A map of complexes that is injective on vertices maps the fine graphs. -/
def fineMap : fineGraph K →g fineGraph K' where
  toFun x := ⟨x.1.map f, by
    obtain ⟨x, hx⟩ := x
    cases x <;> simp only [Node.IsValid, Node.map] at *
    · exact ⟨hf _ hx.1, by rw [Finset.card_image_of_injective _ f.injective, hx.2]⟩
    · exact ⟨hf _ hx.1, by rw [Finset.card_image_of_injective _ f.injective, hx.2.1],
        Finset.mem_image_of_mem _ hx.2.2⟩⟩
  map_rel' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    cases x <;> cases y <;> simp only [fineGraph_adj, Node.map, Node.Adjacent] at h ⊢ <;>
      grind [Finset.image_subset_image, Finset.mem_image_of_mem, Function.Injective]

theorem fineMap_injective : Function.Injective (fineMap f hf) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  have hmap : x.map f = y.map f := congrArg Subtype.val h
  apply Subtype.ext
  cases x <;> cases y <;>
    simp only [Node.map, Node.old.injEq, Node.mid.injEq, Node.inner.injEq, reduceCtorEq] at hmap
  · exact congrArg Node.old (f.injective hmap)
  · exact congrArg Node.mid (Finset.image_injective f.injective hmap)
  · exact congrArg₂ Node.inner (Finset.image_injective f.injective hmap.1) (f.injective hmap.2)

end Naturality

section Stabiliser

variable [DecidableEq V]

/-- A node fixed by a permutation gives a nonempty finite set of vertices that it maps to
itself. -/
theorem exists_finset_image_eq_of_map_eq {g : V → V} {x : Node V} (hx : x.IsValid K)
    (hfix : x.map g = x) : ∃ s : Finset V, s.Nonempty ∧ s.card ≤ 2 ∧ s.image g = s := by
  cases x <;> simp only [Node.map, Node.old.injEq, Node.mid.injEq, Node.inner.injEq,
    Node.IsValid] at *
  case old a => exact ⟨{a}, by simp, by simp, by simp [hfix]⟩
  case mid e => exact ⟨e, Finset.card_pos.1 (by omega), by omega, hfix⟩
  case inner t a => exact ⟨{a}, by simp, by simp, by simp [hfix.2]⟩

end Stabiliser

end FinePattern
