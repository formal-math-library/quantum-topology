/-
PLCW decompositions of a surface as sets of cells.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Sides

/-!
# PLCW decompositions of a surface

A PLCW decomposition of a closed surface cuts it into points, open edges and open 2-cells. An edge
is the image of an interval and a 2-cell the image of a polygon, by piecewise-linear maps that are
injective inside. The sides of the polygon run along edges, each once; different sides may run along
one edge, and different corners may go to one point. A polygon with `n` sides is read as the square
with `n` points on its rim, so that `n` may be one or two.

## Main definitions

* `BordismPresentation.StringNets.IsEdgePath`: a path along an open edge.
* `BordismPresentation.StringNets.IsCellMap`: a polygon over an open 2-cell.
* `BordismPresentation.StringNets.IsPLCWDecomposition`: a PLCW decomposition.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- The path `γ` runs once along the open edge `a`, from a vertex to a vertex. -/
structure IsEdgePath (P a : Set S) (γ : ℝ → S) : Prop where
  isPLPath : IsPLPath γ
  injOn : InjOn γ (Ioo 0 1)
  image_eq : γ '' Ioo 0 1 = a
  zero_mem : γ 0 ∈ P
  one_mem : γ 1 ∈ P

/-- The map `g` is a polygon with `n` sides over the open 2-cell `c`, with its corners at vertices
and its sides along edges. -/
structure IsCellMap (P : Set S) (𝒜 : Set (Set S)) (c : Set S) (n : ℕ) (g : ℂ → S) : Prop where
  pos : 0 < n
  isPLMap : PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict g)
  injOn : InjOn g openUnitSquare
  image_eq : g '' openUnitSquare = c
  exists_edge : ∀ j : Fin n, ∃ a ∈ 𝒜, IsEdgePath P a fun t => g (rim ((j + t) / n))

/-- A PLCW decomposition of a closed surface: the vertices `P`, the open edges `𝒜` and the open
2-cells `𝒞`, finitely many. Every point of the surface lies in exactly one cell.

See more: kirillov-string-net-turaev-viro p.10 -/
structure IsPLCWDecomposition (P : Set S) (𝒜 𝒞 : Set (Set S)) : Prop where
  finite_vertices : P.Finite
  finite_edges : 𝒜.Finite
  finite_cells : 𝒞.Finite
  exists_path : ∀ a ∈ 𝒜, ∃ γ, IsEdgePath P a γ
  exists_map : ∀ c ∈ 𝒞, ∃ n g, IsCellMap P 𝒜 c n g
  existsUnique : ∀ x, ∃! i : P ⊕ 𝒜 ⊕ 𝒞,
    x ∈ Sum.elim (fun p => {p.1}) (Sum.elim Subtype.val Subtype.val) i

namespace IsPLCWDecomposition

variable {P : Set S} {𝒜 𝒞 : Set (Set S)} (h : IsPLCWDecomposition P 𝒜 𝒞)
include h

/-- A point is in one open edge. -/
theorem edge_eq {a b : Set S} (ha : a ∈ 𝒜) (hb : b ∈ 𝒜) {x : S} (hxa : x ∈ a) (hxb : x ∈ b) :
    a = b := by
  have := (h.existsUnique x).unique (y₁ := .inr (.inl ⟨a, ha⟩)) (y₂ := .inr (.inl ⟨b, hb⟩)) hxa hxb
  simpa using this

/-- A point is in one open 2-cell. -/
theorem cell_eq {c d : Set S} (hc : c ∈ 𝒞) (hd : d ∈ 𝒞) {x : S} (hxc : x ∈ c) (hxd : x ∈ d) :
    c = d := by
  have := (h.existsUnique x).unique (y₁ := .inr (.inr ⟨c, hc⟩)) (y₂ := .inr (.inr ⟨d, hd⟩)) hxc hxd
  simpa using this

/-- The vertices are not in the open edges. -/
theorem disjoint_edge {a : Set S} (ha : a ∈ 𝒜) : Disjoint P a :=
  disjoint_left.2 fun x hx hxa => by
    have := (h.existsUnique x).unique (y₁ := .inl ⟨x, hx⟩) (y₂ := .inr (.inl ⟨a, ha⟩)) rfl hxa
    simp at this

/-- The vertices are not in the open 2-cells. -/
theorem disjoint_cell {c : Set S} (hc : c ∈ 𝒞) : Disjoint P c :=
  disjoint_left.2 fun x hx hxc => by
    have := (h.existsUnique x).unique (y₁ := .inl ⟨x, hx⟩) (y₂ := .inr (.inr ⟨c, hc⟩)) rfl hxc
    simp at this

/-- The open edges do not meet the open 2-cells. -/
theorem disjoint_edge_cell {a c : Set S} (ha : a ∈ 𝒜) (hc : c ∈ 𝒞) : Disjoint a c :=
  disjoint_left.2 fun x hxa hxc => by
    have := (h.existsUnique x).unique (y₁ := .inr (.inl ⟨a, ha⟩)) (y₂ := .inr (.inr ⟨c, hc⟩))
      hxa hxc
    simp at this

/-- Every point is a vertex or in an open edge or in an open 2-cell. -/
theorem mem_or (x : S) : x ∈ P ∨ (∃ a ∈ 𝒜, x ∈ a) ∨ ∃ c ∈ 𝒞, x ∈ c := by
  obtain ⟨p | a | c, hx, -⟩ := h.existsUnique x
  · exact .inl (mem_singleton_iff.1 hx ▸ p.2)
  · exact .inr (.inl ⟨a, a.2, hx⟩)
  · exact .inr (.inr ⟨c, c.2, hx⟩)

end IsPLCWDecomposition

end BordismPresentation.StringNets
