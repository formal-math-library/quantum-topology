import Canon.CobordismLurie.LabelledSimplex

/-!
# Vertices and edges of labelled simplices

Diagrams of spaces of simplices over given vertices are contravariant functors of labelled
simplices, and so are Segal categories, subject to conditions on their values. This file names the
small labelled simplices and the maps between them.

## Main definitions

* `CobordismLurie.LabelledSimplex.pair`, `triple`, `quadruple`: the small labelled simplices.
* `CobordismLurie.LabelledSimplex.edge`: the edge between two vertices.
* `CobordismLurie.edge₀₁`, `edge₁₂`, `edge₀₂`: the edges of a 2-simplex.
-/

universe u

open CategoryTheory Simplicial

namespace CobordismLurie

namespace LabelledSimplex

variable {O : Type u}

/-- The position of a vertex under a morphism. -/
abbrev pos {s t : LabelledSimplex O} (f : s ⟶ t) (i : Fin (s.len + 1)) : Fin (t.len + 1) :=
  f.1.toOrderHom i

/-- A morphism is determined by the positions of the vertices. -/
theorem ext_pos {s t : LabelledSimplex O} {f g : s ⟶ t} (h : ∀ i, pos f i = pos g i) : f = g :=
  Subtype.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

/-- The 0-simplex at `a`. -/
abbrev point (a : O) : LabelledSimplex O := ⟨0, ![a]⟩

/-- The 1-simplex from `a` to `b`. -/
abbrev pair (a b : O) : LabelledSimplex O := ⟨1, ![a, b]⟩

/-- The 2-simplex on `a`, `b`, `c`. -/
abbrev triple (a b c : O) : LabelledSimplex O := ⟨2, ![a, b, c]⟩

/-- The 3-simplex on `a`, `b`, `c`, `d`. -/
abbrev quadruple (a b c d : O) : LabelledSimplex O := ⟨3, ![a, b, c, d]⟩

/-- The 4-simplex on `a`, `b`, `c`, `d`, `e`. -/
abbrev quintuple (a b c d e : O) : LabelledSimplex O := ⟨4, ![a, b, c, d, e]⟩

variable (s : LabelledSimplex O) {a b : O}

/-- The vertex `i` of a labelled simplex with label `a`. -/
def vertex (i : Fin (s.len + 1)) (ha : s.vert i = a := by rfl) : point a ⟶ s :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋s.len⦌ i,
    fun j => ha.trans (congrArg ![a] (Subsingleton.elim (0 : Fin 1) j))⟩

/-- The edge from the vertex `i` to the vertex `j` of a labelled simplex, with labels `a` and
`b`. -/
def edge (i j : Fin (s.len + 1)) (hij : i ≤ j := by exact of_decide_eq_true rfl)
    (ha : s.vert i = a := by rfl) (hb : s.vert j = b := by rfl) : pair a b ⟶ s :=
  ⟨SimplexCategory.mkOfLe i j hij, fun k => match k with
    | ⟨0, _⟩ => ha
    | ⟨1, _⟩ => hb⟩

/-- The edge of the spine that starts at the vertex `i`. -/
abbrev spineEdge (i : Fin s.len) : pair (s.vert i.castSucc) (s.vert i.succ) ⟶ s :=
  s.edge i.castSucc i.succ i.castSucc_le_succ

/-- The degeneracy of the 1-simplex from `a` to `a`. -/
def degen (a : O) : pair a a ⟶ point a :=
  ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, fun k => match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl⟩

end LabelledSimplex

open LabelledSimplex

variable {O : Type u}

/-- The first edge of a 2-simplex. -/
abbrev edge₀₁ (a b c : O) : pair a b ⟶ triple a b c := (triple a b c).edge 0 1

/-- The second edge of a 2-simplex. -/
abbrev edge₁₂ (a b c : O) : pair b c ⟶ triple a b c := (triple a b c).edge 1 2

/-- The long edge of a 2-simplex. -/
abbrev edge₀₂ (a b c : O) : pair a c ⟶ triple a b c := (triple a b c).edge 0 2

/-- The edge `01` of a 3-simplex. -/
abbrev quadEdge₀₁ (a b c d : O) : pair a b ⟶ quadruple a b c d :=
  (quadruple a b c d).edge 0 1

/-- The edge `12` of a 3-simplex. -/
abbrev quadEdge₁₂ (a b c d : O) : pair b c ⟶ quadruple a b c d :=
  (quadruple a b c d).edge 1 2

/-- The edge `23` of a 3-simplex. -/
abbrev quadEdge₂₃ (a b c d : O) : pair c d ⟶ quadruple a b c d :=
  (quadruple a b c d).edge 2 3

/-- The edge `02` of a 3-simplex. -/
abbrev quadEdge₀₂ (a b c d : O) : pair a c ⟶ quadruple a b c d :=
  (quadruple a b c d).edge 0 2

/-- The edge `13` of a 3-simplex. -/
abbrev quadEdge₁₃ (a b c d : O) : pair b d ⟶ quadruple a b c d :=
  (quadruple a b c d).edge 1 3

/-- The edge `03` of a 3-simplex. -/
abbrev quadEdge₀₃ (a b c d : O) : pair a d ⟶ quadruple a b c d :=
  (quadruple a b c d).edge 0 3

end CobordismLurie
