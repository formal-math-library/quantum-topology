import Canon.CategoryTheory.Limits.Basic
import Mathlib.Combinatorics.Quiver.Prefunctor

universe w' w u v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory

/-- A directed graph: a functor to sets from the category with two objects `E`, `V` and a pair
of parallel maps `s, t : E ⇉ V`. Here `E = WalkingParallelPair.zero`, `V = .one`, `s = left`,
`t = right`; `G(E)` is the set of edges and `G(V)` the set of vertices.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 1.2.11.
See more: Perrone, Notes on Category Theory with examples from basic mathematics, arXiv:1912.10642,
Example 1.3.46.
Catalogue: ht-def-directed-graph. -/
abbrev DirectedGraph : Type (u + 1) :=
  WalkingParallelPair ⥤ Type u

namespace DirectedGraph

variable (G : DirectedGraph.{u})

/-- The set of edges `G(E)` of a directed graph.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 1.2.11.
See more: Perrone, Notes on Category Theory with examples from basic mathematics, arXiv:1912.10642,
Example 1.3.46.
Catalogue: ht-def-directed-graph. -/
def edges : Type u :=
  G.obj WalkingParallelPair.zero

/-- The set of vertices `G(V)` of a directed graph.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 1.2.11.
See more: Perrone, Notes on Category Theory with examples from basic mathematics, arXiv:1912.10642,
Example 1.3.46.
Catalogue: ht-def-directed-graph. -/
def vertices : Type u :=
  G.obj WalkingParallelPair.one

/-- The source `s(e)` of an edge `e`: the image of the first parallel map `s : E → V`.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 1.2.11.
See more: Perrone, Notes on Category Theory with examples from basic mathematics, arXiv:1912.10642,
Example 1.3.46.
Catalogue: ht-def-directed-graph. -/
def src (e : G.edges) : G.vertices :=
  G.map WalkingParallelPairHom.left e

/-- The target `t(e)` of an edge `e`: the image of the second parallel map `t : E → V`.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 1.2.11.
See more: Perrone, Notes on Category Theory with examples from basic mathematics, arXiv:1912.10642,
Example 1.3.46.
Catalogue: ht-def-directed-graph. -/
def tgt (e : G.edges) : G.vertices :=
  G.map WalkingParallelPairHom.right e

/-- The quiver of a directed graph: an arrow `a ⟶ b` is an edge with source `a` and target `b`.
This is the comparison with Mathlib's fibred presentation `Quiver` of directed graphs.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 1.2.11.
See more: Lurie, Kerodon, Definition 1.1.6.1; Perrone, Notes on Category Theory, arXiv:1912.10642,
Example 1.3.46; Etingof et al., Introduction to representation theory, arXiv:0901.0827, Definition
1.28.
Catalogue: ht-def-directed-graph. -/
instance quiver : Quiver.{u} G.vertices where
  Hom a b := {e : G.edges // G.src e = a ∧ G.tgt e = b}

/-- A graph morphism preserves sources: `f_V (s e) = s (f_E e)`.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 1.2.11.
See more: Perrone, Notes on Category Theory with examples from basic mathematics, arXiv:1912.10642,
Example 1.3.46.
Catalogue: ht-def-graph-homomorphism. -/
@[simp]
lemma app_src {G H : DirectedGraph.{u}} (f : G ⟶ H) (e : G.edges) :
    f.app WalkingParallelPair.one (G.src e) = H.src (f.app WalkingParallelPair.zero e) :=
  NatTrans.naturality_apply f _ e

/-- A graph morphism preserves targets: `f_V (t e) = t (f_E e)`.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 1.2.11.
See more: Perrone, Notes on Category Theory with examples from basic mathematics, arXiv:1912.10642,
Example 1.3.46.
Catalogue: ht-def-graph-homomorphism. -/
@[simp]
lemma app_tgt {G H : DirectedGraph.{u}} (f : G ⟶ H) (e : G.edges) :
    f.app WalkingParallelPair.one (G.tgt e) = H.tgt (f.app WalkingParallelPair.zero e) :=
  NatTrans.naturality_apply f _ e

/-- A graph morphism `f : G ⟶ H` as a prefunctor of the associated quivers: `f_V` on vertices
and `f_E` on arrows.
Original citation: Riehl, Categorical Homotopy Theory, Exercise 1.2.11.
See more: Perrone, Notes on Category Theory with examples from basic mathematics, arXiv:1912.10642,
Example 1.3.46.
Catalogue: ht-def-directed-graph. -/
@[simps]
def toPrefunctor {G H : DirectedGraph.{u}} (f : G ⟶ H) : G.vertices ⥤q H.vertices where
  obj v := f.app WalkingParallelPair.one v
  map {a b} e := ⟨f.app WalkingParallelPair.zero (Subtype.val e),
    by rw [← app_src, (Subtype.property e).1], by rw [← app_tgt, (Subtype.property e).2]⟩

end DirectedGraph

namespace Limits

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C] {F : J ⥤ C}

/-- A cocone `c` is an absolute colimit if it is a colimit cocone and, for every category `D`
and every functor `G : C ⥤ D`, the image cocone `G c` is a colimit cocone. The universe
parameters fix the size of the test categories `D`.
Original citation: Riehl, Categorical Homotopy Theory, Lemma 8.3.1.
See more: Perrone, Tholen, Kan extensions are partial colimits, arXiv:2101.04531, §3.2.3, opening
sentence.
Catalogue: ht-def-absolute-colimit. -/
def Cocone.IsAbsoluteColimit (c : Cocone F) : Prop :=
  Nonempty (IsColimit c) ∧
    ∀ (D : Type w) [Category.{w'} D] (G : C ⥤ D), Nonempty (IsColimit (G.mapCocone c))

end Limits

end CategoryTheory
