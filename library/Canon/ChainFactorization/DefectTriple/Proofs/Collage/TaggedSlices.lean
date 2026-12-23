/-
Vertices of the coherent nerve of tagged unions.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.PairNerve
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TaggedCubes

/-!
# The coherent nerve of unions of tagged pieces

A vertex of the coherent nerve of a topological category is determined by its object; for unions
of tagged pieces we name the nerve and the union of a vertex.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.taggedCoherent`, `taggedUnion`: the nerve and the union of a vertex.
* `FieldTheoryResults.DefectTriple.vertex_eq_of_point`: vertices with the same object are equal.
-/

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite SSet InfinityCat
  ChainFactorization
open InfinityCat.OperadicNerve (Objects)

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A vertex of the coherent nerve of a topological category is determined by its object. -/
theorem vertex_eq_of_point {C : Type 1} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
    {v w : (SimplicialNerve (Objects hC)) _⦋0⦌}
    (h : Canon.coherentNerve.point (C := Objects hC) v =
      Canon.coherentNerve.point (C := Objects hC) w) : v = w :=
  (CoherentNerve.eq_vertexOf_obj v).trans
    ((congrArg CoherentNerve.vertexOf h).trans (CoherentNerve.eq_vertexOf_obj w).symm)

variable {d n : ℕ}

variable (d n) in
/-- The coherent nerve of unions of tagged pieces. -/
abbrev taggedCoherent : SSet.{1} :=
  SimplicialNerve (Objects (TaggedCubes.continuous_comp (d := d) (n := n)))

/-- The tagged union of a vertex. -/
abbrev taggedUnion (v : (taggedCoherent d n) _⦋0⦌) : TaggedCubes d n :=
  Canon.coherentNerve.point (C := Objects TaggedCubes.continuous_comp) v

end FieldTheoryResults.DefectTriple

end
