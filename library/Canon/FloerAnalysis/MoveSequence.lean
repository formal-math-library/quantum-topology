/-
Sequences of Heegaard moves through admissible pointed diagrams.
-/
import Canon.FloerAnalysis.Moves
import Mathlib.Logic.Relation

/-!
# Diagrams joined by admissible moves

A pointed Heegaard diagram with a set of further points is joined to another by admissible moves
when finitely many isotopies, handleslides, stabilisations, destabilisations and
orientation-preserving diffeomorphisms of diagrams lead from the one to the other, the isotopies
and handleslides avoiding the basepoints and the further points, and every diagram passed on the
way is admissible.  Which admissibility is meant depends on the Floer complex in question, so
the condition is an argument: weak admissibility for all Spin^c structures unless another is
given, strong admissibility for one structure being another.

## Main definitions

* `FloerAnalysis.PointedDiagram.AreJoinedByAdmissibleMoves D z D' z'`: the diagram `(D, z)` is
  joined to `(D', z')` by admissible moves; a last argument changes what admissible means.
-/

namespace FloerAnalysis

namespace PointedDiagram

/-- The diagram `D` with the set `z` of further points and the diagram `D'` with the set `z'` are
*joined by admissible moves*, admissible meaning that `adm` holds: a finite sequence of pointed
diagrams with further points leads from `(D, z)` to `(D', z')`, each obtained from the one before
by one move in the sense of `IsMove` (an isotopy or a handleslide avoiding basepoints and further
points, a stabilisation, a destabilisation, or an orientation-preserving diffeomorphism of
diagrams), and every diagram in it is admissible, both ends included.

The condition `adm` sees a diagram with its basepoints and not the further points.  If it is left
out, it is `IsAdmissible`: every non-zero periodic domain that vanishes at the basepoints takes
both signs, and nothing is asked of its values at the further points.  The sequence may consist
of `(D, z)` alone.

See more: manolescu-ozsvath-sarkar-combinatorial p.14 ; ozsvath-szabo-holomorphic-disks p.52
See more: ozsvath-szabo-knot-invariants p.15
Convention: the admissibility adm of every stage is an argument (HD p.52: strong for a Spin^c structure s, given as adm); its default is weak for all Spin^c structures, as MOS p.14 and the hat version need; diffeomorphisms may stand anywhere; further points: second basepoints of a knot, none, or any set. -/
def AreJoinedByAdmissibleMoves (D : PointedDiagram) (z : Set D.Surface) (D' : PointedDiagram)
    (z' : Set D'.Surface) (adm : PointedDiagram → Prop := IsAdmissible) : Prop :=
  adm D ∧
    Relation.ReflTransGen
      (fun P Q : Σ E : PointedDiagram, Set E.Surface => IsMove P.1 P.2 Q.1 Q.2 ∧ adm Q.1)
      ⟨D, z⟩ ⟨D', z'⟩

end PointedDiagram

end FloerAnalysis
