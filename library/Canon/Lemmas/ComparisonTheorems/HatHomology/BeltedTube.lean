/-
Numbered diagrams with a tube between two basepoints and two circles around the tube.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Tubed

/-!
# Belted tubes

When two components of a link are joined through a one-handle, the surface of a diagram of the link
gets a tube.  If the tube joins the places of two basepoints, one on each component, the link runs
through it and crosses the surface there: the two basepoints move onto the tube, between a new lower
and a new upper circle, its belts.  So the diagram keeps the number of its basepoints.

## Main definitions

* `ComparisonTheorems.HatHomology.IsBelted P Q i j f ψ`: the diagram `Q` is `P` with a belted tube between
  the basepoints of the pairs `i` and `j`.
* `ComparisonTheorems.HatHomology.IsBeltedStep`, `ComparisonTheorems.HatHomology.IsBeltedChain`: any number of
  belted tubes, with different feet.
-/

open Set Metric
open scoped Manifold ContDiff

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP FloerAnalysis.Link FurtherNotions.KnotFloer

/-- The diagram `Q` is the diagram `P` with a *belted tube* between the basepoints of the pairs `i`
and `j`, by the map `f` off these two points.

The tube has its feet at the two basepoints.  In the disc `ψ` about the basepoint of the pair `j`,
which is otherwise free, the circle of radius one about `-1 / 2` becomes a new lower circle and that
about `1 / 2` a new upper circle.  Both run once around the tube, and they cross twice.  Of the
pieces between them, one holds `ψ (-1)`, the new basepoint of the pair `i`, and one `ψ 1`, the new
basepoint of the pair `j`.  All other points and circles stay. -/
structure IsBelted {k : ℕ} (P Q : LinkPointed k) (i j : Fin k)
    (f : OpenPartialHomeomorph P.D.Surface Q.D.Surface) (ψ : ℂ → P.D.Surface) : Prop where
  ne : i ≠ j
  exists_isTube : ∃ (b : Bool → ℂ → P.D.Surface) (ν : ℝ × Circle → Q.D.Surface), IsTube f b ν ∧
    b true 0 = P.w i ∧ b false 0 = P.w j ∧ b false '' ball 0 1 ⊆ ψ '' ball 0 (1 / 2) ∧
    Disjoint (b true '' ball 0 1)
      ((⋃ l, range (P.D.lower l)) ∪ (⋃ l, range (P.D.upper l)) ∪ (range P.w \ {P.w i}) ∪ range P.z)
  exists_isDisc : ∃ O, IsDisc ψ O ∧ closedBall 0 2 ⊆ O
  centre : ψ 0 = P.w j
  disjoint_disc : Disjoint (ψ '' closedBall 0 2)
    ((⋃ l, range (P.D.lower l)) ∪ (⋃ l, range (P.D.upper l)) ∪ (range P.w \ {P.w j}) ∪ range P.z)
  range_lower : range (range ∘ Q.D.lower) =
    insert (range (f ∘ discCircle ψ (-(1 / 2)))) (range fun l => range (f ∘ P.D.lower l))
  range_upper : range (range ∘ Q.D.upper) =
    insert (range (f ∘ discCircle ψ (1 / 2))) (range fun l => range (f ∘ P.D.upper l))
  w_eq : Q.w = f ∘ Function.update (Function.update P.w i (ψ (-1))) j (ψ 1)
  z_eq : Q.z = f ∘ P.z

/-- One more belted tube, with feet at basepoints outside a finite set of pairs, to which the two
pairs are added. -/
def IsBeltedStep {k : ℕ} (P Q : LinkPointed k × Finset (Fin k)) : Prop :=
  ∃ i ∉ P.2, ∃ j ∉ P.2, ∃ f ψ, IsBelted P.1 Q.1 i j f ψ ∧ Q.2 = insert i (insert j P.2)

/-- The diagram `Q` is `P` with any number of belted tubes, whose feet are different basepoints. -/
def IsBeltedChain {k : ℕ} (P Q : LinkPointed k) : Prop :=
  ∃ s, Relation.ReflTransGen IsBeltedStep (P, ∅) (Q, s)

end ComparisonTheorems.HatHomology
