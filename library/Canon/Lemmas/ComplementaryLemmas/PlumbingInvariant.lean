/-
The invariant of Witten, Reshetikhin and Turaev on the diagrams of the link of a plumbing tree.
-/
import Canon.Lemmas.ComplementaryLemmas.FramedDiagramInertia
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.FurtherNotions.PlumbingWRT.SurgerySum

/-!
# The quantum invariant on the diagrams of the link of a plumbing tree

## Main results

* `ComplementaryLemmas.PlumbingInvariant.colouredStabilizer_wittenRoot`: the normalising factors are the
  surgery sums of the graphs with one vertex.
* `ComplementaryLemmas.PlumbingInvariant.diagramInvariant_wittenRoot`: the invariant of every diagram of
  the link of a tree is the quotient of the surgery sums.
-/

open Metric
open scoped Manifold

namespace ComplementaryLemmas.PlumbingInvariant

/-- The unknot is the link of the graph with one vertex. -/
theorem isChainedLink_unlink_one (w : ℤ) :
    Plumbing.IsChainedLink (Plumbing.singleVertex w).graph (Knot.unlink 1).toSphere := by
  refine ⟨⟨⟨fun a b => by rw [Subsingleton.elim a b]⟩, SimpleGraph.isAcyclic_bot⟩, _, 1, .refl _,
    fun i => ⟨fun _ => ?_, fun h => absurd (Fin.val_eq_zero i) h⟩⟩
  have hi : (Knot.unlink 1).toSphere.component ((1 : Equiv.Perm (Fin 1)) i) =
      (Knot.unlink 1).toSphere := by
    ext j t : 2
    rw [Subsingleton.elim j ((1 : Equiv.Perm (Fin 1)) i)]
    rfl
  rw [hi, Knot.unlink_one_eq_unknot]
  exact .refl _

/-- The normalising factor of the invariant at a framing of the unknot is the surgery sum of the
graph with one vertex of this weight. -/
theorem colouredStabilizer_wittenRoot {k : ℕ} (hk : 2 ≤ k) (w : ℤ) :
    WRT.colouredStabilizer (WRT.wittenRoot k) (Finset.range (k - 1)) w =
      (Plumbing.singleVertex w).surgerySum k :=
  (WRT.colouredSum_roundCircle _ _ LinkPoly.roundCircleOrientation w).symm.trans
    (FurtherNotions.PlumbingWRT.colouredSum_wittenRoot_eq_surgerySum _ (isChainedLink_unlink_one w) hk
      (Diagram.PD.isFramedDiagramOfSphere_unknot w LinkPoly.roundCircleOrientation))

/-- **The invariant of a diagram of the link of a plumbing tree** at the root of Witten is the
quotient of the surgery sums of the tree. -/
theorem diagramInvariant_wittenRoot {s : ℕ} {Γ : Plumbing.Graph s}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s}
    (hL : Plumbing.IsChainedLink Γ.graph L) (hM : L.linkingMatrix Γ.weight = Γ.linkingMatrix)
    {k : ℕ} (hk : 2 ≤ k) {D : Diagram.PD} {o : D.Orientation} {f : D.Component → ℤ}
    (hD : D.IsFramedDiagramOfSphere o f ⟨L, Γ.weight⟩) :
    WRT.diagramInvariant (WRT.wittenRoot k) k D o f = Γ.wrtValue k := by
  obtain ⟨hp, hn⟩ := FramedDiagramInertia.inertia_framedLinkingMatrix hD
  rw [WRT.diagramInvariant_of_ne_one _ (by omega), hp, hn, hM, colouredStabilizer_wittenRoot hk,
    colouredStabilizer_wittenRoot hk,
    FurtherNotions.PlumbingWRT.colouredSum_wittenRoot_eq_surgerySum Γ hL hk hD, Plumbing.Graph.wrtValue]

end ComplementaryLemmas.PlumbingInvariant
