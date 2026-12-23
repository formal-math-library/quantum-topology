/-
The Kauffman–Lins evaluation depends on the framed link alone.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.BarComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Invariance

/-!
# The Kauffman–Lins evaluation as an invariant

The evaluation takes a diagram, a numbering of its components and a cut point on each of them.  It
is the Euler characteristic of the coloured homology with projectors in the boxes, which depends
on the framed link alone; so none of these choices matters.

## Main results

* `Diagram.PD.IsBlackboardDiagramOf.kauffmanLins_eq`: blackboard diagrams of isotopic framed
  links have the same evaluation at any cut points.
-/

open BarNatan CategoryTheory

noncomputable section

namespace Diagram

namespace PD

variable {k : ℕ} {n : Fin k → ℕ} {hn : ∀ l, 0 < n l}
  {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {P : PD} {o : P.Orientation}
  {e : P.Component ≃ Fin k}

/-- Blackboard diagrams of isotopic framed links have the same Kauffman–Lins evaluation, whatever
their cut points. -/
theorem IsBlackboardDiagramOf.kauffmanLins_eq (hP : P.IsBlackboardDiagramOf o L e)
    (cut : P.CutPoints o) {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {P' : PD}
    {o' : P'.Orientation} {e' : P'.Component ≃ Fin k} (hP' : P'.IsBlackboardDiagramOf o' L' e')
    (cut' : P'.CutPoints o') (hL : L.IsotopicB L') :
    kauffmanLins e n hn cut = kauffmanLins e' n hn cut' := by
  choose C hC using fun l => exists_isCategorifiedProjector_cochain ℚ (n l)
  have hC' : ∀ l, IsCategorifiedProjector (Or.inl rfl) (C l) := fun l => (hC l).1
  obtain ⟨p, hp, hpc⟩ :=
    exists_eulerChar_colouredHomology_projector (hn := hn) hP cut C hC'
  obtain ⟨p', hp', hpc'⟩ :=
    exists_eulerChar_colouredHomology_projector (hn := hn) hP' cut' C hC'
  have hcoeff : p.coeff = p'.coeff := Finsupp.ext fun q => by
    rw [hpc q, hpc' q]
    exact finsum_congr fun i => by
      rw [(nonempty_colouredHomology_linearEquiv (hn := hn) hP cut C hC' cut' C hC' hL hP' i
        q).some.finrank_eq]
  rw [← hp, ← hp', hcoeff]

end PD

end Diagram

end
