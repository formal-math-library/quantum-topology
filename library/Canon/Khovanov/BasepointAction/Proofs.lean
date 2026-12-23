/-
The unlink detected by the Khovanov module: proof.
-/
import Canon.Khovanov.BasepointAction.Statements
import Canon.Lemmas.FloerLinks.Detection.Proofs.Conditional
import Canon.Lemmas.FloerLinks.Detection.Proofs.LayeredPresentations

/-!
# The Khovanov module detects the unlink: proof

Free modules force links to split, and layered presentations of knots give genus detection, so a
module like that of the unlink forces the unlink.

## Main results

* `KhovanovB.isotopic_trivialLink_of_basepointModule_proved`
-/

open scoped Manifold
open Metric FloerLinks.Detection

attribute [local instance 10000] chartedSpaceSelf

namespace KhovanovB

open Diagram

/-- The proof of `KhovanovB.isotopic_trivialLink_of_basepointModule`.

Route: Hedden and Ni's argument, as an induction over splittings
(`FloerLinks.Detection.Reduction.detects_trivialLink_of_split_of_unknot`).  The module belongs to
the link (`KhovanovB.nonempty_basepointModule_linearEquiv`), and the homology of a split link has
the product of the dimensions (`Diagram.PD.Decomposition.finrank_homology_differential`).
Departures: the spectral sequence to the Floer homology of the double branched cover with its action
of the module's algebra, the detection of `S¹ × S²` summands and the equivariant sphere theorem,
which makes such a summand a splitting of the link, give way to the splitting forced by a free
action of two marked points (`FloerLinks.Detection.freeImpliesSplit_of_layered`), and Kronheimer
and Mrowka's detection of the unknot to Dowlin's rank inequality
(`KnotFloer.finrank_hatHomology_le_finrank_reducedKhovanov_proved`) with genus detection over `ℚ`
(`FloerLinks.Detection.genusDetection_of_two_mul_genus_le`).  Both steps read grid homology from
layered presentations (`FloerLinks.Detection.nonempty_layeredPresentation`,
`FloerLinks.Detection.exists_layeredPresentation_genus`). -/
theorem isotopic_trivialLink_of_basepointModule_proved {m : ℕ} (hm : 1 ≤ m)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin m) (p : Fin m → D.Edge),
      D.IsNumberedDiagramOfSphere o L e ∧ IsBasepointFamily D e p) ∧
    (∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
      (e : D.Component ≃ Fin m) (e' : D'.Component ≃ Fin m)
      (p : Fin m → D.Edge) (p' : Fin m → D'.Edge),
      D.IsNumberedDiagramOfSphere o L e → D'.IsNumberedDiagramOfSphere o' L e' →
      IsBasepointFamily D e p → IsBasepointFamily D' e' p' →
      letI := basepointModule (ZMod 2) D p
      letI := basepointModule (ZMod 2) D' p'
      Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin m)]
        TotalHomology (ZMod 2) D')) ∧
    (∃ (D' : PD) (o' : D'.Orientation) (e' : D'.Component ≃ Fin m) (p' : Fin m → D'.Edge),
      D'.IsNumberedDiagramOfSphere o' (Knot.trivialLink m).toSphere e' ∧
        IsBasepointFamily D' e' p') ∧
    ∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
      (e : D.Component ≃ Fin m) (e' : D'.Component ≃ Fin m)
      (p : Fin m → D.Edge) (p' : Fin m → D'.Edge),
      D.IsNumberedDiagramOfSphere o L e →
      D'.IsNumberedDiagramOfSphere o' (Knot.trivialLink m).toSphere e' →
      IsBasepointFamily D e p → IsBasepointFamily D' e' p' →
      (letI := basepointModule (ZMod 2) D p
       letI := basepointModule (ZMod 2) D' p'
       Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin m)]
        TotalHomology (ZMod 2) D')) →
      L.IsotopicB (Knot.trivialLink m).toSphere :=
  detects_trivialLink_of_layered
    (fun L hl hs => nonempty_layeredPresentation L (.inr ⟨hl, hs⟩)) exists_layeredPresentation_genus
    hm L

end KhovanovB
