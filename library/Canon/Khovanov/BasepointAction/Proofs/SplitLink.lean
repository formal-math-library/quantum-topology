/-
Split links detected by the Khovanov module: proof.
-/
import Canon.Khovanov.BasepointAction.Statements
import Canon.Lemmas.FloerLinks.Detection.Proofs.SplitOfLayered
import Canon.Lemmas.FloerLinks.Detection.Proofs.LayeredPresentations

/-!
# The Khovanov module detects split links: proof

A free module forces vanishing twisted grid homology.  Links that are not split have layered
presentations, built along hierarchies of sutured pieces in the lattice, and these have twisted
classes that do not vanish.

## Main results

* `KhovanovB.isSplitLink_iff_exists_free_basepointModule_proved`
-/

open scoped Manifold
open Metric FloerLinks.Detection

attribute [local instance 10000] chartedSpaceSelf

namespace KhovanovB

open Diagram

/-- The proof of `KhovanovB.isSplitLink_iff_exists_free_basepointModule`.

Route: split links have free modules
(`FloerLinks.Basepoint.exists_free_basepointModule_of_isSplitLink`), and the module
is an invariant (`KhovanovB.nonempty_basepointModule_linearEquiv`).  Conversely a free module
makes a twisted tilde grid homology over `ℚ(s)` of the link or its mirror vanish
(`FloerLinks.Detection.vanishesOfFree`), which a link that is not split forbids
(`FloerLinks.Detection.twistedNonvanishing_of_layeredPresentation`).

Departures.  Freeness on the two sides of a split diagram comes from relabelling circles
(`FloerLinks.Basepoint.free_basepointModule_of_sides`) and not from the exact sequence of odd
Khovanov homology.  Reduced homology, the spectral sequence of Ozsváth and Szabó to the branched
double cover, the theorem of Hedden and Ni on spheres in that cover and the one of Alishahi and
Lipshitz on twisted Floer homology are not used; in their place non-vanishing comes from layered
presentations, built along a hierarchy of taut sutured pieces in the lattice
(`FloerLinks.Detection.nonempty_layeredPresentation`). -/
theorem isSplitLink_iff_exists_free_basepointModule_proved {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n) (p : Fin n → D.Edge),
      D.IsNumberedDiagramOfSphere o L e ∧ IsBasepointFamily D e p) ∧
    (∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
      (e : D.Component ≃ Fin n) (e' : D'.Component ≃ Fin n)
      (p : Fin n → D.Edge) (p' : Fin n → D'.Edge),
      D.IsNumberedDiagramOfSphere o L e → D'.IsNumberedDiagramOfSphere o' L e' →
      IsBasepointFamily D e p → IsBasepointFamily D' e' p' →
      letI := basepointModule (ZMod 2) D p
      letI := basepointModule (ZMod 2) D' p'
      Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin n)]
        TotalHomology (ZMod 2) D')) ∧
    ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n) (p : Fin n → D.Edge),
      D.IsNumberedDiagramOfSphere o L e → IsBasepointFamily D e p →
      ((∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
          L.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink) ↔
        ∃ i j : Fin n, i ≠ j ∧
          letI := basepointModule (ZMod 2) D ![p i, p j]
          Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D)) :=
  isSplitLink_iff_of_layered
    (fun L hl hs => nonempty_layeredPresentation L (.inr ⟨hl, hs⟩)) L

end KhovanovB
