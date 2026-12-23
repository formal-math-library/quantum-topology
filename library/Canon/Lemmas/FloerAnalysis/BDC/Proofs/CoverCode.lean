/-
A code that carries the double covers of all resolutions of a diagram.
-/
import Canon.HeegaardFloer.Hat
import Canon.Manifold3.BranchedCover
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PartialResolution
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexTransfer

/-!
# One code for all resolutions

One nice admissible code with a strip at every crossing of a diagram carries the double covers of
all partial resolutions of the diagram when resolving some strips one way or the other gives a
code of a Heegaard diagram of the double cover branched along any link with the resolved diagram.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Propositions 2.1
and 6.2 and the proof of Theorem 6.3.

## Main definitions

* `FloerAnalysis.BDC.CarriesResolutions`: the code carries the resolutions.
-/

open Set Metric Manifold3 Diagram HeegaardFloer
open scoped Manifold

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode)
open Gadget (IsStrip keptSet deleteEdge deleteBase MeetsCircles)

/-- The code with strips at the crossings of `E` carries the double covers of the resolutions of
`E`: it is nice and admissible, the strips lie on different lower circles, and for every set of
crossings, smoothed as a state prescribes, the code with these strips so resolved is a code of a
Heegaard diagram of some double cover of the sphere branched along any given link that the
resolved diagram presents. -/
structure CarriesResolutions (E : PD) {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4))
    (o : E.Crossing → Fin m × ZMod 4) (L k N : E.Crossing → ℕ) : Prop where
  /-- There is a strip at every crossing. -/
  strip : ∀ c, IsStrip hc (o c) P (L c) (k c) (N c)
  /-- The strips lie on different circles. -/
  dist : Function.Injective fun c => circ ((o c).1, false)
  /-- The code is nice, with a saturated basepoint. -/
  rigid : Gadget.IsRigidBase edge P
  /-- The code is admissible. -/
  admissible : IsAdmissibleCode edge P
  /-- Resolved strips leave crossings on every circle. -/
  meets : ∀ (S : Finset E.Crossing) (s : E.State), MeetsCircles circ (keptSet hc o L k S s)
  /-- The resolved code is read from a diagram of the double cover. -/
  cover : ∀ (S : Finset E.Crossing) (s : E.State) (R : PD),
    E.IsResolution (fun c => if c ∈ S then some (s c) else none) R →
    ∀ (o' : R.Orientation) {n : ℕ}
      (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      R.IsDiagramOfSphere o' Lk →
    ∀ {m' : ℕ} (e : Fin m' → Fin m), Function.Injective e →
    ∀ (hR : MeetsCircles circ (range e)), range e = keptSet hc o L k S s →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsDoubleBranchedCover π Lk.carrier ∧
          ∃ (H₁ H₂ : Set Y) (a b : Fin g → Circle → Y) (w : Y),
            IsHeegaardDiagram g H₁ H₂ a b ∧
              IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w
                (deleteEdge e hR (hc := hc)) (fun p => circ (e p.1, p.2)) (deleteBase hc e P)

end FloerAnalysis.BDC
