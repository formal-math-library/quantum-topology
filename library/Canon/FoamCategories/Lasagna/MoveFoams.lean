/-
Foams that describe what happens inside a disc of the plane during a step of a movie.
-/
import Canon.LinkPoly.FoamEvaluation.FoamMap
import Canon.LinkPoly.FoamEvaluation.Diagram
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Connected.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Traces and local pieces of foams

The foams of a step of a movie are traces of isotopies of the plane, or are walls outside a disc
and a given piece inside it.

## Main definitions

* `FoamCat.PlaneIsotopy`: isotopies of the plane starting at the identity.
* `FoamCat.IsTraceFoam ψ W`: the foam is the trace of an isotopy on a web.
* `FoamCat.LocalTerm`: a piece of foam inside a disc, with dots and a coefficient.
* `FoamCat.LocalTerm.IsRealizedBy`: a foam is that piece inside and walls outside.
* `FoamCat.LocalTerm.IsDiscs`: the piece consists of discs.
-/

open GlFoam

namespace FoamCat

/-- The points of a web. -/
def webSupport (Γ : PlaneWeb) : Set (ℝ × ℝ) :=
  ⋃ e, segment ℝ (Γ.tail e) (Γ.head e)

/-- The points of a foam between webs. -/
def foamSupport {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') : Set ((ℝ × ℝ) × ℝ) :=
  ⋃ t, convexHull ℝ (Set.range (W.vertex t))

/-- All decorations of the foam are one. -/
def IsUndecorated {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') : Prop :=
  ∀ f, W.decoration f = 1

/-- An isotopy of the plane: homeomorphisms, one at each time, jointly continuous, the identity
at time `0`. -/
def PlaneIsotopy : Type :=
  {ψ : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) //
    Continuous (fun p : ℝ × (ℝ × ℝ) => ψ p.1 p.2) ∧ ∀ x, ψ 0 x = x}

namespace PlaneIsotopy

/-- The homeomorphism of an isotopy at a time. -/
def toFun (ψ : PlaneIsotopy) : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := ψ.1

/-- The isotopy that does not move. -/
def refl : PlaneIsotopy := ⟨fun _ => Homeomorph.refl _, continuous_snd, fun _ => rfl⟩

end PlaneIsotopy

/-- The foam is the trace of the isotopy on its bottom web: it carries no decoration, and at every
height it is the image of that web under the isotopy at that time.  The trace is compared as a set
of points: thicknesses and orientations then follow from the two ends. -/
def IsTraceFoam (ψ : PlaneIsotopy) {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') : Prop :=
  IsUndecorated W ∧
    foamSupport W = {p | p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 ∈ ψ.toFun p.2 '' webSupport Γ}

/-- The decorations of the foam come from the dots: each dot `(p, i)` is the `i`-th elementary
symmetric polynomial at a point `p` inside a facet, and a facet is decorated by the product of
the dots on it. -/
def HasDots {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') (dots : List (((ℝ × ℝ) × ℝ) × ℕ)) : Prop :=
  ∃ site : Fin dots.length → Triangulation.Facet W.vertex,
    (∀ k, dots[k].1 ∈ foamSupport W ∧ ∀ t, dots[k].1 ∈ convexHull ℝ (Set.range (W.vertex t)) →
      W.toFoam.facet t = site k) ∧
    ∀ f, (W.decoration f : MvPolynomial (Fin (W.thickness f)) ℤ) =
      open Classical in
        ∏ k ∈ Finset.univ.filter (fun k => site k = f),
          MvPolynomial.esymm (Fin (W.thickness f)) ℤ dots[k].2

/-- What a component of a local map has inside a disc: a coefficient, oriented triangles with
thicknesses, and dots. -/
def LocalTerm (N : ℕ) : Type :=
  SymPoly N ℤ × Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) × List (((ℝ × ℝ) × ℝ) × ℕ)

namespace LocalTerm

variable {N : ℕ} (T : LocalTerm N)

/-- The coefficient. -/
def coeff : SymPoly N ℤ := T.1

/-- The triangles inside, with all three cyclic numberings of each. -/
def pieces : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) := T.2.1

/-- The dots, all inside. -/
def dots : List (((ℝ × ℝ) × ℝ) × ℕ) := T.2.2

/-- The points of the piece. -/
def support : Set ((ℝ × ℝ) × ℝ) :=
  ⋃ p ∈ T.pieces, convexHull ℝ (Set.range p.1)

/-- The foam from `Γ` to `Γ'` is the piece inside `U × [0, 1]` and the product of `Γ` with the
interval outside: its triangles with all vertices over `U` are those of the piece with their
orientations and thicknesses, all others lie in the walls over the part of `Γ` outside the
interior of `U`, which they cover, and its decorations are the dots of the piece, which lie over
the interior of `U`.  So outside the disc it is the identity foam, triangulated in any way. -/
def IsRealizedBy (U : Set (ℝ × ℝ)) {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') : Prop :=
  T.pieces = {p | ∃ t r, (∀ i, (W.vertex t i).1 ∈ U) ∧ p.1 = (fun i => W.vertex t (i + r)) ∧
    p.2 = W.thickness (W.toFoam.facet t)} ∧
  (∀ t, (∃ i, (W.vertex t i).1 ∉ U) → convexHull ℝ (Set.range (W.vertex t)) ⊆
    (webSupport Γ \ interior U) ×ˢ Set.Icc (0 : ℝ) 1) ∧
  (webSupport Γ \ U) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ foamSupport W ∧
  (∀ d ∈ T.dots, d.1.1 ∈ interior U) ∧ HasDots W T.dots

/-- The piece has coefficient one, no dots, and each of its connected components is a disc;
with `through`, each of these also reaches from height `0` to height `1`. -/
def IsDiscs (through : Prop) : Prop :=
  T.coeff = 1 ∧ T.dots = [] ∧ ∀ x ∈ T.support,
    Nonempty (connectedComponentIn T.support x ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) ∧
      (through → ∀ h : ℝ, h = 0 ∨ h = 1 → ∃ y ∈ connectedComponentIn T.support x, y.2 = h)

end LocalTerm

end FoamCat
