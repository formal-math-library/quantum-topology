/-
The normal form of the Cauchy-Riemann operators on the triangle and the gauges that give it.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeLinear
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting

/-!
# Normal forms of Cauchy-Riemann operators on the triangle

In a complex linear frame that is given on the three edges and standard at the three corners, a
Cauchy-Riemann operator over a triangle is `ξ ↦ ρ (∂ξ/∂s + i ∂ξ/∂t + S ξ)`, `ρ` the weight, with
a potential `S` that tends to `i diag` of generic vectors at the corners, at the middle one in
its own coordinates.  A gauge is a change to such a frame along a representative.

## Main definitions

* `FarFloer.Signs.triangleModelOperator`: the normal form.
* `FarFloer.Signs.IsTrianglePotential`: the potentials with given ends at the three corners.
* `FarFloer.Signs.IsTriangleSupContinuous`: continuity of a family, uniformly in the cylindrical
  coordinates of the three ends.
* `FarFloer.Signs.IsTriangleModelSign`: an orientation of the normal forms with given ends.
* `FarFloer.Signs.shiftAngle`: framed tori with the first angle shifted by whole turns.
* `FarFloer.Signs.FramedTriple`: framed tori for the three pairs, with common frames.
* `FarFloer.Signs.IsTriangleGauge`: a change to such a frame along a representative.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerDerivative
  scaleBy triangleSections triangleTargets triangleForms)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The operator `ξ ↦ ρ (∂ξ/∂s + i ∂ξ/∂t + S ξ)`, zero off the triangle. -/
def triangleModelOperator (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : Fin d → ℂ :=
  open Classical in
  if p ∈ triangleStrip then
    triangleWeight p • (fderivWithin ℝ ξ strip p (1, 0) +
      FloerAnalysis.Gauge.mulI d (fderivWithin ℝ ξ strip p (0, 1)) + S p (ξ p))
  else 0

/-- The potential read in the coordinates of the middle corner. -/
def cornerPotential (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (scaleBy (starRingEnd ℂ (cornerDerivative q)) (FloerAnalysis.Gauge.mulI d)).comp
    (S (cornerPoint q))

/-- A smooth potential on the triangle that tends exponentially with all derivatives to `i diag a`
as `t → -∞`, to `i diag c` as `t → +∞`, and at the middle corner, in its coordinates, to
`i diag b`. -/
structure IsTrianglePotential (a b c : Fin d → ℝ)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ S triangleStrip
  left : ConvergesAtEnd S (fun _ => diagI a) (-1)
  corner : ConvergesAtEnd (cornerPotential S) (fun _ => diagI b) (-1)
  right : ConvergesAtEnd S (fun _ => diagI c) 1

/-- The family `S` is continuous on `K`, uniformly on the triangle after multiplication by the
weight, that is uniformly in the coordinates of the three ends. -/
def IsTriangleSupContinuous {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S : P → ℝ × ℝ → F) (K : Set P) : Prop :=
  ∀ τ₀ ∈ K, ∀ ε > 0, ∀ᶠ τ in 𝓝[K] τ₀, ∀ p ∈ triangleStrip,
    ‖triangleWeight p • (S τ p - S τ₀ p)‖ ≤ ε

/-- The border `f` frames the normal form on the triangle with the potential `S`. -/
abbrev IsTriangleFraming (f : StripBorder d)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  f.IsFraming (triangleModelOperator S) (triangleSections d) (triangleTargets d) (triangleForms d)

/-- An orientation of the normal forms on the triangle with the ends `a`, `b`, `c`. -/
structure IsTriangleModelSign (a b c : Fin d → ℝ)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) : Prop where
  eq_one_or : ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S →
    sgn S f = 1 ∨ sgn S f = -1
  mul_relSign : ∀ S f g, IsTrianglePotential a b c S → IsTriangleFraming f S →
    IsTriangleFraming g S → sgn S g = sgn S f *
      relSign (triangleModelOperator S) (triangleSections d) (triangleTargets d) (triangleForms d)
        f g
  transport : ∀ (S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f g : StripBorder d) (σ : ℤ),
    (∀ τ ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c (S τ)) →
    IsTriangleSupContinuous S (Icc 0 1) →
    IsTriangleFraming f (S 0) → IsTriangleFraming g (S 1) →
    TransportSign (fun τ => triangleModelOperator (S τ)) (triangleSections d) (triangleTargets d)
        (triangleForms d) f g σ →
      sgn (S 1) g = σ * sgn (S 0) f

section Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}

/-- The framed tori with the first angle shifted by `k` whole turns. -/
def shiftAngle (F : FramedTori (d := d) Tα Tβ) (k : ℤ) : FramedTori (d := d) Tα Tβ where
  __ := F
  angle x := shiftEnd k (F.angle x)
  isGeneric x hx := (F.isGeneric x hx).shiftEnd k
  rotation x hx v := by rw [endRotation_shiftEnd_one]; exact F.rotation x hx v

/-- Framed tori for the three pairs of three subsets, with one frame along each subset. -/
structure FramedTriple (Tα Tβ Tγ : Set X) where
  /-- The frames of the first pair. -/
  ab : FramedTori (d := d) Tα Tβ
  /-- The frames of the middle pair. -/
  bc : FramedTori (d := d) Tβ Tγ
  /-- The frames of the outer pair. -/
  ac : FramedTori (d := d) Tα Tγ
  frame_α : ∀ q ∈ Tα, ac.frameα q = ab.frameα q
  frame_β : ∀ q ∈ Tβ, bc.frameα q = ab.frameβ q
  frame_γ : ∀ q ∈ Tγ, bc.frameβ q = ac.frameβ q

/-- The frames along the three subsets extend smoothly near each point. -/
def FramedTriple.ExtendsLocally (F : FramedTriple (d := d) Tα Tβ Tγ) : Prop :=
  F.ab.ExtendsLocally ∧ F.bc.ExtendsLocally ∧ F.ac.ExtendsLocally

/-- The field `G` changes the frame of `r` to a complex linear one that is `F`'s on the three
edges and at the corners is `F`'s rotated with the speeds of the crossings, at the right end
shifted by `k`. -/
structure IsTriangleGauge (F : FramedTriple (d := d) Tα Tβ Tγ) (r : StripRep d X) (x y v : X)
    (k : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G triangleStrip
  bijective : ∀ p ∈ triangleStrip, Function.Bijective (G p)
  map_smul_I : ∀ p ∈ triangleStrip, ∀ w,
    r.frame p (G p (Complex.I • w)) = Complex.I • r.frame p (G p w)
  edge_one : ∀ t w, r.frame (1, t) (G (1, t) w) = F.ab.frameα (r.map (1, t)) w
  edge_lower : ∀ t < 0, ∀ w, r.frame (0, t) (G (0, t) w) = F.ab.frameβ (r.map (0, t)) w
  edge_upper : ∀ t, 0 < t → ∀ w, r.frame (0, t) (G (0, t) w) = F.ac.frameβ (r.map (0, t)) w
  left : ConvergesAtEnd (fun p => (r.frameInChart x p).comp (G p))
    (fun s => ((F.ab.frameβ x).restrictScalars ℝ).comp
      (FloerAnalysis.TR.endRotation (F.ab.angle x) s)) (-1)
  corner : ConvergesAtEnd (fun q => (r.frameInChart y (cornerPoint q)).comp (G (cornerPoint q)))
    (fun s => ((F.bc.frameβ y).restrictScalars ℝ).comp
      (FloerAnalysis.TR.endRotation (F.bc.angle y) s)) (-1)
  right : ConvergesAtEnd (fun p => (r.frameInChart v p).comp (G p))
    (fun s => ((F.ac.frameβ v).restrictScalars ℝ).comp
      (FloerAnalysis.TR.endRotation (shiftEnd k (F.ac.angle v)) s)) 1

end Manifold

end FarFloer.Signs
