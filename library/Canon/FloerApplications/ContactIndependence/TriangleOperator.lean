/-
Cauchy-Riemann operators on the triangle, with its three corners as ends.
-/
import Canon.FloerAnalysis.Triangle
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Cauchy-Riemann operators on the triangle

In the coordinates `(s, t)` of the strip the triangle is `[0, 1] × ℝ` without the origin: the
vertices `-i` and `i` are the two ends and the vertex `-1` is the origin.  Near the origin the
coordinates `q = (σ, τ)`, `τ → -∞`, of the third end are those of the strip read at `-1` through
`z ↦ i z`.  A representative is a map with a frame and a term of order zero, as for the strip.  Its
operator is `ρ (∂ξ/∂s + A ∂ξ/∂t + B ξ)` for a positive weight `ρ` that has the order of `|p|` at
the origin and tends to one at the ends, so that all three corners are cylindrical ends.

## Main definitions

* `FarFloer.ContactIndependence.triangleStrip`, `FarFloer.ContactIndependence.cornerPoint`,
  `FarFloer.ContactIndependence.cornerCoordinate`: the domain and the coordinates of its third end.
* `FarFloer.ContactIndependence.triangleSections`, `FarFloer.ContactIndependence.triangleTargets`,
  `FarFloer.ContactIndependence.triangleForms`: the spaces of the operators.
* `FarFloer.ContactIndependence.triangleOperator`: the operator of a representative.
* `FarFloer.ContactIndependence.IsOverTriangle`: a representative lies over a class of Whitney
  triangles.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.ContactIndependence

variable {d : ℕ}

/-- The triangle in the coordinates of the strip: the strip without the origin. -/
def triangleStrip : Set (ℝ × ℝ) :=
  strip \ {0}

/-- The weight `√(1 - exp (-|p|²))`: positive off the origin, of the order of `|p|` there and
tending to one at infinity. -/
def triangleWeight (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (1 - Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))

/-- The point `e^{iπ (s + i t)}` of the upper half plane. -/
def halfPlanePoint (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (p.1 + Complex.I * p.2))

/-- The coordinates `(s, t)` of the point with third-end coordinates `q`: with `w` the half plane
point of `q` it is the point of half plane coordinate `(w - 1) / (w + 1)`, so that the rotation
`z ↦ i z` carries its point of the disk to that of `q`. -/
def cornerPoint (q : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProd
    (Complex.log ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)) / (Complex.I * Real.pi))

/-- The third-end coordinates of the point `p`, inverse to `cornerPoint`. -/
def cornerCoordinate (p : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProd
    (Complex.log ((1 + halfPlanePoint p) / (1 - halfPlanePoint p)) / (Complex.I * Real.pi))

/-- The complex derivative `2 w / (w² - 1)` of `cornerPoint` at `q`, `w` the half plane point. -/
def cornerDerivative (q : ℝ × ℝ) : ℂ :=
  2 * halfPlanePoint q / (halfPlanePoint q ^ 2 - 1)

/-- The endomorphism `c` in the complex structure `A`: `re c + im c A`. -/
def scaleBy (c : ℂ) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  c.re • ContinuousLinearMap.id ℝ (Fin d → ℂ) + c.im • A

/-- The admitted right-hand sides: smooth on the triangle, zero off it, and decaying exponentially
with all derivatives at the three ends, at the third in its own coordinates. -/
def triangleTargets (d : ℕ) : Set (ℝ × ℝ → Fin d → ℂ) :=
  {f | (∀ p ∉ triangleStrip, f p = 0) ∧ ContDiffOn ℝ ∞ f triangleStrip ∧
    ConvergesAtEnd f (fun _ => 0) (-1) ∧ ConvergesAtEnd f (fun _ => 0) 1 ∧
    ConvergesAtEnd (f ∘ cornerPoint) (fun _ => 0) (-1)}

/-- The admitted unknowns: those that are, in addition, real on the edges. -/
def triangleSections (d : ℕ) : Set (ℝ × ℝ → Fin d → ℂ) :=
  {ξ | ξ ∈ triangleTargets d ∧ ∀ t : ℝ, ξ (0, t) ∈ realVectors d ∧ ξ (1, t) ∈ realVectors d}

/-- The linear forms that evaluate a section at a point of the triangle. -/
def triangleForms (d : ℕ) : Set ((ℝ × ℝ → Fin d → ℂ) → ℝ) :=
  {e | ∃ (p : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ), p ∈ triangleStrip ∧ e = fun ξ => ℓ (ξ p)}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The complex structure `K_z`, `z` the point of the disk of `p`, read in the frame of `r`. -/
def frameStructure (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (r.coframe p).comp
    ((K (stripPoint p) (r.map p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame p))

/-- The operator `ρ (∂ξ/∂s + A ∂ξ/∂t + B ξ)` of the representative `r` on the triangle, `A` being
the family `K` read in the frame. -/
def triangleOperator (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : Fin d → ℂ :=
  open Classical in
  if p ∈ triangleStrip then
    triangleWeight p • (fderivWithin ℝ ξ strip p (1, 0) +
      frameStructure r K p (fderivWithin ℝ ξ strip p (0, 1)) + r.potential p (ξ p))
  else 0

/-- The representative `r` read in the coordinates of the third end, where its operator is
`∂/∂σ + A ∂/∂τ + B'`: the map and frame are composed with `cornerPoint` and, for the derivative
`a + i b` of that map, `B' = (a - b A) B`. -/
def cornerRep (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : StripRep d X :=
  (r.map ∘ cornerPoint, r.frame ∘ cornerPoint, r.coframe ∘ cornerPoint, fun q =>
    (scaleBy (starRingEnd ℂ (cornerDerivative q)) (frameStructure r K (cornerPoint q))).comp
      (r.potential (cornerPoint q)))

/-- The representative lies over the class `ψ` of Whitney triangles connecting `x`, `y`, `v`: on
the triangle its map is a triangle of the class, its frame is smooth and invertible and carries
`ℝ^d` to the tangent spaces of `Tα` at `s = 1`, of `Tβ` at `s = 0 > t` and of `Tγ` at `s = 0 < t`,
its potential is smooth, and it has its ends at `x`, `y`, `v`, where the operator is linearised. -/
def IsOverTriangle [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
    (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (ψ : TriangleClass Tα Tβ Tγ x y v) : Prop :=
  (∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyTriangle Tα Tβ Tγ x y v u),
      Quot.mk _ ⟨u, h⟩ = ψ ∧ ∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p)) ∧
    (∀ p ∈ triangleStrip, (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _) ∧
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (triangleStrip ×ˢ univ) ∧
    ContDiffOn ℝ ∞ r.potential triangleStrip ∧
    (∀ t : ℝ, r.frame (1, t) '' realVectors d = tangentVectors Tα (r.map (1, t)) ∧
      (t < 0 → r.frame (0, t) '' realVectors d = tangentVectors Tβ (r.map (0, t))) ∧
      (0 < t → r.frame (0, t) '' realVectors d = tangentVectors Tγ (r.map (0, t)))) ∧
    r.HasEnd x (-1) ∧ r.HasEnd v 1 ∧ (cornerRep r K).HasEnd y (-1)

/-- Beyond `R` at each of the three ends the representative and the family do not depend on the
time of that end, and the family is there the path of the vertex. -/
def IsTriangleStatic (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (R : ℝ) : Prop :=
  1 ≤ R ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R,
    (r.map (s, t) = r.map (s, -R) ∧ r.frame (s, t) = r.frame (s, -R) ∧
      r.potential (s, t) = r.potential (s, -R) ∧ K (stripPoint (s, t)) = Jab s) ∧
    (r.map (s, -t) = r.map (s, R) ∧ r.frame (s, -t) = r.frame (s, R) ∧
      r.potential (s, -t) = r.potential (s, R) ∧ K (stripPoint (s, -t)) = Jac s) ∧
    (cornerRep r K).map (s, t) = (cornerRep r K).map (s, -R) ∧
      (cornerRep r K).frame (s, t) = (cornerRep r K).frame (s, -R) ∧
      (cornerRep r K).potential (s, t) = (cornerRep r K).potential (s, -R) ∧
      K (stripPoint (cornerPoint (s, t))) = Jbc s

/-- At the end `σ` of the coordinates `e` the structures of `K τ`, read in the frames of `r τ`,
settle down uniformly in `τ`, so that the leading coefficient of the operators does. -/
def HasUniformStructure (r : ℝ → StripRep d X) (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (e : ℝ × ℝ → ℝ × ℝ) (σ : ℤˣ) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
    R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
      ‖frameStructure (r τ) (K τ) (e (s, t)) - frameStructure (r τ) (K τ) (e (s, t'))‖ < ε

/-- The representatives `r τ` vary continuously with the families `K τ`, uniformly up to the three
ends, where also the structures in the frames settle down uniformly, as a norm continuous path
of their operators requires. -/
def IsContinuousTriangleFamily [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (r : ℝ → StripRep d X)
    (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (x y v : X) : Prop :=
  ContinuousOn (fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) =>
      (⟨(r a.1).map a.2.1, (r a.1).frame a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
    (Icc 0 1 ×ˢ (triangleStrip ×ˢ univ)) ∧
  ContinuousOn (fun a : ℝ × ℝ × ℝ => (r a.1).potential a.2) (Icc 0 1 ×ˢ triangleStrip) ∧
  StripRep.HasUniformEnd r x (-1) ∧ StripRep.HasUniformEnd r v 1 ∧
  StripRep.HasUniformEnd (fun τ => cornerRep (r τ) (K τ)) y (-1) ∧
  HasUniformStructure r K id (-1) ∧ HasUniformStructure r K id 1 ∧
    HasUniformStructure r K cornerPoint (-1)

end FarFloer.ContactIndependence
