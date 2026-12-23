/-
The signs of the configurations over the triangle classes of index one of all multiplicities.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.Triangle.SignedConfigurations
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap

/-!
# Signed configurations in all classes

A configuration of a disc of index one next to a rigid triangle has the sign that a system of
orientations of triangles gives it, whatever the multiplicities of the two classes.  Signed ends in
all classes mean that these signs add up to zero over each class of index one.

## Main definitions

* `FarFloer.Signs.Degeneration.classConfigurationSign`: the sign.
* `FarFloer.Signs.Degeneration.HasSignedClassBreakings`: the signed ends in all classes.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)

noncomputable section

namespace FarFloer.Signs.Degeneration

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus a ∩ torus b)} (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- The sign of a configuration of any multiplicities. -/
def classConfigurationSign {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)}
    {v : ↥(torus a ∩ torus c)} : MinusTriangle.Configurations a b c Jab Jbc Jac K x y v → ℤ :=
  configurationSign
    (DA := fun x x' : ↥(torus a ∩ torus b) => MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk a b Jab (x : SymmetricProductSpace S d) x')
    (DB := fun y y' : ↥(torus b ∩ torus c) => MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk b c Jbc (y : SymmetricProductSpace S d) y')
    (DC := fun v v' : ↥(torus a ∩ torus c) => MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk a c Jac (v : SymmetricProductSpace S d) v')
    (N := fun x y v => MinusTriangle.RigidTriangles a b c K (x : SymmetricProductSpace S d) y v)
    (fun x x' O => oab.diskSign (x := x) (y := x') Jab O.1.1 O.2.1)
    (fun y y' O => obc.diskSign (x := y) (y := y') Jbc O.1.1 O.2.1)
    (fun v v' O => oac.diskSign (x := v) (y := v') Jac O.1.1 O.2.1)
    (fun x y v A => o.triangleSign (x := x) (y := y) (v := v) K A.1.1 A.2.1)
    (fun x => (-1) ^ (o.degree x).val) x y v

/-- **Signed ends in all classes**: over each class of index one the signs of the configurations
add up to zero. -/
def HasSignedClassBreakings : Prop :=
  ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v),
    IsTriangleIndex a b c ψ 1 →
    ∑ᶠ t : {t // MinusTriangle.glue a b c Jab Jbc Jac K x y v t = ψ},
      classConfigurationSign o K t.1 = 0

end FarFloer.Signs.Degeneration

end
