import Canon.EulerStructure.Charge
import Canon.Knot.IntFramed

/-!
# The numbers of the spinᶜ structures of a rational surgery

Gukov and Manolescu number the spinᶜ structures of the surgery `S³_{p/r}(K)` on a knot by the
elements of `ℤ + (r + 1) / 2` modulo `p`.  They cut the manifold into the exterior of the knot and
the new solid torus and number the structures of the two pieces so that conjugation is negation.
Here the structures are glued from Turaev's Euler structures of the pieces.

## Main definitions

* `FurtherTheorems.SurgeryNumber.IsSurgeryNumber K p r o ψ σ b`: the spinᶜ structure `σ` has the number
  `b`.
-/

open Manifold3.IsChargeStructure
open scoped ContDiff Manifold

namespace FurtherTheorems.SurgeryNumber

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The tube `V` parametrizes the solid torus which the surgery map `ψ` with the coefficient `m / r`
glues to the exterior of the tube `U` of a knot: for integers `x` and `y` with `r x - m y = 1`, the
point `(t, e^{a + iθ})` of `V` is the image of the point `(y t - r θ, e^{a + i(x t - m θ)})` of `U`.
So its discs are bounded by `m` meridians and `r` parallels of `U`, and its core runs so that the
meridian of the knot is `r` times the core.  For `-m` and `-r` the core runs the other way. -/
def IsFillingTube (U : Knot.Tube K) (m r : ℤ)
    (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) {C : Knot.Link (𝓡 3) M 1}
    (V : Knot.Tube C) : Prop :=
  ∃ x y : ℤ, r * x - m * y = 1 ∧ ∀ t a θ : ℝ,
    V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I)))

/-- The field `u` represents the relative spinᶜ structure with the **number** `a` of the exterior of
the tube `U` of a knot: the Chern class of its Euler structure is `2 a + ε` times the meridian.
There is one such Euler structure for each sign `ε`.  Conjugation exchanges the signs and turns `a`
into `-a`, so `0` is the number of the self-conjugate structure. -/
def IsExteriorField (U : Knot.Tube K) (ε : ℤˣ) (a : ℤ)
    (u : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y) : Prop :=
  IsChargeField U (fun _ => 2 * a + ε) u

/-- The field `u` represents the relative spinᶜ structure with the **number** `a`, an element of
`ℤ + (r + 1) / 2`, of the solid torus of the tube `V`, in which the meridian of the knot runs `r`
times around: the Chern class of its Euler structure is the odd multiple `2 a - ε r` of the core,
the class of a knot which runs as many times around the solid torus.  There is one such Euler
structure for each sign `ε`.  Conjugation exchanges the signs and turns `a` into `-a`. -/
def IsSolidTorusField {C : Knot.Link (𝓡 3) M 1} (V : Knot.Tube C) (r : ℕ) (ε : ℤˣ) (a : ℚ)
    (u : ∀ x : M, TangentSpace (𝓡 3) x) : Prop :=
  ∃ (k : ℤ) (l : Knot.Link (𝓡 3) M 1) (W : Knot.Tube l) (s : ℝ → ℝ) (w : ℝ → ℂ),
    Odd k ∧ k = 2 * a - (ε : ℤ) * r ∧ Continuous s ∧ Continuous w ∧
    (∀ t, l 0 t = V 0 (s t, w t) ∧ s (t + 2 * Real.pi) = s t + k * (2 * Real.pi)) ∧
    HasChernClassOn {innerCollar V 0} (solidTorus V 0) W u

/-- The spinᶜ structure `σ` of the surgery `(M, o) = S³_{p/r}(K)`, which the map `ψ` exhibits, has
the **number** `b`, an element of `ℤ + (r + 1) / 2` which is determined modulo `p`: up to a multiple
of `p` it is `r a + a'`, where `σ` is glued from the relative spinᶜ structures with the numbers `a`
and `a'` of the exterior of `K` and of the new solid torus.  The factor is `r` because the meridian
of the knot is `r` times the core `C` of the solid torus.

In both pieces conjugation is negation of the numbers, and so it is for the structures of `M`.  The
Chern class of `σ` is `2 b C`.

The spinᶜ structures enter as smooth Euler structures.  These are the isomorphism classes of
Hermitian rank two bundles with Clifford multiplication, by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`, and
conjugation is that of bundles, by
`Checks.SeibergWitten.SpincStructure.eulerStructure_eq_conj_iff`.

See more: gukov-manolescu-two-variable-series p.42; gukov-manolescu-two-variable-series p.35
See more: turaev-surgery-formula-torsions-sw p.5
Convention: spinᶜ structures are smooth Euler structures; the source glues relative spinᶜ structures of the two pieces, each numbered so that conjugation is negation; on the boundary torus Turaev's differ from them by half a meridian, which `ε` moves from one piece to the other. -/
def IsSurgeryNumber (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (p : ℤ) (r : ℕ) (o : Manifold.Orientation (𝓡 3) M)
    (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (σ : SmoothEulerStructure (𝓡 3) M)
    (b : ℚ) : Prop :=
  ∃ (U : Knot.Tube K) (m : ℤ) (C : Knot.Link (𝓡 3) M 1) (V : Knot.Tube C) (ε : ℤˣ) (a : ℤ) (a' : ℚ)
    (u : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
    (u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x)
    (hG : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) G),
    m = p - r * (U.corePair 0).sphereLinkingNumber 0 1 ∧
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U (fun _ => m) (fun _ => r) o ψ ∧
    IsFillingTube U m r ψ V ∧
    IsExteriorField U ε a u ∧
    (∀ y ∈ U.exterior, u₀ (ψ y) = mfderiv (𝓡 3) (𝓡 3) ψ y (u y)) ∧
    IsSolidTorusField V r ε a' u₁ ∧
    IsGluedField V u₀ u₁ G ∧ SmoothEulerStructure.mk G hG = σ ∧
    ∃ n : ℤ, b = r * a + a' + p * n

end FurtherTheorems.SurgeryNumber
