/-
Orders, windings and intersections of holomorphic curves in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.EmbeddedContact.Index.IntersectionExists
import Canon.Lemmas.FloerApplications.Taubes.SurfaceOperator

/-!
# Holomorphic curves and their translates

A holomorphic curve in a symplectisation is compared with its translates.  The contact part of its
derivative has isolated zeros of positive order, if the curve is not the cylinder over a closed
orbit, and near a puncture it turns as often as the curve turns round the orbit.  Near the
puncture the curve is a graph in coordinates near the orbit, and two curves with ends at one orbit
meet their pushed copies there as often as their strands turn round each other.

The winding numbers of negative ends are those of positive ones after the line has been turned
about.

## Main definitions

* `EmbeddedContact.HasContactOrder α J u z m`: the contact part of the derivative of `u` has the
  order `m` at `z`.
* `EmbeddedContact.HasEndWinding α J ψ u p w`: at the puncture `p` the curve `u` turns `w` times.
* `EmbeddedContact.IsVerticalAt α u z`: this part of the derivative vanishes at `z`.
* `EmbeddedContact.IsOrbitCylinder α u`: the curve is the cylinder over a closed orbit.
* `EmbeddedContact.IsFramedTube α J ψ γ T Ψ K`: coordinates near an orbit that fit `ψ`.
* `EmbeddedContact.IsGraphEnd T Ψ K u p σ a h`: near `p` the curve is the graph of `h`.
* `EmbeddedContact.HasEndNumber α ψ u v p p' k`: near `p` and `p'` the surface `u` meets the pushed
  surface `v` just `k` times.
* `EmbeddedContact.HasCurveIndex α J u n`: the curve `u` has the Fredholm index `n`.
-/

open Filter Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (ψ : (x : M) → TangentSpace (𝓡 3) x) (u v : Parametrisation M)

/-- The contact part of the derivative of `u` at the point with the coordinate `ζ` in the chart at
`z`, in the direction `h` and in the frame `ψ`. -/
def contactDeriv (z : u.Domain) (ζ h : ℂ) : ℂ :=
  frameCoord α J ψ (u.map ((chartAt ℂ z).symm ζ)).2
    ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun ζ => (u.map ((chartAt ℂ z).symm ζ)).2) ζ) h)

/-- The contact part of the derivative of `u` has the order `m` at `z`, in a frame near `u z`. -/
def HasContactOrder (z : u.Domain) (m : ℤ) : Prop :=
  ∃ ψ : (x : M) → TangentSpace (𝓡 3) x, IsFrameOn α ψ {(u.map z).2} ∧
    (∀ᶠ y in 𝓝 (u.map z).2, α y (fun _ => ψ y) = 0) ∧
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) (u.map z).2 ∧
    HasOrder (fun ζ => contactDeriv α J ψ u z ζ 1) (chartAt ℂ z z) m

/-- At the puncture `p` the contact part of the radial derivative of `u` turns `w` times in the
frame `ψ`, as the point goes round the puncture clockwise. -/
def HasEndWinding (p : u.Domain) (w : ℤ) : Prop :=
  HasOrder (fun ζ => contactDeriv α J ψ u p ζ (ζ - chartAt ℂ p p)) (chartAt ℂ p p) (-w)

/-- At `z` the derivative of `u` is tangent to the cylinder over a trajectory of the Reeb field. -/
def IsVerticalAt (z : u.Domain) : Prop :=
  ∀ (h : ℂ) (w : EuclideanSpace ℝ (Fin 3)),
    Manifold.extDeriv (𝓡 3) α (u.map z).2 ![u.projDeriv z h, w] = 0

/-- The image of `u` is the cylinder over a closed orbit. -/
def IsOrbitCylinder : Prop :=
  ∃ C ∈ reebOrbits α, u.image = univ ×ˢ C

/-- The tube `Ψ` about the orbit `γ` of period `T` has the direction `ψ` for its first normal
coordinate. -/
structure IsFramedTube (γ : ℝ → M) (T : ℝ) (Ψ : ℝ × ℂ → M)
    (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) : Prop where
  isReebOrbit : IsReebOrbit α γ T
  isTube : Ends.IsTube (FarFloer.Taubes.complexStructure α J) γ T Ψ K
  exists_smul (θ : ℝ) : ∃ c : ℝ, 0 < c ∧ (Ends.tubeDeriv T Ψ (θ, 0) (0, 0, 1)).2 = c • ψ (γ (T * θ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Near the puncture `p`, an end of sign `σ` at the `a`-fold cover of an orbit of period `T`, the
curve `u` is the graph of `h` in the coordinates `Ψ` near the orbit, in which the structure is
`K`. -/
structure IsGraphEnd (T : ℝ) (Ψ : ℝ × ℂ → M) (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ)
    (u : Parametrisation M) (p : u.Domain) (σ : ℤˣ) (a : ℕ) (h : ℝ × ℝ → ℂ) : Prop where
  pos : 0 < a
  exists_hasDecay : ∃ δ > 0, Ends.HasDecay δ h
  exists_isSheet : ∃ (s₀ t₀ : ℝ) (w : ℝ × ℝ → ℝ × ℝ × ℂ),
    Ends.IsHalfCylinder (Ends.pulledBack (σ * a) K) s₀ w ∧ Ends.IsSheet w h ∧
      ∀ z : ℝ × ℝ, s₀ < z.1 → u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀)) =
        ((σ : ℤ) * (a * T * (w z).1), Ψ ((σ : ℤ) * (a * (w z).2.1), (w z).2.2))

/-- Near the punctures `p` and `p'` the surfaces `u` and `v` do not meet, and `u` meets the surface
`v`, pushed a little in the direction `ψ`, just `k` times. -/
def HasEndNumber (p : u.Domain) (p' : v.Domain) (k : ℤ) : Prop :=
  (∃ N ∈ 𝓝 p, ∃ N' ∈ 𝓝 p', ∀ z ∈ N \ {p}, ∀ w ∈ N' \ {p'}, u.map z ≠ v.map w) ∧
    ∀ P, IsMotion P ψ → ∀ N ∈ 𝓝 p, ∀ N' ∈ 𝓝 p', ∃ U ⊆ N, ∃ U' ⊆ N', IsOpen U ∧ IsOpen U' ∧ p ∈ U ∧
      p' ∈ U' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        HasIntersectionNumber α ((U \ {p}) ×ˢ (U' \ {p'})) u.map (v.moved (P ε)) k

/-- The curve `u` has the *Fredholm index* `n`: twice the relative Chern number, less the Euler
number of the punctured surface, plus the indices of the orbits at the ends, with signs. -/
def HasCurveIndex (n : ℤ) : Prop :=
  ∃ (ψ : (x : M) → TangentSpace (𝓡 3) x) (σ : u.Domain → ℤˣ) (C : u.Domain → Set M)
    (a : u.Domain → ℕ) (l i : u.Domain → ℤ) (X : u.Domain → ℂ) (c : ℤ),
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) ∧
    (∀ x, α x (fun _ => ψ x) = 0) ∧
    (∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (a p) ∧ HasOrbitIndex α J ψ (C p) (a p) (i p)) ∧
    FarFloer.Taubes.IsSurfaceField u σ l X ∧ HasRelativeChernNumber α ψ u c ∧
    n = 2 * c + ∑ p ∈ u.punctures, (σ p : ℤ) * (l p + i p)

end EmbeddedContact
