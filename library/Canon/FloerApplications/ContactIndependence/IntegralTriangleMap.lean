/-
Triangle maps with signs: the top generator over the integers and the coefficients of the maps.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Published2.RegularPath

/-!
# Triangle maps over the integers

For two families of circles that give, with the basepoint, a diagram of a connected sum of copies
of `S¹ × S²`, and a system of orientations whose top group is infinite cyclic, the top generator
over the integers is a cycle whose class generates that group.  Put in one corner of a triangle it
gives, with a coherent orientation of the triangles, a map of complexes over the integers.

## Main definitions

* `FarFloer.ContactIndependence.IsIntegralTopGenerator`: the cycles representing `± Θ` over `ℤ`.
* `FarFloer.ContactIndependence.middleCoefficient`: the coefficients of `x ↦ f(x ⊗ θ)`.
* `FarFloer.ContactIndependence.firstCoefficient`: the coefficients of `x ↦ f(θ ⊗ x)`.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.ContactIndependence

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The paths of nearly symmetric structures for an open set and a metric. -/
abbrev nearlySymmetricFor (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) :
    Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
  {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J}

/-- The families over the triangle with given paths at the vertices, for some size `T` of the
corners; as corners shrink when `T` grows, sizes `T ≥ 1` give all of them. -/
def triangleFamilies (a b c : Fin d → Set S) (B : Set S) (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
  {K | ∃ T : ℝ, IsTriangleFamily a b c B V g Jab Jbc Jac T K}

section Top

variable (a b : Fin d → Set S) (z : S)

/-- The differential over `ℤ` of the complex `CF^{≤0}(a, b)` for the signs of `o`. -/
def signedNonPositiveDifferential
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    (↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) →ₗ[ℤ]
      (↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) :=
  levelDifferential (fun x y : ↥(torus a ∩ torus b) =>
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk a b z J
      (x : SymmetricProductSpace S d) y
      (fun φ O => CoherentOrientation.diskSign o (x := x) (y := y) J φ O)) (Set.Iic 0)

/-- The chain `v` is supported on pairs `[y, i]` with `y` torsion and of degree `e`. -/
def IsHomogeneousTorsionChain (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ)
    (v : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) : Prop :=
  ∀ p ∈ v.support, IsTorsionGenerator a b z p.1 ∧ M p.1 + 2 * (p.2 : ℤ) = e

/-- The chain `θ` of `CF^{≤0}(a, b)` over the integers, for the orientations `o`, *represents a top
generator* `± Θ` in the torsion structure `s₀`: for crossing circles its class generates the last
non-zero group of `HF^{≤0}(a, b, s₀)`, an infinite cyclic one, by
`FarFloer.ContactIndependence.isIntegralTopGenerator_iff`.  Two families of circles in the position
that a triple subordinate to a knot has, with suitable orientations, have one, an intersection
point: `Supplements.ContactIndependence.exists_signedTop`.  The complex is that of the path `J`, a
regular path of nearly symmetric almost complex structures for the marked points `B`, as generic
ones are; for an admissible diagram `∂² = 0` on its torsion generators.  All torsion generators are
in one `Spin^c` structure, so that their relative grading `M` is fixed up to one constant; `θ` is a
cycle of torsion generators of one degree `e` no non-zero multiple of which is a boundary; every
such cycle of degree `e` is homologous to a multiple of it; and every such cycle of higher degree is
a boundary.

See more: ozsvath-szabo-holomorphic-disks p.84 ; jtz-naturality-mapping-class p.99
Convention: levels i ≤ 0, HF⁻ up to U; meant for admissible (a, b) and generic J, where counts are finite and ∂² = 0; of this only that J is regular is asked, an infinite count reading 0 with no claim there; for sums of S¹ × S² only the standard orientations and one torsion structure have such θ; existence is a theorem. θ is any cycle of the class, where the source takes an intersection point; for admissible (a, b), ∂² = 0 at each J allowed here (proved). -/
def IsIntegralTopGenerator (B : Set S) {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) : Prop :=
  Published2.RegularPath.IsRegular a b B V g J ∧
  (∀ y y', IsTorsionGenerator a b z y → IsTorsionGenerator a b z y' →
    AreInOneSpinClass a b z y y') ∧
  ∃ (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ),
    IsTorsionDegree a b z M ∧ IsHomogeneousTorsionChain a b z M e θ ∧
    signedNonPositiveDifferential a b z o J θ = 0 ∧
    (∀ k : ℤ, k • θ ∈ LinearMap.range (signedNonPositiveDifferential a b z o J) → k = 0) ∧
    (∀ θ', IsHomogeneousTorsionChain a b z M e θ' →
      signedNonPositiveDifferential a b z o J θ' = 0 →
        ∃ k : ℤ, θ' - k • θ ∈ LinearMap.range (signedNonPositiveDifferential a b z o J)) ∧
    ∀ (e' : ℤ) (θ' : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ),
      e < e' → IsHomogeneousTorsionChain a b z M e' θ' →
        signedNonPositiveDifferential a b z o J θ' = 0 →
          θ' ∈ LinearMap.range (signedNonPositiveDifferential a b z o J)

end Top

section Coefficient

variable {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {P : Set ↥(torus a ∩ torus b)} {S' : Type*} [TopologicalSpace S'] {d' : ℕ}

open Classical in
/-- The coefficient at `y` and `n` of `[x, i] ↦ f([x, i] ⊗ θ)`, read through the identification
`h` of the surfaces with the signs `ε` at the generators: the sum over the terms `k [q, j]` of `θ`
and the points `v` carried to `y` of `ε v` times `k` times the signed number of triangles
connecting `x`, `q`, `v` with multiplicity `n + j`. -/
def middleCoefficient (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 P) (z : S)
    (L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (h : S → S')
    (θ : ↥(torus b ∩ torus c) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) (ε : ↥(torus a ∩ torus c) → ℤˣ)
    (x : ↥(torus a ∩ torus b)) (y : SymmetricProductSpace S' d') (n : ℤ) : ℤ :=
  ∑ᶠ v : ↥(torus a ∩ torus c),
    if Carries h v.1 y then
      (ε v : ℤ) * θ.sum fun q k => k * τ.levelCount z L x q.1 v (n + (q.2 : ℤ))
    else 0

open Classical in
/-- The coefficient at `y` and `n` of `[x, i] ↦ f(θ ⊗ [x, i])`, read in the same way: the chain
`θ` is in the first corner and `x` in the middle one. -/
def firstCoefficient (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 P) (z : S)
    (L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (h : S → S')
    (θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) (ε : ↥(torus a ∩ torus c) → ℤˣ)
    (x : ↥(torus b ∩ torus c)) (y : SymmetricProductSpace S' d') (n : ℤ) : ℤ :=
  ∑ᶠ v : ↥(torus a ∩ torus c),
    if Carries h v.1 y then
      (ε v : ℤ) * θ.sum fun q k => k * τ.levelCount z L q.1 x v (n + (q.2 : ℤ))
    else 0

end Coefficient

end FarFloer.ContactIndependence

end
