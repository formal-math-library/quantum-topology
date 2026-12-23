/-
Weak and strong admissibility of a pointed Heegaard diagram for a Spin^c structure.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.SeibergWitten.TuraevClass

/-!
# Admissibility for a `Spin^c` structure

A periodic domain `P` of a pointed Heegaard diagram of a closed oriented three-manifold `Y` gives
a class `H(P) ∈ H₂(Y)`: close it by the attaching discs.  Its Poincaré dual is the class of a map
`θ` to the circle, which lifts to real functions on the two handlebodies cut along their discs
with difference `P` on the surface.  So the number `⟨c₁(s), H(P)⟩` is twice the degree of the
map `(θ, n)` to `S¹ × S²`, with `n` the direction of a field of the class `s`.

## Main definitions

* `HeegaardFloer.HasChernPairing o H₁ H₂ α β φ s k`: `⟨c₁(s), H(φ)⟩ = k`.
* `HeegaardFloer.IsWeaklyAdmissible`, `HeegaardFloer.IsStronglyAdmissible`: the two conditions of
  admissibility for `s`.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}

namespace HasChernPairing

/-- The maps `F i` are disjoint discs embedded in the piece `H`, each meeting the other piece `H'`
exactly along its boundary, the `i`-th circle. -/
def IsDiscSystem (H H' : Set M) (c : Fin g → Circle → M)
    (F : Fin g → Metric.closedBall (0 : ℂ) 1 → M) : Prop :=
  (∀ i, Topology.IsEmbedding (F i) ∧ range (F i) ⊆ H ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, F i z ∈ H' ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F i z = c i u) ∧
  Pairwise fun i j => Disjoint (range (F i)) (range (F j))

/-- The circle-valued function `θ` is Poincaré dual to the class of the domain `φ` closed by
discs: on the two pieces cut along systems of discs it has continuous real lifts `f₁`, `f₂` with
`f₁ - f₂ = φ` on the surface off the circles.  So along a loop that crosses the surface upwards at
`p` and downwards at a point of multiplicity zero it winds `φ p` times. -/
def IsDual (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (φ : M → ℤ) (θ : M → ℂ) : Prop :=
  ∃ (F₁ F₂ : Fin g → Metric.closedBall (0 : ℂ) 1 → M) (f₁ f₂ : M → ℝ),
    IsDiscSystem H₁ H₂ α F₁ ∧ IsDiscSystem H₂ H₁ β F₂ ∧
    ContinuousOn f₁ (H₁ \ ⋃ i, range (F₁ i)) ∧ ContinuousOn f₂ (H₂ \ ⋃ i, range (F₂ i)) ∧
    (∀ y ∈ H₁ \ ⋃ i, range (F₁ i), θ y = Circle.exp (2 * Real.pi * f₁ y)) ∧
    (∀ y ∈ H₂ \ ⋃ i, range (F₂ i), θ y = Circle.exp (2 * Real.pi * f₂ y)) ∧
    ∀ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), f₁ y - f₂ y = φ y

end HasChernPairing

open HasChernPairing in
/-- The integer `k` is the value `⟨c₁(s), H(φ)⟩` of the first Chern class of the `Spin^c`
structure `s` on the class in `H₂(M; ℤ)` of the periodic domain `φ` of the diagram with surface
`H₁ ∩ H₂`.  That is `HeegaardFloer.hasChernPairing_iff_firstChernClass`: there `c₁(s)` is the first
Chern class of the planes orthogonal to a field of class `s`, and `H(φ)` is the class of the domain
closed by attaching discs.  The definition reads this value on maps: for a positive frame, a smooth
field `u` of class `s` and a smooth map `θ` to the circle Poincaré dual to `H(φ)`, it is twice the
degree of `(θ, u / |u|) : M → S¹ × S²`.  `Spin^c` structures are classes of vector fields without
zeros; these are the isomorphism classes of Hermitian rank two bundles with Clifford multiplication,
by `Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`.  Each class `s`
and each periodic domain of a pointed diagram with one basepoint have exactly one such `k`
(`HeegaardFloer.existsUnique_hasChernPairing`).

See more: ozsvath-szabo-holomorphic-disks p.37 ; ozsvath-szabo-holomorphic-disks p.15
Convention: `c₁(s)` is the Euler class of the plane bundle orthogonal to `u`, with `(u, plane)` positive; `H(φ)` is oriented as the surface, the boundary of `H₁`; the class is carried by its dual map to the circle; that the value exists and depends on no choice is not part of the definition. -/
def HasChernPairing (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (φ : M → ℤ) (s : Manifold.VectorFieldClass (𝓡 3) M) (k : ℤ) :
    Prop :=
  ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace (𝓡 3) x)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) (θ : M → ℂ),
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    Manifold.VectorFieldClass.mk u hu = s ∧
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧ (∀ x, ‖θ x‖ = 1) ∧ IsDual H₁ H₂ α β φ θ ∧
    (k : ℝ) = 2 * SeibergWitten.IsTuraevClass.degree o he θ u

/-- The pointed diagram is *weakly admissible* for the `Spin^c` structure `s`: every periodic
domain that is not zero and has `⟨c₁(s), H(φ)⟩ = 0` has both a positive and a negative
multiplicity. This is the condition on the value of the first Chern class of `s` on the homology
class of `φ` (`HeegaardFloer.isWeaklyAdmissible_iff_firstChernClass`). The periodic domains may be
taken to be zero off the surface and on the circles: `Checks.DomainSupport.isWeaklyAdmissible_iff`.

See more: ozsvath-szabo-holomorphic-disks p.37
Convention: for one basepoint `z`; domains are functions, of which only the values on the surface off the circles count. -/
def IsWeaklyAdmissible (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (z : M) (s : Manifold.VectorFieldClass (𝓡 3) M) : Prop :=
  ∀ φ : M → ℤ,
    Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β) {z} φ →
    (∃ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y ≠ 0) →
    HasChernPairing o H₁ H₂ α β φ s 0 →
      (∃ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), 0 < φ y) ∧
        ∃ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y < 0

/-- The pointed diagram is *strongly admissible* for the `Spin^c` structure `s`: every periodic
domain that is not zero and has `⟨c₁(s), H(φ)⟩ = 2 n ≥ 0` has a multiplicity greater than `n`. This
is the condition on the value of the first Chern class of `s` on the homology class of `φ`
(`HeegaardFloer.isStronglyAdmissible_iff_firstChernClass`). The periodic domains may be taken to be
zero off the surface and on the circles: `Checks.DomainSupport.isStronglyAdmissible_iff`. When `s`
pairs to zero with every domain this is weak admissibility, by
`FloerAnalysis.SpinAdmissible.isStronglyAdmissible_iff_isWeaklyAdmissible_torsion`.

See more: ozsvath-szabo-holomorphic-disks p.37
Convention: for one basepoint `z`; domains are functions, of which only the values on the surface off the circles count. -/
def IsStronglyAdmissible (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (z : M) (s : Manifold.VectorFieldClass (𝓡 3) M) : Prop :=
  ∀ φ : M → ℤ,
    Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β) {z} φ →
    (∃ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y ≠ 0) →
    ∀ n : ℕ, HasChernPairing o H₁ H₂ α β φ s (2 * n) →
      ∃ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), (n : ℤ) < φ y

end HeegaardFloer
