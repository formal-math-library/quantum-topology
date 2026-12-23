/-
Complex structures on Heegaard surfaces, and pointed Heegaard diagrams with such a structure.
-/
import Canon.Manifold3.HeegaardCode
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Heegaard diagrams with a complex structure

The holomorphic disks of Heegaard Floer homology live in a symmetric product of the Heegaard
surface of a Heegaard diagram, which for this purpose carries a complex structure.  A complex
structure `j` on the Heegaard surface `Σ` is given here by the Riemann surface `(Σ, j)`: a
Riemann surface `S` with a smooth embedding `ι` onto the Heegaard surface, which respects the
orientations.

## Main definitions

* `HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂ ι`: the smooth embedding `ι` of the Riemann
  surface `S` is a complex structure on the oriented Heegaard surface of `(H₁, H₂)`.
* `HeegaardFloer.IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι`: `(H₁, H₂, α, β, w)` is a pointed
  Heegaard diagram whose circles are smooth and in general position, with the complex structure
  `ι` on its Heegaard surface.
* `HeegaardFloer.velocity c s`: the velocity of a closed curve on a Riemann surface, in the
  chart at its point.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The velocity of the closed curve `c` on the Riemann surface `S` at the parameter `s`, in the
chart of `S` at the point `c s`: the derivative at `θ = 0` of `θ ↦ c (s e^{iθ})` read in that
chart. -/
noncomputable def velocity (c : Circle → S) (s : Circle) : ℂ :=
  deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0

/-- A *complex structure on the Heegaard surface* `H₁ ∩ H₂` of the Heegaard splitting `(H₁, H₂)`
of genus `g` of the oriented three-manifold `M`, given as the Riemann surface `S` that it makes
of the surface and the inclusion `ι` of that surface in `M`.

Here `S` is a complex manifold of dimension one.  The condition is: `(H₁, H₂)` is a Heegaard
splitting of genus `g`; `ι` is a smooth embedding of `S`, as a real surface, into `M` (a
topological embedding which is smooth and has an injective derivative at every point) with image
the Heegaard surface; and the orientation of `S` as a complex curve is that of the Heegaard surface
as the boundary of `H₁`: whenever the images of two closed curves `c` and `c'` of `S` cross with
a sign `ε` in `M`, at parameters where both curves have a non-zero velocity, the velocity of `c`
followed by that of `c'` is a positive frame of `S` if `ε = 1` and a negative one if `ε = -1`.

The curves `c`, `c'` are arbitrary, so the orientations are compared wherever two curves on the
surface cross, whether or not circles of a diagram are chosen on it.

See more: ozsvath-szabo-holomorphic-disks p.8 ; ozsvath-szabo-holomorphic-disks p.5
Convention: a complex structure `j` on `Σ` is given by the Riemann surface `(Σ, j)` and its inclusion in `M`; `j` induces the orientation of `Σ` as the boundary of `H₁`, which is read from the signs of crossings of curves on the surface. -/
structure IsSurfaceComplexStructure [T2Space M] [IsManifold 𝓘(ℂ) ω S]
    (o : Manifold.Orientation I M) (g : ℕ) (H₁ H₂ : Set M) (ι : S → M) : Prop where
  /-- The two pieces form a Heegaard splitting of genus `g`. -/
  isHeegaardSplitting : Manifold3.IsHeegaardSplitting g H₁ H₂
  /-- The map `ι` is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding ι
  /-- The map `ι` is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) I ∞ ι
  /-- The derivative of `ι` is injective at every point. -/
  injective_mfderiv : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I ι x)
  /-- The image of `ι` is the Heegaard surface. -/
  range_eq : Set.range ι = H₁ ∩ H₂
  /-- The complex orientation is the orientation of the surface as the boundary of `H₁`. -/
  frame : ∀ (c c' : Circle → S) (s t : Circle) (ε : ℤˣ), velocity c s ≠ 0 → velocity c' t ≠ 0 →
    Manifold3.IsHeegaardCrossing o H₁ H₂ (ι ∘ c) (ι ∘ c') s t ε →
      0 < ((ε : ℤ) : ℝ) * ((starRingEnd ℂ) (velocity c s) * velocity c' t).im

/-- A *pointed Heegaard diagram in general position with a complex structure on its surface*:
the data from which Heegaard Floer complexes are defined, before the almost complex structures
on the symmetric product are chosen.  In the oriented three-manifold `M`, the handlebodies `H₁`,
`H₂` with the circles `α`, `β` and the basepoints `w` form a pointed Heegaard diagram of genus
`g` with `k` basepoints; every circle is a smoothly embedded circle of `M`; every `α i` crosses
every `β j` transversally, so that each of their common points is a crossing with a sign in
`M`; and `ι` is a complex structure on the Heegaard surface `H₁ ∩ H₂`.

The circles are not part of the data a second time: as curves of the Riemann surface `S` they
are the preimages under `ι` of the circles `α i`, `β j`.

See more: ozsvath-szabo-holomorphic-disks p.33 ; ozsvath-szabo-holomorphic-disks p.20
Convention: `k` basepoints, for the source's one; any genus and any three-manifold, not only positive genus and rational homology spheres; no genericity is asked of the complex structure; general position means smooth circles meeting transversally. -/
structure IsComplexHeegaardDiagram [T2Space M] [IsManifold 𝓘(ℂ) ω S]
    (o : Manifold.Orientation I M) (g k : ℕ)
    (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M) (ι : S → M) :
    Prop where
  /-- The data form a pointed Heegaard diagram. -/
  isPointed : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w
  /-- The map `ι` is a complex structure on the Heegaard surface. -/
  complexStructure : IsSurfaceComplexStructure o g H₁ H₂ ι
  /-- The lower circles are smoothly embedded. -/
  lower_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) I ∞ (α i)
  /-- The upper circles are smoothly embedded. -/
  upper_isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) I ∞ (β j)
  /-- A lower and an upper circle cross transversally at every common point. -/
  exists_crossing : ∀ (i j : Fin (g + k - 1)) (s t : Circle), α i s = β j t →
    ∃ ε : ℤˣ, Manifold3.IsHeegaardCrossing o H₁ H₂ (α i) (β j) s t ε

end HeegaardFloer
