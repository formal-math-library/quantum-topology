/-
Trisections of four-manifolds and their stabilisation.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.SmoothHandlebody
import Canon.Trisection.Manifold
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Trisections of four-manifolds

A trisection cuts a smooth 4-manifold into three 4-dimensional 1-handlebodies with corners along
a surface, any two of which meet in a 3-dimensional handlebody bounded by that surface.  Near a
point of the surface it looks like `ℝ²` times the three sectors `Trisection.sector c` of the
plane.

## Main definitions

* `HandleCalculus.IsTrisection g k T`: the sets `T 0`, `T 1`, `T 2` are a trisection of genus `g`
  with parameters `k`.
* `HandleCalculus.IsStabilisation o T T'`: the trisection `T'` is a connected sum of `T` with a
  trisection of genus one of the 4-sphere, at a point of the surface.
-/

open Set Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The points of `ℝ⁴` with the last two coordinates in the sector `c` of the plane. -/
def sectorBlock (c : Fin 3) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | !₂[x 2, x 3] ∈ Trisection.sector c}

/-- The map of `ℝ⁴` which keeps the first two coordinates and the length of the last two, and
sends the angle `θ` of the last two to `2π c / 3 + 2 θ / 3`.  On the half space `0 ≤ x 3` it is
the closing of a straight angle to the corner of the sector `c`. -/
def cornerMap (c : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0, x 1,
    ‖(⟨x 2, x 3⟩ : ℂ)‖ * Real.cos (2 * π * (c : ℝ) / 3 + 2 * Complex.arg ⟨x 2, x 3⟩ / 3),
    ‖(⟨x 2, x 3⟩ : ℂ)‖ * Real.sin (2 * π * (c : ℝ) / 3 + 2 * Complex.arg ⟨x 2, x 3⟩ / 3)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The map `φ` is a chart in which the three sets `T c` are the three sector blocks: an open
embedding of `ℝ⁴` which is a local diffeomorphism. -/
def IsTrisectionChart (T : Fin 3 → Set M) (φ : EuclideanSpace ℝ (Fin 4) → M) : Prop :=
  IsOpenEmbedding φ ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ ∧ ∀ c, φ ⁻¹' T c = sectorBlock c

/-- The three subsets `T 0`, `T 1`, `T 2` of the smooth 4-manifold `M` form a **trisection** of
genus `g` with parameters `k 0`, `k 1`, `k 2`.

* They cover `M`.
* Each `T c` is the boundary connected sum `Trisection.model (k c)` of `k c` copies of `S¹ × B³`
  after its corner is smoothed: a continuous bijection of the model onto `T c` is a local
  diffeomorphism away from the points over the triple intersection `⋂ c, T c`, and at such a
  point it reads, in a boundary chart of the model and a chart of `M` in which the sets are the
  three sector blocks, as the closing of the straight angle to the sector.
* The intersection of two of the sets is a smoothly embedded handlebody of genus `g`, whose
  boundary is the triple intersection.

So the triple intersection is a closed connected surface of genus `g`.

See more: standard notion (Gay–Kirby 2016, Trisecting 4-manifolds, Definition 1)
Convention: `k c` may differ with `c`, as each piece is some boundary connected sum of copies of `S¹ × B³`; balanced trisections have `k` constant. Corners are smoothed by charts in which the three pieces are the sectors of angle `2π/3`. -/
structure IsTrisection [IsManifold (𝓡 4) ∞ M] (g : ℕ) (k : Fin 3 → ℕ) (T : Fin 3 → Set M) :
    Prop where
  /-- The three pieces cover the manifold. -/
  iUnion_eq : ⋃ c, T c = univ
  /-- Each piece is a 1-handlebody after smoothing its corner along the triple intersection. -/
  piece : ∀ c, ∃ f : EuclideanSpace ℝ (Fin 4) → M,
    ContinuousOn f (Trisection.model (k c)) ∧ InjOn f (Trisection.model (k c)) ∧
    f '' Trisection.model (k c) = T c ∧
    IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model (k c) \ f ⁻¹' ⋂ c', T c') ∧
    ∀ q ∈ Trisection.model (k c), f q ∈ ⋂ c', T c' →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k c) = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x)
  /-- The intersection of two pieces is a handlebody bounded by the triple intersection. -/
  inter : ∀ c : Fin 3, ∃ (h : EuclideanSpace ℝ (Fin 3) → M)
      (U : Set (EuclideanSpace ℝ (Fin 3))),
    IsOpen U ∧ Manifold3.smoothHandlebody g ⊆ U ∧ ContMDiffOn (𝓡 3) (𝓡 4) ∞ h U ∧
    (∀ x ∈ Manifold3.smoothHandlebody g, Function.Injective (mfderiv (𝓡 3) (𝓡 4) h x)) ∧
    InjOn h (Manifold3.smoothHandlebody g) ∧
    h '' Manifold3.smoothHandlebody g = T (c + 2) ∩ T c ∧
    h '' frontier (Manifold3.smoothHandlebody g) = ⋂ c', T c'

variable [IsManifold (𝓡 4) ∞ M]

/-- The three sets `T'` are obtained from `T` by one **stabilisation** in the oriented 4-manifold
`(M, o)`: they are the connected sum of `T` with a trisection of genus one of the 4-sphere at a
point of the surface.  The two balls are charts `φ` and `ψ` in which the sets are the three
sector blocks, `φ` preserving and `ψ` reversing the orientation; `M` is covered by the images of
`M` without `φ 0` and of the sphere without `ψ 0`, matched on the punctured balls by the
inversion, which carries each sector block to itself, and each piece of `T'` is made of the
corresponding pieces of `T` and of the sphere.

See more: standard notion (Gay–Kirby 2016, Trisecting 4-manifolds, the stabilisation in Theorem 11; Meier–Schirmer–Zupan 2016, §2, for the three summands)
Convention: the sum of `M` and the sphere is identified with `M` by any orientation-preserving diffeomorphism, so `T'` is determined up to those of `M`; a trisection of genus one of the 4-sphere has one `k c` equal to `1` and the other two `0`, the three choices of `c` giving the three of them. -/
def IsStabilisation (o : Manifold.Orientation (𝓡 4) M) (T T' : Fin 3 → Set M) : Prop :=
  ∃ (i : Fin 3) (T₀ : Fin 3 → Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
    (φ : EuclideanSpace ℝ (Fin 4) → M)
    (ψ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (j : M → M) (j₀ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → M),
    IsTrisection 1 (Pi.single i 1) T₀ ∧ IsTrisectionChart T φ ∧ IsTrisectionChart T₀ ψ ∧
    (∃ oE : Orientation ℝ (EuclideanSpace ℝ (Fin 4))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
      (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ ∧
        (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses (Manifold.sphereOrientation 4) ψ) ∧
    IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ j {φ 0}ᶜ ∧ InjOn j {φ 0}ᶜ ∧
    IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ j₀ {ψ 0}ᶜ ∧ InjOn j₀ {ψ 0}ᶜ ∧
    (∀ x, x ≠ φ 0 → o.PreservesAt o j x) ∧
    (∀ y, y ≠ ψ 0 → (Manifold.sphereOrientation 4).PreservesAt o j₀ y) ∧
    j '' {φ 0}ᶜ ∪ j₀ '' {ψ 0}ᶜ = univ ∧
    j '' {φ 0}ᶜ ∩ j₀ '' {ψ 0}ᶜ = j '' (φ '' {0}ᶜ) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 →
      j (φ x) = j₀ (ψ (EuclideanGeometry.inversion 0 1 x))) ∧
    ∀ c, T' c = j '' (T c \ {φ 0}) ∪ j₀ '' (T₀ c \ {ψ 0})

end HandleCalculus
