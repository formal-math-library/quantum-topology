/-
Kuperberg's invariant from a Heegaard diagram on a collared surface.
-/
import Canon.Bordism.Basic
import Canon.Export.Invariant.KuperbergBracket
import Canon.Export.Invariant.SplittingSurfaceCollar
import Canon.Kuperberg.Invariant
import Canon.Manifold.Orientation
import Canon.Manifold3.HeegaardSplitting
import Canon.Surface.ClosedOriented
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Kuperberg's invariant from a Heegaard diagram

The bracket of a diagram on a surface that is placed as the Heegaard surface of a 3-manifold
computes the invariant of that manifold and of every manifold diffeomorphic to it.
-/

open scoped Manifold ContDiff
open Set

namespace Export

/-- Let `H` be a finite-dimensional Hopf algebra over a field `k`, involutory and of dimension
not zero in `k`. Let `α`, `β` be `g` curves each on a closed oriented surface `S` of genus `g`,
and let `(U, V)` be a genus-`g` Heegaard splitting of the closed oriented 3-manifold `M`
(`BordismB.ClosedOrientedManifold 3`). The
surface is placed on the splitting surface by `p ↦ C (p, 0)`, for an oriented collar `C` of that
surface with low side `U`; this says that the placement preserves the orientation of the surface,
as the boundary of `U`. The placed curves, parametrised as `a` and
`b`, form a Heegaard diagram, so bound disc systems in `U` and in `V`, cross transversally, and
have the bracket `z`. Then, for every closed oriented `M'` with an orientation-preserving
diffeomorphism from `M`, a scalar is Kuperberg's invariant of `M'` exactly when it is
`(dim H) ^ (-g) * z`.

Catalogue: qt-thm-w-export-iskuperberginvariant-of-node
Convention: `H` is involutory and `dim H` is not zero in `k`, which is the setting in which Kuperberg defines the invariant and in which the division by `(dim H) ^ g` makes sense. -/
theorem isKuperbergInvariant_of_node (k : Type*) [Field k] (H : Type*) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (hS : Hopf.IsInvolutory k H) (hdim : (Module.finrank k H : k) ≠ 0)
    {ι : Type*} [Fintype ι] (bH : Module.Basis ι k H)
    (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (g : ℕ) (Sg : Surface.ClosedOriented S g) (α β : Fin g → Circle → S)
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (α i))
    (hβ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (β i))
    (M : BordismB.ClosedOrientedManifold 3) (U V : Set M.carrier)
    (hsplit : Manifold3.IsSmoothHeegaardSplitting g U V)
    (C : S × ℝ → M.carrier)
    (hcollar : IsSplittingSurfaceCollar Sg.orientation M.orientation U V C)
    (a b : Fin g → Circle → M.carrier)
    (ha : ∀ i, range (a i) = (fun p => C (p, 0)) '' range (α i))
    (hb : ∀ i, range (b i) = (fun p => C (p, 0)) '' range (β i))
    (z : k) (hz : IsKuperbergBracket bH M.orientation U V a b z)
    (M' : BordismB.ClosedOrientedManifold 3) (Φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hΦ : M.orientation.Preserves M'.orientation Φ)
    (w : k) :
    Kuperberg.IsValue k H M'.orientation w ↔ w = ((Module.finrank k H : k) ^ g)⁻¹ * z :=
  sorry

end Export
