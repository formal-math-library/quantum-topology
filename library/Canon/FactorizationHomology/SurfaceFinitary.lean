/-
Finitary manifolds with boundary, and the finitary framed or oriented surfaces.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.InfinityCat.FullSubcomplex
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Finitary surfaces

A manifold is finitary when it has a finite good cover: finitely many open basic pieces that
cover it and meet in basic pieces.  For a manifold with boundary the basic pieces are the
Euclidean space and the closed half-space; for a surface with corners they are the plane, the
half-plane and the quadrant, compared by diffeomorphisms, so that a finitary surface has finitely
many corners as well as finitely many components.  The functors on surfaces that satisfy
excision are determined by their values on disks only on the finitary surfaces: a surface with
infinitely many components is not reached from disks by finitely many gluings.

## Main definitions

* `FactorizationHomology.IsFinitaryManifoldWithBoundary n M`: the space `M` is a finitary
  topological manifold with boundary of dimension `n`.
* `FactorizationHomology.Surface.IsFinitary M`: the surface with corners `M` is finitary.
* `FactorizationHomology.Mfld2Op.finitary s`: the full simplicial subset of the category of
  operators of framed or oriented surfaces spanned by the families of finitary surfaces.
-/

universe u

open CategoryTheory TopologicalSpace Simplicial
open scoped Manifold ContDiff

namespace FactorizationHomology

/-- A topological space `M` is a *finitary manifold with boundary* of dimension `n ≥ 1` when it
is Hausdorff and has a finite open cover `U 0, …, U (m - 1)` such that every non-empty
intersection of a non-empty subfamily of the cover is homeomorphic to the Euclidean space `ℝ^n`
or to the closed half-space of the points of `ℝ^n` whose first coordinate is not negative.
The cover may be empty, so that the empty space is one, and no member of the cover need be a
half-space, so that a finitary manifold without boundary is one.  Such a space is a topological
manifold with boundary that has finitely many connected components.

See more: ayala-francis-factorization-homology p.11 ; ayala-francis-factorization-homology p.6
Convention: Hausdorff is required explicitly; the models are Mathlib's `EuclideanSpace ℝ (Fin n)` and `EuclideanHalfSpace n`, the half-space of the first coordinate, for `n ≥ 1`; each intersection may be homeomorphic to either model. -/
def IsFinitaryManifoldWithBoundary (n : ℕ) [NeZero n] (M : Type u) [TopologicalSpace M] : Prop :=
  T2Space M ∧ ∃ (m : ℕ) (U : Fin m → Opens M), (⨆ i, U i) = ⊤ ∧
    ∀ t : Finset (Fin m), t.Nonempty → (⋂ i ∈ t, (U i : Set M)).Nonempty →
      Nonempty ((⋂ i ∈ t, (U i : Set M) : Set M) ≃ₜ EuclideanSpace ℝ (Fin n)) ∨
        Nonempty ((⋂ i ∈ t, (U i : Set M) : Set M) ≃ₜ EuclideanHalfSpace n)

/-- A surface with corners `M` is *finitary* when it has a finite good cover by disks: open
subsets `U 0, …, U (m - 1)` that cover `M` such that every non-empty intersection of a non-empty
subfamily is diffeomorphic, as a manifold with corners, to one of the model disks: the plane, a
half-plane or the quadrant.  The cover may be empty, so that the empty surface is finitary.  The
framing or orientation plays no role.

A diffeomorphism keeps corners apart from the other boundary points, so each of these pieces has
at most one corner and a finitary surface has finitely many: the corners are seen, although a
quadrant is homeomorphic to a half-plane.

See more: ayala-francis-primer p.13 ; bzbj-integrating-quantum-groups p.16
Convention: the source's good cover for n = 2, a surface being 2-dimensional (general n: `IsFinitaryManifoldWithBoundary`), with the quadrant added to the basic pieces since surfaces have corners (the disks of bzbj p.16); for a surface without corners it is the source's notion. -/
def Surface.IsFinitary {s : Bool} (M : Surface.{u} s) : Prop :=
  ∃ (m : ℕ) (U : Fin m → Opens M), (⨆ i, U i) = ⊤ ∧
    ∀ t : Finset (Fin m), t.Nonempty → ((t.inf U : Opens M) : Set M).Nonempty →
      ∃ σ : Finset (Fin 2), Nonempty
        ((t.inf U : Opens M) ≃ₘ^∞⟮M.corners, (Surface.disk.{u} s σ).corners⟯
          Surface.disk.{u} s σ)

/-- The full simplicial subset of the category of operators `(Mfld2Op s).1` of framed (`s` is
`true`) or oriented (`s` is `false`) surfaces spanned by the finite families of surfaces each of
whose members is finitary (`Surface.IsFinitary`): it has a finite good cover by planes,
half-planes and quadrants, up to diffeomorphism of manifolds with corners.  So a member has
finitely many components and finitely many corners, and the finite disjoint unions of disks are
members.  The morphisms are all the framed or oriented embeddings.  The restriction to this
subset of the structure map `(Mfld2Op s).2` to the nerve of pointed finite sets makes it the
symmetric monoidal ∞-category of finitary surfaces under disjoint union, since disjoint unions of
finitary surfaces are finitary.

See more: bzbj-integrating-quantum-groups p.16 ; lurie-ha p.193
Convention: the sub-∞-operad `D⊗` of Higher Algebra for the full subcategory `D` of finitary surfaces: a full simplicial subset of the category of operators, structure map restricted from `Mfld2Op`. Finitary: a good cover of disks with corners, as in Ayala–Francis–Tanaka. `s` is `true` for framed. -/
noncomputable def Mfld2Op.finitary (s : Bool) : (Mfld2Op.{u} s).1.Subcomplex :=
  InfinityCat.fullSubcomplex (Mfld2Op.{u} s).1
    {S | ∀ i, Surface.IsFinitary ((InfinityCat.OperadicNerve.family S).2 i)}

end FactorizationHomology
