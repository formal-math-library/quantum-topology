/-
Embeddings of surfaces with corners are open embeddings and preserve the boundary.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Canon.FactorizationHomology.SurfaceOperad

/-!
# Embeddings of surfaces

The morphisms of framed or oriented surfaces are injective local diffeomorphisms.

## Main results

* `Surface.IsEmbedding.isOpenEmbedding`: an embedding of surfaces is an open embedding of
  topological spaces.
* `Surface.IsEmbedding.isBoundaryPoint_iff`: it sends boundary points to boundary points and
  interior points to interior points.
* `Surface.Hom.isStrict_id`, `Surface.Hom.IsStrict.comp`: identities are strict, and a composite
  of strict morphisms is strict.
-/

universe u

open CategoryTheory
open scoped Manifold ContDiff

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- An embedding of surfaces is an open map. -/
theorem IsEmbedding.isOpenMap {M N : Surface.{u} s} {e : C(M, N)} (h : IsEmbedding M N e) :
    IsOpenMap e :=
  h.2.isLocalHomeomorph.isOpenMap

/-- An embedding of surfaces is an open embedding of topological spaces: a homeomorphism onto an
open subset. -/
theorem IsEmbedding.isOpenEmbedding {M N : Surface.{u} s} {e : C(M, N)}
    (h : IsEmbedding M N e) : Topology.IsOpenEmbedding e :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap e.continuous h.1 h.isOpenMap

/-- An embedding of surfaces sends boundary points to boundary points and interior points to
interior points. -/
theorem IsEmbedding.isBoundaryPoint_iff {M N : Surface.{u} s} {e : C(M, N)}
    (h : IsEmbedding M N e) (x : M) :
    N.corners.IsBoundaryPoint (e x) ↔ M.corners.IsBoundaryPoint x :=
  ((h.2 x).isBoundaryPoint_iff (by simp)).symm

/-- The underlying map of a morphism of surfaces is injective. -/
theorem Hom.injective {M N : Surface.{u} s} (f : M ⟶ N) :
    Function.Injective (Hom.toContinuousMap f) :=
  (Hom.isEmbedding f).1

/-- The underlying map of a morphism of surfaces is an open embedding. -/
theorem Hom.isOpenEmbedding {M N : Surface.{u} s} (f : M ⟶ N) :
    Topology.IsOpenEmbedding (Hom.toContinuousMap f) :=
  (Hom.isEmbedding f).isOpenEmbedding

/-- A morphism of surfaces sends boundary points to boundary points and interior points to
interior points. -/
theorem Hom.isBoundaryPoint_iff {M N : Surface.{u} s} (f : M ⟶ N) (x : M) :
    N.corners.IsBoundaryPoint (Hom.toContinuousMap f x) ↔ M.corners.IsBoundaryPoint x :=
  (Hom.isEmbedding f).isBoundaryPoint_iff x

/-- The identity of a surface is strict. -/
theorem Hom.isStrict_id : {s : Bool} → (M : Surface.{u} s) → Hom.IsStrict (𝟙 M)
  | true, _ => fun _ => rfl
  | false, _ => trivial

/-- A composite of strict morphisms of surfaces is strict. -/
theorem Hom.IsStrict.comp : {s : Bool} → {M N P : Surface.{u} s} → {f : M ⟶ N} →
    {g : N ⟶ P} → Hom.IsStrict f → Hom.IsStrict g → Hom.IsStrict (f ≫ g)
  | true, _, _, _, f, g, hf, hg => fun x => by
    change FramedEmbedding.homotopy g (FramedEmbedding.toContinuousMap f x.1, x.2) *
      FramedEmbedding.homotopy f x = 1
    have hf' : FramedEmbedding.homotopy f x = 1 := hf x
    have hg' : FramedEmbedding.homotopy g (FramedEmbedding.toContinuousMap f x.1, x.2) = 1 :=
      hg _
    rw [hf', hg', one_mul]
  | false, _, _, _, _, _, _, _ => trivial

end Surface

end FactorizationHomology
