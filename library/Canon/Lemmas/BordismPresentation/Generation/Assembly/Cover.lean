/-
Every closed oriented surface is the surface of a closed bordism.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.BordismPresentation.Generation.Assembly.DiffeoClasses
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surface

/-!
# Closed manifolds as surfaces of closed bordisms

A closed oriented manifold of dimension `m + 1`, charted over the half-space, is a bordism between
manifolds without points, and the surface of that bordism is diffeomorphic to the manifold.

## Main results

* `BordismPresentation.Generation.exists_iso_toSurface`: every closed oriented manifold is
  identified by diffeomorphisms with the surface of a bordism between given manifolds without
  points.
* `BordismPresentation.Generation.diffeoClasses_surfaceDiffeo`: an isomorphism of bordisms
  identifies their surfaces.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Generation

variable {m : ℕ} {M N : ClosedOrientedManifold m} [IsEmpty M.carrier] [IsEmpty N.carrier]

/-- Every closed oriented manifold is identified, by classes of diffeomorphisms, with the surface
of some bordism from `M` to `N`. -/
theorem exists_iso_toSurface (L : ClosedOrientedManifold (m + 1)) :
    ∃ (S : BordismB M N) (e : L ≅ toSurface S),
      diffeoClasses (m + 1) e.hom ∧ diffeoClasses (m + 1) e.inv := by
  have : IsManifold (𝓡 (m + 1)) 1 L.carrier := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ (m + 1)) 1 (Manifold.OverHalfSpace (m + 1) L.carrier) :=
    Manifold.OverHalfSpace.instIsManifold (m + 1) L.carrier
  let o : Manifold.Orientation (𝓡∂ (m + 1)) (Manifold.OverHalfSpace (m + 1) L.carrier) :=
    Manifold.OverHalfSpace.orientation (m + 1) L.orientation
  let S : BordismB M N := ofClosed (Manifold.OverHalfSpace (m + 1) L.carrier) o
  let g : L.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ S.carrier :=
    Manifold.OverHalfSpace.diffeomorph (m + 1) L.carrier ∞
  let f := g.trans (surfaceEquiv S)
  have h₁ : L.orientation.Preserves S.orientation g :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have hf : L.orientation.Preserves (toSurface S).orientation f :=
    fun x => Manifold.Orientation.PreservesAt.comp
      (g := surfaceEquiv S)
      (f := g)
      (preserves_surfaceEquiv _ _) (h₁ x)
      ((surfaceEquiv S).mdifferentiable (by simp) _)
      (g.mdifferentiable (by simp) _)
  exact ⟨S, ClosedOrientedManifold.isoOfDiffeo f hf, diffeoClasses.ofDiffeo f hf,
    diffeoClasses.ofDiffeo _ _⟩

/-- An isomorphism of bordisms identifies their surfaces by classes of diffeomorphisms. -/
theorem diffeoClasses_surfaceDiffeo {S T : BordismB M N} (p : CollarDiffeo S T) :
    ∃ e : toSurface S ≅ toSurface T,
      diffeoClasses (m + 1) e.hom ∧ diffeoClasses (m + 1) e.inv :=
  ⟨ClosedOrientedManifold.isoOfDiffeo (surfaceDiffeo p) (preserves_surfaceDiffeo p),
    diffeoClasses.ofDiffeo _ _, diffeoClasses.ofDiffeo _ _⟩

end BordismPresentation.Generation
