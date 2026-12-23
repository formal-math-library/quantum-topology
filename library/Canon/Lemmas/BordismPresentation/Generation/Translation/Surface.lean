/-
Bordisms between manifolds without points as closed manifolds of one dimension more.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Manifold.Orientation.ModelChange

/-!
# Bordisms without ends as closed manifolds

A bordism `S` between manifolds without points has no boundary.  Charted over Euclidean space it
is a closed oriented manifold `toSurface S` of one dimension more, with the same points and the
same orientation.  Isomorphisms of such bordisms are the orientation-preserving diffeomorphisms
of these manifolds.

## Main definitions

* `BordismPresentation.Generation.toSurface`: the closed manifold.
* `BordismPresentation.Generation.surfaceEquiv`: the identity of the points, between the two
  structures.
* `BordismPresentation.Generation.collarEquiv`: the same, on the products with the half line.
* `BordismPresentation.Generation.surfaceDiffeo`,
  `BordismPresentation.Generation.collarDiffeo`: the passage between isomorphisms of bordisms
  and diffeomorphisms of closed manifolds.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB

noncomputable section

namespace BordismPresentation

namespace Generation

variable {m : ℕ} {M N : ClosedOrientedManifold m} [IsEmpty M.carrier] [IsEmpty N.carrier]

/-- A bordism `S` between manifolds without points, as a closed oriented manifold of one
dimension more: the same points and orientation, charted over Euclidean space. -/
def toSurface (S : BordismB M N) : ClosedOrientedManifold (m + 1) :=
  { carrier := OverEuclidean (m + 1) S.carrier
    orientation := OverEuclidean.orientation (m + 1) S.orientation }

/-- The identity of the points of a bordism between manifolds without points, onto the closed
manifold. -/
def surfaceEquiv (S : BordismB M N) :
    S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡 (m + 1)⟯ (toSurface S).carrier :=
  OverEuclidean.diffeomorph (m + 1) S.carrier ∞

/-- The identity of the points preserves orientation. -/
theorem preserves_surfaceEquiv (S : BordismB M N) :
    S.orientation.Preserves (toSurface S).orientation (surfaceEquiv S) :=
  ModelChange.preserves_equiv _ _ _

/-- The inverse of the identity of the points preserves orientation. -/
theorem preserves_surfaceEquiv_symm (S : BordismB M N) :
    (toSurface S).orientation.Preserves S.orientation (surfaceEquiv S).symm :=
  (ModelChange.preserves_equiv_symm (contMDiffOn_halfSpaceInterior (m + 1) 1)
    (contMDiffOn_halfSpaceInterior_symm (m + 1) 1) S.orientation
    (h := chartAt_mem_source_halfSpaceInterior (m + 1) S.carrier) :)

/-- The identity of the half line times the identity of the points. -/
def collarEquiv (S : BordismB M N) :
    (EuclideanHalfSpace 1 × S.carrier)
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡 (m + 1))⟯
        (EuclideanHalfSpace 1 × (toSurface S).carrier) :=
  prodCongrDiffeomorph (Diffeomorph.refl _ _ _) (surfaceEquiv S)

/-- The identity of the half line times the identity of the points preserves orientation. -/
theorem preserves_collarEquiv (S : BordismB M N) :
    (BordismB.halfLine.prod S.orientation).Preserves
      (BordismB.halfLine.prod (toSurface S).orientation) (collarEquiv S) :=
  Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _)
    (preserves_surfaceEquiv S)
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).mdifferentiable (by simp))
    ((surfaceEquiv S).mdifferentiable (by simp))

variable {S T : BordismB M N}

/-- The diffeomorphism of closed manifolds of an isomorphism of bordisms. -/
def surfaceDiffeo (p : CollarDiffeo S T) :
    (toSurface S).carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ (toSurface T).carrier :=
  ((surfaceEquiv S).symm.trans p.toDiffeomorph).trans (surfaceEquiv T)

/-- The diffeomorphism of closed manifolds of an isomorphism preserves orientation. -/
theorem preserves_surfaceDiffeo (p : CollarDiffeo S T) :
    (toSurface S).orientation.Preserves (toSurface T).orientation (surfaceDiffeo p) :=
  fun x => Manifold.Orientation.PreservesAt.comp (g := surfaceEquiv T)
    (f := (surfaceEquiv S).symm.trans p.toDiffeomorph) (preserves_surfaceEquiv T _)
    (Manifold.Orientation.PreservesAt.comp (g := p.toDiffeomorph) (f := (surfaceEquiv S).symm)
      (p.preserves _) (preserves_surfaceEquiv_symm S x)
      (p.toDiffeomorph.mdifferentiable (by simp) _)
      ((surfaceEquiv S).symm.mdifferentiable (by simp) _))
    ((surfaceEquiv T).mdifferentiable (by simp) _)
    (((surfaceEquiv S).symm.trans p.toDiffeomorph).mdifferentiable (by simp) _)

/-- The isomorphism of bordisms of an orientation-preserving diffeomorphism of closed
manifolds. -/
def collarDiffeo (f : (toSurface S).carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ (toSurface T).carrier)
    (hf : (toSurface S).orientation.Preserves (toSurface T).orientation f) : CollarDiffeo S T :=
  ⟨((surfaceEquiv S).trans f).trans (surfaceEquiv T).symm,
    fun x => Manifold.Orientation.PreservesAt.comp (g := (surfaceEquiv T).symm)
      (f := (surfaceEquiv S).trans f) (preserves_surfaceEquiv_symm T _)
      (Manifold.Orientation.PreservesAt.comp (g := f) (f := surfaceEquiv S) (hf _)
        (preserves_surfaceEquiv S x)
        (f.mdifferentiable (by simp) _) ((surfaceEquiv S).mdifferentiable (by simp) _))
      ((surfaceEquiv T).symm.mdifferentiable (by simp) _)
      (((surfaceEquiv S).trans f).mdifferentiable (by simp) _),
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩

end Generation

end BordismPresentation
