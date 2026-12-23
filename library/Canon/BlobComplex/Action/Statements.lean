/-
The action of chains on homeomorphisms on the blob complex.
-/
import Canon.StatementNotions.CoherentAction
import Canon.StatementNotions.PLBlobAction
import Canon.StatementNotions.PLHomeoGroup.Algebra
import Canon.StatementNotions.PLHomeoGluing
import Mathlib.Algebra.Homology.Homotopy

/-!
# Chains on homeomorphisms act on the blob complex

## Main statements

* `PLBlob.exists_homeoChains_action`: the chains on the homeomorphisms that fix the boundary act on
  the blob complex, compatibly with gluing up to homotopy and coherently associative.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open StatementNotions.SimplicialMonoid
open scoped TensorProduct MonObj

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)

/-- **Chains on homeomorphisms act on the blob complex.**  For all manifolds `X` and sets `C` of
boundary values there are chain maps `e X C : C_*(Homeo_∂(X)) ⊗ B_*(X; C) ⟶ B_*(X; C)` such that

1. a vertex `f` acts as the homeomorphism `f` does;
2. `e` commutes up to homotopy with gluing;
3. acting with a product and acting twice are homotopic;
4. this homotopy belongs to a coherent system: `e X C` is part of an A∞ module structure.

The homeomorphisms are piecewise linear, and so are their families, in the parameter and the point
together. Families of piecewise-linear homeomorphisms that are merely continuous in the parameter
are left out, even over an interval. With them, that is, for the compact-open topology, the claim is
true in dimension one (`exists_continuousHomeoChains_action_of_dimension_one`) and on balls
(`exists_continuousHomeoChains_action_of_isBall`), but false for some fields on the five-dimensional
torus: every path of piecewise-linear homeomorphisms from the identity would end at one that is
piecewise-linearly isotopic to it (`isIsotopicToId_of_action`). But by Kirby and Siebenmann one does
not (`KirbySiebenmann.exists_continuous_not_isIsotopicToId`). The piecewise-linear families form a
simplicial group. Its realisation is the usual space of piecewise-linear homeomorphisms, and all
singular chains on this space act (`exists_singularHomeoChains_action`).

Catalogue: qt-thm-w-action-of-chains-on-homeomorphisms-on-the-blob-c
First proved or stated (we believe): Morrison–Walker (2010), The blob complex.
See more: morrison-walker-blob-complex p.5 ; morrison-walker-blob-complex p.40 ; morrison-walker-blob-complex p.105
Convention: manifolds are PL (p.5), so Homeo(X) is, as usual, the simplicial group of PL families (p.105): with the compact-open topology the claim, as we read and formalise it, fails on 5-tori; dimension ≥ 1; any fields and local relations (p.20), as disk-like n-categories give (p.10, p.64); `C`: a set of boundary values, `{c}` for one. -/
theorem exists_homeoChains_action :
    ∃ e : ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        homeoChains K X X 1 ⊗ U.blobComplex C ⟶ U.blobComplex C,
      (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary))
          (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
            (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier))
          (m : ℕ) (b : (U.blobComplex C).X m),
        (e X C).f m ((HomologicalComplex.ιTensorObj (homeoChains K X X 1) (U.blobComplex C) 0 m m
            (zero_add m)).hom
          (homeoChains.single K f.1 (Manifold.apply_incl_of_fixes f.2) ⊗ₜ[K] b)) =
            HomologicalComplex.Hom.f (U.homeoAction C f) m b) ∧
      (∀ (X Z : Manifold (n + 1)) (g : Gluing X Z) (C : Set (S.Field X.boundary))
          (C' : Set (S.Field Z.boundary)) (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c'),
        Nonempty (Homotopy ((g.isCompatible_one.homeoChainsMap K ⊗ₘ U.glue g h) ≫ e Z C')
          (e X C ≫ U.glue g h))) ∧
      (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        Nonempty (Homotopy (μ ▷ U.blobComplex C ≫ e X C)
          ((α_ _ _ _).hom ≫ _ ◁ e X C ≫ e X C))) ∧
      ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        IsCoherentAction (A := .mk (homeoChains K X X 1)) (e X C) :=
  sorry

end PLBlob

end
