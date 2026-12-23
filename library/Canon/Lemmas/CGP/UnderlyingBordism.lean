/-
The classes of the underlying bordisms of decorated cobordisms.
-/
import Canon.Bordism.Monoidal
import Canon.CGP.CobordismGluing
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.CylinderUnique

/-!
# The underlying bordism of a decorated cobordism

Forgetting the graph, the class and the weight of a decorated cobordism leaves a collared
bordism between the two surfaces, which has a class in the oriented bordism category of
surfaces.  The relations between decorated cobordisms become equalities of these classes.

## Main results

* `CGP.IsCylinderMap.mk_eq_ofDiffeo`: a bordism identified with the cylinder whose incoming end
  is read through a diffeomorphism `f` represents the morphism attached to `f`.
* `CGP.DecoratedCobordism.IsDiffeomorphic.mk_toBordism_eq`: diffeomorphic decorated cobordisms
  have the same class of bordisms.
* `CGP.DecoratedCobordism.IsMappingCylinder.mk_toBordism_eq`: the class of a mapping cylinder.
* `CGP.DecoratedCobordism.IsGluing.mk_toBordism_eq`: the class of a gluing is the composite.
* `CGP.DecoratedCobordism.IsDisjointUnion.mk_toBordism_eq`: the class of a disjoint union is
  the tensor product.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory

namespace CGP

/-- A bordism identified with the cylinder over `N` whose incoming end is read through the
orientation-preserving diffeomorphism `f : M ≃ N` represents the morphism of the bordism
category attached to `f`. -/
theorem IsCylinderMap.mk_eq_ofDiffeo {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier} (hf : M.orientation.Preserves N.orientation f)
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Set.Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) : Hom.mk W = Hom.ofDiffeo f hf := by
  have h1 : W.Equiv ((BordismB.cylinder N).relabelIn f hf) :=
    ⟨_, h.isBordismEquiv (isCylinderMap_relabelIn_cylinder f hf)⟩
  rw [Hom.mk_eq_mk h1, ← Hom.ofDiffeo_comp_mk (BordismB.cylinder N) f hf]
  exact Hom.comp_id _

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r]

/-- Diffeomorphic decorated cobordisms have equivalent underlying bordisms: they represent the
same morphism of the bordism category. -/
theorem IsDiffeomorphic.mk_toBordism_eq {S S' : DecoratedSurface r}
    {M M' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M') :
    Hom.mk M.toBordismB = Hom.mk M'.toBordismB := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact Hom.mk_eq_mk ⟨ψ, hψ⟩

/-- The underlying bordism of a mapping cylinder of an orientation-preserving diffeomorphism `f`
represents the morphism of the bordism category attached to `f`. -/
theorem IsMappingCylinder.mk_toBordism_eq {S S' : DecoratedSurface r}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    {M : DecoratedCobordism S S'} (h : M.IsMappingCylinder f) :
    Hom.mk M.toBordismB = Hom.ofDiffeo f hf := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact hψ.mk_eq_ofDiffeo hf

/-- The underlying bordism of a gluing of two decorated cobordisms represents the composite of
the morphisms which the two underlying bordisms represent. -/
theorem IsGluing.mk_toBordism_eq {S S' S'' : DecoratedSurface r} {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    Hom.mk X.toBordismB = (Hom.mk M₁.toBordismB).comp (Hom.mk M₂.toBordismB) := by
  obtain ⟨j₁, j₂, hj, -⟩ := h
  exact (Hom.comp_eq_of_isComp ⟨_, _, _, j₁, j₂, rfl, rfl, rfl, hj⟩).symm

/-- The underlying bordism of a disjoint union of two decorated cobordisms represents the
disjoint union of the morphisms which the two underlying bordisms represent. -/
theorem IsDisjointUnion.mk_toBordism_eq {S₁ S₁' S₂ S₂' : DecoratedSurface r}
    {M₁ : DecoratedCobordism S₁ S₁'} {M₂ : DecoratedCobordism S₂ S₂'}
    {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')} (h : M₁.IsDisjointUnion M₂ X) :
    Hom.mk X.toBordismB = Hom.tensor (Hom.mk M₁.toBordismB) (Hom.mk M₂.toBordismB) := by
  obtain ⟨ψ, hψ, -⟩ := h
  rw [Hom.mk_tensor_mk]
  exact (Hom.mk_eq_mk ⟨ψ, hψ⟩).symm

end DecoratedCobordism

end CGP
