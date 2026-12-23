/-
The morphisms of the category of decorated cobordisms, on representatives.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.Lemmas.DGGPR.Universal.GraphCategory
import Canon.Lemmas.StatementNotions.DGGPR.GluingTarget

/-!
# Decorated cobordisms and their classes

Gluings, disjoint unions and mapping cylinders of decorated cobordisms are relations between
representatives.  They describe the composition, the tensor product and the identities of the
category of diffeomorphism classes.

## Main results

* `SkeinStructure.GraphBasis.GraphCob.homMk_eq_homMk_iff`
* `SkeinStructure.GraphBasis.GraphCob.homMk_comp_homMk_eq_iff`
* `SkeinStructure.GraphBasis.GraphCob.homMk_tensor_homMk_eq_iff`
* `SkeinStructure.GraphBasis.GraphCob.homMk_eq_ofIso_iff`, `GraphCob.homMk_eq_id_iff`
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace DGGPR.DecoratedCobordism

/-- A decorated cobordism diffeomorphic to a disjoint union is one. -/
theorem IsDisjointUnion.of_isDiffeomorphic {S T S' T' : DecoratedSurface C}
    {M : DecoratedCobordism S T} {N : DecoratedCobordism S' T'}
    {X X' : DecoratedCobordism (S.sum S') (T.sum T')} (h : M.IsDisjointUnion N X)
    (e : X.IsDiffeomorphic X') : M.IsDisjointUnion N X' := by
  obtain ⟨ψ, hψ, h₁, h₂, hw⟩ := h
  obtain ⟨θ, hθ, hs, hw'⟩ := e
  have el : (M.graph.figure.map (ψ ∘ Sum.inl)).map θ =
      M.graph.figure.map (ψ.trans θ ∘ Sum.inl) :=
    BordismFigure.map_map_of_mem _ _ _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inl ψ _).2 (ψ.mdifferentiable (by simp) _))
      fun z _ => θ.mdifferentiable (by simp) _
  have er : (N.graph.figure.map (ψ ∘ Sum.inr)).map θ =
      N.graph.figure.map (ψ.trans θ ∘ Sum.inr) :=
    BordismFigure.map_map_of_mem _ _ _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inr ψ _).2 (ψ.mdifferentiable (by simp) _))
      fun z _ => θ.mdifferentiable (by simp) _
  refine ⟨ψ.trans θ, hψ.trans hθ, ?_, ?_, hw'.symm.trans hw⟩
  · rw [← hs, ← el, ← er]
    exact (congrArg (image _) h₁).trans (image_union _ _ _)
  · rw [← hs, ← el, ← er]
    exact (congrArg (image _) h₂).trans (image_union _ _ _)

end DGGPR.DecoratedCobordism

namespace SkeinStructure.GraphBasis.GraphCob

variable {S T U S' T' : GraphCob C}

/-- **The morphisms are the diffeomorphism classes** of decorated cobordisms. -/
theorem homMk_eq_homMk_iff {M N : DecoratedCobordism S.surface T.surface} :
    homMk M = homMk N ↔ M.IsDiffeomorphic N :=
  Quotient.eq (r := cobordismSetoid C S.surface T.surface)

/-- **The gluings of two decorated cobordisms represent the composite** of their classes. -/
theorem homMk_comp_homMk_eq_iff {M : DecoratedCobordism S.surface T.surface}
    {N : DecoratedCobordism T.surface U.surface} {X : DecoratedCobordism S.surface U.surface} :
    homMk M ≫ homMk N = homMk X ↔ M.IsGluing N X := by
  refine ⟨fun h => ?_, homMk_comp⟩
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing M N
  exact StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hY
    (homMk_eq_homMk_iff.1 ((homMk_comp hY).symm.trans h))

/-- **The disjoint unions of two decorated cobordisms represent the tensor product** of their
classes. -/
theorem homMk_tensor_homMk_eq_iff {M : DecoratedCobordism S.surface T.surface}
    {N : DecoratedCobordism S'.surface T'.surface}
    {X : DecoratedCobordism (S.surface.sum S'.surface) (T.surface.sum T'.surface)} :
    homMk M ⊗ₘ homMk N = homMk (S := S ⊗ S') (T := T ⊗ T') X ↔ M.IsDisjointUnion N X := by
  refine ⟨fun h => ?_, fun h => homMk_tensor h⟩
  obtain ⟨Y, -, hY⟩ := DecoratedCobordism.exists_isDisjointUnion M N
  exact hY.of_isDiffeomorphic
    (homMk_eq_homMk_iff (S := S ⊗ S') (T := T ⊗ T').1 ((homMk_tensor hY).symm.trans h))

/-- **The mapping cylinders of an isomorphism of decorated surfaces represent its class.** -/
theorem homMk_eq_ofIso_iff {g : SurfaceIso S.surface T.surface}
    {M : DecoratedCobordism S.surface T.surface} :
    homMk M = ofIso g ↔ M.IsMappingCylinder g.toDiffeomorph := by
  refine ⟨fun h => ?_, fun h => (ofIso_eq_homMk g h).symm⟩
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder g
  exact hA.of_isDiffeomorphic (homMk_eq_homMk_iff.1 ((ofIso_eq_homMk g hA).symm.trans h.symm))

/-- **The mapping cylinders of the identity represent the identity.** -/
theorem homMk_eq_id_iff {M : DecoratedCobordism S.surface S.surface} :
    homMk M = 𝟙 S ↔ M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.surface.carrier ∞) :=
  homMk_eq_ofIso_iff (g := SurfaceIso.refl S.surface)

end SkeinStructure.GraphBasis.GraphCob
