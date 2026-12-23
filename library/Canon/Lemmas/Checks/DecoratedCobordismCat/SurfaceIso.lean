/-
Isomorphisms of decorated surfaces.
-/
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.CGP.CylinderSumIdentity
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.IdentityCylinder

/-!
# Isomorphisms of decorated surfaces

An isomorphism of decorated surfaces is a diffeomorphism which preserves the orientation and
carries the marked points, the base points, the class and the Lagrangian subspace to those of the
other surface.  The canonical diffeomorphisms of disjoint unions are isomorphisms.

## Main definitions

* `Checks.Cob.SurfaceIso`, with `refl`, `trans`, `symm`, `sumCongr`, `sumAssoc`, `sumComm`,
  `emptySum` and `sumEmpty`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP Set

noncomputable section

namespace Checks.Cob

variable {r : ℕ}

/-- An isomorphism of decorated surfaces. -/
structure SurfaceIso (S T : DecoratedSurface r) where
  /-- The diffeomorphism of the surfaces. -/
  toDiffeomorph : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier
  preserves : S.surface.orientation.Preserves T.surface.orientation toDiffeomorph
  image_marks : MarkedPoint.map toDiffeomorph '' S.marks = T.marks
  base_mem_range : ∀ i, toDiffeomorph (S.base i) ∈ range T.base
  isPullbackOn : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    toDiffeomorph S.cohomologyClass T.cohomologyClass
  comap_lagrangian : S.lagrangian.comap
    (singularCohomologyB.map ℝ ℝ 1 ⟨toDiffeomorph, toDiffeomorph.continuous⟩) = T.lagrangian

namespace SurfaceIso

variable {S T U S' T' : DecoratedSurface r}

/-- Isomorphisms with the same values are equal. -/
theorem ext_apply {g h : SurfaceIso S T} (e : ∀ x, g.toDiffeomorph x = h.toDiffeomorph x) :
    g = h := by
  obtain ⟨g, _⟩ := g
  obtain ⟨h, _⟩ := h
  obtain rfl : g = h := Diffeomorph.ext e
  rfl

/-- The identity. -/
def refl (S : DecoratedSurface r) : SurfaceIso S S where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞
  preserves := MarkDiscs.preserves_refl S
  image_marks := MarkDiscs.map_refl_image_marks S
  base_mem_range i := ⟨i, rfl⟩
  isPullbackOn := S.isPullbackOn_refl
  comap_lagrangian := by
    show S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) = _
    rw [singularCohomologyB.map_id, Submodule.comap_id]

/-- The composite. -/
def trans (g : SurfaceIso S T) (h : SurfaceIso T U) : SurfaceIso S U where
  toDiffeomorph := g.toDiffeomorph.trans h.toDiffeomorph
  preserves := h.preserves.comp g.preserves (h.toDiffeomorph.mdifferentiable (by simp))
    (g.toDiffeomorph.mdifferentiable (by simp))
  image_marks := MarkedPoint.map_trans_image g.image_marks h.image_marks
  base_mem_range i := by
    obtain ⟨j, hj⟩ := g.base_mem_range i
    obtain ⟨k, hk⟩ := h.base_mem_range j
    exact ⟨k, hk.trans (congrArg h.toDiffeomorph hj)⟩
  isPullbackOn := DecoratedSurface.isPullbackOn_trans g.isPullbackOn h.isPullbackOn
  comap_lagrangian := by
    rw [← h.comap_lagrangian, ← g.comap_lagrangian, ← Submodule.comap_comp]
    exact congrArg (Submodule.comap · S.lagrangian)
      (singularCohomologyB.map_comp ℝ ℝ 1 ⟨_, h.toDiffeomorph.continuous⟩
        ⟨_, g.toDiffeomorph.continuous⟩)

/-- The inverse. -/
def symm (g : SurfaceIso S T) : SurfaceIso T S where
  toDiffeomorph := g.toDiffeomorph.symm
  preserves := preserves_symm g.toDiffeomorph g.preserves
  image_marks := MarkedPoint.map_symm_image g.toDiffeomorph g.image_marks
  base_mem_range := DecoratedSurface.symm_base_mem_range g.base_mem_range
  isPullbackOn := DecoratedSurface.isPullbackOn_symm g.base_mem_range g.image_marks g.isPullbackOn
  comap_lagrangian := by
    rw [← g.comap_lagrangian, ← Submodule.comap_comp, ← singularCohomologyB.map_comp]
    have e : (⟨g.toDiffeomorph.symm, g.toDiffeomorph.symm.continuous⟩ :
        C(T.surface.carrier, S.surface.carrier)).comp
          ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ = ContinuousMap.id _ :=
      ContinuousMap.ext g.toDiffeomorph.symm_apply_apply
    rw [e, singularCohomologyB.map_id, Submodule.comap_id]

/-- The diffeomorphism pulls the Lagrangian subspace back to the Lagrangian subspace. -/
theorem map_lagrangian (g : SurfaceIso S T) : T.lagrangian.map
    (singularCohomologyB.map ℝ ℝ 1 ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩) =
      S.lagrangian := by
  rw [← g.comap_lagrangian]
  refine Submodule.map_comap_eq_of_surjective (fun a => ⟨singularCohomologyB.map ℝ ℝ 1
    ⟨g.toDiffeomorph.symm, g.toDiffeomorph.symm.continuous⟩ a, ?_⟩) _
  rw [map_map_singularCohomology]
  have e : (⟨g.toDiffeomorph.symm, g.toDiffeomorph.symm.continuous⟩ :
      C(T.surface.carrier, S.surface.carrier)).comp
        ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ = ContinuousMap.id _ :=
    ContinuousMap.ext g.toDiffeomorph.symm_apply_apply
  rw [e, singularCohomologyB.map_id, LinearMap.id_apply]

/-- The symmetry of disjoint unions. -/
def sumComm (S T : DecoratedSurface r) : SurfaceIso (S.sum T) (T.sum S) where
  toDiffeomorph := ClosedOrientedManifold.sumComm S.surface T.surface
  preserves := ClosedOrientedManifold.preserves_sumComm _ _
  image_marks := S.map_sumComm_image_marks T
  base_mem_range := S.sumComm_base_mem_range T
  isPullbackOn := S.isPullbackOn_sumComm T
  comap_lagrangian := sumLagrangian_comap_sumComm _ _

/-- The disjoint union with an identity. -/
def sumLeft (g : SurfaceIso S T) (U : DecoratedSurface r) : SurfaceIso (S.sum U) (T.sum U) where
  toDiffeomorph := ClosedOrientedManifold.sumCongr g.toDiffeomorph
    (Diffeomorph.refl (𝓡 2) U.surface.carrier ∞)
  preserves := ClosedOrientedManifold.preserves_sumCongr g.preserves (MarkDiscs.preserves_refl U)
  image_marks := DecoratedSurface.map_sumCongr_refl_image_marks U g.image_marks
  base_mem_range := DecoratedSurface.sumCongr_refl_base_mem_range U g.base_mem_range
  isPullbackOn := DecoratedSurface.isPullbackOn_sumCongr_refl U g.base_mem_range g.image_marks
    g.isPullbackOn
  comap_lagrangian := by
    ext a
    refine (mem_sumLagrangian_iff (M := S.surface) (M' := U.surface) (L := S.lagrangian)
      (L' := U.lagrangian)).trans (Iff.trans ?_ (mem_sumLagrangian_iff (M := T.surface)
        (M' := U.surface) (L := T.lagrangian) (L' := U.lagrangian)).symm)
    refine and_congr (Iff.trans ?_ (SetLike.ext_iff.1 g.comap_lagrangian _))
      (Iff.of_eq (congrArg (· ∈ _) (map_map_singularCohomology _ _ a)))
    refine Iff.of_eq (congrArg (· ∈ _) ((map_map_singularCohomology _ _ a).trans ?_))
    exact (map_map_singularCohomology (⟨_, g.toDiffeomorph.continuous⟩ : C(_, T.surface.carrier))
      (ContinuousMap.sumInl : C(_, (T.sum U).surface.carrier)) a).symm

/-- The disjoint union. -/
def sumCongr (g : SurfaceIso S T) (h : SurfaceIso S' T') : SurfaceIso (S.sum S') (T.sum T') :=
  (g.sumLeft S').trans ((sumComm T S').trans ((h.sumLeft T).trans (sumComm T' T)))

/-- The diffeomorphism of a disjoint union. -/
theorem toDiffeomorph_sumCongr (g : SurfaceIso S T) (h : SurfaceIso S' T') :
    (g.sumCongr h).toDiffeomorph =
      ClosedOrientedManifold.sumCongr g.toDiffeomorph h.toDiffeomorph :=
  Diffeomorph.ext (by rintro (x | x) <;> rfl)

/-- The associativity of disjoint unions. -/
def sumAssoc (S T U : DecoratedSurface r) : SurfaceIso ((S.sum T).sum U) (S.sum (T.sum U)) where
  toDiffeomorph := ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface
  preserves := ClosedOrientedManifold.preserves_sumAssoc _ _ _
  image_marks := S.map_sumAssoc_image_marks T U
  base_mem_range := S.sumAssoc_base_mem_range T U
  isPullbackOn := S.isPullbackOn_sumAssoc T U
  comap_lagrangian := sumLagrangian_comap_sumAssoc _ _ _

/-- The empty surface is a unit on the left. -/
def emptySum (S : DecoratedSurface r) : SurfaceIso ((DecoratedSurface.empty r).sum S) S where
  toDiffeomorph := ClosedOrientedManifold.emptySum S.surface
  preserves := ClosedOrientedManifold.preserves_emptySum _
  image_marks := S.map_emptySum_image_marks
  base_mem_range := S.emptySum_base_mem_range
  isPullbackOn := S.isPullbackOn_emptySum
  comap_lagrangian := sumLagrangian_comap_emptySum _

/-- The empty surface is a unit on the right. -/
def sumEmpty (S : DecoratedSurface r) : SurfaceIso (S.sum (DecoratedSurface.empty r)) S where
  toDiffeomorph := ClosedOrientedManifold.sumEmpty S.surface
  preserves := ClosedOrientedManifold.preserves_sumEmpty _
  image_marks := S.map_sumEmpty_image_marks
  base_mem_range := S.sumEmpty_base_mem_range
  isPullbackOn := S.isPullbackOn_sumEmpty
  comap_lagrangian := sumLagrangian_comap_sumEmpty _

end SurfaceIso

end Checks.Cob
