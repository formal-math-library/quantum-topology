/-
Isomorphisms of disjoint unions of surfaces with circles.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Value.RenameComp
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.DGGPR.Universal.SurfaceIso

/-!
# Unions of isomorphisms

The union of two isomorphisms of surfaces with circles acts on the space of a disjoint union as
the tensor product of their maps.

## Main definitions and results

* `FieldTheoryResults.RTDefect.CircleIso.sumCongr`: the union of two isomorphisms.
* `FieldTheoryResults.RTDefect.IsWallValue.circleSpaceSum_renameMap`: its map.
* `FieldTheoryResults.RTDefect.isCarried_sumMap`, `FieldTheoryResults.RTDefect.isCarried_cylinderSum`: carrying maps
  of unions and of the cylinder of a union.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open FurtherNotions.RTDefect (cylinderSum preserves_cylinderSum)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The union of two carrying maps carries the union of the walls. -/
theorem isCarried_sumMap {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {W : WallPattern θ X} {W' : WallPattern θ Y}
    {V : WallPattern θ X'} {V' : WallPattern θ Y'} {f : X → X'} {g : Y → Y'}
    (h : W.IsCarried f V) (h' : W'.IsCarried g V') :
    (sumPattern W W').IsCarried (Sum.map f g) (sumPattern V V') := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | y)
    · exact (inl_mem_support_sumPattern V V' _).trans
        ((h.mem_support_iff x).trans (inl_mem_support_sumPattern W W' x).symm)
    · exact (inr_mem_support_sumPattern V V' _).trans
        ((h'.mem_support_iff y).trans (inr_mem_support_sumPattern W W' y).symm)
  · rintro (x | y) hz
    · rw [← IsOpenEmbedding.inl.map_nhds_eq, eventually_map]
      refine (h.mem_front_iff x ((inl_mem_support_sumPattern W W' x).1 hz)).mono fun z hz => ?_
      simpa [sumPattern] using hz
    · rw [← IsOpenEmbedding.inr.map_nhds_eq, eventually_map]
      refine (h'.mem_front_iff y ((inr_mem_support_sumPattern W W' y).1 hz)).mono fun z hz => ?_
      simpa [sumPattern] using hz
  · rintro ⟨x | y, hz⟩
    · exact h.colour_eq ⟨x, (inl_mem_support_sumPattern W W' x).1 hz⟩
    · exact h'.colour_eq ⟨y, (inr_mem_support_sumPattern W W' y).1 hz⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The union of the products of two patterns is carried to the product of their union. -/
theorem isCarried_cylinderSum {M N : ClosedOrientedManifold 2} (W : WallPattern θ M.carrier)
    (W' : WallPattern θ N.carrier) :
    (sumPattern (productPattern W) (productPattern W')).IsCarried
      (cylinderSum M N).toHomeomorph
      (productPattern (M := M.sum N) (sumPattern W W')) := by
  refine ⟨?_, fun z _ => Eventually.of_forall ?_, ?_⟩
  · rintro (z | z)
    · exact (inl_mem_support_sumPattern W W' _).trans
        (inl_mem_support_sumPattern (productPattern W) (productPattern W') z).symm
    · exact (inr_mem_support_sumPattern W W' _).trans
        (inr_mem_support_sumPattern (productPattern W) (productPattern W') z).symm
  · rintro (z | z)
    · show Sum.inl (cylinderProjection M z) ∈ (sumPattern W W').front ↔
        Sum.inl z ∈ (sumPattern (productPattern W) (productPattern W')).front
      simp [sumPattern, productPattern]
    · show Sum.inr (cylinderProjection N z) ∈ (sumPattern W W').front ↔
        Sum.inr z ∈ (sumPattern (productPattern W) (productPattern W')).front
      simp [sumPattern, productPattern]
  · rintro ⟨z | z, hz⟩ <;> rfl

variable {X Y X' Y' : CircleSurface θ}

/-- The union of two isomorphisms of surfaces with circles. -/
def CircleIso.sumCongr (g : CircleIso X X') (g' : CircleIso Y Y') :
    CircleIso (X.sum Y) (X'.sum Y') where
  toDiffeomorph := ClosedOrientedManifold.sumCongr g.toDiffeomorph g'.toDiffeomorph
  preserves := ClosedOrientedManifold.preserves_sumCongr g.preserves g'.preserves
  comap_lagrangian := (SurfaceIso.sumCongr
    (S := DecoratedSurface.ofExtended (C := C) X.surface)
    (T := DecoratedSurface.ofExtended X'.surface)
    (S' := DecoratedSurface.ofExtended Y.surface) (T' := DecoratedSurface.ofExtended Y'.surface)
    ⟨g.toDiffeomorph, g.preserves, image_empty _, g.comap_lagrangian⟩
    ⟨g'.toDiffeomorph, g'.preserves, image_empty _, g'.comap_lagrangian⟩).comap_lagrangian
  isCarried := isCarried_sumMap g.isCarried g'.isCarried

variable {Z : RTTheory k θ D} {val : WallValues Z}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The isomorphism of unions is natural for isomorphisms.** -/
theorem IsWallValue.circleSpaceSum_renameMap (h : IsWallValue Z val) (hne : HasStates θ)
    (g : CircleIso X X') (g' : CircleIso Y Y') :
    (renameMap val hne g ⊗ₘ renameMap val hne g') ≫
        (h.circleSpaceSum val hne X' Y' (h.stateProj_join X' Y')).hom =
      (h.circleSpaceSum val hne X Y (h.stateProj_join X Y)).hom ≫
        renameMap val hne (g.sumCongr g') := by
  rw [renameMap, renameMap, h.circleSpaceSum_natural hne g.cylinder g'.cylinder g.pattern
    g'.pattern g.isWallBordism_pattern g'.isWallBordism_pattern]
  refine congrArg ((h.circleSpaceSum val hne X Y (h.stateProj_join X Y)).hom ≫ ·) ?_
  let p := cylinderSum X'.surface.surface Y'.surface.surface
  refine h.wallMap_congr hne (g.cylinder.sum g'.cylinder) (g.sumCongr g').cylinder
    (sumPattern g.pattern g'.pattern) (g.sumCongr g').pattern p.toHomeomorph
    (g.isWallBordism_pattern.sum g'.isWallBordism_pattern)
    (g.sumCongr g').isWallBordism_pattern
    (isOrientedRelEnds_diffeomorph (V := (g.cylinder.sum g'.cylinder).toBordismB)
      (V' := (g.sumCongr g').cylinder.toBordismB) p (preserves_cylinderSum _ _)
      (fun z => by rcases z with z | z <;> rfl) fun z => by rcases z with z | z <;> rfl) ?_
    (add_zero 0)
  have h₁ := isCarried_sumMap g.isCarried_pattern g'.isCarried_pattern
  rw [Sum.map_id_id] at h₁
  exact (h₁.trans (isCarried_cylinderSum X'.pattern Y'.pattern) continuous_id).trans
    ((g.sumCongr g').isCarried_pattern.symm (h := Homeomorph.refl _))
    p.toHomeomorph.continuous

end FieldTheoryResults.RTDefect

end
