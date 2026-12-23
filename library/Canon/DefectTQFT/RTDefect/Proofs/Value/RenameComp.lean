/-
Composites of maps of isomorphisms with maps of walls.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Value.Rename
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.RelabelGluing

/-!
# Isomorphisms composed with walls

The map of an isomorphism of surfaces with circles followed or preceded by the map of walls is
the map of the walls in the relabelled bordism; so these maps compose and are invertible.

## Main definitions and results

* `FieldTheoryResults.RTDefect.CircleIso.refl`, `FieldTheoryResults.RTDefect.CircleIso.trans`,
  `FieldTheoryResults.RTDefect.CircleIso.symm`.
* `FieldTheoryResults.RTDefect.IsWallValue.renameMap_comp_wallMap`,
  `FieldTheoryResults.RTDefect.IsWallValue.wallMap_comp_renameMap`: the relabelled walls.
* `FieldTheoryResults.RTDefect.IsWallValue.renameMap_trans`, `FieldTheoryResults.RTDefect.IsWallValue.renameIso`.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {X Y U : CircleSurface θ}

namespace CircleIso

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Isomorphisms with one diffeomorphism are equal. -/
@[ext]
theorem ext {g g' : CircleIso X Y} (h : g.toDiffeomorph = g'.toDiffeomorph) : g = g' := by
  cases g; cases g'; cases h; rfl

variable (X) in
/-- The identity of a surface with circles. -/
def refl : CircleIso X X where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := Manifold.Orientation.Preserves.id _
  comap_lagrangian := by
    rw [show (⟨Diffeomorph.refl (𝓡 2) X.surface.surface.carrier ∞, _⟩ :
      C(X.surface.surface.carrier, X.surface.surface.carrier)) = ContinuousMap.id _ from rfl,
      singularCohomologyB.map_id, Submodule.comap_id]
  isCarried := WallPattern.isCarried_refl _

/-- One isomorphism of surfaces with circles after another. -/
def trans (g : CircleIso X Y) (g' : CircleIso Y U) : CircleIso X U where
  toDiffeomorph := g.toDiffeomorph.trans g'.toDiffeomorph
  preserves := Manifold.Orientation.Preserves.diffeomorph_trans g.preserves g'.preserves
  comap_lagrangian := by
    rw [show (⟨g.toDiffeomorph.trans g'.toDiffeomorph, _⟩ :
        C(X.surface.surface.carrier, U.surface.surface.carrier)) =
      (⟨g'.toDiffeomorph, g'.toDiffeomorph.continuous⟩ : C(_, _)).comp
        ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ from rfl,
      singularCohomologyB.map_comp, Submodule.comap_comp, g.comap_lagrangian,
      g'.comap_lagrangian]
  isCarried := g.isCarried.trans g'.isCarried g.toDiffeomorph.continuous

/-- The inverse of an isomorphism of surfaces with circles. -/
def symm (g : CircleIso X Y) : CircleIso Y X where
  toDiffeomorph := g.toDiffeomorph.symm
  preserves := preserves_symm g.toDiffeomorph g.preserves
  comap_lagrangian := by
    rw [← g.comap_lagrangian, ← Submodule.comap_comp, ← singularCohomologyB.map_comp,
      show (⟨g.toDiffeomorph.symm, g.toDiffeomorph.symm.continuous⟩ : C(_, _)).comp
        (⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ :
          C(X.surface.surface.carrier, Y.surface.surface.carrier)) = ContinuousMap.id _ from
        ContinuousMap.ext g.toDiffeomorph.symm_apply_apply,
      singularCohomologyB.map_id, Submodule.comap_id]
  isCarried := g.isCarried.symm (h := g.toDiffeomorph.toHomeomorph)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The walls of the cylinder of an isomorphism are those of the product of the target, up to
front sides away from the walls. -/
theorem isCarried_pattern (g : CircleIso X Y) :
    g.pattern.IsCarried id (productPattern Y.pattern) :=
  ⟨fun _ => Iff.rfl, fun _ hw => (g.eventually_front_iff hw).mono fun _ e => e.symm, fun _ => rfl⟩

end CircleIso

namespace IsWallValue

variable {Z : RTTheory k θ D} {val : WallValues Z} (h : IsWallValue Z val) (hne : HasStates θ)
include h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **An isomorphism followed by walls** gives the walls read through it at the incoming end. -/
theorem renameMap_comp_wallMap (g : CircleIso X Y) (V : ExtendedBordismB Y.surface U.surface)
    (W W' : WallPattern θ V.toBordismB.carrier)
    (hW : IsWallBordism V.toBordismB W Y.pattern U.pattern)
    (hW' : IsWallBordism (V.toBordismB.relabelIn g.toDiffeomorph g.preserves) W' X.pattern
      U.pattern)
    (hc : W.IsCarried id W') :
    renameMap val hne g ≫ wallMap val hne V W =
      wallMap val hne
        (⟨V.toBordismB.relabelIn g.toDiffeomorph g.preserves, V.weight⟩ :
          ExtendedBordismB X.surface U.surface) W' := by
  obtain ⟨ε, hε, hp⟩ := hW.inEnd.exists_depth
  obtain ⟨Φ, β, hg⟩ := exists_isGluing_relabelIn_cylinder g.toDiffeomorph g.preserves
    g.comap_lagrangian V hε
  refine (h.wallMap_comp hne g.cylinder V _ g.pattern W W' g.isWallBordism_pattern hW hW' hg
    ((g.isCarried_pattern.trans (isCarried_into_collar hp (fun w =>
      (Manifold.halfLineMap (SmoothReparam.shrink ε)
        (Manifold.halfLineMk (β (cylinderDiffeomorph Y.surface.surface w).1)),
          (cylinderDiffeomorph Y.surface.surface w).2))
      (fun _ => Manifold.halfLineCoord_halfLineMap_shrink_lt hε _) _ rfl rfl fun _ _ => rfl)
      continuous_id).trans hc hg.1.continuous_left) ?_).symm
  exact (isCarried_collarTwist hε V.toBordismB.injective_inCollar hp Φ).trans hc
    hg.1.continuous_right

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Walls followed by an isomorphism** give the walls read through it at the outgoing end. -/
theorem wallMap_comp_renameMap (g : CircleIso Y U) (V : ExtendedBordismB X.surface Y.surface)
    (W W' : WallPattern θ V.toBordismB.carrier)
    (hW : IsWallBordism V.toBordismB W X.pattern Y.pattern)
    (hW' : IsWallBordism (V.toBordismB.relabelOut g.toDiffeomorph g.preserves) W' X.pattern
      U.pattern)
    (hc : W.IsCarried id W') :
    wallMap val hne V W ≫ renameMap val hne g =
      wallMap val hne
        (⟨V.toBordismB.relabelOut g.toDiffeomorph g.preserves, V.weight⟩ :
          ExtendedBordismB X.surface U.surface) W' := by
  obtain ⟨ε, hε, hp⟩ := hW'.outEnd.exists_depth
  obtain ⟨σ, β, hg⟩ := exists_isGluing_relabelOut_cylinder g.toDiffeomorph g.preserves
    g.comap_lagrangian V hε
  have h₁ : W.IsCarried (Manifold.collarTwist
      (Manifold.shrunkCollar (V.toBordismB.relabelOut g.toDiffeomorph g.preserves).outCollar ε) σ)
      W' :=
    hc.trans (isCarried_collarTwist hε
      (V.toBordismB.relabelOut g.toDiffeomorph g.preserves).injective_outCollar hp σ) continuous_id
  have h₂ := g.isCarried_pattern.trans (isCarried_into_collar hp (fun w =>
    (Manifold.halfLineMap (SmoothReparam.shrink ε)
      (Manifold.halfLineMk (1 - β (cylinderDiffeomorph U.surface.surface w).1)),
        (cylinderDiffeomorph U.surface.surface w).2))
    (fun _ => Manifold.halfLineCoord_halfLineMap_shrink_lt hε _)
    (productPattern U.pattern) rfl rfl fun _ _ => rfl) continuous_id
  exact (h.wallMap_comp hne V g.cylinder
    (⟨V.toBordismB.relabelOut g.toDiffeomorph g.preserves, V.weight⟩ :
      ExtendedBordismB X.surface U.surface) W g.pattern W' hW g.isWallBordism_pattern hW' hg h₁
    h₂).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The maps of isomorphisms compose. -/
theorem renameMap_trans (g : CircleIso X Y) (g' : CircleIso Y U) :
    renameMap val hne g ≫ renameMap val hne g' = renameMap val hne (g.trans g') :=
  h.renameMap_comp_wallMap hne g g'.cylinder g'.pattern (g.trans g').pattern
    g'.isWallBordism_pattern (g.trans g').isWallBordism_pattern
    (g'.isCarried_pattern.trans
      ((g.trans g').isCarried_pattern.symm (h := Homeomorph.refl _)) continuous_id)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The identity of a surface with circles has the identity map. -/
theorem renameMap_refl (X : CircleSurface θ) : renameMap val hne (CircleIso.refl X) = 𝟙 _ :=
  (h.wallMap_congr hne (CircleIso.refl X).cylinder (idCylinder X.surface)
    (CircleIso.refl X).pattern (productPattern X.pattern) (Homeomorph.refl _)
    (CircleIso.refl X).isWallBordism_pattern (isWallBordism_productPattern X.isTameOn)
    ⟨fun _ => rfl, fun _ => rfl, fun x => (isOrientedRelEnds_diffeomorph
      (V := cylinder X.surface.surface) (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _) (fun _ => rfl) fun _ => rfl).preservesAt x⟩
    (CircleIso.refl X).isCarried_pattern rfl).trans (h.wallMap_product hne X)

/-- An isomorphism of surfaces with circles gives one of their spaces. -/
def renameIso (g : CircleIso X Y) : circleSpace val hne X ≅ circleSpace val hne Y where
  hom := renameMap val hne g
  inv := renameMap val hne g.symm
  hom_inv_id := by
    rw [h.renameMap_trans, ← h.renameMap_refl hne X]
    exact congrArg _ (CircleIso.ext g.toDiffeomorph.self_trans_symm)
  inv_hom_id := by
    rw [h.renameMap_trans, ← h.renameMap_refl hne Y]
    exact congrArg _ (CircleIso.ext g.toDiffeomorph.symm_trans_self)

end IsWallValue

end FieldTheoryResults.RTDefect

end
