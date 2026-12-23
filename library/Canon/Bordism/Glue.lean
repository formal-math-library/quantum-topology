/-
Gluing of two collared bordisms along their common boundary.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Topology.GluedSpace
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.GluingFields
import Canon.Lemmas.Bordism.GluingUnique

/-!
# Gluing of bordisms

For `W₁ : BordismB M N` and `W₂ : BordismB N P`, the space `BordismB.GlueCarrier W₁ W₂` is the
union of `W₁` and `W₂` in which the outgoing boundary of `W₁` is identified with the incoming
boundary of `W₂`.  It is a compact Hausdorff space, and the collars of `N` in `W₁` and `W₂` make
it a smooth manifold with boundary: `W₁` and `W₂` minus the common boundary are open
submanifolds, and the two collars fit together to a smooth bicollar of `N`.

## Main definitions

* `BordismB.GlueCarrier W₁ W₂`: the glued space, with its smooth structure.
* `BordismB.glueInl W₁ W₂`, `BordismB.glueInr W₁ W₂`: the maps from `W₁` and `W₂`.
* `BordismB.glueOrientation W₁ W₂`: the orientation of the glued space.
* `BordismB.glue W₁ W₂`: the glued bordism, from `M` to `P`.

## Main results

* `BordismB.isGluing_glue`: the glued bordism is a gluing of `W₁` and `W₂` in the sense of
  `BordismB.IsGluing`; in particular every two composable bordisms have a gluing
  (`BordismB.exists_isGluing`).
-/

open scoped Manifold ContDiff
open Topology Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The space underlying the glue of two bordisms: the disjoint union of `W₁` and `W₂` in which
each point `W₁.outCollar (0, y)` of the outgoing boundary of `W₁` is identified with the point
`W₂.inCollar (0, y)` of the incoming boundary of `W₂`. -/
def GlueCarrier (W₁ : BordismB M N) (W₂ : BordismB N P) : Type :=
  GluedSpace (fun y : N.carrier => W₁.outCollar (Manifold.halfLineMk 0, y))
    (fun y : N.carrier => W₂.inCollar (Manifold.halfLineMk 0, y))

variable (W₁ : BordismB M N) (W₂ : BordismB N P)

/-- The map from the first bordism into the glued space. -/
def glueInl (w : W₁.carrier) : GlueCarrier W₁ W₂ :=
  GluedSpace.inl _ _ w

/-- The map from the second bordism into the glued space. -/
def glueInr (w : W₂.carrier) : GlueCarrier W₁ W₂ :=
  GluedSpace.inr _ _ w

/-- The glued space carries the quotient topology of the disjoint union. -/
instance GlueCarrier.instTopologicalSpace : TopologicalSpace (GlueCarrier W₁ W₂) :=
  inferInstanceAs (TopologicalSpace (GluedSpace _ _))

instance GlueCarrier.instCompactSpace : CompactSpace (GlueCarrier W₁ W₂) :=
  inferInstanceAs (CompactSpace (GluedSpace _ _))

instance GlueCarrier.instT2Space : T2Space (GlueCarrier W₁ W₂) :=
  GluedSpace.t2Space W₁.isClosedEmbedding_outCollar_zero W₂.isClosedEmbedding_inCollar_zero

/-- The smooth atlas of the glued space: the charts of `W₁` and of `W₂` away from the common
boundary, and the charts of the bicollar made of the out-collar of `W₁` and the in-collar of
`W₂`. -/
instance GlueCarrier.instChartedSpace :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (GlueCarrier W₁ W₂) :=
  Manifold.gluedChartedSpace W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar (fun _ => rfl) (fun _ => rfl)

instance GlueCarrier.instIsManifold : IsManifold (𝓡∂ (m + 1)) ∞ (GlueCarrier W₁ W₂) :=
  Manifold.isManifold_gluedChartedSpace W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar (fun _ => rfl) (fun _ => rfl)

/-- The map from the first bordism into the glued space is continuous. -/
theorem continuous_glueInl : Continuous (glueInl W₁ W₂) :=
  GluedSpace.continuous_inl

/-- The map from the second bordism into the glued space is continuous. -/
theorem continuous_glueInr : Continuous (glueInr W₁ W₂) :=
  GluedSpace.continuous_inr

/-- The map from the first bordism into the glued space is injective. -/
theorem injective_glueInl : Injective (glueInl W₁ W₂) :=
  GluedSpace.inl_injective W₁.isClosedEmbedding_outCollar_zero.injective
    W₂.isClosedEmbedding_inCollar_zero.injective

/-- The map from the second bordism into the glued space is injective. -/
theorem injective_glueInr : Injective (glueInr W₁ W₂) :=
  GluedSpace.inr_injective W₁.isClosedEmbedding_outCollar_zero.injective
    W₂.isClosedEmbedding_inCollar_zero.injective

/-- Every point of the glued space comes from one of the two bordisms. -/
theorem range_glueInl_union_range_glueInr :
    range (glueInl W₁ W₂) ∪ range (glueInr W₁ W₂) = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact Or.inl ⟨w, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

/-- Two points of the two bordisms have the same image in the glued space exactly when they are
the same point of the common boundary. -/
theorem glueInl_eq_glueInr_iff (w₁ : W₁.carrier) (w₂ : W₂.carrier) :
    glueInl W₁ W₂ w₁ = glueInr W₁ W₂ w₂ ↔ ∃ y : N.carrier,
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧
        w₂ = W₂.inCollar (Manifold.halfLineMk 0, y) :=
  GluedSpace.inl_eq_inr_iff W₁.isClosedEmbedding_outCollar_zero.injective
    W₂.isClosedEmbedding_inCollar_zero.injective

/-- Away from the common boundary, the map from the first bordism into the glued space is a
local diffeomorphism. -/
theorem isLocalDiffeomorphAt_glueInl (w : W₁.carrier)
    (hw : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (glueInl W₁ W₂) w :=
  Manifold.isLocalDiffeomorphAt_glue_inl W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar (fun _ => rfl) (fun _ => rfl)
    (W₁.image_outCollar_zero ▸ hw)

/-- Away from the common boundary, the map from the second bordism into the glued space is a
local diffeomorphism. -/
theorem isLocalDiffeomorphAt_glueInr (w : W₂.carrier)
    (hw : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (glueInr W₁ W₂) w :=
  Manifold.isLocalDiffeomorphAt_glue_inr W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar (fun _ => rfl) (fun _ => rfl)
    (W₂.image_inCollar_zero ▸ hw)

/-- The bicollar of the common boundary in the glued space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_bicollar_glue (p : ℝ × N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (bicollar W₁ W₂ (glueInl W₁ W₂) (glueInr W₁ W₂)) p :=
  Manifold.isLocalDiffeomorphAt_glueBicollar W₁.isLocalDiffeomorph_outCollar
    W₁.injective_outCollar W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar (fun _ => rfl)
    (fun _ => rfl) p

/-- Exactly one orientation of the glued space makes the maps from `W₁` and `W₂` preserve
orientation away from the common boundary. -/
theorem existsUnique_glueOrientation :
    ∃! o : Manifold.Orientation (𝓡∂ (m + 1)) (GlueCarrier W₁ W₂),
      (∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
        W₁.orientation.PreservesAt o (glueInl W₁ W₂) w) ∧
      ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
        W₂.orientation.PreservesAt o (glueInr W₁ W₂) w :=
  existsUnique_orientation_of_gluing (injective_glueInl W₁ W₂) (injective_glueInr W₁ W₂)
    (range_glueInl_union_range_glueInr W₁ W₂) (glueInl_eq_glueInr_iff W₁ W₂)
    (isLocalDiffeomorphAt_glueInl W₁ W₂) (isLocalDiffeomorphAt_glueInr W₁ W₂)
    fun y => isLocalDiffeomorphAt_bicollar_glue W₁ W₂ (0, y)

/-- The orientation of the glued space: the unique orientation for which the maps from `W₁` and
`W₂` preserve orientation away from the common boundary. -/
def glueOrientation : Manifold.Orientation (𝓡∂ (m + 1)) (GlueCarrier W₁ W₂) :=
  Classical.choose (existsUnique_glueOrientation W₁ W₂)

/-- Away from the common boundary, the map from the first bordism into the glued space preserves
orientation. -/
theorem preservesAt_glueInl (w : W₁.carrier) (hw : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0}) :
    W₁.orientation.PreservesAt (glueOrientation W₁ W₂) (glueInl W₁ W₂) w :=
  (Classical.choose_spec (existsUnique_glueOrientation W₁ W₂)).1.1 w hw

/-- Away from the common boundary, the map from the second bordism into the glued space
preserves orientation. -/
theorem preservesAt_glueInr (w : W₂.carrier) (hw : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0}) :
    W₂.orientation.PreservesAt (glueOrientation W₁ W₂) (glueInr W₁ W₂) w :=
  (Classical.choose_spec (existsUnique_glueOrientation W₁ W₂)).1.2 w hw

/-- The orientation of the glued space is the only orientation for which the maps from `W₁` and
`W₂` preserve orientation away from the common boundary. -/
theorem eq_glueOrientation {o : Manifold.Orientation (𝓡∂ (m + 1)) (GlueCarrier W₁ W₂)}
    (h₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      W₁.orientation.PreservesAt o (glueInl W₁ W₂) w)
    (h₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      W₂.orientation.PreservesAt o (glueInr W₁ W₂) w) : o = glueOrientation W₁ W₂ :=
  (Classical.choose_spec (existsUnique_glueOrientation W₁ W₂)).2 o ⟨h₁, h₂⟩

/-- The gluing of the bordisms `W₁ : BordismB M N` and `W₂ : BordismB N P` along their common
boundary `N`, a bordism from `M` to `P`: the union of `W₁` and `W₂` in which the outgoing
boundary of `W₁` is identified with the incoming boundary of `W₂`, each point
`W₁.outCollar (0, y)` with `W₂.inCollar (0, y)`.  In its smooth structure `W₁` and `W₂` minus
the common boundary are open submanifolds and the two collars of `N` fit together to a smooth
bicollar; its orientation restricts to those of `W₁` and `W₂`; its collars are the in-collar of
`W₁` and the out-collar of `W₂`.

See more: carqueville-runkel-introductory-lectures-tqft p.9
Convention: of the smooth structures on the union it takes the one fixed by the collars (Remark 2.2, first way); bordisms are glued in the order of composition, `W₁` first. -/
def glue (W₁ : BordismB M N) (W₂ : BordismB N P) : BordismB M P where
  carrier := GlueCarrier W₁ W₂
  orientation := glueOrientation W₁ W₂
  inCollar p := glueInl W₁ W₂ (W₁.inCollar p)
  outCollar p := glueInr W₁ W₂ (W₂.outCollar p)
  isLocalDiffeomorph_inCollar :=
    isLocalDiffeomorph_comp_inCollar (isLocalDiffeomorphAt_glueInl W₁ W₂)
  injective_inCollar := (injective_glueInl W₁ W₂).comp W₁.injective_inCollar
  preserves_inCollar :=
    preserves_comp_inCollar (isLocalDiffeomorphAt_glueInl W₁ W₂) (preservesAt_glueInl W₁ W₂)
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_comp_outCollar (isLocalDiffeomorphAt_glueInr W₁ W₂)
  injective_outCollar := (injective_glueInr W₁ W₂).comp W₂.injective_outCollar
  reverses_outCollar :=
    reverses_comp_outCollar (isLocalDiffeomorphAt_glueInr W₁ W₂) (preservesAt_glueInr W₁ W₂)
  disjoint_range := disjoint_range_comp_collars (glueInl_eq_glueInr_iff W₁ W₂)
  boundary_eq :=
    boundary_eq_of_bicollar (injective_glueInl W₁ W₂) (injective_glueInr W₁ W₂)
      (range_glueInl_union_range_glueInr W₁ W₂) (glueInl_eq_glueInr_iff W₁ W₂)
      (isLocalDiffeomorphAt_glueInl W₁ W₂) (isLocalDiffeomorphAt_glueInr W₁ W₂)
      fun y => isLocalDiffeomorphAt_bicollar_glue W₁ W₂ (0, y)

/-- The glued bordism is a gluing of the two bordisms, by the maps `BordismB.glueInl` and
`BordismB.glueInr`. -/
theorem isGluing_glue :
    IsGluing W₁ W₂ (glue W₁ W₂) (glueInl W₁ W₂) (glueInr W₁ W₂) :=
  IsGluing.mk (continuous_glueInl W₁ W₂) (continuous_glueInr W₁ W₂) (injective_glueInl W₁ W₂)
    (injective_glueInr W₁ W₂) (range_glueInl_union_range_glueInr W₁ W₂)
    (glueInl_eq_glueInr_iff W₁ W₂) (isLocalDiffeomorphAt_glueInl W₁ W₂)
    (preservesAt_glueInl W₁ W₂) (isLocalDiffeomorphAt_glueInr W₁ W₂)
    (preservesAt_glueInr W₁ W₂) (fun y => isLocalDiffeomorphAt_bicollar_glue W₁ W₂ (0, y))
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩

/-- Any two composable bordisms have a gluing. -/
theorem exists_isGluing (W₁ : BordismB M N) (W₂ : BordismB N P) :
    ∃ (X : BordismB M P) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      IsGluing W₁ W₂ X j₁ j₂ :=
  ⟨glue W₁ W₂, glueInl W₁ W₂, glueInr W₁ W₂, isGluing_glue W₁ W₂⟩

end BordismB
