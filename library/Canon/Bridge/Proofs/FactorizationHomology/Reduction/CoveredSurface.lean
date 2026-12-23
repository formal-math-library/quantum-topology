/-
Marked surfaces and the embeddings that hit every marked point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Covering
import Canon.FactorizationHomology.MarkedPointModule
import Canon.Lemmas.FactorizationHomology.SurfaceFactor

/-!
# Embeddings that hit the marked points

The morphisms of the part of `Mkd2Op` over the one-point set are the embeddings of marked
surfaces under which every marked point of the target has a preimage.

* `FactorizationHomology.Bridge.CoveredSurface`: the topological category of these embeddings.
* `CoveredSurface.coversMarks_singleHom_iff`: they are the covering morphisms of one-member
  families.
* `CoveredSurface.exists_factor`: factorisation through an embedding with a larger image.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set

noncomputable section

namespace FactorizationHomology.Bridge

/-- A marked surface, with the embeddings that hit every marked point as morphisms. -/
structure CoveredSurface : Type (u + 1) where
  /-- The marked surface. -/
  marked : MarkedPointSurface.{u}

namespace CoveredSurface

/-- An embedding of marked surfaces that hits every marked point. -/
def Hom (X Y : CoveredSurface.{u}) : Type u :=
  {f : X.marked ⟶ Y.marked //
    ∀ q ∈ Y.marked.marks, q ∈ range (MarkedPointSurface.forget.map f)}

instance instCategory : Category.{u} CoveredSurface.{u} where
  Hom := Hom
  id X := ⟨𝟙 _, fun q _ => ⟨q, MarkedPointSurface.forget.map_id_apply X.marked q⟩⟩
  comp {X Y Z} f g := ⟨f.1 ≫ g.1, fun q hq => by
    obtain ⟨y, rfl⟩ := g.2 q hq
    obtain ⟨x, rfl⟩ := f.2 y ((g.1.2 y).1 hq)
    exact ⟨x, MarkedPointSurface.forget.map_comp_apply f.1 g.1 x⟩⟩

instance instTopologicalSpaceHom (X Y : CoveredSurface.{u}) : TopologicalSpace (X ⟶ Y) :=
  .induced Subtype.val inferInstance

/-- The underlying map of surfaces. -/
abbrev toSurfaceHom {X Y : CoveredSurface.{u}} (f : X ⟶ Y) :
    X.marked.surface ⟶ Y.marked.surface :=
  f.1.1

theorem hom_ext {X Y : CoveredSurface.{u}} {f g : X ⟶ Y}
    (h : toSurfaceHom f = toSurfaceHom g) : f = g :=
  Subtype.ext (Subtype.ext h)

theorem isInducing_toSurfaceHom (X Y : CoveredSurface.{u}) :
    Topology.IsInducing fun f : X ⟶ Y => toSurfaceHom f :=
  (Topology.IsInducing.induced (Subtype.val : (X.marked ⟶ Y.marked) → _)).comp
    (Topology.IsInducing.induced (Subtype.val : (X ⟶ Y) → _))

theorem continuous_comp (X Y Z : CoveredSurface.{u}) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  (isInducing_toSurfaceHom X Z).continuous_iff.2 ((Surface.continuous_comp false _ _ _).comp
    (((isInducing_toSurfaceHom X Y).continuous.comp continuous_fst).prodMk
      ((isInducing_toSurfaceHom Y Z).continuous.comp continuous_snd)))

/-- The functor to sets. -/
def forget : CoveredSurface.{u} ⥤ Type u where
  obj X := MarkedPointSurface.forget.obj X.marked
  map f := MarkedPointSurface.forget.map f.1
  map_id X := MarkedPointSurface.forget.map_id X.marked
  map_comp f g := MarkedPointSurface.forget.map_comp f.1 g.1

theorem mono_hom {X Y : CoveredSurface.{u}} (f : X ⟶ Y) : Mono f :=
  ⟨fun _ _ h => hom_ext (Subtype.ext (ContinuousMap.ext fun x =>
    Surface.Hom.injective (toSurfaceHom f)
      (congrArg (fun g => Surface.Hom.toContinuousMap (toSurfaceHom g) x) h)))⟩

/-- The hitting embeddings are the covering morphisms of one-member families. -/
theorem coversMarks_singleHom_iff {X Y : MarkedPointSurface.{u}} (f : X ⟶ Y) :
    MarkedPointSurface.CoversMarks (MarkedPointSurface.singleHom f) ↔
      ∀ q ∈ Y.marks, q ∈ range (MarkedPointSurface.forget.map f) := by
  refine ⟨fun h q hq => ?_, fun h j q hq => ?_⟩
  · obtain ⟨i, g, hg, hx⟩ := h (0 : Fin 1) q hq
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : f = g := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hg)).2
    exact hx
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(0 : Fin 1), f, rfl, h q hq⟩

/-- An embedding that hits the marked points factors through every one with a larger image. -/
theorem exists_factor {X N Y : CoveredSurface.{u}} (g : N ⟶ Y) (f : X ⟶ Y)
    (h : range (Surface.Hom.toContinuousMap (toSurfaceHom f)) ⊆
      range (Surface.Hom.toContinuousMap (toSurfaceHom g))) :
    ∃ a : X ⟶ N, a ≫ g = f := by
  obtain ⟨a, ha⟩ := Surface.exists_comp_eq_of_range_subset _ _ h
  have hax : ∀ x, MarkedPointSurface.forget.map g.1 ((Surface.forget false).map a x) =
      MarkedPointSurface.forget.map f.1 x := fun x =>
    ((Surface.forget false).map_comp_apply a _ x).symm.trans
      (congrArg (fun φ => (Surface.forget false).map φ x) ha)
  refine ⟨⟨⟨a, fun x => ?_⟩, fun q hq => ?_⟩, hom_ext ha⟩
  · rw [← g.1.2, ← f.1.2]
    exact iff_of_eq (congrArg (· ∈ Y.marked.marks) (hax x))
  · obtain ⟨x, hx⟩ := f.2 _ ((g.1.2 q).2 hq)
    exact ⟨x, Surface.Hom.injective (toSurfaceHom g) ((hax x).trans hx)⟩

end CoveredSurface

end FactorizationHomology.Bridge

end
