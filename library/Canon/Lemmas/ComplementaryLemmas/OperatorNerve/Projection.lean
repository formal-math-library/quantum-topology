import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.RelativeProduct
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# The nerve of a category over a small category

A functor `P : D ⥤ B` to a category `B` in the lowest universe gives a map from the nerve of `D` to
the nerve of `B`, lifted to the universe of `D` (`projection P`). It is an inner fibration. Its
coCartesian edges are the morphisms that are coCartesian over `B` in the sense of ordinary category
theory (`isCocartesianEdge_projection_iff`), and relative products in `D` are relative products in
the nerve (`IsProductOver.isDiscreteRelativeLimit_projection`).
-/

universe v u

open CategoryTheory Simplicial SSet Opposite InfinityCat

namespace ComplementaryLemmas.OperatorNerve

attribute [local instance] uliftCategory

variable {D : Type u} [Category.{v} D] {B : Type} [Category.{0} B] (P : D ⥤ B)

/-- The map from the nerve of a category to the lifted nerve of a small category that a functor
gives. -/
def projection : nerve D ⟶ uliftFunctor.{max u v}.obj (nerve B) where
  app _ := ↾fun s => ULift.up (s ⋙ P)
  naturality _ _ _ := rfl

/-- The functor to the category `B` lifted to the universes of `D`. -/
abbrev liftedFunctor : D ⥤ ULiftHom.{v} (ULift.{u} B) := P ⋙ ULift.upFunctor ⋙ ULiftHom.up

variable (B) in
/-- The nerve of the lifted category is the lifted nerve. -/
def liftedNerveIso :
    nerve (ULiftHom.{v} (ULift.{u} B)) ≅ uliftFunctor.{max u v}.obj (nerve B) where
  hom :=
    { app _ := ↾fun s => ULift.up (s ⋙ ULiftHom.down ⋙ ULift.downFunctor)
      naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾fun s => s.down ⋙ ULift.upFunctor ⋙ ULiftHom.up
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The projection is the map of nerves of the lifted functor. -/
theorem refl_hom_comp_projection : (Iso.refl (nerve D)).hom ≫ projection P =
    nerveMap (liftedFunctor P) ≫ (liftedNerveIso.{v, u} B).hom := rfl

/-- The projection is an inner fibration. -/
theorem innerFibrations_projection : innerFibrations (projection P) :=
  have h : innerFibrations (nerveMap (liftedFunctor P)) :=
    (innerFibration_iff _).1 (innerFibration_nerveMap _)
  (innerFibrations.arrow_mk_iso_iff (Arrow.isoMk (f := Arrow.mk (nerveMap (liftedFunctor P)))
    (g := Arrow.mk (projection P)) (Iso.refl _) (liftedNerveIso.{v, u} B)
    (refl_hom_comp_projection P))).1 h

/-- A morphism `f : x ⟶ y` is coCartesian over `B`: a morphism `g` out of `x` whose image factors as
`P f ≫ w` factors through `f` in exactly one way over `w`. -/
def IsCocartesianOver {x y : D} (f : x ⟶ y) : Prop :=
  ∀ ⦃z : D⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
    ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g

/-- The edge of a morphism is coCartesian for the projection exactly if the morphism is coCartesian
over `B`. -/
theorem isCocartesianEdge_projection_iff {x y : D} (f : x ⟶ y) :
    IsCocartesianEdge (projection P) (ComposableArrows.mk₁ f) ↔ IsCocartesianOver P f := by
  have h : IsCoCartesianEdge (nerveMap (liftedFunctor P)) (ComposableArrows.mk₁ f) ↔
      IsCocartesianOver P f := by
    rw [isCoCartesianEdge_nerveMap_mk₁_iff]
    refine forall_congr' fun z => forall_congr' fun g => ⟨fun H w hw => ?_, fun H w hw => ?_⟩
    · obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := H ⟨w⟩ (congrArg ULift.up hw)
      exact ⟨k, ⟨congrArg ULift.down hk, hk'⟩, fun l hl => hu l ⟨congrArg ULift.up hl.1, hl.2⟩⟩
    · obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := H w.down (congrArg ULift.down hw)
      exact ⟨k, ⟨congrArg ULift.up hk, hk'⟩, fun l hl => hu l ⟨congrArg ULift.down hl.1, hl.2⟩⟩
  rw [← h]
  exact ⟨isCoCartesianEdge_of_iso (Iso.refl _) (liftedNerveIso.{v, u} B)
    (refl_hom_comp_projection P), isCocartesianEdge_of_iso (Iso.refl _) (liftedNerveIso.{v, u} B)
    (refl_hom_comp_projection P)⟩

variable {P} {n : ℕ} {x : D} {y : Fin n → D} {e : ∀ i, x ⟶ y i}

/-- The morphisms of a relative product exhibit a relative product for the projection. -/
theorem IsProductOver.isDiscreteRelativeLimit_projection
    (he : IsProductOver P e) :
    IsDiscreteRelativeLimit (projection P) (ComposableArrows.mk₀ x) fun i =>
      ComposableArrows.mk₁ (e i) :=
  isDiscreteRelativeLimit_of_iso (Iso.refl _) (liftedNerveIso.{v, u} B) (refl_hom_comp_projection P)
    (IsProductOver.isDiscreteRelativeLimit (P := liftedFunctor P) fun z α g h => by
      obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := he α.down g fun i => congrArg ULift.down (h i)
      exact ⟨k, ⟨congrArg ULift.up hk, hk'⟩, fun l hl => hu l ⟨congrArg ULift.down hl.1, hl.2⟩⟩)

end ComplementaryLemmas.OperatorNerve
