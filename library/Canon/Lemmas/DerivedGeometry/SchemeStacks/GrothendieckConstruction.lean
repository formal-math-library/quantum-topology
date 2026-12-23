import Canon.DerivedGeometry.SchemeStack.ElementsFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceElements
import Canon.Lemmas.InfinityCat.ElementsIdentification
import Mathlib.CategoryTheory.ShrinkYoneda

/-!
# The Grothendieck construction for functors to sets

A functor to sets is the same as a left fibration whose lifts are unique: its value at an object is
the set of points over the object, and an arrow moves the points along the edges over it.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_iso_elementsFibration_iff`: the left fibrations of the
  functors to sets are the maps with unique lifts and small fibres.
* `DerivedGeometry.ClassicalPrestack.existsUnique_natTrans_elementsFibration`: the maps between them
  are the natural transformations.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat.IsDiscreteLeftFibration

variable {C : Type (u + 1)} [Category.{u} C] {X : SSet.{u + 1}} {q : X ⟶ nerve C}

/-- The points over an object. -/
abbrev PointsAt (q : X ⟶ nerve C) (c : C) : Type (u + 1) :=
  {x : X _⦋0⦌ // q.app _ x = nerveEquiv.symm c}

variable (hq : IsDiscreteLeftFibration q)

include hq in
/-- There is exactly one edge over an arrow that starts at a given point. -/
theorem existsUnique_edge {c d : C} (f : c ⟶ d) (a : PointsAt q c) :
    ∃! y : X _⦋1⦌, q.app _ y = ComposableArrows.mk₁ f ∧ vertexOf y 0 = a.1 :=
  hq 1 (ComposableArrows.mk₁ f) a.1 (a.2.trans (ComposableArrows.ext₀ rfl))

/-- The end of the edge over an arrow that starts at a given point. -/
def move {c d : C} (f : c ⟶ d) (a : PointsAt q c) : PointsAt q d :=
  ⟨vertexOf (hq.existsUnique_edge f a).choose 1, by
    rw [← vertexOf_app, (hq.existsUnique_edge f a).choose_spec.1.1]
    exact ComposableArrows.ext₀ rfl⟩

/-- Every edge over the arrow from the given point ends at the moved point. -/
theorem vertexOf_one_eq_move {c d : C} {f : c ⟶ d} {a : PointsAt q c} {y : X _⦋1⦌}
    (hy : q.app _ y = ComposableArrows.mk₁ f) (ha : vertexOf y 0 = a.1) :
    vertexOf y 1 = (hq.move f a).1 :=
  congrArg (vertexOf · 1) ((hq.existsUnique_edge f a).choose_spec.2 y ⟨hy, ha⟩)

/-- The functor of the points over the objects. -/
def pointsFunctor : C ⥤ Type (u + 1) where
  obj := PointsAt q
  map f := ↾hq.move f
  map_id c := by
    refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
    have hv (i : Fin 2) : vertexOf (X.σ 0 a.1) i = a.1 :=
      (vertexOf_map (SimplexCategory.σ (0 : Fin 1)).op a.1 i).trans
        ((congrArg (vertexOf a.1) (Subsingleton.elim (α := Fin 1) _ 0)).trans
          (vertexOf_zero_self a.1))
    refine (hq.vertexOf_one_eq_move (f := 𝟙 c) (y := X.σ 0 a.1) ?_ (hv 0)).symm.trans (hv 1)
    rw [SSet.σ_naturality_apply, a.2]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_comp {c d e} f g := by
    refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
    obtain ⟨y, ⟨hy, hy0⟩, -⟩ := hq 2 (ComposableArrows.mk₂ f g) a.1
      (a.2.trans (ComposableArrows.ext₀ rfl))
    have h₁ : vertexOf y 1 = (hq.move f a).1 :=
      (vertexOf_δ 2 y 1).symm.trans (hq.vertexOf_one_eq_move
        (by rw [δ_naturality_apply, hy, nerve.δ₂_mk₂_eq]) ((vertexOf_δ 2 y 0).trans hy0))
    have h₂ : vertexOf y 2 = (hq.move g (hq.move f a)).1 :=
      (vertexOf_δ 0 y 1).symm.trans (hq.vertexOf_one_eq_move
        (by rw [δ_naturality_apply, hy, nerve.δ₀_mk₂_eq]) ((vertexOf_δ 0 y 0).trans h₁))
    exact ((vertexOf_δ 1 y 1).symm.trans (hq.vertexOf_one_eq_move
      (by rw [δ_naturality_apply, hy, nerve.δ₁_mk₂_eq]) ((vertexOf_δ 1 y 0).trans hy0))).symm.trans
        h₂

end InfinityCat.IsDiscreteLeftFibration

namespace DerivedGeometry.ClassicalPrestack

open IsDiscreteLeftFibration

variable {C : Type (u + 1)} [Category.{u} C] {X : SSet.{u + 1}} {q : X ⟶ nerve C}

/-- A map with unique lifts and small fibres is the left fibration of the functor of its points. -/
theorem exists_iso_elementsFibration (hq : IsDiscreteLeftFibration q)
    [FunctorToTypes.Small.{u} hq.pointsFunctor] :
    ∃ F : C ⥤ Type u, Nonempty (elementsFibration.{u + 1} F ≅ Over.mk q) := by
  let F := FunctorToTypes.shrink.{u} hq.pointsFunctor
  let pt (v : F.Elements) : PointsAt q v.1 := (equivShrink (hq.pointsFunctor.obj v.1)).symm v.2
  have hpt {v w : F.Elements} (f : v ⟶ w) : hq.move f.1 (pt v) = pt w :=
    (Equiv.eq_symm_apply _).2 f.2
  let π : (nerve F.Elements : SSet.{u + 1}) ⟶ nerve C := nerveMap (CategoryOfElements.π F)
  have he (v : (nerve F.Elements : SSet.{u + 1}) _⦋0⦌) :
      q.app _ (pt (nerveEquiv v)).1 = π.app _ v :=
    (pt (nerveEquiv v)).2.trans (ComposableArrows.ext₀ rfl)
  have hE (f : (nerve F.Elements : SSet.{u + 1}) _⦋1⦌) :
      vertexOf (hq.liftSimplex π (fun v => (pt (nerveEquiv v)).1) he f) 1 =
        (pt (nerveEquiv (vertexOf f 1))).1 := by
    refine (hq.vertexOf_one_eq_move (f := (ComposableArrows.hom f).1) (a := pt _) ?_ ?_).trans
      (congrArg Subtype.val (hpt (ComposableArrows.hom f)))
    · rw [app_liftSimplex]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact start_liftSimplex ..
  have hm := hq.liftMap_comp π _ he hE
  have hinj {v w : F.Elements} (h : (pt v).1 = (pt w).1) : v = w := by
    obtain ⟨c, a⟩ := v
    obtain ⟨d, b⟩ := w
    obtain rfl : c = d := nerveEquiv.symm.injective
      ((pt ⟨c, a⟩).2.symm.trans ((congrArg (q.app _) h).trans (pt ⟨d, b⟩).2))
    exact congrArg _ ((equivShrink _).symm.injective (Subtype.ext h))
  have := isIso_of_bijective (ReducedPoints.isDiscreteLeftFibration_elements_small F) hq _ hm
    ⟨fun v w h => nerveEquiv.injective (hinj (by
      simpa only [liftMap_app_vertex] using h)), fun x => by
      let a : PointsAt q (nerveEquiv (q.app _ x)) := ⟨x, (nerveEquiv.symm_apply_apply _).symm⟩
      exact ⟨nerveEquiv.symm (F.elementsMk _ (equivShrink (hq.pointsFunctor.obj _) a)),
        (hq.liftMap_app_vertex π _ he hE _).trans
          (congrArg Subtype.val ((equivShrink (hq.pointsFunctor.obj _)).symm_apply_apply a))⟩⟩
  exact ⟨F, ⟨Over.isoMk (@asIso _ _ _ _ _ this) hm⟩⟩

/-- **The left fibrations of the functors to sets** are, up to isomorphism, the maps with exactly
one lift of every simplex from a given first vertex and with small fibres. -/
theorem exists_iso_elementsFibration_iff :
    (∃ F : C ⥤ Type u, Nonempty (elementsFibration.{u + 1} F ≅ Over.mk q)) ↔
      IsDiscreteLeftFibration q ∧
        ∀ c : C, Small.{u} {x : X _⦋0⦌ // q.app _ x = nerveEquiv.symm c} := by
  refine ⟨fun ⟨F, ⟨i⟩⟩ => ?_, fun ⟨hq, h⟩ => @exists_iso_elementsFibration _ _ _ _ hq h⟩
  have hd := ReducedPoints.isDiscreteLeftFibration_elements_small F
  have hi {n : SimplexCategoryᵒᵖ} (y : (elementsFibration.{u + 1} F).left.obj n) :
      q.app _ (i.hom.left.app _ y) = (nerveMap (CategoryOfElements.π F)).app _ y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w i.hom) _) y
  have hs {n : SimplexCategoryᵒᵖ} (x : X.obj n) : ∃ y, i.hom.left.app _ y = x :=
    ⟨i.inv.left.app _ x, ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg CommaMorphism.left i.inv_hom_id) n) x⟩
  have hj {n : SimplexCategoryᵒᵖ} : Function.Injective (i.hom.left.app n) :=
    Function.LeftInverse.injective (g := i.inv.left.app n) fun y => ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg CommaMorphism.left i.hom_inv_id) n) y
  refine ⟨fun n t x hx => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, ⟨hy, hy0⟩, hu⟩ := hd n t x ((hi x).symm.trans hx)
    refine ⟨i.hom.left.app _ y, ⟨(hi y).trans hy, ?_⟩, fun z hz => ?_⟩
    · exact (vertexOf_app i.hom.left y 0).trans (congrArg _ hy0)
    · obtain ⟨z, rfl⟩ := hs z
      exact congrArg _ (hu z ⟨(hi z).symm.trans hz.1,
        hj ((vertexOf_app i.hom.left z 0).symm.trans hz.2)⟩)
  · refine small_of_surjective (α := F.obj c)
      (f := fun a => ⟨i.hom.left.app _ (nerveEquiv.symm (F.elementsMk c a)), (hi _).trans rfl⟩) ?_
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨⟨d, a⟩, rfl⟩ := nerveEquiv.symm.surjective y
    obtain rfl : d = c := nerveEquiv.symm.injective ((hi _).symm.trans hx)
    exact ⟨a, rfl⟩

/-- **The maps over the base between the left fibrations of two functors are the natural
transformations**, acting on the elements. -/
theorem existsUnique_natTrans_elementsFibration {F G : C ⥤ Type u}
    (m : elementsFibration.{u + 1} F ⟶ elementsFibration.{u + 1} G) :
    ∃! α : F ⟶ G, nerveMap (CategoryOfElements.map α) = m.left :=
  existsUnique_natTrans_of_isEquivalence (leftFibrations_nerveMap_π_small F) (Category.id_comp _)
    (isEquivalence_of_isIso (𝟙 _)) (Over.w m)

end DerivedGeometry.ClassicalPrestack

end
