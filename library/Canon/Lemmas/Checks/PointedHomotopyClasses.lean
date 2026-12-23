import Canon.AlgebraicTopology.BasedRealization

/-!
# Based homotopy classes of based maps

`AlgebraicTopology.PointedHomotopyClasses X Y` is a set of morphisms in a quotient category. This
file shows that it is the set of based maps modulo homotopy through based maps.

## Main results

* `Checks.PointedHomotopyClasses.mk_surjective`: every class is the class of a based map.
* `Checks.PointedHomotopyClasses.mk_eq_mk_iff`: two based maps have the same class exactly when
  they are homotopic relative to the base point.
-/

open CategoryTheory AlgebraicTopology

universe u

namespace Checks.PointedHomotopyClasses

variable {X Y : PointedTopCat.{u}}

/-- A map of pointed spaces sends the base point to the base point. -/
theorem map_pt (f : X ⟶ Y) : f.right X.pt = Y.pt :=
  congrArg (fun h => h.hom PUnit.unit) (Under.w f)

/-- For based maps, a homotopy through based maps is a homotopy relative to the base point. -/
theorem homotopic_iff (f g : X ⟶ Y) :
    PointedTopCat.homotopic f g ↔ f.right.hom.HomotopicRel g.right.hom {X.pt} := by
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨H.toHomotopy, fun t x hx => ?_⟩⟩
    obtain rfl : x = X.pt := hx
    have h1 : H (t, X.pt) = Y.pt := H.prop t rfl
    exact h1.trans (map_pt f).symm
  · rintro ⟨H⟩
    refine ⟨⟨H.toHomotopy, fun t x hx => ?_⟩⟩
    obtain rfl : x = X.pt := hx
    exact (H.eq_fst t rfl).trans (map_pt f)

/-- Based homotopy is an equivalence relation that composition respects. -/
instance congruence_homotopic : Congruence PointedTopCat.homotopic.{u} where
  equivalence :=
    ⟨fun f => (homotopic_iff f f).2 (.refl _), fun h => (homotopic_iff _ _).2
      ((homotopic_iff _ _).1 h).symm, fun h h' => (homotopic_iff _ _).2
        (((homotopic_iff _ _).1 h).trans ((homotopic_iff _ _).1 h'))⟩
  comp_left f g g' h := by
    obtain ⟨H⟩ := (homotopic_iff g g').1 h
    refine (homotopic_iff _ _).2 ⟨⟨H.toHomotopy.comp (.refl f.right.hom), fun t x hx => ?_⟩⟩
    obtain rfl : x = _ := hx
    exact H.eq_fst t (map_pt f)
  comp_right g h := (homotopic_iff _ _).2 (((homotopic_iff _ _).1 h).comp_continuousMap g.right.hom)

/-- The based homotopy class of a based map. -/
def mk (f : X ⟶ Y) : PointedHomotopyClasses X Y :=
  (Quotient.functor PointedTopCat.homotopic).map f

/-- Two based maps have the same class exactly when they are homotopic relative to the base
point. -/
theorem mk_eq_mk_iff (f g : X ⟶ Y) :
    mk f = mk g ↔ f.right.hom.HomotopicRel g.right.hom {X.pt} :=
  (Quotient.functor_map_eq_iff _ f g).trans (homotopic_iff f g)

/-- Every based homotopy class is the class of a based map. -/
theorem mk_surjective : Function.Surjective (mk (X := X) (Y := Y)) :=
  fun a => Quot.exists_rep a

end Checks.PointedHomotopyClasses
