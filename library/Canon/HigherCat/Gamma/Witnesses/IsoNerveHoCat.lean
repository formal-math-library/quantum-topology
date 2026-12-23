import Canon.HigherCat.Gamma.Witnesses.IsoNerveArrow
import Canon.HigherCat.HoCat.Sanity
import Canon.Lemmas.HigherCat.EdgeClass

/-!
# The homotopy category of a classification diagram is the category

For a category `C` the homotopy category `HigherCat.hoCat` of the 1-uple simplicial space of the
classification diagram of `C` is equivalent to `C`: the functor `HigherCat.isoNerveHo C` sends an
object to its point and a morphism to the class of its edge, it is bijective on objects, full and
faithful, and it commutes with the maps induced by functors. So the values of a functor from
Segal's category to categories are read off the homotopy categories of its classification
diagrams.

## Main statements

* `HigherCat.isoNerveHo`, `HigherCat.full_isoNerveHo`, `HigherCat.faithful_isoNerveHo`.
* `HigherCat.isoNerveHo_obj_surjective`.
* `HigherCat.isoNerveHo_comp_map`: compatibility with the functors.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace HoCatSanity

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The arrow with constant paths of the classification diagram given by a morphism `f`, between
the points of its source and of its target. -/
noncomputable def isoNerveHom {a b : C} (f : a ⟶ b) :
    ((ofSimplicial.obj (isoNerve C)).homSpace (isoNervePoint a) (isoNervePoint b)).Obj :=
  hoCat.edgeArrow (ofSimplicial.obj (isoNerve C)) (isoNerveEdge f)
    (edgeSource_isoNerveEdge f) (edgeTarget_isoNerveEdge f)

/-- The classes of the arrows of a composable pair of morphisms compose to the class of the
arrow of the composite. -/
theorem homMk_isoNerveHom_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    hoCat.homMk (isoNerveHom f) ≫ hoCat.homMk (isoNerveHom g) =
      hoCat.homMk (isoNerveHom (f ≫ g)) := by
  refine hoCat.homMk_comp_of_isComposite _ _ _ _ ?_
  obtain ⟨x, y, z, p, q, w, hc, h1, h2, h3⟩ := isComposite_isoNerveArrow f g
  have key : ∀ {a b : C} (f : a ⟶ b),
      (⟨isoNervePoint a, isoNervePoint b, SSet.π₀.mk (isoNerveHom f)⟩ : HoArrow (isoNerve C)) =
        isoNerveArrow f := fun f =>
    HoArrow.mk_point_eq_ofEdge (isoNerveEdge f) (edgeSource_isoNerveEdge f)
      (edgeTarget_isoNerveEdge f)
  rw [← key] at h1 h2 h3
  cases h1
  cases h2
  cases h3
  exact hc

/-- The functor from a category to the homotopy category of its classification diagram: an
object goes to its point and a morphism to the class of its edge. -/
noncomputable def isoNerveHo (C : Type u) [Category.{v} C] :
    C ⥤ hoCat (ofSimplicial.obj (isoNerve C)) where
  obj a := hoCat.mk (isoNervePoint a)
  map f := hoCat.homMk (isoNerveHom f)
  map_id a := by
    refine Eq.trans ?_ (hoCat.homMk_idHom _)
    refine hoCat.homMk_congr (arrowClass_eq_of_π₀_mk_eq _ ?_)
    refine Eq.trans ?_ (congrArg SSet.π₀.mk (idHom_eq_idPoint
      (X := ofSimplicial.obj (isoNerve C)) (isoNervePoint a))).symm
    have h := isoNerveArrow_id a
    rw [isoNerveArrow, ← HoArrow.mk_point_eq_ofEdge (isoNerveEdge (𝟙 a))
      (edgeSource_isoNerveEdge (𝟙 a))
      (edgeTarget_isoNerveEdge (𝟙 a))] at h
    exact (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2).symm
  map_comp f g := (homMk_isoNerveHom_comp f g).symm

/-- Every object of the homotopy category of the classification diagram is the point of an
object of the category. -/
theorem isoNerveHo_obj_surjective : Function.Surjective (isoNerveHo C).obj := fun p => by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  exact ⟨isoNerveObj (C := C) x, congrArg (fun y => hoCat.mk (X := ofSimplicial.obj (isoNerve C)) y)
    (isoNervePoint_isoNerveObj (C := C) x)⟩

/-- Every morphism of the homotopy category between points of objects is the class of the edge
of a morphism. -/
instance full_isoNerveHo : (isoNerveHo C).Full := ⟨fun {a b} g => by
  obtain ⟨u, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace (ofSimplicial.obj (isoNerve C))
    (isSegalSpace_isoNerve C) g
  obtain ⟨f, hf⟩ := exists_isoNerveArrow_of_src_tgt
    (⟨isoNervePoint a, isoNervePoint b, SSet.π₀.mk u⟩ : HoArrow (isoNerve C)) rfl rfl
  rw [isoNerveArrow, ← HoArrow.mk_point_eq_ofEdge (isoNerveEdge f) (edgeSource_isoNerveEdge f)
    (edgeTarget_isoNerveEdge f)] at hf
  exact ⟨f, hoCat.homMk_congr (arrowClass_eq_of_π₀_mk_eq _
    (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hf).2)).2).symm)⟩⟩

/-- Different morphisms give different morphisms of the homotopy category. -/
instance faithful_isoNerveHo : (isoNerveHo C).Faithful := ⟨fun {a b} f g h => by
  refine isoNerveArrow_injective ?_
  have h' := (hoCat.homMk_eq_iff_of_isSegalSpace (ofSimplicial.obj (isoNerve C))
    (isSegalSpace_isoNerve C) _ _).1 h
  rw [isoNerveArrow, isoNerveArrow, ← HoArrow.mk_point_eq_ofEdge (isoNerveEdge f)
    (edgeSource_isoNerveEdge f) (edgeTarget_isoNerveEdge f), ← HoArrow.mk_point_eq_ofEdge
    (isoNerveEdge g) (edgeSource_isoNerveEdge g) (edgeTarget_isoNerveEdge g)]
  exact congrArg (fun w => (⟨isoNervePoint a, isoNervePoint b, w⟩ : HoArrow (isoNerve C))) h'⟩

/-- The map of classification diagrams of a functor sends the point of an object to the point
of its image. -/
theorem objMap_isoNerveMap_isoNervePoint (F : C ⥤ D) (a : C) :
    objMap (ofSimplicial.map (isoNerveMap F)) (isoNervePoint a) = isoNervePoint (F.obj a) :=
  isoNerveMap_app_isoNervePoint F a

/-- The functor of homotopy categories induced by a functor is that functor, read through the
classification diagrams. -/
theorem isoNerveHo_comp_map (F : C ⥤ D) :
    isoNerveHo C ⋙ hoCat.map (ofSimplicial.map (isoNerveMap F)) = F ⋙ isoNerveHo D := by
  refine CategoryTheory.Functor.ext (fun a => congrArg
    (fun y => hoCat.mk (X := ofSimplicial.obj (isoNerve D)) y)
    (objMap_isoNerveMap_isoNervePoint F a)) fun a b f => ?_
  have h := hoCat.map_map_homMk (ofSimplicial.map (isoNerveMap F)) (isoNerveHom f)
  have hp : objMap (homSpaceMap (ofSimplicial.map (isoNerveMap F)) (isoNervePoint a)
      (isoNervePoint b)) (isoNerveHom f) = _ :=
    mapSpace.map_point (isoNerveMap F) (isoNerveEdge f) (edgeSource_isoNerveEdge f)
      (edgeTarget_isoNerveEdge f)
  refine h.trans (Eq.trans (congrArg hoCat.homMk hp) ?_)
  refine (hoCat.homOfEdge_eq_eqToHom_comp (ofSimplicial.obj (isoNerve D))
    (objMap_isoNerveMap_isoNervePoint F a) (objMap_isoNerveMap_isoNervePoint F b) _ _ _ ?_ ?_).trans
      ?_
  · exact (edgeSource_map _ _).trans ((congrArg _ (edgeSource_isoNerveEdge f)).trans
      (objMap_isoNerveMap_isoNervePoint F a))
  · exact (edgeTarget_map _ _).trans ((congrArg _ (edgeTarget_isoNerveEdge f)).trans
      (objMap_isoNerveMap_isoNervePoint F b))
  · congr 2
    exact hoCat.homOfEdge_congr (ofSimplicial.obj (isoNerve D)) (x := isoNervePoint (F.obj a))
      (y := isoNervePoint (F.obj b)) (isoNerveMap_app_isoNerveEdge F f) _ _
      (edgeSource_isoNerveEdge (F.map f)) (edgeTarget_isoNerveEdge (F.map f))

end HigherCat
