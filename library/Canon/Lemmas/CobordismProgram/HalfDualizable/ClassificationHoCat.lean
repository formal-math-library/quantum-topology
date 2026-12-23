import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.IsoNerveSegal
import Canon.Lemmas.HigherCat.UnitEndomorphisms

/-!
# The category inside the homotopy category of its classification diagram

A target for half dualizable objects is presented by categories of chains, through classification
diagrams.  To compute in its homotopy category we identify the homotopy category of the
classification diagram of a category `C` with `C`: an object goes to its point and a morphism to
the class of its edge.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.classHoFunctor C`: the functor, full, faithful and
  bijective on objects.
* `CobordismProgram.HalfDualizableTarget.classHoFunctor_comp_map`: it commutes with functors.
* `CobordismProgram.HalfDualizableTarget.classHom_eq`: its values are classes of the arrows
  `CobordismProgram.HalfDualizableTarget.classArrow` of edges with constant paths.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismProgram.HalfDualizableTarget

variable (C : Type u) [Category.{v} C]

/-- The classification diagram is a Segal space. -/
theorem isSegalSpace_classification : IsSegalSpace (isoNerve C) := by
  have hK : ∀ k : ℕ, SSet.KanComplex ((isoNerve C) _⦋k⦌) := fun k => kanComplex_isoNerve_obj C _
  refine ⟨hK, fun m n => ?_⟩
  have := fibration_isoNerve_map_const C n 0
  have sq := (isPullback_isoNerve_map_subinterval C m n).flip
  have := hK m
  have := hK n
  have := hK 0
  exact .of_isWeakEquivalence_lift sq.w.symm (isWeakEquivalence_hoPullback_lift_of_isPullback sq)

variable {C}

/-- The class of the edge of a morphism. -/
noncomputable def classHom {a b : C} (f : a ⟶ b) :
    (hoCat.mk (isoNervePoint a) : hoCat (ofSimplicial.obj (isoNerve C))) ⟶
      hoCat.mk (isoNervePoint b) :=
  hoCat.homOfEdge (X := ofSimplicial.obj (isoNerve C)) (isoNerveEdge f)
    (edgeSource_isoNerveEdge f) (edgeTarget_isoNerveEdge f)

/-- An equality of chains gives an equality of the vertices they give in the diagram. -/
theorem isoNerveIncl_app_map {k l : SimplexCategory} (θ : l ⟶ k)
    (c : (nerve C).obj (op k)) :
    (((isoNerve C).map θ.op).app (op ⦋0⦌)) (((isoNerveIncl C).app (op k)).app (op ⦋0⦌) c) =
      ((isoNerveIncl C).app (op l)).app (op ⦋0⦌) ((nerve C).map θ.op c) :=
  (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) c)
    ((isoNerveIncl C).naturality θ.op)).symm

/-- The edge of an identity is degenerate. -/
theorem isoNerveEdge_id (a : C) :
    isoNerveEdge (𝟙 a) = ((isoNerve C).σ 0).app (op ⦋0⦌) (isoNervePoint a) :=
  ((isoNerveIncl_app_map (SimplexCategory.σ 0) (ComposableArrows.mk₀ a)).trans
    (congrArg (((isoNerveIncl C).app (op ⦋1⦌)).app (op ⦋0⦌))
      (nerve.σ₀_mk₀_eq a))).symm

variable (C)

/-- The functor from a category to the homotopy category of its classification diagram. -/
noncomputable def classHoFunctor : C ⥤ hoCat (ofSimplicial.obj (isoNerve C)) where
  obj a := hoCat.mk (isoNervePoint a)
  map f := classHom f
  map_id a := by
    refine (hoCat.homOfEdge_congr _ (isoNerveEdge_id a) _ _
      (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _)).trans ?_
    exact hoCat.homOfEdge_σ (ofSimplicial.obj (isoNerve C)) (isoNervePoint a) _ _ _
  map_comp {a b c} f g := by
    let t := ((isoNerveIncl C).app (op ⦋2⦌)).app (op ⦋0⦌) (ComposableArrows.mk₂ f g)
    have hv : ∀ (v : Fin 3), triangleVertex (isoNerve C) t v =
        isoNervePoint ((ComposableArrows.mk₂ f g).obj v) := fun v =>
      (isoNerveIncl_app_map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) _).trans
        (congrArg _ (ComposableArrows.ext₀ rfl))
    have h := hoCat.homOfEdge_comp_of_triangle (ofSimplicial.obj (isoNerve C))
      (x := isoNervePoint a) (y := isoNervePoint b) (z := isoNervePoint c) t (hv 0) (hv 1) (hv 2)
    refine Eq.symm ((congrArg₂ (· ≫ ·) ?_ ?_).trans (h.trans ?_))
    all_goals refine hoCat.homOfEdge_congr _ ?_ _ _ _ _
    · exact ((isoNerveIncl_app_map (SimplexCategory.δ (2 : Fin 3)) _).trans
        (congrArg _ (nerve.δ₂_mk₂_eq f g))).symm
    · exact ((isoNerveIncl_app_map (SimplexCategory.δ (0 : Fin 3)) _).trans
        (congrArg _ (nerve.δ₀_mk₂_eq f g))).symm
    · exact (isoNerveIncl_app_map (SimplexCategory.δ (1 : Fin 3)) _).trans
        (congrArg _ (nerve.δ₁_mk₂_eq f g))

/-- The functor is bijective on objects. -/
theorem classHoFunctor_obj_bijective : Function.Bijective (classHoFunctor C).obj :=
  ⟨fun _ _ h => isoNervePoint_injective
    ((hoCat.mk_bijective (X := ofSimplicial.obj (isoNerve C))).1 h), fun p => by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    exact ⟨isoNerveObj x, congrArg (hoCat.mk (X := ofSimplicial.obj (isoNerve C)))
      (isoNervePoint_isoNerveObj x)⟩⟩

variable {C}

/-- The point of the space of arrows given by the edge of a morphism. -/
noncomputable abbrev classPoint {a b : C} (f : a ⟶ b) :
    (mapSpace (isoNerve C) (isoNervePoint a) (isoNervePoint b)) _⦋0⦌ :=
  mapSpace.point (isoNerve C) (isoNerveEdge f) (edgeSource_isoNerveEdge f)
    (edgeTarget_isoNerveEdge f)

/-- The edge of a morphism as an arrow of the classification diagram. -/
noncomputable def classArrow {a b : C} (f : a ⟶ b) :
    ((ofSimplicial.obj (isoNerve C)).homSpace (isoNervePoint a) (isoNervePoint b)).Obj :=
  hoCat.edgeArrow (ofSimplicial.obj (isoNerve C)) (x := isoNervePoint a) (y := isoNervePoint b)
    (isoNerveEdge f) (edgeSource_isoNerveEdge f) (edgeTarget_isoNerveEdge f)

/-- The class of the edge of a morphism is the class of its arrow. -/
theorem classHom_eq {a b : C} (f : a ⟶ b) :
    classHom f = hoCat.homMk (X := ofSimplicial.obj (isoNerve C)) (classArrow f) :=
  rfl

/-- The components of the space of arrows between two points are the morphisms. -/
theorem classPoint_bijective (a b : C) :
    Function.Bijective fun f : a ⟶ b => SSet.π₀.mk (classPoint f) := by
  let S := a ⟶ b
  have hS : ∀ e : (nerve C) _⦋1⦌,
      (∃ s : ULift.{u} S, ComposableArrows.mk₁ s.down = e) ↔
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = ComposableArrows.mk₀ a ∧
          (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = ComposableArrows.mk₀ b := by
    intro e
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
      obtain rfl : x = a := congrArg (fun F : ComposableArrows C 0 => F.obj' 0) ha
      obtain rfl : y = b := congrArg (fun F : ComposableArrows C 0 => F.obj' 0) hb
      exact ⟨⟨g⟩, rfl⟩
  have hinj : Function.Injective fun s : ULift.{u} S => ComposableArrows.mk₁ s.down :=
    fun s t h => ULift.ext _ _
      ((Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans
        ((Category.id_comp _).trans (Category.comp_id _)))
  have sq := isPullback_isoNerveIncl_app_one C (ComposableArrows.mk₀ a) (ComposableArrows.mk₀ b)
    _ hinj hS (SSet.stdSimplex.isTerminalObj₀.from _)
  have := fibration_lift_isoNerve_map_const C
  have hw := (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀
  have key : ∀ s : ULift.{u} S,
      ((hoPullback.lift sq.w).app (op ⦋0⦌)) s = classPoint s.down := fun s => by
    have e : ((hoPullback.lift sq.w).app (op ⦋0⦌)) s =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm s ≫ hoPullback.lift sq.w) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine e.trans (congrArg SSet.yonedaEquiv (hoPullback.hom_ext ?_ ?_ ?_))
    · refine Eq.trans ?_ (hoPullback.lift_fst _).symm
      rw [Category.assoc, hoPullback.lift_fst]
      exact SSet.yonedaEquiv.injective rfl
    · refine Eq.trans ?_ (hoPullback.lift_snd _).symm
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · refine Eq.trans ?_ (hoPullback.lift_path _).symm
      rw [Category.assoc, hoPullback.lift_path]
      exact SSet.yonedaEquiv.injective rfl
  constructor
  · intro f g h
    have := hw.1 (a₁ := SSet.π₀.mk (⟨f⟩ : ULift.{u} S)) (a₂ := SSet.π₀.mk (⟨g⟩ : ULift.{u} S))
      (by rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, key, key]; exact h)
    exact congrArg ULift.down (congrArg (π₀DiscreteEquiv (ULift.{u} S)) this)
  · intro c
    obtain ⟨s, hs⟩ := hw.2 c
    obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective s
    exact ⟨(s : ULift.{u} S).down, by rw [← hs, SSet.mapπ₀_mk, key]; rfl⟩

/-- Every morphism between points is the class of the edge of a morphism. -/
instance : (classHoFunctor C).Full := ⟨fun {a b} g => by
  obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq (X := ofSimplicial.obj (isoNerve C))
    (isSegalSpace_classification C) g
  obtain ⟨f, hf⟩ := (classPoint_bijective a b).2 (SSet.π₀.mk u)
  refine ⟨f, ?_⟩
  refine (classHom_eq f).trans ?_
  exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
    (X := ofSimplicial.obj (isoNerve C)) hf)⟩

/-- Different morphisms have different classes. -/
instance : (classHoFunctor C).Faithful := ⟨fun {a b} f g h =>
  have h' := (classHom_eq f).symm.trans (h.trans (classHom_eq g))
  have k := hoCat.π₀_mk_eq_of_homMk_eq (X := ofSimplicial.obj (isoNerve C))
    (x := isoNervePoint a) (y := isoNervePoint b) (isSegalSpace_classification C) h'
  (classPoint_bijective a b).1 k⟩

variable {D : Type u} [Category.{v} D]

/-- A functor sends the edge of a morphism to the edge of its image. -/
theorem isoNerveMap_app_edge (F : C ⥤ D) {a b : C} (f : a ⟶ b) :
    ((isoNerveMap F).app (op ⦋1⦌)).app (op ⦋0⦌) (isoNerveEdge f) = isoNerveEdge (F.map f) :=
  ComposableArrows.ext₀ (congrArg Core.mk
    (ComposableArrows.ext₁ (F := ComposableArrows.mk₁ f ⋙ F) (G := ComposableArrows.mk₁ (F.map f))
      rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The functors commute with the maps that functors induce. -/
theorem classHoFunctor_comp_map (F : C ⥤ D) :
    classHoFunctor C ⋙ hoCat.map (ofSimplicial.map (isoNerveMap F)) =
      F ⋙ classHoFunctor D := by
  refine CategoryTheory.Functor.ext
    (fun a => congrArg (hoCat.mk (X := ofSimplicial.obj (isoNerve D)))
      (isoNerveMap_app_isoNervePoint F a)) fun a b f => ?_
  have h := hoCat.map_map_homMk (ofSimplicial.map (isoNerveMap F)) (classArrow f)
  have hp : objMap (homSpaceMap (ofSimplicial.map (isoNerveMap F)) (isoNervePoint a)
      (isoNervePoint b)) (classArrow f) = _ :=
    mapSpace.map_point (isoNerveMap F) (isoNerveEdge f) (edgeSource_isoNerveEdge f)
      (edgeTarget_isoNerveEdge f)
  refine h.trans (Eq.trans (congrArg hoCat.homMk hp) ?_)
  refine (hoCat.homOfEdge_eq_eqToHom_comp (ofSimplicial.obj (isoNerve D))
    (isoNerveMap_app_isoNervePoint F a) (isoNerveMap_app_isoNervePoint F b) _ _ _ ?_ ?_).trans ?_
  · exact (edgeSource_map _ _).trans ((congrArg _ (edgeSource_isoNerveEdge f)).trans
      (isoNerveMap_app_isoNervePoint F a))
  · exact (edgeTarget_map _ _).trans ((congrArg _ (edgeTarget_isoNerveEdge f)).trans
      (isoNerveMap_app_isoNervePoint F b))
  · congr 2
    exact hoCat.homOfEdge_congr _ (isoNerveMap_app_edge F f) _ _ _ _

end CobordismProgram.HalfDualizableTarget
