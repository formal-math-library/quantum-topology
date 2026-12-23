import Canon.HigherCat.Truncation
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedAdjointChains
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedHoCat
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.Suspension

/-!
# Labelled chains in the nerve of a category with ordered hom-sets

For two objects of a category `C` with ordered hom-sets the double nerve of the full subcategory on
two labels maps, by constant paths, to the levels of the nerve of `C` with vertices labelled by a
map `g` of the labels.  This file does not use the definition of half dualizable objects, so that
it applies to variants of it.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.labelCat C x`: the full subcategory on two labels.
* `CobordismProgram.HalfDualizableTarget.labelledChains C x g`: the comparison map.
* `CobordismProgram.HalfDualizableTarget.truncArrow f`: the arrow of a morphism.
* `CobordismProgram.HalfDualizableTarget.map_truncArrow`: its labelled image.
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace CobordismProgram.HalfDualizableTarget

variable (C : OrderedCat) (x : Fin 2 → C)

/-- The full subcategory on two labels. -/
abbrev labelCat : OrderedCat where
  α := InducedCategory C.α x
  order _ _ := PartialOrder.lift InducedCategory.Hom.hom fun _ _ h => InducedCategory.hom_ext h
  comp_le h h' := C.comp_le h h'

/-- The inclusion of the subcategory on the labels. -/
abbrev labelIncl : labelCat C x ⟶ C where
  functor := inducedFunctor x
  map_le h := h

/-- The object of the nerve given by an object. -/
abbrev nervePoint (a : C) : (orderedNerve.obj C).Obj :=
  ComposableArrows.mk₀ (Core.mk (ComposableArrows.mk₀ (⟨a⟩ : ChainCat C ⦋0⦌)))

/-- The labelled sequences of chains in all bidegrees. -/
abbrev labelDiagram : SimplexCategoryᵒᵖ × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  Functor.uncurry.obj (doubleNerve (labelCat C x) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op)

/-- The sequence of chains underlying a labelled one. -/
def labelChains (a : SimplexCategoryᵒᵖ) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (labelDiagram C x).obj (a, k) ⟶ (((splitFirst 1).obj (orderedNerve.obj C)).obj a).obj k :=
  discrete.map (↾fun F : Fin (a.unop.len + 1) ⥤ ChainCat (labelCat C x) (k.unop 0) =>
      (show ComposableArrows (ChainCat C (k.unop 0)) a.unop.len from
        F ⋙ ChainCat.map (labelIncl C x) _)) ≫
    (isoNerveIncl (ChainCat C (k.unop 0))).app a

/-- The labels of a sequence. -/
def labelVertices (a : SimplexCategoryᵒᵖ) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (labelDiagram C x).obj (a, k) ⟶
      (vertexPower.obj a).obj ((SimplicialObject.const Type).obj (Fin 2)) where
  app _ := ↾fun (F : Fin (a.unop.len + 1) ⥤ ChainCat (labelCat C x) (k.unop 0)) v => (F.obj v).obj
  naturality _ _ _ := rfl

/-- Maps from the two labels to the levels with first index `0`, among them those of two chosen
objects. -/
abbrev LabelMap : Type _ :=
  NUpleSimplicialSpace.const 1 ((SimplicialObject.const Type).obj (Fin 2)) ⟶
    ((splitFirst 1).obj (orderedNerve.obj C)).obj (op ⦋0⦌)

variable {C} in
/-- The labels map to the degenerate points on the objects `x`. -/
abbrev LabelMap.IsAt (g : LabelMap C) : Prop :=
  ∀ (k : (Fin 1 → SimplexCategory)ᵒᵖ) (p : Fin 2), (g.app k).app (op ⦋0⦌) p =
    ((orderedNerve.obj C).map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌)
      (nervePoint C (x p))

/-- The bisimplicial space of the levels with the vertices labelled along `g`, by the formula of
the full sub-(∞,2)-category on two objects. -/
noncomputable abbrev labelledSpace (g : LabelMap C) :
    SimplicialObject (SimplicialObject SSet.{0}) :=
  Functor.curry.obj (hoPullbackFunctor
      (Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj (orderedNerve.obj C))))
      (Functor.uncurry.map ((vertexPowers 1).map g))) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op

variable {C x} in
/-- The vertices of a labelled sequence are the objects with its labels. -/
theorem labelChains_comp_vertexMaps {g : LabelMap C} (hg : g.IsAt x) (a : SimplexCategoryᵒᵖ)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    labelChains C x a k ≫ (Functor.uncurry.map
        ((vertexMaps 1).app ((splitFirst 1).obj (orderedNerve.obj C)))).app (a, k) =
      labelVertices C x a k ≫ (Functor.uncurry.map ((vertexPowers 1).map g)).app (a, k) :=
  discrete_source_hom_ext fun _ => funext fun _ => Eq.trans
    (ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))) (hg k _).symm

/-- **The labelled chains in the levels with labelled vertices**, by constant paths. -/
noncomputable def labelledChains (g : LabelMap C) (hg : g.IsAt x) :
    doubleNerve (labelCat C x) ⟶ labelledSpace C g := by
  let A : labelDiagram C x ⟶ Functor.uncurry.obj ((splitFirst 1).obj (orderedNerve.obj C)) :=
    { app := fun j => labelChains C x j.1 j.2
      naturality := fun _ _ φ => discrete_source_hom_ext fun F => ComposableArrows.ext₀ rfl }
  let B : labelDiagram C x ⟶ Functor.uncurry.obj ((vertexPowers 1).obj
      (NUpleSimplicialSpace.const 1 ((SimplicialObject.const Type).obj (Fin 2)))) :=
    { app := fun j => labelVertices C x j.1 j.2
      naturality := fun _ _ φ => rfl }
  let L := hoPullbackFunctor.lift (a := A) (b := B)
    (f := Functor.uncurry.map
      ((vertexMaps 1).app ((splitFirst 1).obj (orderedNerve.obj C))))
    (g := Functor.uncurry.map ((vertexPowers 1).map g))
    (NatTrans.ext (funext fun j => labelChains_comp_vertexMaps hg j.1 j.2))
  exact
    { app := fun a =>
        { app := fun b => L.app (a, op fun _ => b.unop)
          naturality := fun b b' φ => by
            have h := L.naturality ((𝟙 a, Quiver.Hom.op fun _ => φ.unop) :
              ((a, op fun _ => b.unop) : SimplexCategoryᵒᵖ × (Fin 1 → SimplexCategory)ᵒᵖ) ⟶
                (a, op fun _ => b'.unop))
            exact Eq.trans (by simp [labelDiagram]; rfl) (h.trans rfl) }
      naturality := fun a a' φ => NatTrans.ext (funext fun b => by
        have h := L.naturality ((φ, 𝟙 _) :
          ((a, op fun _ => b.unop) : SimplexCategoryᵒᵖ × (Fin 1 → SimplexCategory)ᵒᵖ) ⟶
            (a', op fun _ => b.unop))
        refine Eq.trans (congrArg (· ≫ L.app _) ?_) (h.trans rfl)
        exact ((congrArg (((doubleNerve (labelCat C x)).map φ).app b ≫ ·)
          (((doubleNerve (labelCat C x)).obj a').map_id b)).trans (Category.comp_id _)).symm) }

variable {C}

/-- The object of the truncation given by an object. -/
abbrev truncPoint (a : C) : ((truncation 1 1).obj (orderedNerve.obj C)).Obj :=
  isoNervePoint ((singleChain C).obj a)

/-- The arrow of the truncation given by a morphism, with constant paths. -/
noncomputable def truncArrow {a b : C} (f : a ⟶ b) :
    (((truncation 1 1).obj (orderedNerve.obj C)).homSpace (truncPoint a) (truncPoint b)).Obj :=
  hoCat.edgeArrow ((truncation 1 1).obj (orderedNerve.obj C)) (x := truncPoint a)
    (y := truncPoint b) (isoNerveEdge ((singleChain C).map f)) (edgeSource_isoNerveEdge _)
    (edgeTarget_isoNerveEdge _)

/-- The class of the arrow of a morphism is its image in the homotopy category. -/
theorem homMk_truncArrow {a b : C} (f : a ⟶ b) :
    hoCat.homMk (truncArrow f) = (orderedHoFunctor C).map f := by
  unfold truncArrow orderedHoFunctor
  exact (classHom_eq ((singleChain C).map f)).symm

variable {x : Fin 2 → C} {g : LabelMap C} (hg : g.IsAt x)

/-- A map of homotopy fibre products that sends the edge of a morphism to its chain and the point
to its labels sends the arrow of the morphism to the image of its labelled edge. -/
theorem map_truncArrow {i j : Fin 2} (f : x i ⟶ x j)
    (α : ((truncation 1 1).obj (orderedNerve.obj C)).zeroSlice _⦋1⦌ ⟶
      ((orderedNerve.obj C).obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))))
    (β : (Δ[0] : SSet.{0}) ⟶ (vertexPower.obj (op ⦋1⦌)).obj
      ((SimplicialObject.const Type).obj (Fin 2))) (γ) (hα hβ)
    (eα : α.app (op ⦋0⦌) (isoNerveEdge ((singleChain C).map f)) =
      isoNerveEdge ((singleChain C).map f))
    (eβ : β.app (op ⦋0⦌) pointVertex = ![i, j]) :
    (hoPullback.map (g' := (Functor.uncurry.map ((vertexPowers 1).map g)).app
        (op ⦋1⦌, op fun _ => ⦋0⦌))
      (f' := (Functor.uncurry.map
        ((vertexMaps 1).app ((splitFirst 1).obj (orderedNerve.obj C)))).app
        (op ⦋1⦌, op fun _ => ⦋0⦌)) α β γ hα hβ).app (op ⦋0⦌) (truncArrow f) =
      (((labelledChains C x g hg).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (chainEdge (D := labelCat C x) (x := i) (y := j) (InducedCategory.homMk f)) := by
  let F := chainEdge (D := labelCat C x) (x := i) (y := j) (InducedCategory.homMk f)
  unfold truncArrow hoCat.edgeArrow mapSpace.point
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans
    (b := SSet.yonedaEquiv (SSet.yonedaEquiv.symm F ≫
      ((labelledChains C x g hg).app (op ⦋1⦌)).app (op ⦋0⦌)))
    (congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
      ((hoPullback.lift_congr _ ?_ ?_).trans (hoPullback.comp_lift (w := ?_) _).symm)))
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ F))))
  · refine SSet.yonedaEquiv.injective ?_
    exact eα.trans (ComposableArrows.ext₀ (congrArg Core.mk
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)))
  · refine SSet.yonedaEquiv.injective ?_
    exact (congrArg (β.app (op ⦋0⦌)) (eq_pointVertex _)).trans (eβ.trans
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  · exact labelChains_comp_vertexMaps hg (op ⦋1⦌) (op fun _ => ⦋0⦌)

end CobordismProgram.HalfDualizableTarget
