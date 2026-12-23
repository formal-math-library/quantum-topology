/-
The homotopy bicategory of labelled cells of a complete fold Segal space.
-/
import Canon.Lemmas.BraidedDualizability.TransportedBicategory
import Canon.PrTensor.Presentation.Proofs.BrFus.Reading.CompositionFunctor

/-!
# Bicategories of labelled cells

A comparison of a complete (n+2)-fold Segal space `V` with a bicategory consists of an object
for each object of `V` and fully faithful functors from the homotopy categories of arrows to the
hom categories, compatible with composition and identities. Labels of objects and of arrows
with chosen composites and identities then carry a bicategory: a 1-morphism is a label and a
2-morphism an arrow of the homotopy category of arrows between the points of two labels. It
maps to the target of the comparison, adjunctions included.

* `BraidedDualizability.Reading.Comparison`: the comparison with a bicategory.
* `BraidedDualizability.Reading.Labels`, `Labels.Bicat`: labels and their bicategory.
* `BraidedDualizability.Reading.Labels.cell_hcomp`: horizontal composites of 2-morphisms.
-/

noncomputable section

universe v w w' u' a b

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.Reading

variable {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)} (hV : IsCompleteNFoldSegal V)

/-- A bicategory that receives the objects, arrows and arrows between arrows of `V`. -/
structure Comparison (B : Type u') [Bicategory.{w, w'} B] where
  /-- The image of an object. -/
  obj : V.Obj → B
  /-- The images of arrows and of arrows between arrows. -/
  hom : ∀ x y : V.Obj, hoCat (V.homSpace x y) ⥤ (obj x ⟶ obj y)
  /-- Arrows between arrows are all reached. -/
  full : ∀ x y, (hom x y).Full
  /-- Arrows between arrows are told apart. -/
  faithful : ∀ x y, (hom x y).Faithful
  /-- The identity arrow goes to the identity. -/
  idIso : ∀ x, (hom x x).obj (hoCat.mk (V.idHom x)) ≅ 𝟙 (obj x)
  /-- Composition goes to composition. -/
  compIso : ∀ {x y z : V.Obj} (p : hoCat (V.homSpace x y)) (q : hoCat (V.homSpace y z)),
    (hom x z).obj ((compFunctor hV x y z).obj (p, q)) ≅ (hom x y).obj p ≫ (hom y z).obj q
  /-- The comparison of composites is natural. -/
  compIso_natural : ∀ {x y z : V.Obj} {p p' : hoCat (V.homSpace x y)}
    {q q' : hoCat (V.homSpace y z)} (φ : p ⟶ p') (ψ : q ⟶ q'),
    (hom x z).map ((compFunctor hV x y z).map (Prod.mkHom φ ψ)) ≫ (compIso p' q').hom =
      (compIso p q).hom ≫ (hom x y).map φ ▷ (hom y z).obj q ≫ (hom x y).obj p' ◁ (hom y z).map ψ

/-- Labels of objects and arrows of `V` with chosen identities and composites. -/
structure Labels (I : Type a) where
  /-- The object of a label. -/
  obj : I → V.Obj
  /-- The labels of arrows. -/
  Arr : I → I → Type b
  /-- The arrow of a label. -/
  arr : ∀ {i j}, Arr i j → (V.homSpace (obj i) (obj j)).Obj
  /-- The label of the identity. -/
  id : ∀ i, Arr i i
  /-- It labels the identity. -/
  idIso : ∀ i, hoCat.mk (arr (id i)) ≅ hoCat.mk (V.idHom (obj i))
  /-- The label of a composite. -/
  comp : ∀ {i j l}, Arr i j → Arr j l → Arr i l
  /-- It labels the composite. -/
  compIso : ∀ {i j l} (f : Arr i j) (g : Arr j l),
    (compFunctor hV (obj i) (obj j) (obj l)).obj (hoCat.mk (arr f), hoCat.mk (arr g)) ≅
      hoCat.mk (arr (comp f g))

namespace Labels

variable {hV} {B : Type u'} [Bicategory.{w, w'} B] {I : Type a}
  (L : Labels.{v, a, b} hV I) (C : Comparison hV B)

attribute [local instance] Comparison.full Comparison.faithful

/-- The labels, read in the target of a comparison. -/
def transportData : TransportData B I where
  obj i := C.obj (L.obj i)
  Hom i j := InducedCategory (hoCat (V.homSpace (L.obj i) (L.obj j)))
    fun f : L.Arr i j => hoCat.mk (L.arr f)
  category _ _ := inferInstance
  toHom _ _ := inducedFunctor _ ⋙ C.hom _ _
  full _ _ := inferInstance
  faithful _ _ := inferInstance
  id i := L.id i
  idIso i := (C.hom _ _).mapIso (L.idIso i) ≪≫ C.idIso _
  comp f g := L.comp f g
  compIso f g := (C.hom _ _).mapIso (L.compIso f g).symm ≪≫ C.compIso _ _

/-- The bicategory of labels. -/
abbrev Bicat : Type a :=
  (L.transportData C).Index

variable {i j l : L.Bicat C}

/-- The label of a 1-morphism. -/
abbrev label (f : i ⟶ j) : L.Arr i.val j.val :=
  f

/-- The 2-morphism given by an arrow between the points of two labels. -/
def cell {f g : i ⟶ j} (φ : hoCat.mk (L.arr (L.label C f)) ⟶ hoCat.mk (L.arr (L.label C g))) :
    f ⟶ g :=
  ⟨φ⟩

/-- The arrow of a 2-morphism. -/
def cellHom {f g : i ⟶ j} (φ : f ⟶ g) :
    hoCat.mk (L.arr (L.label C f)) ⟶ hoCat.mk (L.arr (L.label C g)) :=
  φ.hom

/-- A 2-morphism is determined by its arrow. -/
theorem cellHom_injective {f g : i ⟶ j} :
    Function.Injective (L.cellHom C (f := f) (g := g)) :=
  fun _ _ h => InducedCategory.Hom.ext h

/-- A horizontal composite is the composite of the arrows, read at the chosen labels. -/
theorem cellHom_hcomp {f f' : i ⟶ j} {g g' : j ⟶ l} (φ : f ⟶ f') (ψ : g ⟶ g') :
    L.cellHom C (φ ▷ g ≫ f' ◁ ψ) = (L.compIso (L.label C f) (L.label C g)).inv ≫
      (compFunctor hV _ _ _).map (Prod.mkHom (L.cellHom C φ) (L.cellHom C ψ)) ≫
        (L.compIso (L.label C f') (L.label C g')).hom := by
  let F := L.transportData C
  apply (C.hom _ _).map_injective
  have key : (F.map i l).map (φ ▷ g ≫ f' ◁ ψ) = (F.mapComp f g).hom ≫
      (F.map i j).map φ ▷ (F.map j l).obj g ≫ (F.map i j).obj f' ◁ (F.map j l).map ψ ≫
        (F.mapComp f' g').inv := by
    rw [Functor.map_comp, TransportData.map_whiskerRight, TransportData.map_whiskerLeft]
    simp
  refine Eq.trans (show (C.hom _ _).map (L.cellHom C (φ ▷ g ≫ f' ◁ ψ)) =
    ((C.hom _ _).map (L.compIso (L.label C f) (L.label C g)).inv ≫
        (C.compIso _ _).hom) ≫
      (C.hom _ _).map (L.cellHom C φ) ▷ (C.hom _ _).obj _ ≫
        (C.hom _ _).obj _ ◁ (C.hom _ _).map (L.cellHom C ψ) ≫
          (C.compIso _ _).inv ≫ (C.hom _ _).map (L.compIso (L.label C f') (L.label C g')).hom
    from key) ?_
  have e := (Iso.eq_comp_inv _).2 (C.compIso_natural (L.cellHom C φ) (L.cellHom C ψ))
  refine Eq.trans ?_ (((C.hom _ _).map_comp _ _).trans
    (congrArg (fun w => _ ≫ w) ((C.hom _ _).map_comp _ _))).symm
  rw [e]
  simp only [Category.assoc]
  rfl

/-- Two arrows whose composite at the chosen labels is a third compose to it horizontally. -/
theorem cell_hcomp {f f' : i ⟶ j} {g g' : j ⟶ l}
    (φ : hoCat.mk (L.arr (L.label C f)) ⟶ hoCat.mk (L.arr (L.label C f')))
    (ψ : hoCat.mk (L.arr (L.label C g)) ⟶ hoCat.mk (L.arr (L.label C g')))
    (χ : hoCat.mk (L.arr (L.label C (f ≫ g))) ⟶ hoCat.mk (L.arr (L.label C (f' ≫ g'))))
    (h : (compFunctor hV _ _ _).map (Prod.mkHom φ ψ) ≫
        (L.compIso (L.label C f') (L.label C g')).hom =
      (L.compIso (L.label C f) (L.label C g)).hom ≫ χ) :
    L.cell C φ ▷ g ≫ f' ◁ L.cell C ψ = L.cell C χ := by
  refine L.cellHom_injective C ((L.cellHom_hcomp C _ _).trans ?_)
  exact (congrArg (fun w => (L.compIso (L.label C f) (L.label C g)).inv ≫ w) h).trans
    (Iso.inv_hom_id_assoc _ _)

end Labels

end BraidedDualizability.Reading

end
