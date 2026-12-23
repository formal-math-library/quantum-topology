/-
The category of endomorphisms of an object and the homotopy bicategory.
-/
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.MarkedMap
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainFunctors
import Canon.Lemmas.HigherFusion.GappedBoundary.EndPush

/-!
# Endomorphisms in the homotopy bicategory

The comparisons of `HigherFusion.EndComparisons` exhibit a monoidal category as the category of
endomorphisms of an object of a complete fold Segal space exactly when it is monoidally equivalent
to the endomorphisms of that object in the homotopy bicategory. The equivalence takes the class of
an arrow to its value under the comparisons.

* `HigherFusion.arrowClasses`: the arrows of the homotopy bicategory in the homotopy category of the
  space of arrows.
* `HigherFusion.exists_functor_of_endComparisons`, `HigherFusion.exists_endComparisons_of_functor`
* `HigherFusion.nonempty_endComparisons_iff_homotopyBicategory`
-/

universe u v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace CobordismLurie
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.Reading (pointFunctor)

noncomputable section

namespace HigherFusion

variable {n : ℕ}

/-- On points the category of classes of arrows is the homotopy category. -/
theorem toHoCat_comp_zeroFunctor {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (hY : IsCompleteNFoldSegal Y) :
    FirstHoCat.toHoCat ⋙ zeroFunctor hY =
      FirstHoCat.toPoints (Y := Y) (h := (isCompleteSegalSpace_zeroSlice hY).1) := by
  refine HoPoint.functor_ext (fun _ => rfl) fun {a b} u => ?_
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective u
  exact arrow_zeroFunctor_map_homMk hY c

/-- The two identifications of the rows of cells with levels of the space agree. -/
theorem cellsRowsIso_inv (X : NUpleSimplicialSpace.{u} (n + 2)) (a b : SimplexCategoryᵒᵖ) :
    ((cellsRowsIso X).inv.app a).app b = (placeInv X a).app b :=
  congrArg X.map (Quiver.Hom.unop_inj (funext fun i => by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    all_goals rfl))

/-- The arrows between two objects as pinned edges, in both descriptions. -/
theorem simplexToPinned_pair (X : NUpleSimplicialSpace.{u} (n + 2)) (x y : X.Obj) :
    simplexToPinned X ![x, y] = pairPins X x y := by
  have h₁ : (vertexLeg (X.cells 1)).app (op ⦋1⦌) ≫ 𝟙 _ =
      𝟙 _ ≫ (vertexLeg (X.cells 1)).app (op ⦋1⦌) :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have h₂ : (marksPoint (X.cells 1) (cellMark X ∘ ![x, y]) ≫ (markLeg (X.cells 1)).app (op ⦋1⦌)) ≫
      𝟙 _ = marksPoint (X.cells 1) (cellMark X ∘ ![x, y]) ≫ (markLeg (X.cells 1)).app (op ⦋1⦌) :=
    Category.comp_id _
  refine NatTrans.ext (funext fun b => ?_)
  refine (hoPullback.map_comp _ _ _
    (congrArg (fun t => t.app b) (leg_comp_markTuple X (l := vertexTuple X 1)
      (proj := tuplePr _) fun i => tupleLift_pr _ i))
    (congrArg (fun t => t.app b) ((point_comp_markTuple X (x := ![x, y])
      fun i => tupleLift_pr _ i).trans (Category.id_comp _).symm)) _ _ _
    (congrArg (fun t => t.app b) h₁) (congrArg (fun t => t.app b) h₂)).trans ?_
  refine hoPullback.map_congr _ _ ((Category.comp_id _).trans (cellsRowsIso_inv X (op ⦋1⦌) b))
    ?_ ?_
  · refine (Category.id_comp _).trans ?_
    exact congrArg SSet.const (funext fun v : Fin 2 => by fin_cases v <;> rfl)
  · refine (Category.comp_id _).trans (vertexPower.hom_ext fun v : Fin 2 => ?_)
    fin_cases v
    · exact congrArg (_ ≫ ·) (cellsRowsIso_inv X (op ⦋0⦌) b)
    · exact congrArg (_ ≫ ·) (cellsRowsIso_inv X (op ⦋0⦌) b)

variable {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- The 1-morphisms of the homotopy bicategory and their 2-morphisms, in the homotopy category of
the space of arrows. -/
def arrowClasses {hX : IsNFoldSegal X} (a b : HomotopyBicategory X hX) :
    (a ⟶ b) ⥤ hoCat (X.homSpace a.obj b.obj) :=
  FirstHoCat.toHoCat (Y := simplexSpace X ![a.obj, b.obj])
    (h := isSegalSpace_simplexSpace hX ![a.obj, b.obj])

/-- Every morphism of the homotopy category comes from a 2-morphism. -/
theorem exists_arrowClasses_map_eq {hX : IsNFoldSegal X} {a b : HomotopyBicategory X hX}
    {p q : (X.homSpace a.obj b.obj).Obj} (η : hoCat.mk p ⟶ hoCat.mk q) :
    ∃ u : (show a ⟶ b from HomotopyBicategory.homMk p) ⟶ HomotopyBicategory.homMk q,
      (arrowClasses a b).map u = η :=
  (FirstHoCat.full_toHoCat (Y := simplexSpace X ![a.obj, b.obj])
    (h := isSegalSpace_simplexSpace hX ![a.obj, b.obj])).map_surjective (X := ⟨p⟩) (Y := ⟨q⟩) η

variable (hX : IsCompleteNFoldSegal X) (y : X.Obj)

/-- An endomorphism of the homotopy bicategory, as an edge of the pinned cells, is the edge of the
arrow under it. -/
def arrowClassesEndArr :
    arrowClasses (hX := hX.1) ⟨y⟩ ⟨y⟩ ⋙
        endArr hX y ((HomotopyBicategory.cellsComparison hX.1).obj ⟨y⟩) rfl ≅
      (HomotopyBicategory.cellsComparison hX.1).hom ⟨y⟩ ⟨y⟩ := by
  have h : (arrowClasses (hX := hX.1) ⟨y⟩ ⟨y⟩ ⋙
      endArr hX y ((HomotopyBicategory.cellsComparison hX.1).obj ⟨y⟩) rfl) ⋙ pointFunctor _ _ =
      (HomotopyBicategory.cellsComparison hX.1).hom ⟨y⟩ ⟨y⟩ ⋙ pointFunctor _ _ := by
    change (arrowClasses (hX := hX.1) ⟨y⟩ ⟨y⟩ ⋙
      zeroFunctor (isCompleteNFoldSegal_homSpace hX y y)) ⋙ HoPoint.map (pairPins X y y) =
        FirstHoCat.toPoints ⋙ HoPoint.map (simplexToPinned X ![y, y])
    rw [simplexToPinned_pair]
    exact congrArg (· ⋙ HoPoint.map (pairPins X y y))
      (toHoCat_comp_zeroFunctor (isCompleteNFoldSegal_homSpace hX y y))
  let m := (HomotopyBicategory.cellsComparison hX.1).obj ⟨y⟩
  let P : MarkedArr (isMarked_cells hX) m m ⥤ HoPoint _ := pointFunctor m m
  have : P.Full := ⟨fun φ => ⟨φ, rfl⟩⟩
  have : P.Faithful := ⟨fun e => e⟩
  exact Functor.fullyFaithfulCancelRight P (eqToIso h)

section Comparisons

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- Endomorphisms in the homotopy bicategory go to those in the pinned cells, monoidally. -/
abbrev toPinnedEnd :
    (EndMonoidal (⟨y⟩ : HomotopyBicategory X hX.1))ᴹᵒᵖ ⥤
      (EndMonoidal ((HomotopyBicategory.cellsComparison hX.1).pseudofunctor.obj ⟨y⟩))ᴹᵒᵖ :=
  mopEndFunctor (HomotopyBicategory.cellsComparison hX.1).pseudofunctor ⟨y⟩

instance : (toPinnedEnd hX y).IsEquivalence :=
  have := HomotopyBicategory.isEquivalence_hom_cellsComparison hX.1 ⟨y⟩ ⟨y⟩
  inferInstanceAs ((MonoidalOpposite.unmopEquiv _).functor ⋙
    (HomotopyBicategory.cellsComparison hX.1).hom ⟨y⟩ ⟨y⟩ ⋙
      (MonoidalOpposite.mopEquiv _).functor).IsEquivalence

/-- The comparisons of endomorphisms with those in the pinned cells. -/
abbrev pinnedComparisons : EndComparisons X y
    (EndMonoidal ((HomotopyBicategory.cellsComparison hX.1).pseudofunctor.obj ⟨y⟩))ᴹᵒᵖ :=
  { markedReading hX y ((HomotopyBicategory.cellsComparison hX.1).pseudofunctor.obj ⟨y⟩) rfl with
    isEquivalence := markedReading_realize_isEquivalence hX y _ rfl }

/-- The comparisons read an arrow as the endomorphism that it gives. -/
def arrowClassesRealize :
    arrowClasses (hX := hX.1) ⟨y⟩ ⟨y⟩ ⋙ (pinnedComparisons hX y).realize ≅
      mopFunctor _ ⋙ toPinnedEnd hX y :=
  Functor.isoWhiskerRight (arrowClassesEndArr hX y) (mopFunctor _)

/-- Comparisons of the endomorphisms of `y` with `B` give a monoidal equivalence of the
endomorphisms in the homotopy bicategory with `B`. -/
theorem exists_functor_of_endComparisons (c : EndComparisons X y B) :
    ∃ (F : (EndMonoidal (⟨y⟩ : HomotopyBicategory X hX.1))ᴹᵒᵖ ⥤ B) (_ : F.Monoidal),
      F.IsEquivalence ∧
        Nonempty (arrowClasses (hX := hX.1) ⟨y⟩ ⟨y⟩ ⋙ c.realize ≅ mopFunctor _ ⋙ F) := by
  let R := pinnedComparisons hX y
  have := c.isEquivalence
  have : R.toReading.realize.IsEquivalence := R.isEquivalence
  let H := EndReading.functor R.toReading c.toReading
  let : H.Monoidal := EndReading.functorMonoidal R.toReading c.toReading (isSegalChains y hX)
  have : H.IsEquivalence := inferInstanceAs (R.toReading.realize.inv ⋙ c.realize).IsEquivalence
  exact ⟨toPinnedEnd hX y ⋙ H, inferInstance, inferInstance,
    ⟨Functor.isoWhiskerLeft _ (EndReading.functorIso R.toReading c.toReading).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (arrowClassesRealize hX y) H ≪≫
        Functor.associator _ _ _⟩⟩

/-- A monoidal equivalence of the endomorphisms in the homotopy bicategory with `B` gives
comparisons. -/
theorem exists_endComparisons_of_functor
    (F : (EndMonoidal (⟨y⟩ : HomotopyBicategory X hX.1))ᴹᵒᵖ ⥤ B) [F.Monoidal] [F.IsEquivalence] :
    ∃ c : EndComparisons X y B,
      Nonempty (arrowClasses (hX := hX.1) ⟨y⟩ ⟨y⟩ ⋙ c.realize ≅ mopFunctor _ ⋙ F) := by
  let G := toPinnedEnd hX y
  let : G.asEquivalence.functor.Monoidal :=
    mopEndFunctorMonoidal (HomotopyBicategory.cellsComparison hX.1).pseudofunctor ⟨y⟩
  let : G.asEquivalence.inverse.Monoidal := G.asEquivalence.inverseMonoidal
  refine ⟨(pinnedComparisons hX y).push (G.asEquivalence.inverse ⋙ F), ⟨?_⟩⟩
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (arrowClassesRealize hX y) (G.asEquivalence.inverse ⋙ F) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight G.asEquivalence.unitIso.symm F ≪≫ Functor.leftUnitor F)

/-- A monoidal category is the category of endomorphisms of the object `y` of a complete fold Segal
space exactly when it is monoidally equivalent to the endomorphisms of `y` in the homotopy
bicategory, with `f ⊗ g = f ∘ g`. -/
theorem nonempty_endComparisons_iff_homotopyBicategory :
    Nonempty (EndComparisons X y B) ↔
      ∃ (F : B ⥤ (EndMonoidal (⟨y⟩ : HomotopyBicategory X hX.1))ᴹᵒᵖ) (_ : F.Monoidal),
        F.IsEquivalence := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨F, _, _, -⟩ := exists_functor_of_endComparisons hX y c
    let : F.asEquivalence.functor.Monoidal := ‹F.Monoidal›
    exact ⟨F.asEquivalence.inverse, F.asEquivalence.inverseMonoidal, inferInstance⟩
  · rintro ⟨F, _, _⟩
    let : F.asEquivalence.functor.Monoidal := ‹F.Monoidal›
    let : F.asEquivalence.inverse.Monoidal := F.asEquivalence.inverseMonoidal
    obtain ⟨c, -⟩ := exists_endComparisons_of_functor hX y F.asEquivalence.inverse
    exact ⟨c⟩

end Comparisons

end HigherFusion
