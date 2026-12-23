import Canon.HigherFusion.Condensation.Proofs.Existence.NerveMap
import Canon.HigherFusion.Condensation.Proofs.Presheaves.Reindex
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceHom
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceNerve
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit

/-!
# The nerve of slices is the base

The map from the nerve of the underlying category of slices to the base sends a slice to its object
and, on morphisms, is the equivalence of maps of slices with arrows of the base.  So it is a
Dwyer–Kan equivalence when every object of the base is equivalent to one of the family.

## Main results

* `HigherFusion.Condensation.homToHomSpace_sliceNerveMap`
* `HigherFusion.Condensation.isDwyerKanEquivalence_sliceNerveMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)} {ι : Type u}
  (y : ι → (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌)

/-- The map from the nerve of slices sends a slice to its object. -/
theorem objMap_sliceNerveMap (i : FamilyOver (slices (B := B) y)) :
    objMap (sliceNerveMap B y) (enrichedNerveObj (n := n) i) = y i := by
  refine (degenerateAt_map B _ _ _).trans ((degenerateAt_zero B _ _).trans ?_)
  exact (congrArg (fun g => (B.map g).app (op ⦋0⦌) (y i))
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ (𝟙 _)))).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_id _) _) _)

/-- The simplex of a single map of slices. -/
theorem chainSimplex_one {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {i j : LevelCat (FamilyOver (slices (B := B) y)) k l} (f : i ⟶ j) :
    (chainSimplex B k l 1 (ComposableArrows.mk₁ f)).1 =
      act B (consShift 0 k) (applyHom f
        (⟨degenerateAt B (y i) _ l, fun _ g _ => degenerateAt_map B (y i) g.op l⟩ :
          ((slice B (y i)).obj (op (consIndex 0 k))).obj l)).1 := by
  refine congrArg (fun t => act B (consShift 0 k) (applyHom f t).1) (Subtype.ext ?_)
  exact degenerateAt_map B (y i) _ l

/-- Evaluation at the point is application at the point of the shape. -/
theorem pointEval_app_eq {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {i j : LevelCat (FamilyOver (slices (B := B) y)) k l} (f : i ⟶ j) :
    ((pointEval B (y i) (sliceOver B (y j))).app k).app l f =
      applyHom f (⟨degenerateAt B (y i) _ l, fun _ g _ => degenerateAt_map B (y i) g.op l⟩ :
        ((slice B (y i)).obj (op (consIndex 0 k))).obj l) := by
  refine congrArg (fun e : (((levelShape.{u} n).obj (k.unop, l.unop)).obj
      (op (consIndex 0 k))).obj l => ((underlyingMap f).app _).app l
        ((⟨degenerateAt B (y i) _ l, fun _ g _ => degenerateAt_map B (y i) g.op l⟩, e) :
          ((slice B (y i)).obj (op (consIndex 0 k))).obj l ×
            (((levelShape.{u} n).obj (k.unop, l.unop)).obj (op (consIndex 0 k))).obj l)) ?_
  refine Prod.ext (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun m => ?_))) rfl
  induction m using Fin.cases with
  | zero => exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
  | succ m => rfl

/-- **The map from the nerve of slices is, on morphisms, the arrow of a map of slices.** -/
theorem homToHomSpace_sliceNerveMap (i j : FamilyOver (slices (B := B) y)) :
    homToHomSpace (n := n) i j ≫ homSpaceMapOfEq (sliceNerveMap B y)
        (objMap_sliceNerveMap y i) (objMap_sliceNerveMap y j) =
      sliceArrow B (y i) (y j) := by
  refine (lift_map_of_square _ (pointEval_sliceInclusion_ends B (y i) (y j)) (𝟙 _) _ _ _ _ _
    ?_ ?_).trans (Category.id_comp _)
  · refine NatTrans.ext (funext fun k => SSet.hom_ext fun l =>
      ConcreteCategory.hom_ext _ _ fun f => ?_)
    change act B (relabelIndex (op (consIndex 1 k)))
        (chainSimplex B k l 1 (ComposableArrows.mk₁
          (X₀ := (i : LevelCat (FamilyOver (slices (B := B) y)) k l)) (X₁ := j) f)).1 =
      act B (consShift 0 k) (((pointEval B (y i) (sliceOver B (y j))).app k).app l f).1
    refine (congrArg (act B _) (chainSimplex_one y (k := k) (l := l) (i := i) (j := j) f)).trans
      ((act_comp B _ _ _).trans (Eq.trans ?_ (congrArg (fun t => act B (consShift 0 k) t.1)
        (pointEval_app_eq y (k := k) (l := l) (i := i) (j := j) f)).symm))
    refine congrArg (fun g => act B g _) (funext fun m => ?_)
    induction m using Fin.cases with
    | zero => exact Category.id_comp (𝟙 (⦋1⦌ : SimplexCategory))
    | succ m => exact Category.id_comp (𝟙 (k.unop m))
  · exact NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {y} (hB : IsInjectivelyFibrant B) (hS : IsNFoldSegal (n := n + 1) B)

include hB hS

/-- The counit on the morphisms between slices is an equivalence. -/
theorem isWeakEquivalence_underlyingCounit_slices (i j : FamilyOver (slices (B := B) y))
    (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (((underlyingSegalCounit n).app (enrichedHom (n := n) i j)).app k) :=
  isWeakEquivalence_underlyingSegalCounit_app_app n _
    (kanComplex_mapsAlongLevels_obj (x := sliceOver B (y i))
      (isInjectiveFibration_sliceProj B (y j) hB) hB)
    (isNFoldSegal_mapsAlongLevels_slice (y i) (y j) hB hS.1 hS).2 k

/-- **The nerve of slices at a family meeting every class of objects is the base.** -/
theorem isDwyerKanEquivalence_sliceNerveMap
    (hy : ∀ z : NUpleSimplicialSpace.Obj (n := n + 1) B, ∃ i, IsEquivalentObj B (y i) z) :
    IsDwyerKanEquivalence (n := n + 1)
      (enrichedNerveMap (underlyingCounit (n := n) (FamilyOver (slices (B := B) y))) ≫
        sliceNerveMap B y) := by
  let P := slices (B := B) y
  let c := enrichedNerveMap (underlyingCounit (n := n) (FamilyOver P))
  have hP : ∀ i, IsInjectiveFibration (P i).hom := fun i =>
    isInjectiveFibration_sliceProj B (y i) hB
  have hx : ∀ i : Underlying (n := n) (FamilyOver P),
      objMap (c ≫ sliceNerveMap B y) (enrichedNerveObj i) = y i := fun i =>
    (congrArg (objMap (sliceNerveMap B y)) (objMap_enrichedNerveMap _ i)).trans
      (objMap_sliceNerveMap y i)
  refine isDwyerKanEquivalence_of_homs _ (kanComplex_enrichedHom_underlying hP hB)
    (fun K => hB.kanComplex_obj K) (fun z => ?_) fun i j k => ?_
  · obtain ⟨i, hi⟩ := hy z
    exact ⟨i, (hx i).symm ▸ hi⟩
  · have e : homToHomSpace (n := n) i j ≫
        homSpaceMapOfEq (c ≫ sliceNerveMap B y) (hx i) (hx j) =
        (underlyingSegalCounit n).app (enrichedHom (n := n) (C := FamilyOver P) i j) ≫
          sliceArrow B (y i) (y j) := by
      rw [homSpaceMapOfEq_comp c (sliceNerveMap B y) (objMap_enrichedNerveMap _ i)
        (objMap_enrichedNerveMap _ j) (objMap_sliceNerveMap y i) (objMap_sliceNerveMap y j)
        (hx i) (hx j), ← homToHomSpace_sliceNerveMap y i j, ← Category.assoc,
        ← Category.assoc]
      exact congrArg (· ≫ _) (homToHomSpace_enrichedNerveMap _ i j)
    have key : ∀ {a b : NUpleSimplicialSpace.Obj (n := n + 1) B}
        (ha : objMap (c ≫ sliceNerveMap B y) (enrichedNerveObj i) = a)
        (hb : objMap (c ≫ sliceNerveMap B y) (enrichedNerveObj j) = b),
        HigherCat.IsWeakEquivalence
          ((homToHomSpace i j ≫ homSpaceMapOfEq (c ≫ sliceNerveMap B y) ha hb).app k) →
        HigherCat.IsWeakEquivalence
          ((homToHomSpace i j ≫ homSpaceMap (c ≫ sliceNerveMap B y) (enrichedNerveObj i)
            (enrichedNerveObj j)).app k) := by
      rintro _ _ rfl rfl h
      exact h
    refine key (hx i) (hx j) ?_
    rw [e]
    exact (isWeakEquivalence_underlyingCounit_slices hB hS i j k).comp
      (isWeakEquivalence_sliceArrow (y i) (y j) hB hS.1 k)

end HigherFusion.Condensation
