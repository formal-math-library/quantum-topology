/-
The reading of a presentation and the labels of cells of the truncation.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PinsNaturality
import Canon.FusionFieldTheory.Proofs.Extension.LabelCells
import Canon.FusionFieldTheory.Proofs.Extension.PartCyclic

/-!
# The reading of a presentation as labels

The arrows between two objects of a 3-fold space are read in the pinned cells of its truncation to
two directions either through all levels or with the last index fixed at zero, and the two
readings agree. So the reading of a presentation in the truncation takes a bimodule category to
the edge of its label and a bimodule functor to the cell of its label, and cells between labels
with one arrow have one class.

## Main results

* `FusionFieldTheory.Extension.pairPins_truncationCells`: the two readings agree.
* `FusionFieldTheory.Extension.cellArrowOf_labelReading_two`: **bimodule functors are labels.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.Extension

universe w

variable {X : NUpleSimplicialSpace.{w} 3} {Y : SimplicialObject (SimplicialObject SSet.{w})}
  (x y : X.Obj) (φ : X.cells 1 ⟶ Y) (φ' : (atLast ⦋0⦌ X).cells 1 ⟶ Y)

/-- The levels at last index zero of arrows are images of one map of indices. -/
private theorem lastLevels_app (m : SimplexCategoryᵒᵖ) :
    (lastLevels (X.homSpace x y)).app m = (X.homSpace x y).map
      (((appendConsHom (n := 0) ⦋0⦌).app (m.unop, zeroIndex 0)) ≫
          (consFunctor 1).map ((𝟙 m.unop, toZero ((appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0))) :
            ((m.unop, (appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0)) :
              SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (m.unop, zeroIndex 1))).op :=
  ((X.homSpace x y).map_comp _ _).symm

/-- Four maps of homotopy fibre products compose to any map with their composites. -/
private theorem map_comp₄ {X₀ Y₀ Z₀ X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ X₄ Y₄ Z₄ : SSet.{w}}
    {f₀ : X₀ ⟶ Z₀} {g₀ : Y₀ ⟶ Z₀} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    {f₃ : X₃ ⟶ Z₃} {g₃ : Y₃ ⟶ Z₃} {f₄ : X₄ ⟶ Z₄} {g₄ : Y₄ ⟶ Z₄}
    {a₁ : X₀ ⟶ X₁} {b₁ : Y₀ ⟶ Y₁} {c₁ : Z₀ ⟶ Z₁} {a₂ : X₁ ⟶ X₂} {b₂ : Y₁ ⟶ Y₂} {c₂ : Z₁ ⟶ Z₂}
    {a₃ : X₂ ⟶ X₃} {b₃ : Y₂ ⟶ Y₃} {c₃ : Z₂ ⟶ Z₃} {a₄ : X₃ ⟶ X₄} {b₄ : Y₃ ⟶ Y₄} {c₄ : Z₃ ⟶ Z₄}
    {a : X₀ ⟶ X₄} {b : Y₀ ⟶ Y₄} {c : Z₀ ⟶ Z₄}
    (h₁ : f₀ ≫ c₁ = a₁ ≫ f₁) (k₁ : g₀ ≫ c₁ = b₁ ≫ g₁) (h₂ : f₁ ≫ c₂ = a₂ ≫ f₂)
    (k₂ : g₁ ≫ c₂ = b₂ ≫ g₂) (h₃ : f₂ ≫ c₃ = a₃ ≫ f₃) (k₃ : g₂ ≫ c₃ = b₃ ≫ g₃)
    (h₄ : f₃ ≫ c₄ = a₄ ≫ f₄) (k₄ : g₃ ≫ c₄ = b₄ ≫ g₄) (h : f₀ ≫ c = a ≫ f₄)
    (k : g₀ ≫ c = b ≫ g₄) (ha : a = a₁ ≫ a₂ ≫ a₃ ≫ a₄) (hb : b = b₁ ≫ b₂ ≫ b₃ ≫ b₄)
    (hc : c = c₁ ≫ c₂ ≫ c₃ ≫ c₄) :
    hoPullback.map a b c h k = hoPullback.map a₁ b₁ c₁ h₁ k₁ ≫ hoPullback.map a₂ b₂ c₂ h₂ k₂ ≫
      hoPullback.map a₃ b₃ c₃ h₃ k₃ ≫ hoPullback.map a₄ b₄ c₄ h₄ k₄ := by
  subst ha hb hc
  rw [hoPullback.map_comp, hoPullback.map_comp, hoPullback.map_comp]

/-- Arrows read through all levels and at last index zero agree after compatible maps. -/
private theorem pairPins_pinnedMap_eq (m : SimplexCategoryᵒᵖ)
    (hφ : ∀ a : SimplexCategoryᵒᵖ, (placeInv X a).app m ≫ (φ.app a).app m =
      (X.curry.obj a).map (((appendConsHom (n := 0) ⦋0⦌).app (m.unop, zeroIndex 0)) ≫
          (consFunctor 1).map ((𝟙 m.unop, toZero ((appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0))) :
            ((m.unop, (appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0)) :
              SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (m.unop, zeroIndex 1))).op ≫
        (appendCurry ⦋0⦌ X a).app ((onePlace 0).op.obj m) ≫
          (placeInv (atLast ⦋0⦌ X) a).app m ≫ (φ'.app a).app m)
    (hm : ∀ z : X.Obj, mapPoint φ (objMark X z) =
      mapPoint φ' (objMark (atLast ⦋0⦌ X) (appendObj ⦋0⦌ X z))) :
    (pairPins (n := 1) X x y).app m ≫ ((Bridge.pinnedMap φ).app (op ⦋1⦌)).app m =
      (lastLevels (X.homSpace x y)).app m ≫ (cellPins ⦋0⦌ x y).app m ≫
        ((Bridge.pinnedMap φ').app (op ⦋1⦌)).app m := by
  rw [lastLevels_app, cellPins, NatTrans.comp_app, levelsMap_app]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
  dsimp only [homSpace, hoPullbackFunctor, homSpaceAppend, hoPullbackFunctor.map, pairPins,
    Bridge.pinnedMap, hoPullbackRows.map, Bridge.pinned, hoPullbackRows]
  erw [hoPullback.map_comp]
  refine map_comp₄ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact hφ (op ⦋1⦌)
  · refine (SSet.const_comp _ _).trans (Eq.trans ?_ ((Category.id_comp _).trans
      ((Category.id_comp _).trans (SSet.const_comp _ _))).symm)
    exact congrArg SSet.const (funext fun v : Fin 2 => by
      fin_cases v
      · exact hm x
      · exact hm y)
  · refine vertexPower.hom_ext fun v : Fin 2 => ?_
    fin_cases v
    · exact congrArg (fst _ _ ≫ ·) (hφ _)
    · exact congrArg (snd _ _ ≫ ·) (hφ _)

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- **The two readings of arrows in the truncation agree.** -/
theorem pairPins_truncationCells (x y : (D.obj oneLabel).Obj) :
    pairPins (n := 1) (D.obj oneLabel) x y ≫
        (Bridge.pinnedMap (truncationCells (D.obj oneLabel)).hom).app (op ⦋1⦌) =
      lastLevels ((D.obj oneLabel).homSpace x y) ≫ cellPins ⦋0⦌ x y ≫
        (Bridge.pinnedMap (Bridge.cellsMap 1 (truncMap D))).app (op ⦋1⦌) := by
  refine NatTrans.ext (funext fun m => pairPins_pinnedMap_eq x y _ _ m (fun a => ?_) fun z => ?_)
  · show (D.obj oneLabel).map _ ≫ (D.obj oneLabel).map _ = (D.obj oneLabel).map _ ≫
      (D.obj oneLabel).map _ ≫ (D.obj oneLabel).map _ ≫ (truncMap D).app _
    rw [truncMap_app]
    have key : ∀ {X : NUpleSimplicialSpace.{w} 3} {A B C E F B' : (Fin 3 → SimplexCategory)ᵒᵖ}
        (p : A ⟶ B) (q : B ⟶ C) (r : C ⟶ E) (s : E ⟶ F) (p' : A ⟶ B') (q' : B' ⟶ F),
        p' ≫ q' = p ≫ q ≫ r ≫ s →
        X.map p' ≫ X.map q' = X.map p ≫ X.map q ≫ X.map r ≫ X.map s :=
      fun p q r s p' q' h => by simp only [← Functor.map_comp, h]
    refine key _ _ _ _ _ _ (Quiver.Hom.unop_inj (funext fun i => ?_))
    have key₀ : ∀ {K₀ K₁ K₂ K₃ K₄ : (Fin 3 → SimplexCategory)ᵒᵖ} (p : K₀ ⟶ K₁) (e : K₁ = K₂)
        (r : K₂ ⟶ K₃) (e' : K₃ = K₄) (j : Fin 3),
        (p ≫ eqToHom e ≫ r ≫ eqToHom e').unop j =
          eqToHom (congrFun (congrArg unop e') j).symm ≫ r.unop j ≫
            eqToHom (congrFun (congrArg unop e) j).symm ≫ p.unop j := by
      rintro _ _ _ _ _ p rfl r rfl j
      simp
    have key₁ : ∀ {A B C : Fin 2 → SimplexCategory} (e : A = B) (f : B ⟶ C) (j : Fin 2),
        (eqToHom e ≫ f) j = eqToHom (congrFun e j) ≫ f j := by
      rintro A B C rfl f j
      simp
    simp only [appendConsHom, eqToHom_app, eqToHom_op]
    refine Eq.trans ?_ (key₀ _ _ _ _ i).symm
    fin_cases i
    · rfl
    · show _ = eqToHom _ ≫ _ ≫ eqToHom _ ≫ ((eqToHom _ ≫ (consFunctor 1).map _ :
        (_ : Fin 2 → SimplexCategory) ⟶ _) 0)
      rw [key₁]
      rfl
    · exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) _ _ _
  · exact (labelMark_eq z).symm

section Reading

variable {k : Type w} [Field k] [PerfectField k] (P : TCPresentation k D)
  (hC : IsSymmetricMonoidalComplete (D ⋙ NUpleSimplicialSpace.truncation 2 1))
  {C E : FinTensorCat.{w, w, w + 1} k}

/-- **A bimodule functor is read as the cell of its label.** -/
theorem cellArrowOf_labelReading_two {M N : FinBimodCat k C E} (f : M ⟶ N) :
    cellArrowOf hC ((labelReading P hC).two f) = labelArrow D (appendObj ⦋0⦌ _ (P.two f)) := by
  refine (IsPinned.arrow_mapCell (isMarked_cells P.complete).isPinned
    (isMarked_label hC oneLabel).isPinned
    (Bridge.pinnedMap (truncationCells (D.obj (1 : ℕ))).hom) (hx := rfl) (hy := rfl)
    ((arrFunctor P.complete _ _).map (twoClass P f))).trans ?_
  rw [labelArrow, cellArrow, zeroArrow_cellLift, HoArrow.map_map, HoArrow.map_map]
  refine Eq.trans (congrArg (HoArrow.map _) ((HoPoint.arrow_map _ _).trans
    (congrArg (HoArrow.map _) (arrow_zeroFunctor_map_homMk _ (P.two f))))) ?_
  refine (HoArrow.map_map _ _ _).trans ?_
  exact congrArg (fun t => HoArrow.map t _) (pairPins_truncationCells (P.obj C) (P.obj E))

/-- A bimodule category is read as the edge of its label. -/
theorem edge_labelReading_one (M : FinBimodCat k C E) :
    ((labelReading P hC).one M).edge = labelEdge D (P.one M) :=
  congrArg HoArrow.src (cellArrowOf_labelReading_two P hC (𝟙 M))

end Reading

end FusionFieldTheory.Extension
