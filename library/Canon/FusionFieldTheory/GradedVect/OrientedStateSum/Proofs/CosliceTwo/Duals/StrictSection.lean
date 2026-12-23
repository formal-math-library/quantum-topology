import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Edges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsTarget
import Canon.Lemmas.HigherCat.Suspension

/-!
# The levels at a grid without steps

At the grid of the strict line over a point both pins are strictly redundant: the levels map to
the undercategory by weak equivalences, with sections by constant paths which lie strictly over
the base.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_toUnder_zero`
* `FusionFieldTheory.CosliceTwo.exists_strictSection`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index)
open FusionFieldTheory.Codiagonal (colLevels colCollapse lineFunctor constantColumns rowCells)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The index of the strict line at a point. -/
abbrev pointGridIndex : Fin 2 → SimplexCategory :=
  (sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌

/-- The index of the strict line at a point has no steps. -/
theorem pointGridIndex_eq : pointGridIndex = zeroIndex 2 :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- Maps between indices equal to the index without steps are invertible. -/
theorem isIso_of_eq_zeroIndex {K L : Fin 2 → SimplexCategory} (hK : K = zeroIndex 2)
    (hL : L = zeroIndex 2) (f : K ⟶ L) : IsIso f := by
  subst hK hL
  rw [hom_zeroIndex_ext f (𝟙 _)]
  infer_instance

/-- The degeneracy to the index of the strict line at a point is invertible. -/
theorem isIso_toZero_pointGrid : IsIso (toZero pointGridIndex) :=
  isIso_of_eq_zeroIndex pointGridIndex_eq rfl _

/-- The collapse at the index of the strict line at a point is invertible. -/
theorem isIso_colCollapse_pointGrid : IsIso (colCollapse.app pointGridIndex) :=
  isIso_of_eq_zeroIndex pointGridIndex_eq (by rw [pointGridIndex_eq]; exact colLevels_zero) _

variable (Z : Canon.GammaSpace.{0} 3) (r : ℕ)

/-- The lengths at one label and the index of the strict line at a point. -/
abbrev pointChains : SimplexCategoryᵒᵖ ⥤
    (SegalGamma × SimplexCategoryᵒᵖ) × (Fin 2 → SimplexCategory)ᵒᵖ :=
  chains (r : SegalGamma) (op pointGridIndex)

/-- The pins of the base at a point are invertible. -/
theorem isIso_strictBase_point :
    IsIso (Functor.whiskerLeft (pointChains r) ((byLength ⋙ asCells).map (strictBase Z))) := by
  have := isIso_colCollapse_pointGrid
  have : ∀ a, IsIso ((Functor.whiskerLeft (pointChains r)
      ((byLength ⋙ asCells).map (strictBase Z))).app a) := fun a ↦ by
    change IsIso ((((gridBase Z).map (colCollapse.app pointGridIndex).op).app
      (r : SegalGamma)).app (op (lineFunctor.obj a.unop)))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

section Pins

variable (S : SimplicialObject (NUpleSimplicialSpace.{0} 2))

/-- The lengths at the index of the strict line at a point, for the pinned objects. -/
abbrev pointVertices : SimplexCategoryᵒᵖ ⥤
    (SimplicialObject (NUpleSimplicialSpace.{0} 2) × SimplexCategoryᵒᵖ) ×
      (Fin 2 → SimplexCategory)ᵒᵖ :=
  Prod.sectR S _ ⋙
    Prod.sectL (SimplicialObject (NUpleSimplicialSpace.{0} 2) × SimplexCategoryᵒᵖ)
      (op pointGridIndex)

/-- The pins of the objects at a point. -/
abbrev pointPins :=
  Functor.whiskerLeft (pointVertices S) (Functor.uncurry.map (Functor.uncurry.map
    (Functor.whiskerLeft ((evaluation SimplexCategoryᵒᵖ _).obj (op ⦋0⦌))
      (Functor.whiskerRight (zeroDegeneracies.{0} 2) (vertexPowers 2)))))

/-- The pins of the objects at a point are invertible. -/
theorem isIso_pointPins : IsIso (pointPins S) := by
  have := isIso_toZero_pointGrid
  have : ∀ a, IsIso ((pointPins S).app a) := fun a ↦ by
    change IsIso ((vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero pointGridIndex).op))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The objects at a point are pinned by their own vertices. -/
def pointVertexMaps :=
  have := isIso_pointPins S
  Functor.whiskerLeft (pointVertices S)
      (Functor.uncurry.map (Functor.uncurry.map (vertexMaps.{0} 2))) ≫ inv (pointPins S)

/-- The chosen vertices agree with the objects. -/
theorem pointVertexMaps_spec : 𝟙 _ ≫ Functor.whiskerLeft (pointVertices S)
      (Functor.uncurry.map (Functor.uncurry.map (vertexMaps.{0} 2))) =
    pointVertexMaps S ≫ pointPins S := by
  have := isIso_pointPins S
  rw [pointVertexMaps, Category.assoc, IsIso.inv_hom_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The section of the pin of the objects by constant paths. -/
def pinSection (a : SimplexCategoryᵒᵖ) :
    (S.obj a).obj (op pointGridIndex) ⟶
      (((restrictObjects 2).obj S).obj a).obj (op pointGridIndex) :=
  (hoPullbackFunctor.lift (pointVertexMaps_spec S)).app a

/-- The section of the pin of the objects is one. -/
theorem pinSection_ι (a : SimplexCategoryᵒᵖ) :
    pinSection S a ≫ (((restrictObjectsι 2).app S).app a).app (op pointGridIndex) = 𝟙 _ := by
  rw [pinSection, restrictObjectsι_app_app_app]
  exact hoPullback.lift_fst (congrArg (fun t ↦ t.app a) (pointVertexMaps_spec S))

/-- The section of the pin of the objects commutes with the changes of length. -/
theorem pinSection_naturality {a a' : SimplexCategoryᵒᵖ} (u : a ⟶ a') :
    (S.map u).app (op pointGridIndex) ≫ pinSection S a' =
      pinSection S a ≫ (((restrictObjects 2).obj S).map u).app (op pointGridIndex) :=
  (congrArg (· ≫ _) (by simp [pointVertices, Prod.sectR, Prod.sectL, Functor.uncurry])).trans
    ((hoPullbackFunctor.lift (pointVertexMaps_spec S)).naturality u)

end Pins

/-- The base at a point, pinned to itself. -/
def pointBase :=
  have := isIso_strictBase_point Z r
  Functor.whiskerLeft (pointChains r) ((byLength ⋙ asCells).map (gridProj Z)) ≫
    inv (Functor.whiskerLeft (pointChains r) ((byLength ⋙ asCells).map (strictBase Z)))

/-- The undercategory at a point lies over its base. -/
theorem pointBase_spec : 𝟙 _ ≫ Functor.whiskerLeft (pointChains r)
      ((byLength ⋙ asCells).map (gridProj Z)) =
    pointBase Z r ≫ Functor.whiskerLeft (pointChains r)
      ((byLength ⋙ asCells).map (strictBase Z)) := by
  have := isIso_strictBase_point Z r
  rw [pointBase, Category.assoc, IsIso.inv_hom_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The section of the pin of the base by constant paths. -/
def baseSection (n : SimplexCategoryᵒᵖ) :
    ((byLength ⋙ asCells).obj (gridUnder Z)).obj ((pointChains r).obj n) ⟶
      (((basePinned Z).obj (r : SegalGamma)).obj n).obj (op pointGridIndex) :=
  (hoPullbackFunctor.lift (pointBase_spec Z r)).app n

/-- The section of the pin of the base is one. -/
theorem baseSection_fst (n : SimplexCategoryᵒᵖ) :
    baseSection Z r n ≫
      hoPullback.fst (((byLength ⋙ asCells).map (gridProj Z)).app ((pointChains r).obj n))
        (((byLength ⋙ asCells).map (strictBase Z)).app ((pointChains r).obj n)) = 𝟙 _ :=
  hoPullback.lift_fst (congrArg (fun t ↦ t.app n) (pointBase_spec Z r))

/-- The section of the pin of the base lies over the base. -/
theorem baseSection_snd (n : SimplexCategoryᵒᵖ) :
    baseSection Z r n ≫
      hoPullback.snd (((byLength ⋙ asCells).map (gridProj Z)).app ((pointChains r).obj n))
        (((byLength ⋙ asCells).map (strictBase Z)).app ((pointChains r).obj n)) =
      (pointBase Z r).app n :=
  hoPullback.lift_snd (congrArg (fun t ↦ t.app n) (pointBase_spec Z r))

/-- The section of the pin of the base commutes with the changes of length. -/
theorem baseSection_naturality {n n' : SimplexCategoryᵒᵖ} (u : n ⟶ n') :
    ((byLength ⋙ asCells).obj (gridUnder Z)).map ((pointChains r).map u) ≫ baseSection Z r n' =
      baseSection Z r n ≫
        (((basePinned Z).obj (r : SegalGamma)).map u).app (op pointGridIndex) :=
  (hoPullbackFunctor.lift (pointBase_spec Z r)).naturality u

/-- The section by constant paths into the levels at a point. -/
def pointSection (n : SimplexCategoryᵒᵖ) :
    ((byLength ⋙ asCells).obj (gridUnder Z)).obj ((pointChains r).obj n) ⟶
      (((levels Z).obj n).obj (r : SegalGamma)).obj (op pointGridIndex) :=
  baseSection Z r n ≫ pinSection ((basePinned Z).obj (r : SegalGamma)) n

/-- The undercategory part of a level is the projection through both pins. -/
theorem toUnder_app_app_app (n : SimplexCategoryᵒᵖ) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (((toUnder Z).app n).app (r : SegalGamma)).app q =
      (((restrictObjectsι 2).app ((basePinned Z).obj (r : SegalGamma))).app n).app q ≫
        hoPullback.fst (((byLength ⋙ asCells).map (gridProj Z)).app (((r : SegalGamma), n), q))
          (((byLength ⋙ asCells).map (strictBase Z)).app (((r : SegalGamma), n), q)) :=
  congrArg (_ ≫ ·) ((Category.id_comp _).trans
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)))

/-- The base part of a level is the other projection. -/
theorem toBase_app_app_app (n : SimplexCategoryᵒᵖ) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (((toBase Z).app n).app (r : SegalGamma)).app q =
      (((restrictObjectsι 2).app ((basePinned Z).obj (r : SegalGamma))).app n).app q ≫
        hoPullback.snd (((byLength ⋙ asCells).map (gridProj Z)).app (((r : SegalGamma), n), q))
          (((byLength ⋙ asCells).map (strictBase Z)).app (((r : SegalGamma), n), q)) :=
  congrArg (_ ≫ ·) ((Category.id_comp _).trans
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)))

/-- The section is one of the projection to the undercategory. -/
theorem pointSection_toUnder (n : SimplexCategoryᵒᵖ) :
    pointSection Z r n ≫ (((toUnder Z).app n).app (r : SegalGamma)).app (op pointGridIndex) =
      𝟙 _ := by
  rw [pointSection, toUnder_app_app_app]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pinSection_ι _ n)).trans (Category.id_comp _)))).trans ?_)
  exact baseSection_fst Z r n

/-- The section lies strictly over the base. -/
theorem pointSection_toBase (n : SimplexCategoryᵒᵖ) :
    pointSection Z r n ≫ (((toBase Z).app n).app (r : SegalGamma)).app (op pointGridIndex) =
      (pointBase Z r).app n := by
  rw [pointSection, toBase_app_app_app]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pinSection_ι _ n)).trans (Category.id_comp _)))).trans ?_)
  exact baseSection_snd Z r n

/-- The section commutes with the changes of length. -/
theorem pointSection_naturality {n n' : SimplexCategoryᵒᵖ} (u : n ⟶ n') :
    ((byLength ⋙ asCells).obj (gridUnder Z)).map ((pointChains r).map u) ≫ pointSection Z r n' =
      pointSection Z r n ≫ (((levels Z).map u).app (r : SegalGamma)).app (op pointGridIndex) := by
  rw [pointSection, pointSection]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (baseSection_naturality Z r u)).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  exact congrArg (_ ≫ ·) (pinSection_naturality _ u)

variable {Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- At a point the levels are the undercategory. -/
theorem isWeakEquivalence_toUnder_zero (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((((toUnder Z).app n).app (r : SegalGamma)).app (op pointGridIndex)) := by
  have := isIso_toZero_pointGrid
  have hS := kanComplex_basePinned hZ hZ' (r : SegalGamma)
  have h₁ := isWeakEquivalence_restrictObjectsι_app_app_app
    ((basePinned Z).obj (r : SegalGamma)) hS n (op pointGridIndex) (isWeakEquivalence_of_isIso _)
  let p := (((r : SegalGamma), n), op pointGridIndex)
  have : IsIso (((byLength ⋙ asCells).map (strictBase Z)).app p) :=
    have := isIso_strictBase_point Z r
    inferInstanceAs (IsIso ((Functor.whiskerLeft (pointChains r)
      ((byLength ⋙ asCells).map (strictBase Z))).app n))
  have hT := isTarget_gridPower hZ hZ'
  have hB := fun q ↦ Codiagonal.isTarget_constantColumns (isSymmetricMonoidal_rowCells (hT q))
  have : SSet.KanComplex (((byLength ⋙ asCells).obj (gridUnder Z)).obj p) :=
    Codiagonal.kanComplex_obj (Codiagonal.isTarget_decalage (hT (op pointGridIndex)))
      ((r : SegalGamma), lineFunctor.op.obj n)
  have : SSet.KanComplex (((byLength ⋙ asCells).obj (gridBase Z)).obj p) :=
    Codiagonal.kanComplex_obj (hB (op pointGridIndex)) ((r : SegalGamma), lineFunctor.op.obj n)
  have : SSet.KanComplex (((byLength ⋙ asCells).obj (colLevels.op ⋙ gridBase Z)).obj p) :=
    Codiagonal.kanComplex_obj (hB (colLevels.op.obj (op pointGridIndex)))
      ((r : SegalGamma), lineFunctor.op.obj n)
  have h₂ : IsWeakEquivalence (hoPullback.fst (((byLength ⋙ asCells).map (gridProj Z)).app p)
      (((byLength ⋙ asCells).map (strictBase Z)).app p)) :=
    isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ (isWeakEquivalence_of_isIso _)
  rw [toUnder_app_app_app]
  exact h₁.comp h₂


/-- The grid of the strict line at a point. -/
abbrev pointGrid (Z : Canon.GammaSpace.{0} 3) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  (gridPower Z).obj (op pointGridIndex)

include hZ hZ' in
/-- **At a point the levels have a section over the base**, natural in the chain length, by weak
equivalences. -/
theorem exists_strictSection :
    ∃ (sec : ∀ n : SimplexCategory,
        (Codiagonal.total (Codiagonal.decalage (pointGrid Z)) r).obj (op n) ⟶
          (((levels Z).obj (op n)).obj (r : SegalGamma)).obj (op pointGridIndex))
      (secBase : ∀ n : SimplexCategory,
        (Codiagonal.total (constantColumns (rowCells (pointGrid Z))) r).obj (op n) ⟶
          (((baseLevels Z).obj (op n)).obj (r : SegalGamma)).obj (op pointGridIndex)),
      (∀ {n n' : SimplexCategory} (u : n ⟶ n'),
        (Codiagonal.total (Codiagonal.decalage (pointGrid Z)) r).map u.op ≫ sec n =
          sec n' ≫ (((levels Z).map u.op).app (r : SegalGamma)).app (op pointGridIndex)) ∧
      (∀ {n n' : SimplexCategory} (u : n ⟶ n'),
        (Codiagonal.total (constantColumns (rowCells (pointGrid Z))) r).map u.op ≫ secBase n =
          secBase n' ≫
            (((baseLevels Z).map u.op).app (r : SegalGamma)).app (op pointGridIndex)) ∧
      (∀ n : SimplexCategory,
        sec n ≫ (((toBase Z).app (op n)).app (r : SegalGamma)).app (op pointGridIndex) =
          (chainProj (pointGrid Z) r).app (op n) ≫ secBase n) ∧
      ∀ n : SimplexCategory, IsWeakEquivalence (sec n) ∧ IsWeakEquivalence (secBase n) ∧
        sec n ≫ underAt Z r n pointGridIndex = 𝟙 _ := by
  have := isIso_strictBase_point Z r
  let inv' := inv (Functor.whiskerLeft (pointChains r) ((byLength ⋙ asCells).map (strictBase Z)))
  refine ⟨fun n ↦ pointSection Z r (op n), fun n ↦ inv'.app (op n), ?_, ?_, ?_, ?_⟩
  · intro n n' u
    refine (congrArg (· ≫ _) ?_).trans (pointSection_naturality Z r u.op)
    exact (Category.comp_id _).symm.trans
      (((chainsIso (gridUnder Z) (r : SegalGamma) (op pointGridIndex)).hom.naturality u.op).trans
        (Category.id_comp _))
  · intro n n' u
    refine (congrArg (· ≫ _) ?_).trans ((inv'.naturality u.op).trans (congrArg (_ ≫ ·) ?_))
    · exact (Category.comp_id _).symm.trans
        (((chainsIso (gridBase Z) (r : SegalGamma) (op pointGridIndex)).hom.naturality u.op).trans
          (Category.id_comp _))
    · exact ((Category.comp_id _).symm.trans
        (((chainsIso (colLevels.op ⋙ gridBase Z) (r : SegalGamma)
          (op pointGridIndex)).hom.naturality u.op).trans (Category.id_comp _))).symm
  · intro n
    exact (pointSection_toBase Z r (op n)).trans (NatTrans.comp_app _ _ _)
  · intro n
    have h := pointSection_toUnder Z r (op n)
    refine ⟨?_, ?_, ?_⟩
    · exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_toUnder_zero r hZ hZ' (op n))
        ((congrArg IsWeakEquivalence h).mpr (isWeakEquivalence_id _))
    · exact @isWeakEquivalence_of_isIso _ _ (inv'.app (op n)) inferInstance
    · exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans h

end FusionFieldTheory.CosliceTwo
