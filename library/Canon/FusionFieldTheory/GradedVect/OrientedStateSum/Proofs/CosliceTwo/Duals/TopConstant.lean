import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Base
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.GridCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsEdges
import Canon.HigherCat.DwyerKan.Witnesses.FullyFaithfulComplete
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackPi

/-!
# Grids without strict steps

Below a point of the strict direction the cells of the target do not depend on the top direction,
so over the grids `(k, 0)` the first rows of the powers are constant in `k`, and so are the bases
and the points of the undercategories.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_gridBase_top`: the bases.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_gridUnder_top`: the points of the
  undercategories.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (Index IsTarget)
open FusionFieldTheory.Codiagonal (pairIndex rowLevels colLevels shiftLevels lineFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The collapse of a grid without strict steps. -/
abbrev topCollapse (k : SimplexCategory) : topPlace k ⟶ topPlace ⦋0⦌ :=
  (sliceFunctor (0 : Fin 2) (zeroIndex 2)).map (SimplexCategory.const k ⦋0⦌ 0)

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z) (m : ℕ)

include hZ in
/-- One-step cells without strict steps do not depend on the top direction. -/
theorem isWeakEquivalence_gridPower_step (k : SimplexCategory) :
    IsWeakEquivalence ((((gridPower Z).map (topCollapse k).op).app (m : SegalGamma)).app
      (op (shiftedPlace ⦋0⦌))) := by
  have h₁ := (Bridge.isWeakEquivalence_iff _).1
    (((hZ.isComplete m).toIsNFoldSegalSpace).essentiallyConstant 1 (cubePlace ⦋0⦌ k) rfl)
  have hz : Canon.MultiSimplicialSpace.zeroAbove 1 (cubePlace ⦋0⦌ k) = cubePlace ⦋0⦌ ⦋0⦌ :=
    funext fun j ↦ by fin_cases j <;> rfl
  have h₂ : IsWeakEquivalence (Z.map (cubeMap m (𝟙 ⦋0⦌) (SimplexCategory.const k ⦋0⦌ 0))) := by
    change IsWeakEquivalence ((Z.level m).map ((cellIndexFunctor 2 3).map
      ((𝟙 _, SimplexCategory.const k ⦋0⦌ 0) :
        ((⦋0⦌, k) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))).op)
    rw [show (cellIndexFunctor 2 3).map ((𝟙 _, SimplexCategory.const k ⦋0⦌ 0) :
        ((⦋0⦌, k) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) =
      Canon.MultiSimplicialSpace.toZeroAbove 1 (cubePlace ⦋0⦌ k) ≫ eqToHom hz from
        triple_ext (by simp [Canon.MultiSimplicialSpace.toZeroAbove]; rfl)
          (SimplexCategory.isTerminalZero.hom_ext _ _)
          (SimplexCategory.isTerminalZero.hom_ext _ _), op_comp, Functor.map_comp]
    exact (isWeakEquivalence_of_isIso _).comp h₁
  exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso (cubesToGrids Z m ⦋0⦌ ⦋0⦌))
    ((congrArg IsWeakEquivalence (cubesToGrids_grid Z m ⦋0⦌ (SimplexCategory.const k ⦋0⦌ 0))).mp
      (h₂.comp (isWeakEquivalence_of_isIso (cubesToGrids Z m ⦋0⦌ k))))

include hZ hZ' in
/-- Rows without strict steps do not depend on the top direction. -/
theorem isWeakEquivalence_gridPower_row {q q' : Fin 2 → SimplexCategory} (f : q ⟶ q')
    {k : SimplexCategory} (hq : q = topPlace k) (hq' : q' = topPlace ⦋0⦌)
    (x : Fin 2 → SimplexCategory)
    (hx : x 1 = ⦋0⦌) :
    IsWeakEquivalence ((((gridPower Z).map f.op).app (m : SegalGamma)).app (op x)) := by
  subst hq hq'
  obtain rfl : f = topCollapse k := Codiagonal.entries_ext
    (SimplexCategory.isTerminalZero.hom_ext _ _) (SimplexCategory.isTerminalZero.hom_ext _ _)
  obtain ⟨a, rfl⟩ : ∃ a, x = (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj ⦋a⦌ :=
    ⟨(x 0).len, funext fun i ↦ by
      fin_cases i
      · exact (SimplexCategory.mk_len (x 0)).symm
      · exact hx⟩
  let φ := Functor.whiskerLeft (sliceFunctor (0 : Fin 2) (zeroIndex 2)).op
    (((gridPower Z).map (topCollapse k).op).app (m : SegalGamma))
  have at' : ∀ y, y = (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj ⦋0⦌ ∨
      y = (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj ⦋1⦌ →
      IsWeakEquivalence
        ((((gridPower Z).map (topCollapse k).op).app (m : SegalGamma)).app (op y)) := by
    rintro y (rfl | rfl)
    · have e : pairIndex ⦋0⦌ ⦋0⦌ = (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj ⦋0⦌ :=
        funext fun i ↦ by fin_cases i <;> rfl
      exact e ▸ isWeakEquivalence_gridPower_point hZ m (topCollapse k)
    · have e : shiftedPlace ⦋0⦌ = (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj ⦋1⦌ :=
        funext fun i ↦ by fin_cases i <;> rfl
      exact e ▸ isWeakEquivalence_gridPower_step hZ m k
  exact HigherCat.isWeakEquivalence_app_of_isSegalSpace ((isTarget_gridPower hZ hZ' _).segal m 0 _)
    ((isTarget_gridPower hZ hZ' _).segal m 0 _) φ (at' _ (.inl rfl)) (at' _ (.inr rfl)) a

include hZ hZ' in
/-- **Over grids without strict steps the bases do not depend on the top direction.** -/
theorem isWeakEquivalence_gridBase_top (k : SimplexCategory) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((((gridBase Z).map (Codiagonal.colCollapse.app (topPlace k)).op).app
      (m : SegalGamma)).app (lineFunctor.op.obj n)) := by
  have hB := fun q ↦ Codiagonal.isTarget_constantColumns
    (isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' q))
  exact isWeakEquivalence_diagramMap
    (rowsConstant.map ((gridPower Z).map (Codiagonal.colCollapse.app (topPlace k)).op))
    (fun d ↦ isWeakEquivalence_gridPower_row hZ hZ' d.1 _ rfl
      (funext fun i ↦ by fin_cases i <;> rfl) (rowLevels.obj d.2.unop) rfl)
    (fun d ↦ (hB _).kan d) (fun d ↦ (hB _).kan d) ((m : SegalGamma), lineFunctor.op.obj n)

include hZ hZ' in
/-- **Over grids without strict steps the points of the undercategories do not depend on the top
direction.** -/
theorem isWeakEquivalence_gridUnder_top (k : SimplexCategory) :
    IsWeakEquivalence ((((gridUnder Z).map (topCollapse k).op).app (m : SegalGamma)).app
      (op (lineFunctor.obj ⦋0⦌))) := by
  let F := (gridPower Z).map (topCollapse k).op
  let C := (gridPower Z).obj (op (topPlace ⦋0⦌))
  let C' := (gridPower Z).obj (op (topPlace k))
  let d : Index 2 := Index.mk m (pairIndex ⦋0⦌ ⦋0⦌)
  have hC : IsTarget C := isTarget_gridPower hZ hZ' _
  have hC' : IsTarget C' := isTarget_gridPower hZ hZ' _
  have hrow := fun (r : ℕ) x hx ↦ isWeakEquivalence_gridPower_row hZ hZ' r (topCollapse k)
    rfl rfl x hx
  have hk : ∀ K, SSet.KanComplex ((Codiagonal.cellsAt C K).obj d) :=
    fun K ↦ Codiagonal.kanComplex_cellsAt hC K d
  have hk' : ∀ K, SSet.KanComplex ((Codiagonal.cellsAt C' K).obj d) :=
    fun K ↦ Codiagonal.kanComplex_cellsAt hC' K d
  have := hk shiftLevels; have := hk' shiftLevels; have := hk (𝟭 _); have := hk' (𝟭 _)
  have := hk colLevels; have := hk' colLevels; have := hk rowLevels; have := hk' rowLevels
  have : SSet.KanComplex ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) :=
    hC.kan ((0 : ℕ), op Codiagonal.pointIndex)
  have : SSet.KanComplex ((C'.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) :=
    hC'.kan ((0 : ℕ), op Codiagonal.pointIndex)
  have := kanComplex_tensor ((Codiagonal.cellsAt C rowLevels).obj d)
    ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))
  have := kanComplex_tensor ((Codiagonal.cellsAt C' rowLevels).obj d)
    ((C'.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))
  have := kanComplex_tensor ((Codiagonal.cellsAt C (𝟭 _)).obj d)
    ((Codiagonal.cellsAt C colLevels).obj d)
  have := kanComplex_tensor ((Codiagonal.cellsAt C' (𝟭 _)).obj d)
    ((Codiagonal.cellsAt C' colLevels).obj d)
  have hα : IsWeakEquivalence (X := (Codiagonal.cellsAt C shiftLevels).obj d)
      (Y := (Codiagonal.cellsAt C' shiftLevels).obj d)
      ((Codiagonal.cellsOf F shiftLevels).app d) := hrow m _ rfl
  have hcell : ∀ K, (K.obj d.2.unop) 1 = ⦋0⦌ → IsWeakEquivalence
      (X := (Codiagonal.cellsAt C K).obj d) (Y := (Codiagonal.cellsAt C' K).obj d)
      ((Codiagonal.cellsOf F K).app d) := fun K hK ↦ hrow m _ hK
  have hE : IsWeakEquivalence (X := (C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))
      (Y := (C'.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))
      ((F.app (0 : ℕ)).app (op Codiagonal.pointIndex)) := hrow 0 _ rfl
  have hP := isWeakEquivalence_tensorHom_of_kanComplex (hcell rowLevels rfl) hE
  have hQ := isWeakEquivalence_tensorHom_of_kanComplex (hcell (𝟭 _) rfl) (hcell colLevels rfl)
  have hD : IsWeakEquivalence (((Codiagonal.decalageMap F).app (m : SegalGamma)).app
      (op (pairIndex ⦋0⦌ ⦋0⦌))) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (X := (Codiagonal.cellsAt C shiftLevels).obj d)
      (Y := (Codiagonal.cellsAt C rowLevels).obj d ⊗
        (C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))
      (Z := (Codiagonal.cellsAt C (𝟭 _)).obj d ⊗ (Codiagonal.cellsAt C colLevels).obj d)
      (X' := (Codiagonal.cellsAt C' shiftLevels).obj d)
      (Y' := (Codiagonal.cellsAt C' rowLevels).obj d ⊗
        (C'.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))
      (Z' := (Codiagonal.cellsAt C' (𝟭 _)).obj d ⊗ (Codiagonal.cellsAt C' colLevels).obj d)
      (f := (Codiagonal.decalageLeg C).app d) (g := (Codiagonal.unitLeg C).app d)
      (f' := (Codiagonal.decalageLeg C').app d) (g' := (Codiagonal.unitLeg C').app d)
      hα hP hQ (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf F) d)
      (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf F) d)
  let τ := restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)
  have hτ : ∀ X, IsWeakEquivalence (τ.app X) := fun X ↦
    @isWeakEquivalence_of_isIso _ _ _ (Codiagonal.isIso_restrict_zero X m)
  exact IsWeakEquivalence.of_comp_right (hτ _)
    ((congrArg IsWeakEquivalence (τ.naturality (Codiagonal.decalageMap F))).mpr
      ((hτ _).comp (isWeakEquivalence_levelEval_map _ m ⦋0⦌ ⦋0⦌ hD)))

end FusionFieldTheory.CosliceTwo
