/-
A sector whose two defects differ, and the cells of nets with the two defects exchanged.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Base
import Canon.Lemmas.FieldTheoryResults.ConformalNets.LineInstances

/-!
# A sector whose two defects differ

The zero space is a sector from the zero defect to the identity defect of the trivial net, and
these differ.  So exchanging upper and lower defects changes the cells of nets.

## Main results

* `FieldTheoryResults.ConformalNets.upperFunctor_ne_lowerFunctor`: the functors to the two defects differ.
* `FieldTheoryResults.ConformalNets.exchangedCells`: the cells with the two defects exchanged.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- Some sector has different defects above and below. -/
theorem exists_upperFunctor_obj_ne :
    ∃ H : SectorObj, SectorObj.upperFunctor.obj H ≠ SectorObj.lowerFunctor.obj H := by
  let A : FiniteNet := FiniteNet.trivial
  refine ⟨⟨A, A, Line.zeroDefectOf A A, Line.defect, ⟨ZeroDefect.zeroSector _ _,
    inferInstanceAs (TopologicalSpace.SeparableSpace (EuclideanSpace ℂ (Fin 0)))⟩⟩, fun h => ?_⟩
  have hs : Subsingleton ((Line.zeroDefectOf A A).net.alg BiInterval.standard).Elements :=
    ZeroDefect.subsingleton_zeroAlgebra
  change (⟨A, A, Line.zeroDefectOf A A⟩ : DefectObj) = ⟨A, A, Line.defect⟩ at h
  simp only [DefectObj.mk.injEq, heq_eq_eq, true_and] at h
  rw [h] at hs
  have e := congrArg Subtype.val (hs.elim 1 0)
  exact one_ne_zero (α := ℂ) (congrArg (fun T : ℂ →L[ℂ] ℂ => T (1 : ℂ)) e)

/-- The functors to upper and to lower defects differ. -/
theorem upperFunctor_ne_lowerFunctor : SectorObj.upperFunctor ≠ SectorObj.lowerFunctor := fun h => by
  obtain ⟨H, hH⟩ := exists_upperFunctor_obj_ne
  exact hH (Functor.congr_obj h H)

/-- Being equal up to equalities of the ends is symmetric. -/
theorem isEqUpTo_symm {C : Type*} [Category C] {x y x' y' : C} {f : x ⟶ y} {g : x' ⟶ y'}
    (h : IsEqUpTo f g) : IsEqUpTo g f := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨a.symm, b.symm, by simp⟩

/-- The cells of nets with upper and lower defects exchanged. -/
def exchangedCells : Dicategory.Cells ConcreteTwoCategory.smc.{1, 0} where
  C₀ := netCells.C₀
  C₁ := netCells.C₁
  C₂ := netCells.C₂
  s₀ := netCells.s₀
  t₀ := netCells.t₀
  s₁ := netCells.t₁
  t₁ := netCells.s₁
  target_source := netCells.target_source.symm
  target_target := netCells.target_target.symm
  isIso₀ := netCells.isIso₀
  isIso₁ := netCells.isIso₁
  fibration₂ h {D E} φ ψ hs ht := by
    obtain ⟨h', e, he₁, he₂, h₁, h₂⟩ := netCells.fibration₂ h ψ φ
      (isEqUpTo_symm hs) (isEqUpTo_symm ht)
    exact ⟨h', e, he₂, he₁, h₂, h₁⟩
  fibration₁ := netCells.fibration₁

end FieldTheoryResults.ConformalNets

end
