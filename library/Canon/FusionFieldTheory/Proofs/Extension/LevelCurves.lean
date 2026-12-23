/-
Cells over one level as curves cut in the other direction.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Regular
import Canon.FusionFieldTheory.Proofs.Extension.RowCells

/-!
# Cells over one level are curves

At the cells of no extent in the last direction the degeneracy from one level is invertible. So a
part of a theory which on degeneracies of bordisms over one level has the values of a theory of
curves at their cuts has at such cells the cells of these curves, naturally in members and cuts.

## Main definitions

* `FusionFieldTheory.Extension.levelCurves`: the curves of the cells over one level.

## Main results

* `FusionFieldTheory.Extension.levelCurves_comp_curveCells`: **the values are the cells of the
  curves**.
* `FusionFieldTheory.Extension.levelCurves_map`: naturality in the cuts.
* `FusionFieldTheory.Extension.mem_regularSub_cell`: **every bordism over one level is regular**.
-/

open CategoryTheory Simplicial Opposite
open HigherCat (appendZeroFunctor_obj_last initFunctor appendZeroFunctor)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Slices (forgetLast appendLast appendLastAdjunction)
open FusionFieldTheory.Codiagonal (lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The degeneracy from one level is invertible at cells of no extent in the last direction. -/
instance isIso_counit_cell (m a : ℕ) :
    IsIso (appendLastAdjunction.counit.app (Local.Index.mk m (cellIndex a 0))) := by
  let k := (Local.Index.mk m (cellIndex a 0) : Local.Index 2).2.unop
  have hzero : ∀ {x y : SimplexCategory} (f : x ⟶ y), x = ⦋0⦌ → y = ⦋0⦌ → IsIso f := by
    rintro x y f rfl rfl
    rw [SimplexCategory.isTerminalZero.hom_ext f (𝟙 _)]
    infer_instance
  have : ∀ i, IsIso (((Slices.initAppendAdjunction 1).unit.app k) i) := fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact hzero _ rfl (appendZeroFunctor_obj_last 1 ((initFunctor 1).obj k))
    | cast j =>
      have heq : ∀ {x y : SimplexCategory} (p : x = y), IsIso (eqToHom p) := fun p ↦ by
        subst p
        infer_instance
      change IsIso (Fin.lastCases (motive := fun i ↦ k i ⟶
        (appendZeroFunctor 1 1).obj ((initFunctor 1).obj k) i) _ _ j.castSucc)
      rw [Fin.lastCases_castSucc]
      exact heq _
  have : IsIso ((Slices.initAppendAdjunction 1).unit.app k) := (isIso_pi_iff _).2 this
  refine (isIso_prod_iff ..).2 ⟨inferInstanceAs (IsIso (𝟙 _)), ?_⟩
  change IsIso ((Slices.initAppendAdjunction 1).unit.app k).op
  infer_instance

/-- The line of cuts is the first direction of a cell. -/
instance isIso_lineCell (m a b : ℕ) : IsIso (lineCell m a b) := by
  refine (isIso_prod_iff ..).2 ⟨inferInstanceAs (IsIso (𝟙 _)), ?_⟩
  have : IsIso (lineCell m a b).2.unop := (isIso_pi_iff _).2 fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact inferInstanceAs (IsIso (𝟙 ⦋a⦌))
  exact isIso_op_iff (lineCell m a b).2.unop |>.2 this

open Canon.Bordism in
/-- A family with one interval of last times has no critical point of that time, as it is
submersive over the interval in which its times lie. -/
theorem isRegular_of_last_eq_zero {n m l : ℕ} {k : Fin (n + 1) → ℕ}
    (σ : BordismFamily (n + 1) m k l) (hk : k (Fin.last n) = 0) : Slices.IsRegular σ := by
  intro p hp w
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hp
  have ht := (σ.isBordismFamily β).mem_box p hβ (Fin.last n)
  have h0 : Fin.last (k (Fin.last n)) = 0 := Fin.ext (by simp [hk])
  obtain ⟨h₁, h₂⟩ := ht
  rw [h0] at h₂
  obtain ⟨e, he, hw⟩ :=
    (σ.isBordismFamily β).submersive p hβ (Fin.last n) 0 ⟨le_of_lt h₁, le_of_lt h₂⟩ w
  refine ⟨e, Submodule.span_mono (tangentConeAt_mono ?_) he, hw⟩
  exact fun q hq ↦ Set.mem_iUnion.2 ⟨β, hq⟩

open Canon.Bordism in
/-- **Every bordism over one level of the last time is regular.** -/
theorem mem_regularSub_cell (S : FamilyPresheaf 2) {m a : ℕ} {L : SimplexCategoryᵒᵖ}
    (σ : (((Functor.uncurry.obj (HigherCat.Bridge.ofGammaSpace
      (StructuredFamily.gammaSpace S))).obj (Local.Index.mk m (cellIndex a 0))).obj L)) :
    (Slices.regularSub S).Mem σ :=
  isRegular_of_last_eq_zero _ rfl

variable {R M : Local.Diagram 2} {F : Local.Diagram 1} (sl : appendLast ⋙ R ⟶ F)

/-- The curves at the cuts of cells over one level. -/
def levelCurves (m a : ℕ) :
    R.obj (Local.Index.mk m (cellIndex a 0)) ⟶ F.obj (lineIndex m ⦋a⦌) :=
  R.map (inv (appendLastAdjunction.counit.app (Local.Index.mk m (cellIndex a 0)))) ≫
    sl.app _ ≫ F.map (inv (lineCell m a 0))

variable {sl}

/-- **Over one level the values are the cells of the curves.** -/
theorem levelCurves_comp_curveCells {Φ : R ⟶ M} {φ : forgetLast ⋙ F ⟶ M}
    (h : Functor.whiskerRight appendLastAdjunction.counit R ≫ Φ =
      Functor.whiskerLeft forgetLast sl ≫ φ) (m a : ℕ) :
    levelCurves sl m a ≫ curveCells φ m a 0 = Φ.app (Local.Index.mk m (cellIndex a 0)) := by
  let d := Local.Index.mk m (cellIndex a 0)
  have h' := NatTrans.congr_app h d
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h'
  simp only [levelCurves, curveCells, Category.assoc]
  rw [← F.map_comp_assoc, IsIso.inv_hom_id, F.map_id, Category.id_comp]
  refine (congrArg (R.map _ ≫ ·) h'.symm).trans ?_
  rw [← R.map_comp_assoc, IsIso.inv_hom_id, R.map_id, Category.id_comp]

/-- The curves are natural in the cuts. -/
theorem levelCurves_map (m : ℕ) {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    R.map (cellMap m θ (𝟙 ⦋0⦌)) ≫ levelCurves sl m a' =
      levelCurves sl m a ≫ F.map (lineMap m θ) := by
  simp only [levelCurves, Category.assoc]
  have hl : F.map (inv (lineCell m a 0)) ≫ F.map (lineMap m θ) =
      F.map (forgetLast.map (cellMap m θ (𝟙 ⦋0⦌))) ≫ F.map (inv (lineCell m a' 0)) := by
    rw [← F.map_comp, ← F.map_comp]
    refine congrArg F.map ?_
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact (lineCell_map θ (𝟙 ⦋0⦌)).symm
  rw [hl, ← Category.assoc (sl.app _)]
  erw [← sl.naturality (forgetLast.map (cellMap m θ (𝟙 ⦋0⦌)))]
  simp only [Functor.comp_map, Category.assoc]
  rw [← R.map_comp_assoc, ← R.map_comp_assoc]
  refine congrArg (R.map · ≫ _) ?_
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact (appendLastAdjunction.counit.naturality (cellMap m θ (𝟙 ⦋0⦌))).symm

end FusionFieldTheory.Extension
