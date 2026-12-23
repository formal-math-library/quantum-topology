import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.CurveSheets
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarSketch

/-!
# Sheets over a curve keeping the second time

When the second times of a sheet are those of a curve, they may be kept.  The family over the
curve so given is joined to that of the squashing clock by mixing the two clocks.

## Main definitions

* `HigherFusion.Sheets.Sheet.keep`: the clock which keeps the second time.
* `HigherFusion.Sheets.Sheet.mixClock`: the mixture of the two clocks over the interval.
* `HigherFusion.Sheets.keptFamily`: the family over the curve with the times kept.

## Main results

* `HigherFusion.Sheets.π₀_mk_keptFamily`: it is the value of the map of sheets up to a path.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismProgram.Excision (sideSub IsAdmissible)
open CobordismProgram.Wall (wallSide)
open scoped ContDiff
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {K : MultiSimplex 2}
  {T : StructuredFamily (fieldStructure (frameType 2 2)) 1 ![1, 0] ⦋0⦌} (hT : IsClosedCurve T)

/-- The clock which keeps the second time. -/
def Sheet.keep {a : SimplexCategory} (S : Sheet (fun i ↦ (K i).len) a.len)
    (hS : ∀ x ∈ S.grid.box,
      x.1 1 ∈ Ioo ((T.family.intervals 1).lo 0 default)
        ((T.family.intervals 1).hi (Fin.last _) default)) :
    Clock T.family.intervals S.grid where
  toFun x := x.1
  smooth := IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id
  increasing x := by
    refine lt_of_lt_of_eq zero_lt_one ?_
    exact (DFunLike.congr_fun (hasFDerivAt_id (𝕜 := ℝ) x.1).fderiv 1).symm
  mapsTo := hS

variable (S : Sheet (fun i ↦ (K i).len) (⦋0⦌ : SimplexCategory).len)
  (hS : ∀ x ∈ S.grid.box, x.1 1 ∈ Ioo ((T.family.intervals 1).lo 0 default)
    ((T.family.intervals 1).hi (Fin.last _) default))

/-- The clock which keeps the second time mixed with the squashing one along the interval. -/
def Sheet.mixClock :
    Clock T.family.intervals
      (S.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).grid where
  toFun x := (1 - x.2.1 1) * x.1 + x.2.1 1 * (S.squash T).toFun (x.1, default)
  smooth := IsSmoothAlongFibres.of_contDiff_param
    (g := fun q : ℝ × ℝ ↦ (1 - q.2) * q.1 + q.2 *
      ((T.family.intervals 1).lo 0 default +
        ((T.family.intervals 1).hi (Fin.last _) default - (T.family.intervals 1).lo 0 default) *
          Real.sigmoid q.1))
    (((contDiff_const.sub contDiff_snd).mul contDiff_fst).add (contDiff_snd.mul
      (contDiff_const.add (contDiff_const.mul
        ((contDiff_sigmoid.of_le le_top).comp contDiff_fst)))))
    (φ := fun s : TopologicalSimplex (⦋1⦌ : SimplexCategory).len ↦ s.1 1)
    ((continuous_apply 1).comp continuous_subtype_val) _
  increasing x := by
    have h₀ : 0 ≤ x.2.1 1 := x.2.2.1 1
    have h₁ : x.2.1 1 ≤ 1 := stdSimplex.le_one x.2 1
    have hd : HasFDerivAt
        (fun t : ℝ ↦ (1 - x.2.1 1) * t + x.2.1 1 * (S.squash T).toFun (t, default))
        ((1 - x.2.1 1) • ContinuousLinearMap.id ℝ ℝ +
          x.2.1 1 • fibreDeriv (S.squash T).toFun (x.1, default)) x.1 :=
      ((hasFDerivAt_id x.1).const_smul (1 - x.2.1 1)).add
        (((S.squash T).smooth.hasFDerivAt (q := (x.1, default)) (mem_univ _)).const_smul (x.2.1 1))
    refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun hd.fderiv 1).symm
    have h := (S.squash T).increasing (x.1, default)
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rcases h₀.eq_or_lt with e | e
    · rw [← e]
      simp
    · nlinarith
  mapsTo x hx := by
    have hx' := S.grid.mapsTo_box_reindex (fun _ ↦ OrderHom.id)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) hx
    exact (convex_Ioo _ _) (hS _ hx') ((S.squash T).mapsTo _ hx')
      (sub_nonneg.2 (stdSimplex.le_one x.2 1)) (x.2.2.1 1) (sub_add_cancel _ _)

/-- The family over the curve with the times of the sheet kept. -/
def keptFamily :
    StructuredFamily (fieldStructure (frameType 3 3)) 1
      (fun i ↦ ((MultiSimplex.cons 2).obj (⦋1⦌, K) i).len) ⦋0⦌ :=
  ((S.keep hS).family hT).reindex some (levelMap K) (𝟙 ⦋0⦌)

/-- It has the side condition of the wall. -/
theorem isAdmissible_keptFamily : IsAdmissible (wallSide 2) (keptFamily hT S hS) :=
  have h : IsAdmissible (wallSide 2) ((S.keep hS).family hT) := Clock.isAdmissible_family _ hT
  IsAdmissible.piece_top h (CobordismLow.Stage.isPiece_reindex 3
    ((S.keep hS).family hT) some (levelMap K) (𝟙 ⦋0⦌))

/-- An end of the mixed family is that of the clock at that end. -/
theorem reindex_mixClock (i : Fin 2) (c : Clock T.family.intervals S.grid)
    (hc : ∀ x : ℝ × TopologicalSimplex 0,
      c.toFun x = if i = 0 then (S.squash T).toFun x else x.1) :
    (((S.mixClock hS).family hT).reindex some (levelMap K) (𝟙 ⦋1⦌)).reindex some
        (fun _ ↦ OrderHom.id) (SimplexCategory.δ i) =
      (c.family hT).reindex some (levelMap K) (𝟙 ⦋0⦌) := by
  let S₁ := S.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  have hpt : ∀ s : TopologicalSimplex 0, TopologicalSimplex.map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (TopologicalSimplex.map (SimplexCategory.δ i) s) = s :=
    fun s ↦ Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  have key : ((S.mixClock hS).reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ i)).family hT =
      c.family hT := by
    refine Clock.family_congr hT _ c (funext fun r ↦ ?_) (fun x _ ↦ ?_) (fun x _ ↦ ?_)
      (funext fun x ↦ ?_)
    · exact IntervalFamily.ext
        (funext fun j ↦ funext fun s ↦ congrArg ((S.grid r).lo j) (hpt s))
        (funext fun j ↦ funext fun s ↦ congrArg ((S.grid r).hi j) (hpt s))
    · exact congrArg (fun s ↦ S.height (x.1, s)) (hpt x.2)
    · exact congrArg (fun s ↦ S.frame (x.1, s)) (hpt x.2)
    · rw [hc, show x = (x.1, default) from Prod.ext rfl (Subsingleton.elim _ _)]
      simp only [Clock.reindex, Sheet.mixClock, map_δ_apply_one]
      fin_cases i <;> simp
  rw [← key, Clock.family_reindex]
  refine (StructuredFamily.reindex_reindex _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (StructuredFamily.reindex_reindex _ _ _ _ _ _ _).symm)
  rw [Category.comp_id, Category.id_comp]
  congr 1
  funext r
  cases r using Fin.cases <;> rfl

/-- **The family with the times kept is the value of the map of sheets**, up to a path. -/
theorem π₀_mk_keptFamily :
    SSet.π₀.mk (⟨keptFamily hT S hS, isAdmissible_keptFamily hT S hS⟩ :
        ((sideSub (wallSide 2)).toDiagram.obj
          ((1 : ℕ), op ((MultiSimplex.cons 2).obj (⦋1⦌, K)))) _⦋0⦌) =
      SSet.π₀.mk (((curveSheet hT).app (op K)).app (op ⦋0⦌) S.point) := by
  let e := ((S.mixClock hS).family hT).reindex some (levelMap K) (𝟙 ⦋1⦌)
  have he : IsAdmissible (wallSide 2) e :=
    IsAdmissible.piece_top (Clock.isAdmissible_family (S.mixClock hS) hT)
      (CobordismLow.Stage.isPiece_reindex 3 ((S.mixClock hS).family hT) some (levelMap K) (𝟙 ⦋1⦌))
  refine SSet.π₀.sound (SSet.Edge.mk (⟨e, he⟩ : ((sideSub (wallSide 2)).toDiagram.obj
    ((1 : ℕ), op ((MultiSimplex.cons 2).obj (⦋1⦌, K)))) _⦋1⦌) (Subtype.ext ?_) (Subtype.ext ?_))
  · exact reindex_mixClock hT S hS 1 (S.keep hS) fun x ↦ rfl
  · exact (reindex_mixClock hT S hS 0 (S.squash T) fun x ↦ rfl).trans
      (family_congr_of_eq hT S.point S rfl).symm

end HigherFusion.Sheets
