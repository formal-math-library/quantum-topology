/-
The permutations of the branches act on the multiple points of a normal crossings divisor.
-/
import Canon.Lemmas.DeligneWeight.Crossing.Compact

/-!
# The action of the permutations of the branches

The symmetric group acts on the points with `m` ordered distinct branches of a normal crossings
divisor by changing the order of the branches.  The action is holomorphic.

## Main results

* `FurtherNotions.DeligneWeight.MultiplePoint.contMDiff_smul`: a permutation is a smooth map.
* `FurtherNotions.DeligneWeight.MultiplePoint.mfderiv_smul_complexStructure`: its derivatives are
  complex linear.
-/

open Equiv Filter Set Topology
open scoped ContDiff Manifold
open FurtherNotions.WeightFiltration (complexStructure realCoordinates)

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {D : Set M} {m : ℕ}

/-- The sheet with its branches in another order. -/
def Sheet.permute (S : Sheet d D m) (s : Perm (Fin m)) : Sheet d D m where
  chart := S.chart
  index := S.index
  isCrossingChart := S.isCrossingChart
  column := s⁻¹.toEmbedding.trans S.column
  column_mem _ := S.column_mem _

/-- The multiple points on the sheet with its branches in another order. -/
theorem Sheet.Contains.permute {S : Sheet d D m} {x : M} {F : Fin m → Filter M}
    (h : S.Contains x F) (s : Perm (Fin m)) : (S.permute s).Contains x (F ∘ ⇑s⁻¹) :=
  ⟨h.mem_source, fun _ => h.apply_column _, fun _ => h.germ_eq _⟩

namespace MultiplePoint

/-- The permutations change the order of the branches. -/
instance : MulAction (Perm (Fin m)) (MultiplePoint d D m) where
  smul s p := ⟨p.point, p.germ ∘ ⇑s⁻¹, p.sheet.permute s, p.contains_sheet.permute s⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A permutation of the branches is continuous. -/
instance : ContinuousConstSMul (Perm (Fin m)) (MultiplePoint d D m) := by
  refine ⟨fun s => continuous_iff_continuousAt.2 fun p => ?_⟩
  have hp := p.contains_sheet
  set S := p.sheet.permute s
  have hs : S.coord (S.chart p.point) ∈ (sheetChart S (s • p)).target :=
    (sheetChart S (s • p)).map_source (x := s • p) (hp.permute s)
  have h1 : ContinuousAt (fun q : MultiplePoint d D m => S.coord (S.chart q.point)) p :=
    S.continuous_coord.continuousAt.comp
      ((S.chart.continuousAt hp.mem_source).comp continuous_point.continuousAt)
  refine (((sheetChart S (s • p)).continuousAt_symm hs).comp_of_eq h1 rfl).congr ?_
  filter_upwards [(isOpen_contains p.sheet).mem_nhds hp] with q hq
  exact (sheetChart S (s • p)).left_inv (x := s • q) (hq.permute s)

/-- A permutation of the branches in the charts at `p` and at its image. -/
theorem writtenInExtChartAt_smul (s : Perm (Fin m)) (p : MultiplePoint d D m) :
    writtenInExtChartAt (𝓡 (2 * (d - m))) (𝓡 (2 * (d - m))) p (s • ·)
      =ᶠ[𝓝 (extChartAt (𝓡 (2 * (d - m))) p p)]
        realCoordinates (d - m) ∘ Sheet.transition p.sheet (s • p).sheet ∘
          (realCoordinates (d - m)).symm := by
  have ht : (sheetChart p.sheet p).target ∈ 𝓝 (sheetChart p.sheet p p) :=
    (sheetChart p.sheet p).open_target.mem_nhds ((sheetChart p.sheet p).map_source p.contains_sheet)
  refine eventually_of_mem ht fun w hw => ?_
  have h1 := point_eq ((sheetChart p.sheet p).map_target hw) p
  rw [(sheetChart p.sheet p).right_inv hw] at h1
  show (s • p).sheet.coord ((s • p).sheet.chart ((sheetChart p.sheet p).symm w).point) = _
  rw [← h1]
  rfl

/-- A permutation of the branches in the charts is smooth at `p`, with complex linear derivative. -/
theorem contDiffAt_transition_smul (s : Perm (Fin m)) (p : MultiplePoint d D m) :
    ContDiffAt ℝ ∞ (realCoordinates (d - m) ∘ Sheet.transition p.sheet (s • p).sheet ∘
        (realCoordinates (d - m)).symm) (extChartAt (𝓡 (2 * (d - m))) p p) ∧
      ∀ v, fderiv ℝ (realCoordinates (d - m) ∘ Sheet.transition p.sheet (s • p).sheet ∘
          (realCoordinates (d - m)).symm) (extChartAt (𝓡 (2 * (d - m))) p p)
            (complexStructure (d - m) v) =
        complexStructure (d - m) (fderiv ℝ (realCoordinates (d - m) ∘
          Sheet.transition p.sheet (s • p).sheet ∘ (realCoordinates (d - m)).symm)
            (extChartAt (𝓡 (2 * (d - m))) p p) v) := by
  have hp := p.contains_sheet
  refine contDiffAt_realCoordinates ((p.sheet.chart.isOpen_inter_preimage_symm
    (s • p).sheet.chart.open_source).preimage (extendCoord p.sheet.column).continuous)
      Sheet.differentiableOn_transition ?_
  have h1 : extendCoord p.sheet.column ((realCoordinates (d - m)).symm
      (extChartAt (𝓡 (2 * (d - m))) p p)) = p.sheet.chart p.point :=
    p.sheet.extend_coord hp.apply_column
  rw [mem_preimage, h1]
  refine ⟨p.sheet.chart.map_source hp.mem_source, ?_⟩
  rw [mem_preimage, p.sheet.chart.left_inv hp.mem_source]
  exact (s • p).contains_sheet.mem_source

/-- **A permutation of the branches is a smooth map.** -/
theorem contMDiff_smul (s : Perm (Fin m)) : ContMDiff (𝓡 (2 * (d - m))) (𝓡 (2 * (d - m))) ∞
    fun p : MultiplePoint d D m => s • p := fun p =>
  contMDiffAt_iff.2 ⟨(continuous_const_smul s).continuousAt,
    ((contDiffAt_transition_smul s p).1.congr_of_eventuallyEq
      (writtenInExtChartAt_smul s p)).contDiffWithinAt⟩

/-- **The derivatives of a permutation of the branches are complex linear.** -/
theorem mfderiv_smul_complexStructure (s : Perm (Fin m)) (p : MultiplePoint d D m)
    (v : EuclideanSpace ℝ (Fin (2 * (d - m)))) :
    mfderiv (𝓡 (2 * (d - m))) (𝓡 (2 * (d - m))) (fun p : MultiplePoint d D m => s • p) p
        (complexStructure (d - m) v) =
      (complexStructure (d - m) (mfderiv (𝓡 (2 * (d - m))) (𝓡 (2 * (d - m)))
        (fun p : MultiplePoint d D m => s • p) p v) : EuclideanSpace ℝ (Fin (2 * (d - m)))) := by
  rw [((contMDiff_smul s).mdifferentiable (by simp) p).mfderiv, ModelWithCorners.range_eq_univ,
    fderivWithin_univ, (writtenInExtChartAt_smul s p).fderiv_eq]
  exact (contDiffAt_transition_smul s p).2 v

end MultiplePoint

end FurtherNotions.DeligneWeight
