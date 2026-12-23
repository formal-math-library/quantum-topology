import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.CornerPath
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscFamily

/-!
# The standard disc is a minimum of the square

The last time of the standard disc has one critical point, a minimum between the intervals.  The
standard disc is thus a point of the space of families with a minimum on a square.

## Main results

* `FusionFieldTheory.RotationSphere.isExtremumAt_discVertex`: the standard disc is a minimum.
* `FusionFieldTheory.RotationSphere.discExtremum`: the standard disc among the minima of the square.
-/

open CategoryTheory Simplicial Opposite Set Function Canon.Bordism CobordismLow HigherCat
open CobordismLow.Local (unitIndex Index)
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- The slots of a square: each interval is its own slot. -/
abbrev squareSlots : ∀ r : Fin 2, Fin ((unitIndex r).len + 1) →o Fin 2 := fun _ ↦ OrderHom.id

/-- The two slots of a square are its two intervals. -/
theorem squareSlots_ends (r : Fin 2) :
    squareSlots r 0 = 0 ∧ squareSlots r (Fin.last _) = 1 :=
  ⟨rfl, rfl⟩

/-- The standard disc as a square. -/
def discVertex : ((fieldBord labelType).obj (Index.mk 1 unitIndex)) _⦋0⦌ :=
  discFamily (a := ⦋0⦌) (.const _ standardDisc)

/-- The point of the plane at the centre of the standard disc. -/
theorem standardDisc_zero :
    discPatches.param (0 : Fin 1) (0, standardDisc) = (0, ![0, -2]) :=
  Prod.ext (by simp [discPosition, shrink])
    (funext (Fin.forall_fin_two.2 ⟨by simp [discTimes, shrink], by simp [discTimes]⟩))

/-- **The standard disc is a minimum of the square.** -/
theorem isExtremumAt_discVertex :
    Sites.IsExtremumAt 1 univ (0 : Fin 1) squareSlots
      (discFamily (a := ⦋0⦌) (.const _ standardDisc)) := by
  let g : C(Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len, Discs) := .const _ standardDisc
  let F : (Fin 2 → ℝ) × Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len → ℝ :=
    fun q ↦ -2 + Sites.dotForm q.1 q.1
  have hφ := isPlaced_discPatches.isPatchOf_labelled continuousOn_discTag g (0 : Fin 1)
    fun j ↦ Subsingleton.elim (α := Fin 1) _ _
  have hF : IsSmoothAlongFibres F univ :=
    (IsSmoothAlongFibres.of_contDiff
      (contDiff_const.add ((Sites.dotForm.contDiff).clm_apply contDiff_id))).mono fun _ _ ↦ trivial
  have ht : ∀ q : (Fin 2 → ℝ) × Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len,
      (q.1, g q.2) ∈ discPatches.dom (0 : Fin 1) →
      (discPatches.param (0 : Fin 1) (q.1, g q.2)).2 1 = F q := fun q _ ↦ by
    simp [discTimes, F, Sites.dotForm_apply]
    ring
  have hform : Sites.IsExtremumForm 1 (discFamily g).family.total univ :=
    ⟨4, _, _, F, hφ, hF, fun q v hv ↦ by
      show 0 < (1 : ℝ) * fderiv ℝ (fderiv ℝ fun w ↦ -2 + Sites.dotForm w w) q.1 v v
      rw [Sites.QuadraticData.fderiv_fderiv_form, add_apply, add_apply,
        ContinuousLinearMap.flip_apply, one_mul]
      exact add_pos (Sites.dotForm_self_pos hv) (Sites.dotForm_self_pos hv), ht⟩
  have h0 : ∀ s, ((0 : Fin 2 → ℝ), g s) ∈ discPatches.dom (0 : Fin 1) := fun s ↦ by
    show (0 : Fin 2 → ℝ) ⬝ᵥ 0 < (3 : ℝ)
    norm_num
  have hcentre : ∀ s, Sites.IsCentre (discFamily g) (inclLinear 2 4 (0, ![0, -2])) s := fun s ↦ by
    have hd : fibreDeriv F ((0 : Fin 2 → ℝ), s) = 0 := by
      show fderiv ℝ (fun w ↦ -2 + Sites.dotForm w w) 0 = 0
      rw [(Sites.QuadraticData.hasFDerivAt_form _ _ _).fderiv]
      simp
    have := (Sites.isCentre_iff (q := ((0 : Fin 2 → ℝ), s)) hφ hF ht (h0 s)).2 hd
    rwa [show g s = standardDisc from rfl, standardDisc_zero] at this
  have hσ : Sites.IsExtremum (discFamily g) 1 := ⟨hform, fun s ↦ ⟨_, hcentre s⟩⟩
  refine ⟨hσ, fun p c _ _ ↦ mem_univ _, fun s ↦ ?_, fun s r ↦ ?_⟩
  · change (Sites.centre (discFamily g) s, s) ∈ _
    rw [← hσ.eq_centre (hcentre s)]
    exact (discPatches.mem_piece_iff g (fun i ↦ discPatches.label i = 0) _).2
      ⟨(0 : Fin 1), 0, rfl, h0 s, by
        rw [show g _ = standardDisc from rfl, Patches.point, standardDisc_zero]⟩
  · change Sites.slot (discGrid.grid g r) ((Sites.centre (discFamily g) s).2 r) s = _
    rw [← hσ.eq_centre (hcentre s)]
    show Sites.slot (discGrid.grid g r) ((![0, -2] : Fin 2 → ℝ) r) s = squareSlots r
    refine OrderHom.ext _ _ (funext fun j ↦ ?_)
    change Sites.slot (discGrid.grid g r) _ s j = j
    change Fin 2 at j
    fin_cases j <;> fin_cases r <;>
      simp [Sites.slot_eq_zero_iff, Sites.slot_eq_one_iff, discGrid] <;> norm_num

/-- The standard disc is a minimum of the square. -/
theorem discVertex_mem :
    discVertex ∈ (Sites.extremumPart 1 univ (Index.mk 1 unitIndex) (0 : Fin 1) squareSlots).obj
      (op ⦋0⦌) :=
  isExtremumAt_discVertex

/-- The standard disc, among the minima of the square. -/
def discExtremum :
    (Sites.extremumPart 1 univ (Index.mk 1 unitIndex) (0 : Fin 1) squareSlots : SSet.{0}) _⦋0⦌ :=
  ⟨discVertex, discVertex_mem⟩

end FusionFieldTheory.RotationSphere
