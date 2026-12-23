import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CornerRound
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCornersPaths

/-!
# The corner of the round disc as a corner of a tilted disc

The corner of the round disc is the corner of the tilted disc in the plane of the second and third
coordinate vectors, with tilt the first coordinate vector and middle interval from minus one half
to minus one quarter.  Planes, tilts and middle intervals are joined by paths, so every corner of
a tilted disc and a cut gives restrictions homotopic to those along the cap.

## Main definitions

* `CobordismProgram.Oriented.roundPlane`: the two vectors of the plane.
* `CobordismProgram.Oriented.roundData`: the data of the corner of the round disc.

## Main results

* `CobordismProgram.Oriented.lt_four_of_mem_span`: the configurations at time one lie in the disc.
* `CobordismProgram.Oriented.param_roundPatches_one`: their points are those of that disc.
* `CobordismProgram.Oriented.cornerAt_roundData`: the corner of the data is that of the round disc.
* `CobordismProgram.Oriented.isHomotopic_precomp_cornerAt_cornerCap`: the corners of tilted discs
  and cuts are in the component of the cap.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Canon Canon.Bordism
open HigherCat hiding cellIndex
open CobordismLow
open CobordismLow.Local (Index pairIndex pairCorner part)
open CobordismLow.Slices (Directions straight index_hom_ext)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Sites (dotForm dotForm_apply faceGrid cornerCap)
open CobordismLow.DimensionTwo.Generation (minimumSub)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Oriented

/-- The plane of the round corner: the second and third coordinate vectors. -/
def roundPlane : StableTuple 2 := fun j r ↦ if r = j.val + 1 then 1 else 0

/-- The plane of the round corner uses three coordinates. -/
theorem roundPlane_apply_of_le (j : Fin 2) (r : ℕ) (h : 3 ≤ r) : roundPlane j r = 0 :=
  if_neg (by omega)

/-- The vectors of the plane of the round corner are independent. -/
theorem linearIndependent_roundPlane : LinearIndependent ℝ roundPlane := by
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simpa [roundPlane, Fin.sum_univ_two] using congrFun hg 1
  · simpa [roundPlane, Fin.sum_univ_two] using congrFun hg 2

variable {d : Index 2} {z : Index.mk 1 pairIndex ⟶ d}

/-- At time one the configurations over the corner lie in the disc of radius two. -/
theorem lt_four_of_mem_span (hz : Local.face z ∈ pairCorner) {w : Fin 2 → ℝ}
    (hw : Sites.foldTimes 1 roundProfile (w, (1 : I)) ∈
      (Sites.faceGrid roundGrid z).span (1 : I)) : w 0 ^ 2 + w 1 ^ 2 < 4 := by
  obtain ⟨-, h₁, -⟩ := vertices_of_mem_pairCorner hz
  rw [foldTimes_roundProfile_one] at hw
  have h : w 0 ^ 2 + w 1 ^ 2 < roundHi 1 1 (Local.vertexMap z 1 (Fin.last _)) := (hw 1).2
  obtain ⟨-, -, -, e⟩ := roundGrid_one
  rcases h₁ (Fin.last _) with e' | e' <;> rw [e', e] at h <;> norm_num at h <;> linarith

/-- At time one the parameters are those of the tilted disc in the plane of the round corner. -/
theorem param_roundPatches_one (γ : C(I, Directions)) (i : Fin (roundPatches z γ).num)
    (w : Fin 2 → ℝ) :
    (roundPatches z γ).param i (w, (1 : I)) =
      ((fun r : Fin 3 ↦ w 0 * roundPlane 0 r + w 1 * roundPlane 1 r),
        ![Sites.dotForm ![1, 0] w, Sites.dotForm w w]) := by
  show (spreadPoint (w, (1 : I)), Sites.foldTimes 1 roundProfile (w, (1 : I))) = _
  rw [spreadPoint_one, foldTimes_roundProfile_one]
  refine Prod.ext (funext fun r ↦ ?_) ?_
  · fin_cases r <;> simp [roundPlane]
    rfl
  · simp [Sites.dotForm_apply]
    ring

/-- The data of the corner of the round disc. -/
def roundData : CornerData Unit where
  plane := ContinuousMap.const _ roundPlane
  tilt := ContinuousMap.const _ ![1, 0]
  low := ContinuousMap.const _ (-1 / 2)
  high := ContinuousMap.const _ (-1 / 4)
  coords := 3
  indep _ := linearIndependent_roundPlane
  eq_zero _ := roundPlane_apply_of_le
  tilt_le _ := by norm_num
  low_lt_high _ := by norm_num
  low_sq_le _ := by norm_num
  high_sq_le _ := by norm_num

/-- **The corner of these data is the corner of the round disc.** -/
theorem cornerAt_roundData : roundData.cornerAt () = roundCorner := by
  refine (cancel_mono minimumSub.ι).1 (NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ ?_))
  refine Eq.trans ?_ (roundCorner_app (d := d) y).symm
  refine (CornerData.cornerAt_app roundData () y).trans ?_
  set D := roundData.comap (ContinuousMap.const (Canon.TopologicalSimplex l.unop.len) ())
  set z : Index.mk 1 pairIndex ⟶ d := y.1
  obtain ⟨hl₀, hh₀, hl₁, hh₁⟩ := roundGrid_one
  have hI : (faceGrid D.grid z).grid (ContinuousMap.id _) =
      (faceGrid roundGrid z).grid (ContinuousMap.const _ 1) := funext fun r ↦ by
    refine IntervalFamily.ext (funext fun j ↦ funext fun q ↦ ?_) (funext fun j ↦ funext fun q ↦ ?_)
    · show D.gridLo q r (Local.vertexMap z r j) = roundLo 1 r (Local.vertexMap z r j)
      fin_cases r
      exacts [(congrFun hl₀ _).symm, (congrFun hl₁ _).symm]
    · show D.gridHi q r (Local.vertexMap z r j) = roundHi 1 r (Local.vertexMap z r j)
      fin_cases r
      exacts [(congrFun hh₀ _).symm, (congrFun hh₁ _).symm]
  have hspan : ∀ q, (faceGrid D.grid z).span q = (faceGrid roundGrid z).span (1 : I) :=
    fun q ↦ Set.ext fun t ↦ by
      have h := (faceGrid D.grid z).mem_box_grid (ContinuousMap.id _) (q := (t, q))
      rw [hI] at h
      exact h.symm.trans ((faceGrid roundGrid z).mem_box_grid _)
  refine (D.isPlaced_patches y.2).labelled_congr_point _ _ (isPlaced_round _ y.2) _ _
    (Equiv.refl _) (fun _ ↦ rfl) (fun i w q ↦ ?_) hI (fun i w q _ ↦ ?_) (fun i w q _ ↦ ?_)
    fun i w q _ ↦ ?_
  · have e : (![dotForm ![1, 0] w, dotForm w w] : Fin 2 → ℝ) =
        Sites.foldTimes 1 roundProfile (w, (1 : I)) := by
      rw [foldTimes_roundProfile_one]
      simp [dotForm_apply, sq]
    show Sites.foldTimes 1 roundProfile (w, (1 : I)) ∈ (faceGrid roundGrid z).span (1 : I) ↔
      dotForm w w < 4 ∧ ![dotForm ![1, 0] w, dotForm w w] ∈ (faceGrid D.grid z).span q
    rw [e, hspan]
    refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
    simpa [dotForm_apply, sq] using lt_four_of_mem_span y.2 h
  · refine congrArg (inclLinear 2 3) ((param_roundPatches_one _ i w).trans (Prod.ext ?_ rfl))
    funext r
    simp [capCoords, D, roundData]
  · exact funext (roundFrame_one _ rfl w)
  · exact roundLabel_one _ w

/-- **Every corner of a tilted disc and a cut is in the component of the cap.** -/
theorem isHomotopic_precomp_cornerAt_cornerCap {P : Type} [TopologicalSpace P] (D : CornerData P)
    (p : P) (s : Slices.directionSimplices _⦋0⦌) (G : Local.Diagram 2) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (D.cornerAt p) G)
      (Canon.mapSpace.precomp (cornerCap s) G) := by
  have h := D.isHomotopic_precomp_cornerAt p roundData () (𝟙 _) G
  rw [cornerAt_roundData] at h
  exact h.trans (isHomotopic_precomp_cornerCap_round s (𝟙 _) G).symm

end CobordismProgram.Oriented

end
