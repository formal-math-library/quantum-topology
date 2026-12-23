import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCornersDiscs
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCornersModel

/-!
# The square of the corner of a tilted disc

The square of the corner has the outer vertices in both times, so there the corner of a tilted
disc with an interval in the middle is the tilted disc itself, whatever the interval.

## Main results

* `CobordismProgram.Oriented.CornerData.map_boxIndexHom_discAtTop`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open HigherCat CobordismLow
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Local (Index part pairCorner)
open CobordismLow.Opens (value)
open CobordismLow.Sites (dotForm colour faceGrid)
open CobordismGeneral.Values (reflectTimes)

noncomputable section

namespace CobordismProgram.Oriented.CornerData

variable {P : Type} [TopologicalSpace P] (D : CornerData P) (p : P)

/-- **The square of the corner at a parameter is the tilted disc of its frame and tilt.** -/
theorem map_boxIndexHom_discAtTop {v : StableTuple 2} {c : Fin 2 → ℝ} {N : ℕ}
    (e : D.plane p = v) (e' : D.tilt p = c) (hu : LinearIndependent ℝ v)
    (hN : ∀ j r, N ≤ r → v j r = 0) (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) :
    (minimumSub.toDiagram.map boxIndexHom).app _
        (discAtTop (L := op ⦋0⦌) (u := ContinuousMap.const _ v) (c := ContinuousMap.const _ c)
          (fun _ ↦ hu) (fun _ ↦ hN) fun _ ↦ hc) =
      ((D.cornerAt p).app _).app _ ⟨boxFace, boxFace_mem⟩ := by
  subst e e'
  set D' := D.comap (ContinuousMap.const (Canon.TopologicalSimplex 0) p)
  set u : C(Canon.TopologicalSimplex 0, StableTuple 2) := ContinuousMap.const _ (D.plane p)
  set c : C(Canon.TopologicalSimplex 0, Fin 2 → ℝ) := ContinuousMap.const _ (D.tilt p)
  let σ := discAtTopFamily (L := op ⦋0⦌) (u := u) (c := c) (fun _ ↦ hu) (fun _ ↦ hN) fun _ ↦ hc
  set φ := (Bridge.toCanonGamma.map boxIndexHom.1).toFun
  set θ := fun i ↦ (boxIndexHom.2.unop i).toOrderHom
  have hid : ∀ z : Point 2 0, (z.1, Canon.TopologicalSimplex.map (𝟙 ⦋0⦌) z.2) = z := fun z ↦
    Prod.ext rfl (by simp [Canon.TopologicalSimplex.map_id])
  have hsome : (colour boxFace).isSome :=
    (Sites.isSome_colour_iff (d := Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1)) boxFace).2
      (Local.mem_labels.2 (Fin.succ_ne_zero (0 : Fin 1)))
  obtain ⟨β₀, hβ₀⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨i₀, -⟩ := (Sites.exists_get_toList_iff _ β₀).2 hβ₀
  have hI : σ.family.intervals.reindex θ (𝟙 ⦋0⦌) =
      (faceGrid D'.grid boxFace).grid (ContinuousMap.id _) := funext fun r ↦ by
    refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
    · refine ((intervals_discAtTop (L := op ⦋0⦌) (u := u) (c := c) (fun _ ↦ hu) (fun _ ↦ hN)
        (fun _ ↦ hc) r (θ r j) _).1).trans ?_
      show _ = D'.gridLo s r (Local.vertexMap boxFace r j)
      revert j
      revert r
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rfl
    · refine ((intervals_discAtTop (L := op ⦋0⦌) (u := u) (c := c) (fun _ ↦ hu) (fun _ ↦ hN)
        (fun _ ↦ hc) r (θ r j) _).2).trans ?_
      show _ = D'.gridHi s r (Local.vertexMap boxFace r j)
      revert j
      revert r
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rfl
  have hspan : ∀ (w : Fin 2 → ℝ) (s : Canon.TopologicalSimplex 0), w 0 ^ 2 + w 1 ^ 2 < 4 →
      (w, s) ∈ (D'.patches boxFace).dom i₀ := fun w s hw ↦ by
    rw [← dotForm_self] at hw
    have h := abs_lt.1 (abs_dotForm_lt_two hc hw)
    have hnn : 0 ≤ dotForm w w := by rw [dotForm_self]; positivity
    refine ⟨hw, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · show dotForm (D.tilt p) w ∈ Ioo (-4 : ℝ) 4
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · show dotForm w w ∈ Ioo (-4 : ℝ) 4
      exact ⟨by linarith, hw⟩
  refine Subtype.ext ((Opens.fieldBord_map_apply (D := labelType) boxIndexHom σ).trans
    (((D'.isPlaced_patches boxFace_mem).eq_labelled (tag := fun _ _ ↦ 0)
      (fun _ ↦ continuousOn_const) (ContinuousMap.id _) hI (fun β ↦ Set.ext fun z ↦ ?_)
      fun i w z hw he ↦ ?_).trans ?_))
  · refine Iff.trans ?_ ((D'.patches boxFace).mem_piece_iff (ContinuousMap.id _) _ z).symm
    show (timeParam z ∈ (σ.family.intervals.reindex θ (𝟙 ⦋0⦌)).box ∧ ∃ β', φ β' = some β ∧
      (z.1, Canon.TopologicalSimplex.map (𝟙 ⦋0⦌) z.2) ∈ σ.family.part β') ↔ _
    rw [hI, hid]
    constructor
    · rintro ⟨-, β', -, hp⟩
      obtain ⟨w, hw, he⟩ := (mem_total_discAtTop (L := op ⦋0⦌) (u := u) (c := c) (fun _ ↦ hu)
        (fun _ ↦ hN) (fun _ ↦ hc) z).1 (mem_iUnion.2 ⟨β', hp⟩)
      exact ⟨i₀, w, Subsingleton.elim (α := Fin 1) _ _, hspan w z.2 hw,
        (point_discPatches D'.eq_zero 0 (w, z.2)).trans he⟩
    · rintro ⟨i, w, -, ⟨hw, hw'⟩, he⟩
      obtain ⟨β', hβ'⟩ := mem_iUnion.1 ((mem_total_discAtTop (L := op ⦋0⦌) (u := u) (c := c)
        (fun _ ↦ hu) (fun _ ↦ hN) (fun _ ↦ hc) z).2
          ⟨w, (dotForm_self w).symm.trans_lt hw,
            (point_discPatches D'.eq_zero 0 (w, z.2)).symm.trans he⟩)
      refine ⟨?_, β', ?_, hβ'⟩
      · rw [timeParam, ← he]
        exact hw'
      · obtain rfl : β' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
  · have hb : (Opens.basePoint σ φ θ (𝟙 ⦋0⦌) z).1 = z.1 := hid z.1
    refine (value_discAtTop (L := op ⦋0⦌) (u := u) (c := c) (fun _ ↦ hu) (fun _ ↦ hN)
      (fun _ ↦ hc) (Opens.basePoint σ φ θ (𝟙 ⦋0⦌) z) (w := w)
      ((dotForm_self w).symm.trans_lt hw.1) ?_).trans ?_
    · rw [hb]
      exact (point_discPatches D'.eq_zero 0 (w, z.1.2)).symm.trans he
    · rw [hb]
      exact Prod.ext
        (funext fun j ↦ (inclLinear_deriv_discPatches D'.eq_zero 0 (w, z.1.2) j).symm) rfl

  · exact (D.cornerAt_app p (d := Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1)) (l := op ⦋0⦌)
      ⟨boxFace, boxFace_mem⟩).symm

end CobordismProgram.Oriented.CornerData

end
