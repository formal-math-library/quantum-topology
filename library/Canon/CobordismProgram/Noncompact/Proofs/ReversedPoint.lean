import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Comparison
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.EndArcs
import Canon.CobordismLow.Structured.Proofs.Continuous.Model
import Canon.CobordismProgram.Noncompact.Proofs.Reversal

/-!
# The reflected point

The reflection of the positively framed point, with the last vector negated back, is the point
moved down by one in the last time.  Moving it up again is a path in the space of objects.

## Main results

* `CobordismProgram.Noncompact.π₀_mk_frameFlip_framesPoint`: the two lie in one component.
* `CobordismProgram.Noncompact.mem_upperSub_of_eq_zero`: objects and 1-morphisms meet their cuts.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat HigherBord CobordismLow
open CobordismGeneral.Values (reflectTimes timeSign_of_ne reverseFamily)
open CobordismLow.DimensionTwo.Framed (framesPoint)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismProgram.Noncompact

/-- Over a single interval of the last direction the upper cuts are met. -/
theorem mem_upperSub_of_eq_zero {D : FieldType 2} {d : Local.Index 2}
    (hd : (d.2.unop 1).len = 0) {L : SimplexCategoryᵒᵖ} (σ : ((fieldBord D).obj d).obj L) :
    (upperSub D).Mem σ := by
  intro β s lo hi _ x hx
  refine ⟨x, mem_connectedComponentIn hx, ?_⟩
  have h : hi 1 = lo 1 := Fin.ext (by
    have h₁ := (hi 1).isLt
    have h₂ := (lo 1).isLt
    change _ < (d.2.unop 1).len + 1 at h₁ h₂
    omega)
  exact h ▸ (hx.2 1).1.le

/-- The member of the positively framed point. -/
private abbrev pointMember : FieldMember (frameType 2 2) 1 (fun _ : Fin 2 ↦ 0) :=
  fieldMembers (a := ⦋0⦌)
    (framesPoint : StructuredFamily (fieldStructure (frameType 2 2)) 1 (fun _ ↦ 0) ⦋0⦌)
    (stdSimplex.vertex 0)

/-- The shift of the times: down by the first coordinate in the last time. -/
private def shiftDown : C(Canon.TopologicalSimplex 1, Fin 2 → ℝ) :=
  ⟨fun t i ↦ if i = 1 then -t.1 0 else 0, continuous_pi fun i ↦ by
    split_ifs
    · exact ((continuous_apply 0).comp continuous_subtype_val).neg
    · exact continuous_const⟩

/-- The reflected point with its two vectors. -/
private abbrev reflectedPoint :
    StructuredFamily (fieldStructure (frameType 2 2)) 1 (fun _ : Fin 2 ↦ 0) ⦋0⦌ :=
  (frameFlip.app (objectIndex 2)).app (op ⦋0⦌) framesPoint

/-- The points of the reflected point. -/
private theorem mem_total_reflectedPoint (e : Ambient 2) (v : Canon.TopologicalSimplex 0) :
    (e, v) ∈ reflectedPoint.family.total ↔
      e.1 = 0 ∧ e.2 0 ∈ Ioo (0 : ℝ) 1 ∧ e.2 1 ∈ Ioo (-1 : ℝ) 0 := by
  refine ((CobordismGeneral.Values.mem_total_reverseFamily 1).trans
    (Set.ext_iff.1 (BordismFamily.total_point (n := 2) (l := 0)) _)).trans ?_
  simp [cubeFamily, Fin.forall_fin_two, CobordismGeneral.Values.reversePoint,
    timeSign_of_ne, neg_lt, lt_neg, and_comm]

/-- The reflected point, as a member, is the point moved down by one. -/
private theorem fieldMembers_reflectedPoint (v : Canon.TopologicalSimplex 0) :
    fieldMembers reflectedPoint v =
      pointMember.affineTime 1 (fun i ↦ if i = 1 then -1 else 0) := by
  refine FieldMember.ext ?_ (funext fun e ↦ ?_)
  · refine FamilyMember.ext ?_ ?_ (funext fun β ↦ Set.ext fun e ↦ ?_)
    · funext i j
      show (CobordismGeneral.Values.reverseGrid 1 (unitGrid (fun _ : Fin 2 ↦ 0) 0) i).lo j v =
        (1 : ℝ) * 0 + if i = 1 then -1 else 0
      fin_cases i <;> simp [CobordismGeneral.Values.reverseGrid,
        CobordismGeneral.Values.reverseIntervals, unitGrid, Function.update]
    · funext i j
      show (CobordismGeneral.Values.reverseGrid 1 (unitGrid (fun _ : Fin 2 ↦ 0) 0) i).hi j v =
        (1 : ℝ) * 1 + if i = 1 then -1 else 0
      fin_cases i <;> simp [CobordismGeneral.Values.reverseGrid,
        CobordismGeneral.Values.reverseIntervals, unitGrid, Function.update]
    · show (CobordismGeneral.Values.reversePoint 1 (e, v) ∈ cubeFamily 2 0) ↔
        e ∈ affinePointTime 1 _ '' {e | (e, stdSimplex.vertex 0) ∈ cubeFamily 2 0}
      rw [Set.mem_image]
      constructor
      · intro h
        refine ⟨(e.1, e.2 - fun i ↦ if i = 1 then -1 else 0), ⟨h.1, fun i ↦ ?_⟩,
          Prod.ext rfl (funext fun i ↦ by simp [affinePointTime])⟩
        have := h.2 i
        fin_cases i <;>
          simp [CobordismGeneral.Values.reversePoint, timeSign_of_ne] at this ⊢ <;>
          exact ⟨by linarith [this.1, this.2], by linarith [this.1, this.2]⟩
      · rintro ⟨e₀, ⟨h0, h⟩, rfl⟩
        refine ⟨h0, fun i ↦ ?_⟩
        have := h i
        fin_cases i <;>
          simp [CobordismGeneral.Values.reversePoint, timeSign_of_ne, affinePointTime]
            at this ⊢ <;>
          exact ⟨by linarith [this.1, this.2], by linarith [this.1, this.2]⟩
  · have hback : affinePointTime (1 : Fin 2 → ℝ)⁻¹
        (-((fun i ↦ if i = 1 then (-1 : ℝ) else 0) / (1 : Fin 2 → ℝ))) e =
        (e.1, e.2 - fun i ↦ if i = 1 then -1 else 0) := by
      refine Prod.ext rfl (funext fun i ↦ ?_)
      simp [affinePointTime, sub_eq_add_neg]
    have hid : (timeScale (1 : Fin 2 → ℝ)).toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ Prod.ext rfl (funext fun i ↦ one_mul (x.2 i))
    show _ = ((pointMember).value _).map _
    rw [hback, hid, funext (frameType 2 2).map_id]
    set e' : Ambient 2 := (e.1, e.2 - fun i ↦ if i = 1 then -1 else 0) with he'def
    have key : (e', (stdSimplex.vertex 0 : Canon.TopologicalSimplex 0)) ∈
        (framesPoint : StructuredFamily (fieldStructure (frameType 2 2)) 1 (fun _ ↦ 0)
          ⦋0⦌).family.total ↔ (e, v) ∈ reflectedPoint.family.total := by
      refine ((Set.ext_iff.1 (BordismFamily.total_point (n := 2) (l := 0)) _)).trans
        (Iff.trans ?_ (mem_total_reflectedPoint e v).symm)
      simp [cubeFamily, Fin.forall_fin_two, he'def, and_assoc]
      intro _ _ _ _
      constructor <;> intro h <;> linarith
    by_cases he : (e, v) ∈ reflectedPoint.family.total
    · refine (fieldMembers_value reflectedPoint he).trans (Eq.trans (congrArg some ?_)
        (congrArg (Option.map fun x ↦ x) (fieldMembers_value _ (key.2 he))).symm)
      refine funext fun j ↦ ?_
      show CobordismGeneral.Values.timeSign (1 : Fin 2) j •
        reflectTimes 1 ((0, Pi.single j 1) : Ambient 2) = (0, Pi.single j 1)
      fin_cases j <;> ext i <;> simp [timeSign_of_ne] <;> fin_cases i <;> simp [timeSign_of_ne]
    · refine (dif_neg fun h ↦ he ((mem_fieldTuple reflectedPoint).1 h)).trans ?_
      refine (congrArg (Option.map fun x ↦ x) (?_ : pointMember.value e' = none)).symm
      exact dif_neg fun h ↦ he (key.1 ((mem_fieldTuple _).1 h))

/-- **The reflected point lies in the component of the point.** -/
theorem π₀_mk_frameFlip_framesPoint :
    SSet.π₀.mk ((frameFlip.app (objectIndex 2)).app (op ⦋0⦌) framesPoint) =
      SSet.π₀.mk (framesPoint : ((fieldBord (frameType 2 2)).obj (objectIndex 2)) _⦋0⦌) := by
  have hv : IsFieldMemberFamily fun t : Canon.TopologicalSimplex 1 ↦
      pointMember.affineTime 1 (shiftDown t) :=
    (((isFieldMemberFamily_fieldMembers (a := ⦋0⦌)
      (framesPoint : StructuredFamily (fieldStructure (frameType 2 2)) 1 (fun _ ↦ 0) ⦋0⦌))).comp
      (ContinuousMap.const (Canon.TopologicalSimplex 1) (stdSimplex.vertex 0))).affineTime
        (ContinuousMap.const _ 1) shiftDown fun _ _ ↦ one_pos
  obtain ⟨σ, hσ⟩ := exists_fieldMembers_eq (a := ⦋1⦌) hv
  have hend : ∀ (θ : ⦋0⦌ ⟶ ⦋1⦌) (v : Canon.TopologicalSimplex 0),
      fieldMembers (σ.reindex some (fun _ ↦ OrderHom.id) θ) v =
        pointMember.affineTime 1 (shiftDown (Canon.TopologicalSimplex.map θ v)) := fun θ v ↦ by
    rw [fieldMembers_reindex, hσ]
    rfl
  refine SSet.π₀.sound (SSet.Edge.mk
    (σ : ((fieldBord (frameType 2 2)).obj (objectIndex 2)) _⦋1⦌) ?_ ?_)
  · refine fieldMembers_injective (funext fun v ↦ (hend _ v).trans
      (Eq.trans ?_ (fieldMembers_reflectedPoint v).symm))
    refine congrArg (fun b ↦ pointMember.affineTime 1 b) (funext fun i ↦ ?_)
    have h : (Canon.TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 2)) v).1 0 = 1 := by
      rw [show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide]
      exact (congrArg (fun w : Canon.TopologicalSimplex 1 ↦ w.1 0)
        (Canon.TopologicalSimplex.map_const_apply 0 v)).trans
          (Pi.single_eq_same (M := fun _ ↦ ℝ) 0 1)
    show (if i = 1 then -(Canon.TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 2)) v).1 0
      else (0 : ℝ)) = _
    rw [h]
  · refine fieldMembers_injective (funext fun v ↦ (hend _ v).trans ?_)
    have h : (Canon.TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) v).1 0 = 0 := by
      rw [show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide]
      exact (congrArg (fun w : Canon.TopologicalSimplex 1 ↦ w.1 0)
        (Canon.TopologicalSimplex.map_const_apply 1 v)).trans
          (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (show (0 : Fin 2) ≠ 1 by decide) 1)
    refine (congrArg (fun b ↦ pointMember.affineTime 1 b)
      (show shiftDown (Canon.TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) v) = 0 from
        funext fun i ↦ ?_)).trans
      (pointMember.affineTime_one.trans (congrArg (fieldMembers (a := ⦋0⦌)
        (framesPoint : StructuredFamily (fieldStructure (frameType 2 2)) 1 (fun _ ↦ 0) ⦋0⦌))
        (Subsingleton.elim (α := Canon.TopologicalSimplex 0) _ v)))
    show (if i = 1 then -(Canon.TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) v).1 0
      else (0 : ℝ)) = 0
    rw [h, neg_zero, ite_self]

end CobordismProgram.Noncompact

end
