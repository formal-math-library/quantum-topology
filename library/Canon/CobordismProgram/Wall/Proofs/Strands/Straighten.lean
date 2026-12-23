import Canon.CobordismProgram.Wall.Proofs.Strands.Rising
import Canon.CobordismProgram.Wall.Proofs.Strands.Stages

/-!
# The ends of the stages of straightening strands

At the start the stages give back the family of strands; at the end they are the standard strands
of its slice at the middle, labelled by labels and classes.  The stages commute with changes of
parameters.

## Main results

* `CobordismProgram.Strands.family_stageCurves_zero`, `family_stageCurves_one`: the two ends.
* `CobordismProgram.Strands.stageCurves_reindex`: changes of parameters.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism
open CobordismGeneral.DimensionZero (pos)

noncomputable section

namespace CobordismProgram.Strands

variable {m : ℕ} {k : Fin 1 → ℕ} {a b : SimplexCategory}

/-- Before the first stage points are unchanged. -/
theorem stagePoint_zero (y : ℝ) (x : ℕ → ℝ) : stagePoint 0 0 y x = x := by
  funext j
  cases j <;> simp [stagePoint]

/-- After the last stage points are moved up by one. -/
theorem stagePoint_one (y : ℝ) (x : ℕ → ℝ) : stagePoint 1 1 y x = consCoord y x := by
  funext j
  cases j <;> simp [stagePoint]

section Ends

variable {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a} (hσ : IsStrandFamily σ)
  (w : C(TopologicalSimplex a.len, unitInterval))

/-- At the start nothing changes. -/
theorem family_stageCurves_zero (hw : ∀ s, (w s : ℝ) = 0) :
    (stageCurves hσ w).family = σ := by
  refine Eq.trans ?_ (family_sheetCurves hσ.increasing)
  refine Curves.family_congr ?_ id Function.surjective_id (fun _ ↦ rfl)
    (fun f q _ ↦ ?_) fun f q _ ↦ ?_
  · funext i
    ext t s <;>
      simp [stageCurves, sheetCurves, stageGrid, mixGrid, IntervalFamily.combine,
        ramp_zero 2 (hw _)]
  · change onPlane f.1 q = stagePoint (ramp 0 w q.2) (ramp 1 w q.2) _
      (onPlane f.1 (stageTime σ w q, q.2))
    rw [stageTime, shrinkTime_zero _ _ (ramp_zero 2 (hw _)), ramp_zero 0 (hw _),
      ramp_zero 1 (hw _), stagePoint_zero]
  · change sheetScale f q = (1 - (ramp 2 w q.2 : ℝ)) * sheetScale f (stageTime σ w q, q.2) +
      ramp 2 w q.2
    rw [stageTime, shrinkTime_zero _ _ (ramp_zero 2 (hw _)), ramp_zero 2 (hw _)]
    simp

/-- The first coordinate and the others at the end. -/
theorem map_stageCurves_one (hw : ∀ s, (w s : ℝ) = 1) (f : Sheet σ)
    (q : ℝ × TopologicalSimplex a.len) :
    (stageCurves hσ w).map f q = consCoord (q.1 - stdGap (sheetClass σ f.1).val)
      (onPlane f.1 (centre σ.family.intervals q.2, q.2)) := by
  change stagePoint _ _ (q.1 - stageGap w f q.2) (onPlane f.1 (stageTime σ w q, q.2)) = _
  rw [stageTime, shrinkTime_one _ _ (ramp_one le_rfl (hw _)), ramp_one (by omega) (hw _),
    ramp_one (by omega) (hw _), stagePoint_one, stageGap, ramp_one le_rfl (hw _)]
  simp

/-- The frame at the end. -/
theorem frame_stageCurves_one (hw : ∀ s, (w s : ℝ) = 1)
    (p : (stageCurves hσ w).bordism.total) :
    (stageCurves hσ w).frame p = (consCoord 1 0, fun _ ↦ 1) := by
  refine ((stageCurves hσ w).frame_eq ((stageCurves hσ w).map_index p)).trans ?_
  set f := (stageCurves hσ w).index p
  have hscale : (stageCurves hσ w).scale f (p.1.1.2 0, p.1.2) = 1 := by
    simp [stageCurves, ramp_one le_rfl (hw _)]
  rw [hscale, one_smul]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  cases j <;> simp [liftVelocity, velocity, map_stageCurves_one hσ w hw f]

/-- **At the end: standard strands of the middle slice of the strands labelled by classes.** -/
theorem family_stageCurves_one (k₀ : Fin 0 → ℕ) (hw : ∀ s, (w s : ℝ) = 1) :
    (stageCurves hσ w).family =
      (stdStrands k (middleSlice (classCurves hσ).isIncreasing_family k₀)).family := by
  have hgrid : stageGrid σ w = stdGrid k a.len := by
    funext i
    ext t s <;> simp [stageGrid, mixGrid, IntervalFamily.combine, ramp_one le_rfl (hw _)]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hgrid
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ funext fun _ ↦ ?_
  · refine Iff.trans ?_ (mem_part_stdStrands_iff k _).symm
    have hspan : ∀ q : ℝ × TopologicalSimplex a.len,
        q ∈ span (stageCurves hσ w).grid ↔ q ∈ span (stdGrid k a.len) := fun q ↦ by
      change q ∈ span (stageGrid σ w) ↔ _
      rw [hgrid]
    constructor
    · intro hp
      obtain ⟨hq, f, hf, e⟩ := (stageCurves hσ w).mem_part_iff.1 hp
      refine ⟨(hspan _).1 hq, sheetClass σ f.1, _, ?_,
        (map_stageCurves_one hσ w hw f (p.1.2 0, p.2)).symm.trans e⟩
      refine (mem_part_middleSlice_iff (classCurves hσ).isIncreasing_family).2 ?_
      exact (classCurves hσ).mem_part_iff.2 ⟨centre_mem_span _ p.2, f,
        congrArg (fun β ↦ finProdFinEquiv (β, sheetClass σ f.1)) hf, rfl⟩
    · rintro ⟨hq, c, e, hp, he⟩
      obtain ⟨-, f, hf, hfe⟩ := (classCurves hσ).mem_part_iff.1
        ((mem_part_middleSlice_iff (classCurves hσ).isIncreasing_family).1 hp)
      obtain ⟨hβ, hc⟩ := Prod.mk.inj (finProdFinEquiv.injective hf)
      refine (stageCurves hσ w).mem_part_iff.2 ⟨(hspan _).2 hq, f, hβ, ?_⟩
      have hfe' : onPlane f.1 (centre σ.family.intervals p.2, p.2) = e := hfe
      refine (map_stageCurves_one hσ w hw f (p.1.2 0, p.2)).trans ?_
      rw [hfe', hc]
      exact he
  · exact (frame_stageCurves_one hσ w hw ⟨p, hp⟩).trans (frame_stdStrands k _ ⟨p, hp'⟩).symm

end Ends

/-- **The stages commute with changes of parameters.** -/
theorem stageCurves_reindex {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k b}
    (hσ : IsStrandFamily σ) (w : C(TopologicalSimplex b.len, unitInterval)) (h : a ⟶ b)
    (hσ' : IsStrandFamily (σ.reindex some (fun _ ↦ OrderHom.id) h)) :
    (stageCurves hσ w).family.reindex some (fun _ ↦ OrderHom.id) h =
      (stageCurves hσ' (w.comp (TopologicalSimplex.map h))).family := by
  rw [Curves.reindex_family]
  refine Curves.family_congr rfl (pullSheet σ some (fun _ ↦ OrderHom.id) h)
    (surjective_pullSheet some _ h hσ.increasing) (fun x ↦ sheetLabel_pullSheet σ some _ h x)
    (fun x q hq ↦ ?_) fun x q hq ↦ ?_
  · have hq₁ : (stageTime (σ.reindex some (fun _ ↦ OrderHom.id) h)
        (w.comp (TopologicalSimplex.map h)) q, q.2) ∈
        span (σ.family.intervals.reindex (fun _ ↦ OrderHom.id) h) :=
      mapsTo_shrinkTime _ _ _ hq
    have hX := onPlane_pullSheet σ some (fun _ ↦ OrderHom.id) h x hq₁
    have hgap : stageGap (w.comp (TopologicalSimplex.map h))
        (pullSheet σ some (fun _ ↦ OrderHom.id) h x) q.2 =
        stageGap w x.1.1 (TopologicalSimplex.map h q.2) := by
      exact congrArg₂ (fun r c : ℝ ↦ (1 - (ramp 2 w (TopologicalSimplex.map h q.2) : ℝ)) * r +
        (ramp 2 w (TopologicalSimplex.map h q.2) : ℝ) * c) (gapTime_pullSheet hσ hσ' x q.2)
        (congrArg (fun c : Fin (k 0 + 2) ↦ stdGap c.val) (sheetClass_pullSheet_id hσ hσ' x))
    change stagePoint _ _ (q.1 - stageGap (w.comp (TopologicalSimplex.map h)) _ q.2) _ =
      stagePoint _ _ (q.1 - stageGap w x.1.1 (TopologicalSimplex.map h q.2)) _
    rw [hgap, hX]
    rfl
  · have hq₁ := mapsTo_shrinkTime (σ.family.intervals.reindex (fun _ ↦ OrderHom.id) h)
      (stdGrid k a.len) (ramp 2 (w.comp (TopologicalSimplex.map h))) hq
    have hq₂ := Curves.mapsTo_span_reindex (fun _ ↦ OrderHom.id) h (I := σ.family.intervals) hq₁
    refine congrArg (fun c : ℝ ↦ (1 - (ramp 2 w (TopologicalSimplex.map h q.2) : ℝ)) * c +
      ramp 2 w (TopologicalSimplex.map h q.2)) ?_
    refine (sheetScale_of_mem (pullSheet σ some _ h x) hq₁).trans
      (Eq.trans ?_ (sheetScale_of_mem x.1.1 hq₂).symm)
    refine congrArg (fun p ↦ (frameVec σ p).2 0)
      (a₁ := CobordismLow.Opens.basePoint σ some _ h _)
      (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
    exact onPlane_pullSheet σ some _ h x hq₁

end CobordismProgram.Strands
