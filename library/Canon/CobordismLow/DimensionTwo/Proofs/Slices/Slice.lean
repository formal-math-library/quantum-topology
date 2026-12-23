import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Level
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Setting
import Canon.Other.Proofs.HigherCategory.Bordism.Framed

/-!
# Slices of framed surfaces without critical points

A framed family of surfaces without critical points of the last time is cut at the middle of the
span of the last intervals in a framed family of curves.  The curve is framed by the combination
of the two vectors which keeps the level, and coloured by the last times of the two vectors.

## Main definitions

* `CobordismLow.Slices.sliceVector`: the framing and the colour of the curve at a point.
* `CobordismLow.Slices.slice`: the coloured framed family of curves.

## Main results

* `CobordismLow.Slices.slice_reindex`: slices commute with maps of parameters.
-/

open CategoryTheory Set Canon Canon.Bordism

namespace CobordismLow.Slices

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}

/-- The vector tangent to a level of the last time made from two vectors, without that time. -/
def sliceVector (w : Fin 2 → Ambient 2) : Ambient 1 :=
  ((w 1).2 1 • (w 0).1 - (w 0).2 1 • (w 1).1,
    fun _ ↦ (w 1).2 1 * (w 0).2 0 - (w 0).2 1 * (w 1).2 0)

/-- The slice vector is the combination of the two vectors which keeps the level. -/
theorem levelVector_sliceVector (w : Fin 2 → Ambient 2) :
    levelVector (sliceVector w) = (w 1).2 1 • w 0 - (w 0).2 1 • w 1 := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  show Fin.snoc (α := fun _ ↦ ℝ) (sliceVector w).2 0 j = _
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · show Fin.snoc (α := fun _ ↦ ℝ) (sliceVector w).2 0 (Fin.last 1) =
      (w 1).2 1 * (w 0).2 1 - (w 0).2 1 * (w 1).2 1
    rw [Fin.snoc_last, mul_comm, sub_self]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [sliceVector]

/-- The slice vector depends continuously on the two vectors. -/
theorem continuous_sliceVector : Continuous sliceVector := by
  unfold sliceVector
  refine Continuous.prodMk ?_ (continuous_pi fun _ ↦ ?_) <;> fun_prop

section Cut

variable {σ : BordismFamily 2 m k a.len}

/-- A point of the cut as a point of the family on the middle level. -/
noncomputable def levelBase (h : IsRegular σ) (p : (sliceFamily σ h).total) : σ.total :=
  ⟨levelPoint (middle σ.intervals) p.1, (mem_total_sliceFamily σ).1 p.2⟩

/-- The point of the family under a point of the cut depends continuously on it. -/
theorem continuous_levelBase (h : IsRegular σ) : Continuous (levelBase h) :=
  ((continuous_levelPoint (continuous_middle σ.intervals)).comp continuous_subtype_val).subtype_mk
    _

/-- The last times of the vectors of a framing at a regular point do not both vanish. -/
theorem lastTimes_ne_zero (h : IsRegular σ) (φ : Framing σ.total) (q : σ.total) :
    (fun i ↦ (φ.vec q i).2 1) ≠ 0 := fun h0 ↦ by
  obtain ⟨e, he, hew⟩ := h q.1 q.2 fun _ ↦ 1
  rw [← φ.span_eq q] at he
  let T : Ambient 2 →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp (LinearMap.snd ℝ (ℕ → ℝ) _)
  have : Submodule.span ℝ (range (φ.vec q)) ≤ LinearMap.ker T :=
    Submodule.span_le.2 (range_subset_iff.2 fun i ↦ congrFun h0 i)
  have h1 : e.2 1 = 1 := hew 1 le_rfl
  have h2 : e.2 1 = 0 := this he
  linarith

/-- The slice of a framing: the curves are framed by the combination which keeps the level and
coloured by the last times of the two vectors. -/
noncomputable def sliceField (h : IsRegular σ) (φ : Framing σ.total) :
    TangentField (colouredFrameType Directions) (sliceFamily σ h).total where
  value p := (fun _ ↦ sliceVector (φ.vec (levelBase h p)),
    ⟨fun i ↦ (φ.vec (levelBase h p) i).2 1, lastTimes_ne_zero h φ _⟩)
  continuous_value := by
    have hv := φ.continuous_vec.comp (continuous_levelBase h)
    refine Continuous.prodMk (continuous_pi fun _ ↦ continuous_sliceVector.comp hv)
      ((continuous_pi fun i ↦ ?_).subtype_mk _)
    exact (continuous_apply (1 : Fin 2)).comp
      (continuous_snd.comp ((continuous_apply i).comp hv))
  isAdmissible p := by
    set q := levelBase h p
    refine ⟨⟨linearIndependent_unique_iff.2 fun h0 ↦ lastTimes_ne_zero h φ q ?_, fun i ↦ ?_⟩,
      trivial⟩
    · have hl : (φ.vec q 1).2 1 • φ.vec q 0 + (-(φ.vec q 0).2 1) • φ.vec q 1 = 0 := by
        have e : sliceVector (φ.vec q) = 0 := h0
        rw [neg_smul, ← sub_eq_add_neg, ← levelVector_sliceVector, e, map_zero]
      have hc := Fintype.linearIndependent_iff.1 (φ.linearIndependent q)
        ![(φ.vec q 1).2 1, -(φ.vec q 0).2 1] (by simpa [Fin.sum_univ_two] using hl)
      refine funext fun j ↦ ?_
      have h0' := hc 0
      have h1' := hc 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero] at h0' h1'
      fin_cases j
      · exact h1'
      · exact h0'
    · rw [verticalTangent_sliceFamily σ p.2, Submodule.mem_comap, levelVector_sliceVector]
      show _ ∈ verticalTangent σ.total q.1
      rw [← φ.span_eq q]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _)))

end Cut

/-- **The slice** of a framed family of surfaces without critical points of the last time, as a
coloured framed family of curves. -/
noncomputable def slice (σ : StructuredFamily (framingStructure 2) m k a)
    (h : IsRegular σ.family) :
    StructuredFamily (fieldStructure (colouredFrameType Directions)) m
      (fun i : Fin 1 ↦ k i.castSucc) a :=
  ⟨sliceFamily σ.family h, sliceField h σ.str⟩

/-- **Slices commute with reindexings which keep the middle level.** -/
theorem slice_reindex_of_middle {m' : ℕ} {k' : Fin 2 → ℕ}
    (σ : StructuredFamily (framingStructure 2) m k b) (h : IsRegular σ.family)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    (hg : ∀ s, middle (σ.family.intervals.reindex g f) s =
      middle σ.family.intervals (Canon.TopologicalSimplex.map f s)) :
    (slice σ h).reindex φ (fun i ↦ g i.castSucc) f =
      slice (σ.reindex φ g f) (h.reindex _ _ _) := by
  have hp : ∀ p : Point 1 a.len,
      (((levelPoint (middle (σ.family.intervals.reindex g f)) p).1,
        Canon.TopologicalSimplex.map f p.2) : Point 2 b.len) =
      levelPoint (middle σ.family.intervals) (p.1, Canon.TopologicalSimplex.map f p.2) := fun p ↦ by
    simp only [levelPoint, hg]
  have hbox := fun p : Point 1 a.len ↦
    levelPoint_mem_box_iff (σ.family.intervals.reindex g f) p
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p h₁ h₂ ↦ ?_
  · show timeParam p ∈ (initGrid (σ.family.intervals.reindex g f)).box ∧ (∃ β', φ β' = some β ∧
        levelPoint (middle σ.family.intervals) (p.1, Canon.TopologicalSimplex.map f p.2) ∈
          σ.family.part β') ↔
      timeParam (levelPoint (middle (σ.family.intervals.reindex g f)) p) ∈
        (σ.family.intervals.reindex g f).box ∧ ∃ β', φ β' = some β ∧
          ((levelPoint (middle (σ.family.intervals.reindex g f)) p).1,
            Canon.TopologicalSimplex.map f p.2) ∈ σ.family.part β'
    rw [hp, hbox]
  · exact congrArg (fun q : σ.family.total ↦ ((fun _ ↦ sliceVector (σ.str.vec q),
      ⟨fun i ↦ (σ.str.vec q i).2 1, lastTimes_ne_zero h σ.str q⟩) :
        (colouredFrameType Directions).Value)) (Subtype.ext (hp p).symm)

/-- **Slices commute with maps of parameters.** -/
theorem slice_reindex (σ : StructuredFamily (framingStructure 2) m k b) (h : IsRegular σ.family)
    (f : a ⟶ b) :
    (slice σ h).reindex some (fun _ ↦ OrderHom.id) f =
      slice (σ.reindex some (fun _ ↦ OrderHom.id) f) (h.reindex _ _ _) :=
  slice_reindex_of_middle σ h some (fun _ ↦ OrderHom.id) f fun _ ↦ rfl

end CobordismLow.Slices
