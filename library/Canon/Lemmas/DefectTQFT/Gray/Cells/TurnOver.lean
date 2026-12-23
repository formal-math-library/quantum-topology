import Canon.DefectTQFT.Gray.BendPictures
import Canon.Lemmas.DefectTQFT.Gray.Cells.Switch
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Dagger
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Identity

/-!
# The cube turned over

The half turn of space about the axis of the first coordinate through the middle of the cube
carries the product on a diagram to the product on its dagger, with orientations. So the mirror
image of a map of diagrams is a map between their daggers.

## Main definitions and results

* `DefectTQFT.turnOver`, `DefectTQFT.keepsMarks_turnOver`.
* `DefectTQFT.IsDiagramMap.dagger`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- The half turn of the last two coordinates about the middle of the cube. -/
def turnOver : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun q := ![q 0, 1 - q 1, 1 - q 2]
  invFun q := ![q 0, 1 - q 1, 1 - q 2]
  left_inv q := by funext i; fin_cases i <;> simp
  right_inv q := by funext i; fin_cases i <;> simp
  continuous_toFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  continuous_invFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

@[simp]
theorem turnOver_symm : turnOver.symm = turnOver := rfl

theorem turnOver_apply (q : Fin 3 → ℝ) : turnOver q = ![q 0, 1 - q 1, 1 - q 2] := rfl

/-- The half turn is piecewise affine. -/
theorem isPiecewiseAffine_turnOver : IsPiecewiseAffine turnOver :=
  IsPiecewiseAffine.pi fun i => by
    fin_cases i
    exacts [IsPiecewiseAffine.id.apply 0,
      (IsPiecewiseAffine.const 1).sub (IsPiecewiseAffine.id.apply 1),
      (IsPiecewiseAffine.const 1).sub (IsPiecewiseAffine.id.apply 2)]

/-- The cube is kept by the half turn. -/
theorem turnOver_cube_iff (q : Fin 3 → ℝ) :
    (∀ i, turnOver q i ∈ Icc (0 : ℝ) 1) ↔ ∀ i, q i ∈ Icc (0 : ℝ) 1 := by
  refine forall_congr' fun i => ?_
  fin_cases i <;> simp [turnOver_apply, and_comm]

/-- The boundary of the cube is kept by the half turn. -/
theorem turnOver_mem_cubeBoundary {q : Fin 3 → ℝ} (hq : q ∈ cubeBoundary) :
    turnOver q ∈ cubeBoundary := by
  refine ⟨(turnOver_cube_iff q).2 hq.1, ?_⟩
  obtain ⟨i, hi⟩ := hq.2
  refine ⟨i, ?_⟩
  fin_cases i <;> simp [turnOver_apply] at hi ⊢
  · exact hi
  · rcases hi with h | h <;> simp [h]
  · rcases hi with h | h <;> simp [h]

variable {L : Fin 4 → Type u}

/-- Turning over keeps orientations up to reversing lines. -/
theorem keepsMarks_turnOver_reverseLine {X : Set (Fin 3 → ℝ)} {μ μ' : (Fin 3 → ℝ) → Mark L}
    (h : ∀ v ∈ X, μ' (turnOver v) = (μ v).reverseLine) : KeepsMarks turnOver X μ μ' where
  isPiecewiseAffine := isPiecewiseAffine_turnOver
  isPiecewiseAffine_symm := isPiecewiseAffine_turnOver
  stratum_eq v hv := by
    rw [h v hv]
    cases μ v <;> rfl
  pos := by
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    simp only [markVolume, List.append_nil] at h0 ⊢
    rw [← (hq _ he).2.2, h _ (hq _ he).1]
    generalize μ (∑ a, ((k : ℝ) + 1)⁻¹ • q a) = m at h0 ⊢
    rcases k with _ | _ | _ | _ | k
    · cases m <;> simp [Mark.orientValue, Mark.reverseLine] at h0 ⊢
    · cases m with
      | line Y s =>
        simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue, Mark.reverseLine,
          turnOver_apply, Pi.sub_apply] at h0 ⊢
        simp only [Matrix.cons_val, Units.val_neg, Int.cast_neg]
        nlinarith [mul_self_pos.2 h0]
      | _ => simp [Mark.orientValue] at h0
    · cases m with
      | surface x =>
        simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue, Mark.reverseLine,
          turnOver_apply, Pi.sub_apply] at h0 ⊢
        simp only [Matrix.cons_val, Matrix.cons_val_one]
        nlinarith [mul_self_pos.2 h0]
      | _ => simp [Mark.orientValue] at h0
    · cases m with
      | bulk u =>
        simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue, Mark.reverseLine,
          Matrix.det_fin_three, Matrix.of_apply, turnOver_apply] at h0 ⊢
        simp only [Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply] at h0 ⊢
        exact lt_of_lt_of_eq (mul_self_pos.2 h0) (by ring)
      | _ => simp [Mark.orientValue] at h0
    · cases m <;> simp [Mark.orientValue, List.ofFn_succ] at h0

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g f' g' : SurfaceWord A.data a b}

/-- The dagger of a diagram is drawn upside down with lines reversed. -/
theorem FoldedSequence.drawing_dagger_flip (X : FoldedSequence f g) (x y : ℝ) :
    StepSequence.drawing FoldedLabel.glyph (FoldedSequence.dagger X) x y =
      (X.drawing FoldedLabel.glyph x (1 - y)).reverseLine := by
  have hd : (StepSequence.gens (FoldedSequence.dagger X)).length = X.gens.length :=
    FoldedSequence.length_gens_dagger X
  simp only [StepSequence.drawing, hd]
  refine (FoldedSequence.drawingAt_dagger (fun s => FoldedLabel.glyph_dagger s) X _ x).trans ?_
  congr 2
  ring

/-- The half turn carries the product on a diagram to that on its dagger. -/
theorem keepsMarks_turnOver (X : FoldedSequence f g) :
    KeepsMarks turnOver univ (productMark FoldedLabel.glyph X)
      (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) :=
  keepsMarks_turnOver_reverseLine fun v _ => by
    show StepSequence.drawing FoldedLabel.glyph (FoldedSequence.dagger X) (v 0) (1 - v 1) = _
    rw [FoldedSequence.drawing_dagger_flip, sub_sub_cancel]
    rfl

/-- The mirror image of a map of diagrams is a map between the daggers. -/
theorem IsDiagramMap.dagger {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {X : FoldedSequence f g}
    {Y : FoldedSequence f' g'} (h : IsDiagramMap θ X Y) :
    ∃ θ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      IsDiagramMap θ' (FoldedSequence.dagger X) (FoldedSequence.dagger Y) ∧
        ∀ x y, θ' (x, y) = ((θ (x, 1 - y)).1, 1 - (θ (x, 1 - y)).2) := by
  have htame : ∀ {f g : SurfaceWord A.data a b} (Z : FoldedSequence f g),
      IsTame univ (productMark FoldedLabel.glyph Z) (fun _ => []) 0 :=
    fun Z => (Z.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph).isTame
  let σ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (Homeomorph.refl ℝ).prodCongr (Homeomorph.subLeft 1)
  have himg : ∀ S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), S '' univ = univ := fun S => by
    rw [image_univ, S.surjective.range_eq]
  have k := (((keepsMarks_turnOver X).symm (htame X) (himg _)).trans h.keeps (mapsTo_univ _ _)
    (htame _).isVolume ((himg _).symm ▸ (htame Y).isVolume)).trans (keepsMarks_turnOver Y)
    (mapsTo_univ _ _) (htame _).isVolume
      ((himg _).symm ▸ (htame (FoldedSequence.dagger Y)).isVolume)
  refine ⟨σ.trans (θ.trans σ), ⟨fun p hp => ?_, ?_⟩, fun x y => rfl⟩
  · show σ (θ (σ p)) = p
    rw [h.outside (σ p) (hp.imp id fun h' h'' => h' ⟨?_, ?_⟩)]
    · simp [σ, Prod.map]
    · have := h''.2; simp [σ] at this; linarith
    · have := h''.1; simp [σ] at this; linarith
  · refine (Homeomorph.ext fun q => ?_ :
      (turnOver.symm.trans (prismMap θ)).trans turnOver = prismMap (σ.trans (θ.trans σ))) ▸ k
    funext i
    fin_cases i <;> simp [turnOver_apply, prismMap, σ]

end DefectTQFT

end
