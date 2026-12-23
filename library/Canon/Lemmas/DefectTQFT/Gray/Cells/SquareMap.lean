import Canon.Lemmas.DefectTQFT.Gray.Cells.Switch
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Margins
import Canon.Lemmas.DefectTQFT.Gray.Engine.KeepsSlab

/-!
# Maps of diagrams given on the square

A piecewise affine homeomorphism of the plane that keeps the square, fixes its edges and carries
one diagram to the other over it is, continued by the identity, a map of diagrams.

## Main results

* `DefectTQFT.drawing_eq_outside`.
* `DefectTQFT.exists_isDiagramMap_of_square`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- The nearest point of the unit square. -/
private def squareClamp (p : ℝ × ℝ) : ℝ × ℝ := (max 0 (min 1 p.1), max 0 (min 1 p.2))

/-- A piecewise affine homeomorphism of the plane that keeps the square and fixes its edges is
continued outside it by the identity. -/
theorem exists_square_extension {ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hψ : IsPiecewiseAffine ψ)
    (hψ' : IsPiecewiseAffine ψ.symm)
    (hmem : ∀ p : ℝ × ℝ, ((ψ p).1 ∈ Icc 0 1 ∧ (ψ p).2 ∈ Icc 0 1) ↔
      (p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1))
    (hedge : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 → p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 →
      ψ p = p) :
    ∃ τ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine τ ∧ IsPiecewiseAffine τ.symm ∧
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → τ p = p) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 → τ p = ψ p := by
  have cmem : ∀ p, (squareClamp p).1 ∈ Icc (0 : ℝ) 1 ∧ (squareClamp p).2 ∈ Icc (0 : ℝ) 1 :=
    fun p => ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have cid : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 → squareClamp p = p := fun p h₁ h₂ => by
    simp [squareClamp, h₁.1, h₁.2, h₂.1, h₂.2]
  have cedge : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 →
      (squareClamp p).1 ∉ Ioo (0 : ℝ) 1 ∨ (squareClamp p).2 ∉ Ioo (0 : ℝ) 1 := fun p hp => by
    have : ∀ x : ℝ, x ∉ Ioo 0 1 → max 0 (min 1 x) ∉ Ioo (0 : ℝ) 1 := fun x hx h => by
      simp only [mem_Ioo, lt_max_iff, max_lt_iff, lt_min_iff, min_lt_iff, lt_irrefl] at h hx
      exact hx ⟨by tauto, by tauto⟩
    exact hp.imp (this p.1) (this p.2)
  have hedge' : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 → p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 →
      ψ.symm p = p := fun p h₁ h₂ h => ψ.symm_apply_eq.2 (hedge p h₁ h₂ h).symm
  have hc : IsPiecewiseAffine squareClamp :=
    ((IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min IsPiecewiseAffine.fst)).prodMk
      ((IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min IsPiecewiseAffine.snd))
  set ext : ((ℝ × ℝ) → ℝ × ℝ) → ℝ × ℝ → ℝ × ℝ :=
    fun F p => p + (F (squareClamp p) - squareClamp p) with hext
  have pa : ∀ {F : ℝ × ℝ → ℝ × ℝ}, IsPiecewiseAffine F → IsPiecewiseAffine (ext F) :=
    fun hF => IsPiecewiseAffine.id.add ((hF.comp hc).sub hc)
  have ein : ∀ F (p : ℝ × ℝ), p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 → ext F p = F p :=
    fun F p h₁ h₂ => by simp [hext, cid p h₁ h₂]
  have eout : ∀ {F : ℝ × ℝ → ℝ × ℝ}, (∀ q : ℝ × ℝ, q.1 ∈ Icc 0 1 → q.2 ∈ Icc 0 1 →
      q.1 ∉ Ioo 0 1 ∨ q.2 ∉ Ioo 0 1 → F q = q) → ∀ p : ℝ × ℝ,
      p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → ext F p = p := fun hF p hp => by
    simp [hext, hF _ (cmem p).1 (cmem p).2 (cedge p hp)]
  have inv : ∀ {F G : ℝ × ℝ → ℝ × ℝ}, Function.LeftInverse G F →
      (∀ q : ℝ × ℝ, ((F q).1 ∈ Icc 0 1 ∧ (F q).2 ∈ Icc 0 1) ↔ (q.1 ∈ Icc 0 1 ∧ q.2 ∈ Icc 0 1)) →
      (∀ q : ℝ × ℝ, q.1 ∈ Icc 0 1 → q.2 ∈ Icc 0 1 → q.1 ∉ Ioo 0 1 ∨ q.2 ∉ Ioo 0 1 → F q = q) →
      (∀ q : ℝ × ℝ, q.1 ∈ Icc 0 1 → q.2 ∈ Icc 0 1 → q.1 ∉ Ioo 0 1 ∨ q.2 ∉ Ioo 0 1 → G q = q) →
      Function.LeftInverse (ext G) (ext F) := fun {F G} hGF hm hF hG p => by
    by_cases hp : p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1
    · rw [ein F p hp.1 hp.2, ein G _ ((hm p).2 hp).1 ((hm p).2 hp).2, hGF p]
    · have hp' : p.1 ∉ Ioo (0 : ℝ) 1 ∨ p.2 ∉ Ioo (0 : ℝ) 1 :=
        (not_and_or.1 hp).imp (fun h h' => h (Ioo_subset_Icc_self h'))
          fun h h' => h (Ioo_subset_Icc_self h')
      rw [eout hF p hp', eout hG p hp']
  refine ⟨⟨⟨ext ψ, ext ψ.symm, inv ψ.symm_apply_apply hmem hedge hedge',
    inv ψ.apply_symm_apply (fun q => by simpa using (hmem (ψ.symm q)).symm) hedge' hedge⟩,
    (pa hψ).continuous, (pa hψ').continuous⟩, pa hψ, pa hψ', eout hedge, fun p h₁ h₂ =>
      ein _ p h₁ h₂⟩

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {X X' : FoldedSequence f g}

/-- Diagrams with the same ends are drawn alike outside the open square. -/
theorem drawing_eq_outside {x y : ℝ} (h : x ∉ Ioo (0 : ℝ) 1 ∨ y ∉ Ioo (0 : ℝ) 1) :
    X'.drawing FoldedLabel.glyph x y = X.drawing FoldedLabel.glyph x y := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with (h | h) | (h | h)
  · exact ((X'.drawingAt_outside _ _ x).2 h).trans ((X.drawingAt_outside _ _ x).2 h).symm
  · exact ((X'.drawingAt_outside _ _ x).1 h).trans ((X.drawingAt_outside _ _ x).1 h).symm
  · exact (X'.drawing_of_nonpos _ h x).trans (X.drawing_of_nonpos _ h x).symm
  · exact (X'.drawing_of_one_le _ h x).trans (X.drawing_of_one_le _ h x).symm

/-- A map that carries one diagram to the other over the square and fixes its edges is, continued
by the identity, a map of diagrams. -/
theorem exists_isDiagramMap_of_square {ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hmem : ∀ p : ℝ × ℝ, ((ψ p).1 ∈ Icc 0 1 ∧ (ψ p).2 ∈ Icc 0 1) ↔
      (p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1))
    (hedge : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 → p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 →
      ψ p = p)
    (hk : KeepsMarks (prismMap ψ) {q | q 0 ∈ Icc 0 1 ∧ q 1 ∈ Icc 0 1}
      (productMark FoldedLabel.glyph X') (productMark FoldedLabel.glyph X))
    (hX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0)
    (hX' : IsTame univ (productMark FoldedLabel.glyph X') (fun _ => []) 0) :
    ∃ τ, IsDiagramMap τ X' X ∧ ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 → τ p = ψ p := by
  obtain ⟨τ, hτ, hτ', hout, hin⟩ := exists_square_extension
    (isPiecewiseAffine_of_prismMap hk.isPiecewiseAffine)
    (isPiecewiseAffine_of_prismMap (θ := ψ.symm) hk.isPiecewiseAffine_symm) hmem hedge
  refine ⟨τ, ⟨hout, ?_⟩, hin⟩
  refine KeepsMarks.of_cover (isPiecewiseAffine_prismMap hτ)
    (by rw [← prismMap_symm]; exact isPiecewiseAffine_prismMap hτ')
    (κ := Bool) (g := fun s q => if s then max 0 (max (max (-q 0) (q 0 - 1)) (max (-q 1) (q 1 - 1)))
      else max 0 (min (min (q 0) (1 - q 0)) (min (q 1) (1 - q 1)))) ?_ (fun q _ => ?_) ?_
    hX'.isVolume (IsVolume.mono hX.isVolume (subset_univ _))
  · have co : ∀ i, IsPiecewiseAffine fun q : Fin 3 → ℝ => q i := fun i =>
      IsPiecewiseAffine.id.apply i
    have one := fun i => (IsPiecewiseAffine.const (1 : ℝ)).sub (co i)
    have neg := fun i => (IsPiecewiseAffine.const (0 : ℝ)).sub (co i)
    rintro (_ | _)
    · exact (IsPiecewiseAffine.const 0).max (((co 0).min (one 0)).min ((co 1).min (one 1)))
    · simpa using (IsPiecewiseAffine.const (0 : ℝ)).max
        (((neg 0).max ((co 0).sub (IsPiecewiseAffine.const 1))).max
          ((neg 1).max ((co 1).sub (IsPiecewiseAffine.const 1))))
  · by_cases hq : (q 0 ∈ Ioo (0 : ℝ) 1 ∧ q 1 ∈ Ioo (0 : ℝ) 1)
    · refine ⟨true, ?_⟩
      simp only [if_true, max_eq_left_iff, max_le_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
    · refine ⟨false, ?_⟩
      simp only [mem_Ioo, not_and_or, not_lt] at hq
      simp only [Bool.false_eq_true, if_false, max_eq_left_iff, min_le_iff]
      rcases hq with (h | h) | (h | h)
      exacts [.inl (.inl h), .inl (.inr (by linarith)), .inr (.inl h), .inr (.inr (by linarith))]
  rintro (_ | _)
  · refine ⟨Homeomorph.refl _, KeepsMarks.refl fun q hq => drawing_eq_outside ?_, fun q _ hq => ?_⟩
    all_goals
      simp only [mem_inter_iff, mem_ofPred_eq, Bool.false_eq_true, if_false, max_eq_left_iff,
        min_le_iff] at hq
    · simp only [mem_Ioo, not_and_or, not_lt]
      rcases hq.2 with (h | h) | (h | h)
      exacts [.inl (.inl h), .inl (.inr (by linarith)), .inr (.inl h), .inr (.inr (by linarith))]
    · show ![(τ (q 0, q 1)).1, (τ (q 0, q 1)).2, q 2] = q
      rw [hout _ (by
        simp only [mem_Ioo, not_and_or, not_lt]
        rcases hq with (h | h) | (h | h)
        exacts [.inl (.inl h), .inl (.inr (by linarith)), .inr (.inl h),
          .inr (.inr (by linarith))])]
      funext i
      fin_cases i <;> rfl
  · refine ⟨prismMap ψ, hk.mono fun q hq => ?_, fun q _ hq => ?_⟩
    all_goals
      simp only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, if_true, max_eq_left_iff,
        max_le_iff, neg_nonpos, sub_nonpos] at hq
    · exact ⟨hq.1, hq.2⟩
    · show ![(τ (q 0, q 1)).1, (τ (q 0, q 1)).2, q 2] = _
      rw [hin (q 0, q 1) hq.1 hq.2]
      rfl

end DefectTQFT

end
