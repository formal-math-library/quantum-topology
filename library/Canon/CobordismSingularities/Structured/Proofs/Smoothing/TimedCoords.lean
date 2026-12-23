import Canon.CobordismSingularities.Structured.Proofs.Smoothing.StandardCoords

/-!
# Coordinates of strata with times

Coordinates of strata extend to times, which the projections keep and the radial directions do
not move.

## Main definitions

* `CobordismSingularities.StrataSmoothing.StrataCoords.timed B n`
-/

namespace CobordismSingularities.StrataSmoothing.StrataCoords

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The coordinates with `n` times, which are in the coordinates of every stratum. -/
noncomputable def timed (B : StrataCoords E k) (n : ℕ) : StrataCoords (E × (Fin n → ℝ)) k where
  form := B.form.bilinearComp (ContinuousLinearMap.fst ℝ E (Fin n → ℝ))
      (ContinuousLinearMap.fst ℝ E (Fin n → ℝ)) +
    (dotForm n).bilinearComp (ContinuousLinearMap.snd ℝ E (Fin n → ℝ))
      (ContinuousLinearMap.snd ℝ E (Fin n → ℝ))
  form_pos v hv := by
    have h₂ : 0 ≤ dotForm n v.2 v.2 := by
      rw [dotForm_apply]
      exact Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _
    show 0 < B.form v.1 v.1 + dotForm n v.2 v.2
    rcases eq_or_ne v.1 0 with h | h
    · have h' : v.2 ≠ 0 := fun h' ↦ hv (Prod.ext h h')
      obtain ⟨p, hp⟩ := Function.ne_iff.1 h'
      rw [h, map_zero, zero_add, dotForm_apply]
      exact Finset.sum_pos' (fun q _ ↦ mul_self_nonneg _)
        ⟨p, Finset.mem_univ _, mul_self_pos.2 hp⟩
    · exact add_pos_of_pos_of_nonneg (B.form_pos _ h) h₂
  form_symm u v := by
    show B.form u.1 v.1 + dotForm n u.2 v.2 = B.form v.1 u.1 + dotForm n v.2 u.2
    rw [B.form_symm, dotForm_apply, dotForm_apply]
    simp only [mul_comm]
  proj j := (B.proj j).prodMap (ContinuousLinearMap.id ℝ _)
  dir i := (B.dir i, 0)
  proj_comp {j i} hji := by
    have h := B.proj_comp hji
    constructor <;> refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ rfl
    exacts [congrArg (fun T : E →L[ℝ] E ↦ T v.1) h.1, congrArg (fun T : E →L[ℝ] E ↦ T v.1) h.2]
  proj_symm j u v := congrArg (· + dotForm n u.2 v.2) (B.proj_symm j u.1 v.1)
  form_dir i i' := by
    show B.form (B.dir i) (B.dir i') + dotForm n 0 0 = _
    rw [map_zero, add_zero, B.form_dir]
  proj_dir j i := by
    show (B.proj j (B.dir i), (0 : Fin n → ℝ)) = _
    rw [B.proj_dir]
    split_ifs <;> rfl

/-- The radial coordinates are those of the position. -/
theorem timed_radial (B : StrataCoords E k) (n : ℕ) (i : Fin k) (v : E × (Fin n → ℝ)) :
    (B.timed n).radial i v = B.radial i v.1 := by
  show B.form (B.dir i) v.1 + dotForm n 0 v.2 = B.form (B.dir i) v.1
  simp

end CobordismSingularities.StrataSmoothing.StrataCoords
