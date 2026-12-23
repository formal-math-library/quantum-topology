import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightBirth
import Canon.CobordismGeneral.Generation.Proofs.Models.Framing

/-!
# The models of straight births

A straight birth of upper index `i` with a family of framings of `i` vectors gives a model: the
vectors give the rows, the profile is the fold in the time before the last, and the form is the
square of the part orthogonal to the framing less the squares of the values of the earlier
vectors.  The last times from a direction on fail to be submersive only at points where the part
orthogonal to the framing and the values of the vectors before that direction vanish, and there
the last time is the fold less squares.

## Main definitions

* `CobordismGeneral.Generation.foldProfile`: the fold read in the time before the last.

## Main results

* `CobordismGeneral.Generation.exists_moving_vector`: where the last time can be moved.
* `CobordismGeneral.Generation.exists_axis_point`: critical values of the fold are critical points.
-/

open Set Matrix Function Canon Canon.Bordism CobordismLow CobordismLow.Sites

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j i : ℕ}

/-- Some vector of the span of a framing takes any given values on its vectors. -/
theorem exists_framing_values (B : FramingSpace i (j + 2)) (w : Fin i → ℝ) :
    ∃ v, frameProjection B.1 v = v ∧ ∀ l, B.1 l ⬝ᵥ v = w l := by
  obtain ⟨v, hfix, hv⟩ := exists_framingRows_eq B.2 w
  exact ⟨v, hfix, congrFun hv⟩

/-- The fold read in the time before the last. -/
def foldProfile (j : ℕ) (μ : ℝ × P → ℝ) (z : (Fin (j + 1) → ℝ) × P) : ℝ :=
  μ (z.1 (Fin.last j), z.2)

variable {μ : ℝ × P → ℝ} (hμ : IsSmoothAlongFibres μ univ)
include hμ

/-- The profile of a fold is smooth along fibres. -/
theorem isSmoothAlongFibres_foldProfile : IsSmoothAlongFibres (foldProfile j μ) univ :=
  (hμ.comp_right isOpen_univ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 1) ↦ ℝ) (Fin.last j))).mono
      fun _ _ ↦ trivial

/-- The derivative of the profile of a fold. -/
theorem fibreDeriv_foldProfile (z : (Fin (j + 1) → ℝ) × P) (w : Fin (j + 1) → ℝ) :
    fibreDeriv (foldProfile j μ) z w =
      w (Fin.last j) * deriv (fun x ↦ μ (x, z.2)) (z.1 (Fin.last j)) := by
  have h := (hμ.hasFDerivAt (q := (z.1 (Fin.last j), z.2)) trivial).comp z.1
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 1) ↦ ℝ) (Fin.last j)).hasFDerivAt
  rw [show fibreDeriv (foldProfile j μ) z = _ from h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [(hμ.hasFDerivAt (q := (z.1 (Fin.last j), z.2)) trivial).hasDerivAt.deriv,
    ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

variable (B : C(P, FramingSpace i (j + 2))) (hi : 1 ≤ i)

/-- The differential of the last time of a model of a straight birth. -/
theorem foldModel_deriv_last (q : Coord (j + 2) × P) (v : Coord (j + 2)) :
    profileDeriv (timedRows B) (foldProfile j μ) (modelForm B (i - 1)) q v (Fin.last (j + 1)) =
      (B q.2).1 ⟨i - 1, by omega⟩ ⬝ᵥ v *
          deriv (fun x ↦ μ (x, q.2)) ((B q.2).1 ⟨i - 1, by omega⟩ ⬝ᵥ q.1) +
        2 * modelBilin (i - 1) (B q.2).1 q.1 v := by
  have hrow : ∀ u, timedRow (B q.2).1 u (Fin.last j) = (B q.2).1 ⟨i - 1, by omega⟩ ⬝ᵥ u :=
    fun u ↦ timedRow_apply_row _ u (by simp only [Fin.val_last]; omega)
  rw [profileDeriv_last, modelForm_apply, modelBilin_comm (i - 1) _ v, two_mul,
    fibreDeriv_foldProfile hμ, timedRows_apply, hrow]
  dsimp only
  rw [hrow]

include hi

/-- **Moving the last time.** Either some vector with value zero on the vectors from `l` on moves
the last time, or the point is in the span of the framing with value zero on the earlier vectors
before `l`, and then the last time is the fold less the squares of the values of the others. -/
theorem exists_moving_vector (q : Coord (j + 2) × P) (l : ℕ) :
    (∃ v, (∀ a : Fin i, l ≤ a → (B q.2).1 a ⬝ᵥ v = 0) ∧
        profileDeriv (timedRows B) (foldProfile j μ) (modelForm B (i - 1)) q v
          (Fin.last (j + 1)) ≠ 0) ∨
      frameProjection (B q.2).1 q.1 = q.1 ∧
        ∀ a : Fin i, (a : ℕ) < l → (a : ℕ) < i - 1 → (B q.2).1 a ⬝ᵥ q.1 = 0 := by
  refine or_iff_not_imp_left.2 fun hno ↦ ?_
  push Not at hno
  have hfix : frameProjection (B q.2).1 q.1 = q.1 := by
    have hrow : ∀ a, (B q.2).1 a ⬝ᵥ (q.1 - frameProjection (B q.2).1 q.1) = 0 := fun a ↦ by
      rw [dotProduct_sub, sub_eq_zero, ← framingRows_apply, ← framingRows_apply,
        framingRows_frameProjection (B q.2).2]
    have e := hno _ fun a _ ↦ hrow a
    rw [foldModel_deriv_last hμ B hi, hrow, zero_mul, zero_add, modelBilin_apply] at e
    simp only [hrow, mul_zero, ite_self, Finset.sum_const_zero, sub_zero,
      mul_eq_zero, OfNat.ofNat_ne_zero, false_or, dotProduct_self_eq_zero] at e
    exact (sub_eq_zero.1 e).symm
  refine ⟨hfix, fun a ha ha' ↦ ?_⟩
  obtain ⟨v, -, hv⟩ := exists_framing_values (B q.2) fun b ↦ if b = a then 1 else 0
  have e := hno v fun b hb ↦ by
    rw [hv, if_neg fun e ↦ by subst e; omega]
  have hne : ((⟨i - 1, by omega⟩ : Fin i)) ≠ a := fun e ↦ by
    have := congrArg Fin.val e
    simp only at this
    omega
  rw [foldModel_deriv_last hμ B hi, hv, if_neg hne, zero_mul, zero_add, modelBilin_apply, hfix,
    sub_self, zero_dotProduct, zero_sub,
    Finset.sum_eq_single a (fun b _ hb ↦ by simp [hv, hb]) (by simp), if_pos ha', hv, if_pos rfl,
    mul_one] at e
  linarith

omit hμ in
/-- In the span of the framing the last time is the fold less the squares. -/
theorem profileTimes_last_of_fixed {q : Coord (j + 2) × P}
    (h : frameProjection (B q.2).1 q.1 = q.1) :
    profileTimes (timedRows B) (foldProfile j μ) (modelForm B (i - 1)) q (Fin.last (j + 1)) =
      μ ((B q.2).1 ⟨i - 1, by omega⟩ ⬝ᵥ q.1, q.2) -
        ∑ a : Fin i, if (a : ℕ) < i - 1 then ((B q.2).1 a ⬝ᵥ q.1) ^ 2 else 0 := by
  rw [profileTimes_last, modelForm_apply, modelBilin_apply, h, sub_self, zero_dotProduct, zero_sub,
    ← sub_eq_add_neg, foldProfile, timedRows_apply]
  dsimp only
  rw [
    timedRow_apply_row (i := ⟨i - 1, by omega⟩) _ q.1 (by simp only [Fin.val_last]; omega)]
  simp only [sq]

omit hμ hi

variable {k : Fin (j + 2) → ℕ} {D : MovingGrid P k} {p q : C(P, ℝ)}
  (h : IsStraightBirth i D μ p q)

include h hi in
/-- **A critical value of the fold between its ends is that of a critical point over the box.** -/
theorem exists_axis_point (s : P) {X : ℝ} (hX : X ∈ Icc (p s) (q s))
    (hd : deriv (fun x ↦ μ (x, s)) X = 0) :
    ∃ u, profileTimes (timedRows B) (foldProfile j μ) (modelForm B (i - 1)) (u, s) ∈ D.span s ∧
      ∀ v, profileDeriv (timedRows B) (foldProfile j μ) (modelForm B (i - 1)) (u, s) v
        (Fin.last (j + 1)) = 0 := by
  obtain ⟨u, hfix, hu⟩ := exists_framing_values (B s) fun a ↦
    if (a : ℕ) = i - 1 then X else 0
  have h0 : ∀ a : Fin i, (a : ℕ) < i - 1 → (B s).1 a ⬝ᵥ u = 0 := fun a ha ↦ by
    rw [hu, if_neg ha.ne]
  have htop : (B s).1 ⟨i - 1, by omega⟩ ⬝ᵥ u = X := by rw [hu, if_pos rfl]
  refine ⟨u, fun r ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨hp, -, hq⟩ := h.fold.inside s
    cases r using Fin.lastCases with
    | last =>
      rw [profileTimes_last_of_fixed B hi (q := (u, s)) hfix, htop, Finset.sum_eq_zero, sub_zero]
      · exact h.fold.window s X hX hd
      · intro a _
        split_ifs with ha
        · rw [h0 a ha, zero_pow two_ne_zero]
        · rfl
    | cast c =>
      rw [profileTimes_castSucc, timedRows_apply]
      rcases (Nat.le_of_lt_succ c.2).lt_or_eq with hcj | hcj
      · have hz : timedRow (B s).1 u c = 0 := by
          rw [timedRow_apply]
          split_ifs with hc
          · exact h0 _ (by simp; omega)
          · rfl
        exact hz ▸ h.centre c.castSucc hcj s
      · obtain rfl : c = Fin.last j := Fin.ext hcj
        rw [timedRow_apply_row (i := ⟨i - 1, by omega⟩) _ u (by simp only [Fin.val_last]; omega),
          htop]
        exact ⟨hp.trans_le hX.1, hX.2.trans_lt hq⟩
  · rw [foldModel_deriv_last h.fold.smooth B hi, htop, hd, mul_zero, zero_add, modelBilin_apply,
      hfix, sub_self, zero_dotProduct, zero_sub, Finset.sum_eq_zero, neg_zero, mul_zero]
    intro a _
    split_ifs with ha
    · rw [h0 a ha, zero_mul]
    · rfl

end CobordismGeneral.Generation
