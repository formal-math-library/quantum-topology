/-
Constant ghosts in front of a pair of matter fields.
-/
import Canon.Lemmas.FieldTheory.InnerTranslations.Cycles
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Homotopy

/-!
# Constant ghosts in front of a pair of matter fields

Exact observables of the theory of the plane vanish on the pairs of matter fields, hence
also on the two constant ghosts in front of such a pair.  For a suitable sequence of pairs these
arrays fade on a disc of radius `r`, but not their values at two points on its boundary.

## Main definitions

* `BVTheory.InnerTranslations.ghostPair`: the constant ghosts in front of a pair.

## Main results

* `BVTheory.InnerTranslations.ceDifferential_ghostPair`: exact observables vanish on them.
* `BVTheory.InnerTranslations.eventually_norm_iteratedFDeriv_ghostPair_le`: they fade on a disc.
* `BVTheory.InnerTranslations.one_le_sum_reindex_ghostPair`: their values on its boundary.
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples Filter Metric Set

noncomputable section

namespace BVTheory.InnerTranslations

/-- The two constant ghosts in front of a pair of matter fields. -/
def ghostPair (a : ℂ) (j : ℕ) : Kernel planeAlgebra.fields 4 :=
  insertField (k := 3) (fun _ b => -planeGhosts.ghost 0 b)
    (insertField (k := 2) (fun _ b => -planeGhosts.ghost 1 b) (matterPair a j))

/-- It is smooth. -/
theorem isSmoothKernel_ghostPair (a : ℂ) (j : ℕ) : IsSmoothKernel (ghostPair a j) :=
  isSmoothKernel_insertField contMDiff_const
    (isSmoothKernel_insertField contMDiff_const (isSmoothKernel_matterPair a j))

/-- The linear part of the generators does not see the ghosts and the matter. -/
theorem applyFirst_matrix_eq_zero (i : Fin 2) {l : ℕ} {w : Kernel planeAlgebra.fields (1 + l)}
    (hw : ∀ y (α : Fin (1 + l) → Fin 24) m, ¬(α m = 1 ∨ α m = 8 ∨ α m = 9) → w y α = 0)
    (π : Equiv.Perm (Fin (1 + l))) :
    applyFirst (linearInsertion (matrixOp (E := planeAlgebra.fields) (planeGhosts.matrix i)) 1)
      (reindex π (degreeTwist (-1) w)) = 0 := by
  have h : ∀ (i : Fin 2) (b : Fin 24) a, (if i = 1 then contractionConst 0 b a else 0) = 0 ∨
      ¬(b = 1 ∨ b = 8 ∨ b = 9) := by decide +kernel
  funext y γ
  show ∑ b, planeGhosts.matrix i (γ (Fin.castAdd l 0)) b * reindex π (degreeTwist (-1) w)
    (Fin.append (fun _ => y (Fin.castAdd l 0)) (y ∘ Fin.natAdd 1))
      (Fin.append (fun _ => b) (γ ∘ Fin.natAdd 1)) = 0
  refine Finset.sum_eq_zero fun b _ => ?_
  rcases h i b (γ (Fin.castAdd l 0)) with h0 | hb
  · exact mul_eq_zero_of_left (neg_eq_zero.2 (Int.cast_eq_zero.2 h0)) _
  · refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
      (hw _ _ (π.symm (Fin.castAdd l 0)) ?_)))
    rwa [Function.comp_apply, Equiv.apply_symm_apply, Fin.append_left]

/-- **The ghosts and the pair are a cycle**: exact observables vanish on them. -/
theorem ceDifferential_ghostPair (a : ℂ) (j : ℕ) {U : Set (Rn 2)} {p : ℤ}
    {O : Jet planeAlgebra.fields} (hO : IsClassicalObservable U p O) :
    planeAlgebra.theory.ceDifferential O 4 (ghostPair a j) = 0 := by
  have hS : ∀ y (α : Fin 2 → Fin 24) m, ¬(α m = 1 ∨ α m = 8 ∨ α m = 9) →
      matterPair a j y α = 0 := fun y α m hm => by
    have h0 : matterCoeff (α m) = 0 := matterCoeff_eq_zero fun h => hm (Or.inr h)
    rw [matterPair, expArray_apply]
    fin_cases m <;> simp_all
  have hd : ∀ i : Fin 2, differenceForm (fun _ => EuclideanSpace.single i 1) = 0 := fun i => by
    simp [differenceForm]
  let G := planeGhosts
  refine planeAlgebra.theory.ceDifferential_insertField_eq_zero (fun _ => rfl) contMDiff_const
    (fun _ _ => G.ghost_eq_zero 0) (G.isFieldOperator_matrix 0)
    (fun k s hs => G.compositeFamily_field 0 k hs) (l := 2)
    (isSmoothKernel_insertField contMDiff_const (isSmoothKernel_matterPair a j))
    ((congrArg _ (insertField_expArray _ _ a j _)).trans (diagonalDeriv_expArray _ _ _ (hd 0)))
    (applyFirst_matrix_eq_zero 0 fun y α m hm => ?_)
    (fun q O hO => planeAlgebra.theory.ceDifferential_insertField_eq_zero (fun _ => rfl)
      contMDiff_const (fun _ _ => G.ghost_eq_zero 1) (G.isFieldOperator_matrix 1)
      (fun k s hs => G.compositeFamily_field 1 k hs) (l := 1)
      (isSmoothKernel_matterPair a j) (diagonalDeriv_expArray _ _ _ (hd 1))
      (applyFirst_matrix_eq_zero 1 hS) (fun q O hO => ceDifferential_matterPair a j hO) hO) hO
  refine Fin.addCases (m := 1) (n := 2) (fun m hm => ?_) (fun m hm => ?_) m hm
  · rw [Subsingleton.elim m 0] at hm
    exact mul_eq_zero_of_left (neg_eq_zero.2 (if_neg fun h => hm (Or.inl h))) _
  · exact mul_eq_zero_of_right _ (hS _ _ m hm)

/-- The ghosts and the pair as an exponential array. -/
theorem ghostPair_eq (a : ℂ) (j : ℕ) : ghostPair a j = expArray (E := planeAlgebra.fields)
    (fun α => if α 0 = (0 : Fin 24) ∧ α 1 = (1 : Fin 24) then
      matterCoeff (α 2) * matterCoeff (α 3) else 0)
    (planeForm.comp (.proj (R := ℝ) (φ := fun _ : Fin 4 => Rn 2) 2) -
      planeForm.comp (.proj (R := ℝ) (φ := fun _ : Fin 4 => Rn 2) 3)) a j := by
  funext y α
  have h : ghostPair a j y α = -(if α 0 = (0 : Fin 24) then 1 else 0) *
      (-(if α 1 = (1 : Fin 24) then 1 else 0) *
        (Complex.exp (((j : ℝ) : ℂ) * (planeForm (y 2) - planeForm (y 3) - a)) *
          (matterCoeff (α 2) * matterCoeff (α 3))).re) := rfl
  rw [h, expArray_apply]
  split_ifs <;> simp_all

/-- A point of a disc has a real part smaller than the radius. -/
theorem abs_re_planeForm_lt {r : ℝ} {x : Rn 2} (hx : x ∈ ball 0 r) : |(planeForm x).re| < r :=
  (Complex.abs_re_le_norm _).trans_lt
    ((Complex.orthonormalBasisOneI.repr.symm.norm_map x).trans_lt (mem_ball_zero_iff.1 hx))

/-- **The ghosts and the pair fade** on the disc of radius `r`. -/
theorem eventually_norm_iteratedFDeriv_ghostPair_le {r : ℝ} {L : Set (Fin 4 → Rn 2)}
    (hLr : L ⊆ univ.pi fun _ => ball 0 r) (hL : IsCompact L) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ L, ‖iteratedFDeriv ℝ i (ghostPair (2 * r) j) x‖ ≤ ε := by
  simp only [ghostPair_eq]
  refine eventually_norm_iteratedFDeriv_expArray_le _ hL (fun x hx => ?_) i hε
  have h2 := abs_lt.1 (abs_re_planeForm_lt (hLr hx 2 trivial))
  have h3 := abs_lt.1 (abs_re_planeForm_lt (hLr hx 3 trivial))
  simp
  linarith [h2.2, h3.1]

/-- **Their values at two points on the boundary of the disc** do not fade. -/
theorem one_le_sum_reindex_ghostPair (r : ℝ) (j : ℕ) :
    1 ≤ ∑ π : Equiv.Perm (Fin 4), reindex π (ghostPair (2 * r) j)
      ![0, 0, EuclideanSpace.single 0 r, -EuclideanSpace.single 0 r] ![0, 1, 8, 8] := by
  let p : Fin 4 → Rn 2 := ![0, 0, EuclideanSpace.single 0 r, -EuclideanSpace.single 0 r]
  let α : Fin 4 → Fin 24 := ![0, 1, 8, 8]
  let t : Fin 4 → ℝ := ![0, 0, r, -r]
  have hp : ∀ m, planeForm (p m) = t m := by
    intro m
    fin_cases m <;> simp [p, t, planeForm_apply]
  have hα : ∀ m, (α m = 0 ↔ m = 0) ∧ (α m = 1 ↔ m = 1) := by decide
  have hπ : ∀ π : Equiv.Perm (Fin 4), π 0 = 0 ∧ π 1 = 1 → α (π 2) = 8 ∧ α (π 3) = 8 ∧
      ∀ i j, i < j → π j < π i →
        planeAlgebra.fields.degree (α (π i)) * planeAlgebra.fields.degree (α (π j)) = 0 := by decide
  have hval : ∀ π : Equiv.Perm (Fin 4), reindex π (ghostPair (2 * r) j) p α =
      if π 0 = 0 ∧ π 1 = 1 then Real.exp (j * (t (π 2) - t (π 3) - 2 * r)) else 0 := by
    intro π
    have h : reindex π (ghostPair (2 * r) j) p α = koszulSign (E := planeAlgebra.fields) π α *
        (Complex.exp (((j : ℝ) : ℂ) * (planeForm (p (π 2)) - planeForm (p (π 3)) - 2 * r)) *
          if α (π 0) = 0 ∧ α (π 1) = 1 then matterCoeff (α (π 2)) * matterCoeff (α (π 3))
            else 0).re := by
      rw [reindex, ghostPair_eq, expArray_apply]
      rfl
    by_cases h0 : π 0 = 0 ∧ π 1 = 1
    · obtain ⟨h2, h3, hs⟩ := hπ π h0
      have hk : koszulSign (E := planeAlgebra.fields) π α = 1 := Finset.prod_eq_one fun i _ =>
        Finset.prod_eq_one fun j _ => by
          split_ifs with hij
          · rw [hs i j hij.1 hij.2, zpow_zero]
          · rfl
      rw [h, if_pos h0, if_pos ⟨(hα _).1.2 h0.1, (hα _).2.2 h0.2⟩, h2, h3, hp, hp, hk, one_mul,
        show matterCoeff 8 = 1 by simp [matterCoeff], mul_one, mul_one, ← Complex.exp_ofReal_re]
      push_cast
      rfl
    · rw [h, if_neg h0, if_neg fun h => h0 ⟨(hα _).1.1 h.1, (hα _).2.1 h.2⟩]
      simp
  have h1 : reindex 1 (ghostPair (2 * r) j) p α = 1 := by
    rw [hval, if_pos ⟨rfl, rfl⟩, show t ((1 : Equiv.Perm (Fin 4)) 2) = r from rfl,
      show t ((1 : Equiv.Perm (Fin 4)) 3) = -r from rfl]
    simp [← two_mul]
  rw [← h1]
  refine Finset.single_le_sum (f := fun π => reindex π (ghostPair (2 * r) j) p α) (fun π _ => ?_)
    (Finset.mem_univ 1)
  show 0 ≤ reindex π (ghostPair (2 * r) j) p α
  rw [hval]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

end BVTheory.InnerTranslations
