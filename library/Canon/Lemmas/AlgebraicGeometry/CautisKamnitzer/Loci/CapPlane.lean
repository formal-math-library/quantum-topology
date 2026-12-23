/-
Bases of the two steps at an inserted pair in its two charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapFibre

/-!
# Bases of the two steps at an inserted pair in its two charts

Let a chain lie in the charts of the two words with a pair of letters inserted at `i`, with
coordinates `t` and `t'` of the first inserted step.  The last columns of the frame matrices of the
members `i + 1` and `i + 2` and the equations of the members `i` and `i + 1` at the inserted
coordinates give bases of the two steps in either chart.  Their pairings across the charts are `t'`,
`1`, `0` and `-t'`.  So on the line in the charts the tensor product of the first step with the dual
of the second changes by `-t' ^ 2`.

## Main results

* `CautisKamnitzer.stack_apply_last`: the coordinates of the two inserted steps.
* `CautisKamnitzer.frameForm_dotProduct`: the values of an equation of a member.
* `CautisKamnitzer.dot_planeBasis`: the pairings.
-/

noncomputable section

namespace CautisKamnitzer

open Matrix Submodule

variable {A : Type} [CommRing A] {N m i k : ℕ}

/-- The values of an equation of a member. -/
theorem frameForm_dotProduct (M : Matrix (Fin 2 × Fin N) (Fin k) A)
    (f : Fin k → Fin 2 × Fin N) (q : Fin 2 × Fin N) (x : Fin 2 × Fin N → A) :
    frameForm M f q ⬝ᵥ x = x q - ∑ r, M q r * x (f r) := by
  simp only [frameForm, sub_dotProduct, sum_dotProduct, smul_dotProduct, single_dotProduct,
    one_mul, smul_eq_mul]

/-- The coordinate of the last step of a stack. -/
theorem stack_apply_last (w : ℕ → Fin 2) (hk : k < N) (hk' : k + 1 ≤ N) :
    stack w hk' (Fin.last k) = top (isStack_stack w hk) (w k) :=
  rfl

/-- The values of a column of a frame matrix on the frame. -/
theorem IsFrameMatrix.apply_frame {L : Submodule A (Fin 2 × Fin N → A)}
    {f : Fin k → Fin 2 × Fin N} {M : Matrix (Fin 2 × Fin N) (Fin k) A}
    (hM : L.IsFrameMatrix f M) (r s : Fin k) :
    M (f r) s = (1 : Matrix (Fin k) (Fin k) A) r s := by
  rw [← hM.1]
  rfl

variable {u v v' : ℕ → Fin 2}

/-- The coordinates of the inserted pair in the other word are exchanged. -/
theorem stack_swap (hv : IsPairInsertion i u v) (hv' : IsPairInsertion i u v')
    (hne : v' i ≠ v i) (h2 : i + 2 ≤ N) :
    stack v' h2 (Fin.last (i + 1)) = stack v h2 (Fin.castSucc (Fin.last i)) ∧
      stack v' h2 (Fin.castSucc (Fin.last i)) = stack v h2 (Fin.last (i + 1)) := by
  have key : ∀ a b : ℕ → Fin 2, IsPairInsertion i u a → IsPairInsertion i u b → b i ≠ a i →
      stack b h2 (Fin.last (i + 1)) = stack a h2 (Fin.castSucc (Fin.last i)) := by
    intro a b ha hb hab
    have hba : b (i + 1) = a i := by
      have h : b (i + 1) ≠ b i := hb.2.1
      omega
    refine Prod.ext hba (Fin.ext ?_)
    show height b (i + 1) (b (i + 1)) = height a i (a i)
    rw [height_succ, hb.height_of_le le_rfl, ha.height_of_le le_rfl, hba, if_neg hab, add_zero]
  exact ⟨key v v' hv hv' hne, (key v' v hv' hv hne.symm).symm⟩

variable {L : Chain A N m}

/-- **The pairings across the two charts**: with `e`, `e'` the last columns of frame matrices and
`c`, `c'` equations at the last coordinates, `c₀ · e₀' = t'`, `c₀ · e₁' = 1`, `c₀ · e₁ = 0` and
`e₁ · c₁' = -t'`. -/
theorem dot_planeBasis (hv : IsPairInsertion i u v) (hv' : IsPairInsertion i u v')
    (hne : v' i ≠ v i) (h2 : i + 2 ≤ N) {t' : A}
    (ht' : IsStepCoord v' (show i < N by omega) L t')
    (M₀ : Matrix (Fin 2 × Fin N) (Fin i) A)
    {M₁' : Matrix (Fin 2 × Fin N) (Fin (i + 1)) A}
    (hM₁' : (L.member (i + 1)).IsFrameMatrix (stack v' (show i + 1 ≤ N by omega)) M₁')
    {M₂ : Matrix (Fin 2 × Fin N) (Fin (i + 2)) A}
    (hM₂ : (L.member (i + 2)).IsFrameMatrix (stack v h2) M₂)
    {M₂' : Matrix (Fin 2 × Fin N) (Fin (i + 2)) A}
    (hM₂' : (L.member (i + 2)).IsFrameMatrix (stack v' h2) M₂') :
    let c₀ := frameForm M₀ (stack v (show i ≤ N by omega))
      (stack v (show i + 1 ≤ N by omega) (Fin.last i))
    let c₁' := frameForm M₁' (stack v' (show i + 1 ≤ N by omega)) (stack v' h2 (Fin.last (i + 1)))
    c₀ ⬝ᵥ (fun x => M₁' x (Fin.last i)) = t' ∧ c₀ ⬝ᵥ (fun x => M₂' x (Fin.last (i + 1))) = 1 ∧
      c₀ ⬝ᵥ (fun x => M₂ x (Fin.last (i + 1))) = 0 ∧
        (fun x => M₂ x (Fin.last (i + 1))) ⬝ᵥ c₁' = -t' := by
  intro c₀ c₁'
  have hiN : i < N := by omega
  let P := stack v (show i + 1 ≤ N by omega) (Fin.last i)
  let P' := stack v h2 (Fin.last (i + 1))
  obtain ⟨hP, hP'⟩ := stack_swap hv hv' hne h2
  have hlow : stack v' hiN.le = stack (N := N) v hiN.le := by
    rw [hv.stack_of_le le_rfl, hv'.stack_of_le le_rfl]
  obtain ⟨M, hM, hstep⟩ := ht'
  have hs := isStack_stack v' hiN
  have hext : (L.member (i + 1)).IsFrameMatrix (stack v' (show i + 1 ≤ N by omega))
      (extendMatrix M (top hs (v' i)) (Chain.stepVector v' hiN M t')) := by
    rw [hstep, stack_succ v' hiN]
    refine isFrameMatrix_extend hM (lift_comp hs hM _) ?_
    rw [Chain.stepVector, lift_top hs hM, Chain.stepValues, if_pos rfl]
  obtain rfl := hM₁'.unique hext
  have hlast (x : Fin 2 × Fin N) :
      extendMatrix M (top hs (v' i)) (Chain.stepVector v' hiN M t') x (Fin.last i) =
        Chain.stepVector v' hiN M t' x := by
    simp [extendMatrix]
  have hP_top : P = top hs (v i) := by
    refine Prod.ext rfl (Fin.ext ?_)
    show height v i (v i) = height v' i (v i)
    rw [hv.height_of_le le_rfl, hv'.height_of_le le_rfl]
  have hz₁ (r : Fin i) : Chain.stepVector v' hiN M t' (stack v hiN.le r) = 0 := by
    rw [← hlow]
    exact congrFun (lift_comp hs hM _) r
  have hv'P : Chain.stepVector v' hiN M t' P = t' := by
    rw [hP_top, Chain.stepVector, lift_top hs hM, Chain.stepValues, if_neg hne.symm]
  have hcast (r : Fin i) : stack v hiN.le r = stack v h2 (Fin.castSucc (Fin.castSucc r)) := rfl
  have hcast' (r : Fin i) : stack v hiN.le r = stack v' h2 (Fin.castSucc (Fin.castSucc r)) := by
    rw [← hlow]
    rfl
  have hz₂ (r : Fin i) : M₂ (stack v hiN.le r) (Fin.last (i + 1)) = 0 := by
    rw [hcast, IsFrameMatrix.apply_frame hM₂, one_apply_ne (Fin.castSucc_lt_last _).ne]
  have hz₂' (r : Fin i) : M₂' (stack v hiN.le r) (Fin.last (i + 1)) = 0 := by
    rw [hcast', IsFrameMatrix.apply_frame hM₂', one_apply_ne (Fin.castSucc_lt_last _).ne]
  have hM₂P : M₂ P (Fin.last (i + 1)) = 0 := by
    show M₂ (stack v h2 (Fin.castSucc (Fin.last i))) _ = 0
    rw [IsFrameMatrix.apply_frame hM₂, one_apply_ne (Fin.castSucc_lt_last _).ne]
  have hM₂P' : M₂ P' (Fin.last (i + 1)) = 1 := by
    rw [IsFrameMatrix.apply_frame hM₂, one_apply_eq]
  have hM₂'P : M₂' P (Fin.last (i + 1)) = 1 := by
    show M₂' (stack v h2 (Fin.castSucc (Fin.last i))) _ = 1
    rw [← hP, IsFrameMatrix.apply_frame hM₂', one_apply_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [frameForm_dotProduct, hlast, hv'P]
    simp [hlast, hz₁]
  · rw [frameForm_dotProduct, hM₂'P]
    simp [hz₂']
  · rw [frameForm_dotProduct, hM₂P]
    simp [hz₂]
  · rw [dotProduct_comm, frameForm_dotProduct, show stack v' h2 (Fin.last (i + 1)) = P from hP,
      hM₂P, Fin.sum_univ_castSucc, hlast]
    have hz (r : Fin i) :
        M₂ (stack v' (show i + 1 ≤ N by omega) r.castSucc) (Fin.last (i + 1)) = 0 := by
      show M₂ (stack v' hiN.le r) _ = 0
      rw [hlow, hz₂]
    have hq : stack v' (show i + 1 ≤ N by omega) (Fin.last i) = P' := hP'
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add, hq, hM₂P', mul_one, zero_sub, hv'P]

end CautisKamnitzer

end
