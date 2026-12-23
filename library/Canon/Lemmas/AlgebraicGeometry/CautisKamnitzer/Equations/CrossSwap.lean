/-
The crossing correspondence between the charts of two words differing by a transposition.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.Crossing

/-!
# Crossings between neighbouring stack charts

Let the word `w'` be `w` with two different letters at `a`, `a + 1` exchanged.  From the index
`a + 2` on the stacks of `w'` are those of `w` in another order.  So for chains `L`, `L'` related by
the crossing at `a` in the charts of `w`, `w'` the coordinates outside `a`, `a + 1` agree, that of
`L'` at `a + 1` is an entry of the frame matrix of `L (a+2)`, and the coordinate `u` of `L'` at `a`
satisfies `(1 - t u) r = 0`.

## Main results

* `CautisKamnitzer.Chain.CrossRel.isStepCoord_swap`: the coordinates outside the pair agree.
* `CautisKamnitzer.Chain.CrossRel.isStepCoord_swap_succ`: the coordinate at `a + 1`.
* `CautisKamnitzer.Chain.exists_crossRel_swap_iff`: the equation.
-/

noncomputable section

namespace Submodule

open Matrix

variable {A ι κ : Type*} [CommRing A] [Fintype κ] [DecidableEq κ]

/-- The frame matrix of a frame in another order. -/
theorem IsFrameMatrix.comp_equiv {L : Submodule A (ι → A)} {s : κ → ι} {M : Matrix ι κ A}
    (h : L.IsFrameMatrix s M) (σ : κ ≃ κ) : L.IsFrameMatrix (s ∘ σ) (M.submatrix id σ) := by
  refine ⟨?_, ?_⟩
  · rw [submatrix_submatrix, show (id ∘ s ∘ σ : κ → ι) = s ∘ σ from rfl,
      show (σ ∘ id : κ → κ) = σ from rfl, show M.submatrix (s ∘ σ) σ =
        (M.submatrix s id).submatrix σ σ from rfl, h.1, submatrix_one_equiv]
  · rw [h.2]
    ext v
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b ∘ σ, by rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id, Function.comp_id]⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b ∘ σ.symm, by rw [submatrix_mulVec_equiv, Function.comp_id]⟩

end Submodule

namespace CautisKamnitzer

open Submodule Matrix

variable {A : Type} [CommRing A] {N n a k : ℕ} {w w' : ℕ → Fin 2}

/-- `w'` is `w` with two different letters at `a` and `a + 1` exchanged. -/
def IsLetterSwap (a : ℕ) (w w' : ℕ → Fin 2) : Prop :=
  w (a + 1) ≠ w a ∧ w' a = w (a + 1) ∧ w' (a + 1) = w a ∧
    ∀ i, i ≠ a → i ≠ a + 1 → w' i = w i

namespace IsLetterSwap

/-- The exchanged word exchanges back. -/
theorem symm (h : IsLetterSwap a w w') : IsLetterSwap a w' w :=
  ⟨by rw [h.2.1, h.2.2.1]; exact Ne.symm h.1, h.2.2.1.symm, h.2.1.symm,
    fun i hi hi' => (h.2.2.2 i hi hi').symm⟩

/-- Up to `a` the heights agree. -/
theorem height_of_le (h : IsLetterSwap a w w') (hk : k ≤ a) : height w' k = height w k := by
  funext c
  rw [height, height]
  refine congrArg Finset.card (Finset.filter_congr fun l hl => ?_)
  have := Finset.mem_range.1 hl
  rw [h.2.2.2 l (by omega) (by omega)]

/-- From `a + 2` on the heights agree. -/
theorem height_of_ge (h : IsLetterSwap a w w') (hk : a + 2 ≤ k) : height w' k = height w k := by
  induction k, hk using Nat.le_induction with
  | base =>
    funext c
    rw [height_succ, height_succ, height_succ, height_succ, congrFun (h.height_of_le le_rfl) c,
      h.2.1, h.2.2.1]
    split_ifs <;> omega
  | succ k hk ih =>
    funext c
    rw [height_succ, height_succ, ih, h.2.2.2 k (by omega) (by omega)]

/-- Up to `a` the stacks agree. -/
theorem stack_of_le (h : IsLetterSwap a w w') (hk : k ≤ a) (hkN : k ≤ N) :
    stack (N := N) w' hkN = stack w hkN := by
  funext l
  have hl : w' l = w l := h.2.2.2 l (by omega) (by omega)
  exact Prod.ext hl (Fin.ext (by
    show height w' l (w' l) = height w l (w l)
    rw [h.height_of_le (by omega), hl]))

/-- From `a + 2` on the stacks agree up to the order. -/
theorem stack_of_ge (h : IsLetterSwap a w w') (hk : a + 2 ≤ k) (hkN : k ≤ N) :
    stack (N := N) w' hkN =
      stack w hkN ∘ Equiv.swap (⟨a, by omega⟩ : Fin k) ⟨a + 1, by omega⟩ := by
  funext l
  rw [Function.comp_apply]
  rcases eq_or_ne l ⟨a, by omega⟩ with rfl | h0
  · rw [Equiv.swap_apply_left]
    refine Prod.ext h.2.1 (Fin.ext ?_)
    show height w' a (w' a) = height w (a + 1) (w (a + 1))
    rw [h.height_of_le le_rfl, h.2.1, height_succ, if_neg (Ne.symm h.1), add_zero]
  rcases eq_or_ne l ⟨a + 1, by omega⟩ with rfl | h1
  · rw [Equiv.swap_apply_right]
    refine Prod.ext h.2.2.1 (Fin.ext ?_)
    show height w' (a + 1) (w' (a + 1)) = height w a (w a)
    rw [height_succ, h.2.1, h.2.2.1, if_neg h.1, add_zero, h.height_of_le le_rfl]
  · have hla : (l : ℕ) ≠ a := fun e => h0 (Fin.ext e)
    have hla1 : (l : ℕ) ≠ a + 1 := fun e => h1 (Fin.ext e)
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
    have hl : w' l = w l := h.2.2.2 l hla hla1
    refine Prod.ext hl (Fin.ext ?_)
    show height w' l (w' l) = height w l (w l)
    rcases lt_or_ge (l : ℕ) a with hlt | hge
    · rw [h.height_of_le hlt.le, hl]
    · rw [h.height_of_ge (by omega), hl]

/-- A member framed by one of the stacks is framed by the other, away from the index `a + 1`. -/
theorem isFramed (h : IsLetterSwap a w w') (hk : k ≠ a + 1) (hkN : k ≤ N)
    {S : Submodule A (Fin 2 × Fin N → A)} (hS : S.IsFramed (stack w hkN)) :
    S.IsFramed (stack w' hkN) := by
  rcases le_or_gt k a with hle | hgt
  · rwa [h.stack_of_le hle]
  · obtain ⟨M, hM⟩ := hS
    rw [h.stack_of_ge (by omega)]
    exact ⟨_, hM.comp_equiv _⟩

end IsLetterSwap

namespace Chain

/-- Chains related by a crossing, in the charts of exchanged words, have the same coordinates
outside the exchanged places. -/
theorem CrossRel.isStepCoord_swap {hn : n ≤ N} {L L' : Chain A N n} (h : CrossRel a L L')
    (hw : IsLetterSwap a w w') (hL' : L'.IsFramedBy (stackFrame w' hn)) (hk : k < n)
    (hka : k ≠ a) (hka1 : k ≠ a + 1) {t : A} (ht : IsStepCoord w (hk.trans_le hn) L t) :
    IsStepCoord w' (hk.trans_le hn) L' t := by
  obtain ⟨M, hM, e⟩ := ht
  have hkN : k < N := hk.trans_le hn
  obtain ⟨M', hM'⟩ := hL'.isFramed_member hk.le
  have hm := h k hk.le hka1
  have hm' := h (k + 1) hk (by omega)
  refine ⟨M', hM', ?_⟩
  rw [← hm', e, hm]
  have hs := isStack_stack w hkN
  have hs' := isStack_stack w' hkN
  have hheight : height w' k = height w k := by
    rcases lt_or_ge k a with hlt | hge
    · exact hw.height_of_le hlt.le
    · exact hw.height_of_ge (by omega)
  have hker := L'.member_le_ker_shift_pow hk.le
  have hv : stepVector w' hkN M' t = stepVector w hkN M t := by
    have h0 : stepVector w' hkN M' t ∘ stack w hkN.le = 0 := funext fun l => by
      have hl := hs.2.1 l
      rw [← hheight] at hl
      obtain ⟨l', hl'⟩ := hs'.2.2 (stack w hkN.le l).1 (stack w hkN.le l).2 hl
      rw [Function.comp_apply, show stack w hkN.le l = stack w' hkN.le l' by rw [hl']]
      exact congrFun (lift_comp hs' hM' _) l'
    rw [eq_lift_of_shift_mem hs hM (hm ▸ hker) hkN (v := stepVector w' hkN M' t)
      (hm ▸ shift_lift_mem hM' hker hkN _) h0]
    show lift M _ _ _ = lift M _ _ _
    congr 1
    funext c
    rw [show top hs c = top hs' c from Prod.ext rfl (Fin.ext (congrFun hheight c).symm),
      stepVector, lift_top hs' hM', hw.2.2.2 k hka hka1]
  rw [hv]

/-- In the chart of the exchanged word the coordinate at `a + 1` is an entry of the frame matrix of
the member of index `a + 2`. -/
theorem CrossRel.isStepCoord_swap_succ {hn : n ≤ N} {L L' : Chain A N n} (h : CrossRel a L L')
    (hw : IsLetterSwap a w w') (hL' : L'.IsFramedBy (stackFrame w' hn)) (ha : a + 2 ≤ n)
    {M₂ : Matrix (Fin 2 × Fin N) (Fin (a + 2)) A}
    (hM₂ : (L.member (a + 2)).IsFrameMatrix (stack w (show a + 2 ≤ N by omega)) M₂) :
    IsStepCoord w' (show a + 1 < N by omega) L'
      (M₂ (top (isStack_stack w' (show a + 1 < N by omega)) (1 - w' (a + 1))) ⟨a, by omega⟩) := by
  have ha1 : a + 1 < N := by omega
  obtain ⟨t', M', hM', e'⟩ := exists_isStepCoord hL' (k := a + 1) ha
  have hs' := isStack_stack w' ha1
  refine ⟨M', hM', ?_⟩
  have hM₂' : (L'.member (a + 2)).IsFrameMatrix (stack w' (show a + 2 ≤ N by omega))
      (M₂.submatrix id (Equiv.swap (⟨a, by omega⟩ : Fin (a + 2)) ⟨a + 1, by omega⟩)) := by
    rw [hw.stack_of_ge le_rfl, ← h (a + 2) ha (by omega)]
    exact hM₂.comp_equiv _
  have hframe : (L'.member (a + 2)).IsFrameMatrix (stack w' (show a + 2 ≤ N by omega))
      (extendMatrix M' (top hs' (w' (a + 1))) (stepVector w' ha1 M' t')) := by
    rw [show L'.member (a + 2) = _ from e', stack_succ w' ha1]
    exact isFrameMatrix_extend hM' (lift_comp hs' hM' _)
      (by rw [stepVector, lift_top hs' hM', stepValues, if_pos rfl])
  have hcol := congrFun (congrFun (hM₂'.unique hframe) (top hs' (1 - w' (a + 1)))) (Fin.last _)
  rw [extendMatrix, Matrix.of_apply, Fin.snoc_last, stepVector, lift_top hs' hM', stepValues,
    if_neg (by omega), submatrix_apply, id, show Fin.last (a + 1) = (⟨a + 1, by omega⟩ :
      Fin (a + 2)) from rfl, Equiv.swap_apply_right] at hcol
  rw [hcol]
  exact e'

/-- A chain related to a chain in one chart lies in the other when its changed member does. -/
theorem CrossRel.isFramedBy_swap {hn : n ≤ N} {L L' : Chain A N n} (h : CrossRel a L L')
    (hw : IsLetterSwap a w w') (hL : L.IsFramedBy (stackFrame w hn)) (ha : a + 1 ≤ n) {u : A}
    (hu : IsStepCoord w' (show a < N by omega) L' u) : L'.IsFramedBy (stackFrame w' hn) := by
  refine isFramedBy_of_member fun k hk => ?_
  rcases eq_or_ne k (a + 1) with rfl | hka
  · exact isFramed_succ_of_isStepCoord hu
  · rw [← h k hk hka]
    exact hw.isFramed hka _ (hL.isFramed_member hk)

/-- **The equation of a crossing between exchanged charts.** -/
theorem exists_crossRel_swap_iff {hn : n ≤ N} {L : Chain A N n} (hw : IsLetterSwap a w w')
    (hL : L.IsFramedBy (stackFrame w hn)) (ha : a + 2 ≤ n)
    {M₀ : Matrix (Fin 2 × Fin N) (Fin a) A}
    (hM₀ : (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) M₀) {t t₁ : A}
    (ht : IsStepCoord w (show a < N by omega) L t)
    (ht₁ : IsStepCoord w (show a + 1 < N by omega) L t₁) (u : A) :
    (∃ L' : Chain A N n, CrossRel a L L' ∧ IsStepCoord w' (show a < N by omega) L' u) ↔
      (1 - t * u) * capEquation w (show a < N by omega) M₀ t₁ = 0 := by
  have ha0 : a < N := by omega
  have hs := isStack_stack w ha0
  have hwa : w' a = 1 - w a := by have := hw.1; have := hw.2.1; omega
  have hx : stepVector w' ha0 M₀ u = u • stepVector w ha0 M₀ t +
      (1 - t * u) • lift M₀ (stack w ha0.le) (height w a) (Pi.single (1 - w a) 1) := by
    rw [stepVector, stepVector, hw.stack_of_le le_rfl, hw.height_of_le le_rfl, ← map_smul,
      ← map_smul, ← map_add]
    congr 1
    funext c
    rcases eq_or_ne c (w a) with h | h
    · simp [stepValues, hwa, h, show ¬ w a = 1 - w a by omega]
    · simp only [stepValues, hwa, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        show c = 1 - w a by omega, if_true, show ¬ 1 - w a = w a by omega, if_false,
        Pi.single_eq_same]
      ring
  rw [← exists_crossRel_line_iff hL ha hM₀ ht ht₁ u (1 - t * u) (top hs (1 - w a)) hx
    (by rw [stepVector, hw.stack_of_le le_rfl, hw.height_of_le le_rfl, lift_top hs hM₀, stepValues,
      if_pos hwa.symm])]
  refine exists_congr fun L' => and_congr_right fun h => ?_
  rw [IsStepCoord, ← h a (by omega) (by omega), hw.stack_of_le le_rfl]
  exact ⟨fun ⟨Q, hQ, e⟩ => hQ.unique hM₀ ▸ e, fun e => ⟨M₀, hM₀, e⟩⟩

end Chain

end CautisKamnitzer
