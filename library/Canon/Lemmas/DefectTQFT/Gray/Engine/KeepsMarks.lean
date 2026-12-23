/-
Composites and inverses of maps that keep marks.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Pictured
import Canon.Lemmas.DefectTQFT.PL.AffinePiece

/-!
# Composites and inverses of maps that keep marks

A map that keeps marks is affine on a smaller tuple inside every tuple, and orientation values
are multiplicative, so composites keep marks. An inverse keeps marks when the source is tame, as
then a tuple with a value comes from one with a value.

## Main results

* `DefectTQFT.KeepsMarks.trans`
* `DefectTQFT.KeepsMarks.symm`
* `DefectTQFT.KeepsMarks.mono`
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u} {T S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {X Y : Set (Fin 3 → ℝ)}
  {μ μ' μ'' : (Fin 3 → ℝ) → Mark L}

/-- Marks kept on a set are kept on its parts. -/
theorem KeepsMarks.mono (hT : KeepsMarks T Y μ μ') (h : X ⊆ Y) : KeepsMarks T X μ μ' where
  isPiecewiseAffine := hT.isPiecewiseAffine
  isPiecewiseAffine_symm := hT.isPiecewiseAffine_symm
  stratum_eq v hv := hT.stratum_eq v (h hv)
  pos σ k q hq := hT.pos σ k q fun w hw => ⟨h (hq w hw).1, (hq w hw).2⟩

/-- A piecewise affine map is affine on a tuple with positive weights in any tuple. -/
theorem exists_affine_subtuple (hT : IsPiecewiseAffine T) {k : ℕ} (hk : 0 < k)
    (q : Fin k → Fin 3 → ℝ) :
    ∃ W : Matrix (Fin k) (Fin k) ℝ, W.det ≠ 0 ∧ (∀ i, ∑ j, W i j = 1) ∧ (∀ i j, 0 < W i j) ∧
      ∀ w ∈ stdSimplex ℝ (Fin k), T (∑ i, w i • ∑ j, W i j • q j) =
        ∑ i, w i • T (∑ j, W i j • q j) := by
  let a : (Fin k → ℝ) →ₗ[ℝ] Fin 3 → ℝ := Fintype.linearCombination ℝ q
  have hF : Continuous fun w : stdSimplex ℝ (Fin k) => T (a w.1) :=
    T.continuous.comp (a.continuous_of_finiteDimensional.comp continuous_subtype_val)
  have hPL : ∀ w : stdSimplex ℝ (Fin k),
      PL.IsAffineSelectionAt Subtype.val (fun w : stdSimplex ℝ (Fin k) => T (a w.1)) w := fun w =>
    (hT.isAffineSelectionAt (a w.1)).comp (f' := fun w : stdSimplex ℝ (Fin k) => a w.1)
      (PL.isAffineSelectionAt_of_eventually_eq_affine a.toAffineMap
        (Filter.Eventually.of_forall fun _ => rfl))
      (a.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousAt
  obtain ⟨r, _, hdet, hr⟩ := exists_affine_piece hk (fun w => T (a w.1)) Finset.univ
    (fun _ v hv => absurd (Finset.mem_univ v) hv) hF hPL
  refine ⟨Matrix.of fun i j => (r i).1 j, hdet, fun i => (r i).2.2, fun i j => ?_, fun w hw => ?_⟩
  · obtain ⟨x, hx, hx1, -⟩ := hr _ (single_mem_stdSimplex ℝ i)
    obtain rfl : x = r i := Subtype.ext (by
      rw [hx1, Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp)
    exact hx j
  · obtain ⟨x, -, hx1, hx2, -⟩ := hr w hw
    simp only [a, Fintype.linearCombination_apply] at hx2
    simp only [Matrix.of_apply]
    rw [← hx2, hx1, sum_smul_sum w (fun i => (r i).1) q]

/-- Composites keep marks. -/
theorem KeepsMarks.trans (hT : KeepsMarks T X μ μ') (hS : KeepsMarks S Y μ' μ'')
    (hXY : MapsTo T X Y) (hvol : IsVolume X (markLabel μ) (markVolume μ fun _ => []))
    (hvol' : IsVolume ((T.trans S) '' X) (markLabel μ'') (markVolume μ'' fun _ => [])) :
    KeepsMarks (T.trans S) X μ μ'' where
  isPiecewiseAffine := hS.isPiecewiseAffine.comp hT.isPiecewiseAffine
  isPiecewiseAffine_symm := hT.isPiecewiseAffine_symm.comp hS.isPiecewiseAffine_symm
  stratum_eq v hv := (hS.stratum_eq _ (hXY hv)).trans (hT.stratum_eq v hv)
  pos := by
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    obtain ⟨W, hdet, hsum, hpos, haff⟩ := exists_affine_subtuple hT.isPiecewiseAffine
      (Nat.succ_pos k) q
    set p := fun i => ∑ j, W i j • q j with hp
    have mem : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), ∑ i, w i • W i ∈ stdSimplex ℝ (Fin (k + 1)) :=
      fun w hw => (convex_stdSimplex ℝ _).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => ⟨fun j => (hpos i j).le, hsum i⟩
    have e : ∀ w : Fin (k + 1) → ℝ, ∑ i, w i • p i = ∑ l, (∑ i, w i • W i) l • q l :=
      fun w => sum_smul_sum w W q
    have hp' : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), ∑ i, w i • p i ∈ X ∧
        (μ (∑ i, w i • p i)).stratum = σ := fun w hw => by
      rw [e w]; exact ⟨(hq _ (mem w hw)).1, (hq _ (mem w hw)).2.1⟩
    have hST : ∀ i, S (T (p i)) = ∑ j, W i j • S (T (q j)) := fun i =>
      (hq _ ⟨fun j => (hpos i j).le, hsum i⟩).2.2
    have v₁ : markVolume μ (fun _ => []) (k + 1) p =
        W.det * markVolume μ (fun _ => []) (k + 1) q :=
      hvol σ (k + 1) q W (fun w hw _ => ⟨(hq w hw).1, congrArg some (hq w hw).2.1⟩) hsum hpos
    have v₂ : markVolume μ'' (fun _ => []) (k + 1) (fun i => S (T (p i))) =
        W.det * markVolume μ'' (fun _ => []) (k + 1) fun j => S (T (q j)) := by
      simp only [hST]
      refine hvol' σ (k + 1) (fun j => S (T (q j))) W (fun w hw _ => ?_) hsum hpos
      rw [show ∑ a, w a • S (T (q a)) = (T.trans S) (∑ a, w a • q a) from (hq w hw).2.2.symm]
      exact ⟨mem_image_of_mem _ (hq w hw).1, congrArg some
        ((hS.stratum_eq _ (hXY (hq w hw).1)).trans ((hT.stratum_eq _ (hq w hw).1).trans
          (hq w hw).2.1))⟩
    have h₁ := hT.pos σ (k + 1) p (fun w hw => ⟨(hp' w hw).1, (hp' w hw).2, haff w hw⟩)
      (v₁ ▸ mul_ne_zero hdet h0)
    have h₂ := hS.pos σ (k + 1) (fun i => T (p i)) (fun w hw => by
      rw [← haff w hw]
      refine ⟨hXY (hp' w hw).1, (hT.stratum_eq _ (hp' w hw).1).trans (hp' w hw).2, ?_⟩
      show S (T (∑ i, w i • p i)) = ∑ i, w i • S (T (p i))
      simp only [hST, e w]
      exact (hq _ (mem w hw)).2.2.trans (sum_smul_sum w W _).symm) (right_ne_zero_of_mul h₁.ne')
    have h := mul_pos h₁ h₂
    rw [v₁, v₂] at h
    show 0 < markVolume μ (fun _ => []) (k + 1) q *
      markVolume μ'' (fun _ => []) (k + 1) fun j => S (T (q j))
    refine pos_of_mul_pos_right (a := (W.det * markVolume μ' (fun _ => []) (k + 1)
      fun i => T (p i)) ^ 2) ?_ (sq_nonneg _)
    calc (0 : ℝ) < _ := h
      _ = _ := by ring

/-- Only frames of the dimension of the stratum have a value. -/
theorem Mark.length_of_orientValue_ne_zero (m : Mark L) {vs : List (Fin 3 → ℝ)}
    (h : m.orientValue vs ≠ 0) : vs.length = m.stratum.1 := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> cases m <;>
    first | exact absurd rfl h | rfl

/-- A tuple with a value is independent. -/
theorem eq_zero_of_markVolume_ne_zero {k : ℕ} {q : Fin k → Fin 3 → ℝ}
    (h : markVolume μ (fun _ => []) k q ≠ 0) (b : Fin k → ℝ) (hb : ∑ a, b a = 0)
    (hq : ∑ a, b a • q a = 0) : b = 0 := by
  classical
  rcases k with _ | k
  · exact funext fun a => a.elim0
  by_contra hne
  set v : Fin k → Fin 3 → ℝ := fun a => q a.succ - q 0
  set c : Fin k → ℝ := fun a => b a.succ
  have hb0 : b 0 = -∑ a, c a := by rw [Fin.sum_univ_succ] at hb; linarith
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra hn
    simp only [not_exists, ne_eq, not_not] at hn
    exact hne (funext fun a => by cases a using Fin.cases with
      | zero => simp [hb0, hn]
      | succ a => exact hn a)
  have hcv : ∑ a, c a • v a = 0 := by
    rw [Fin.sum_univ_succ, hb0] at hq
    rw [← hq]
    simp [v, c, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    abel
  set m := μ (∑ a, ((k : ℝ) + 1)⁻¹ • q a)
  have key : ∀ d : Fin k → ℝ, ∑ a, d a • v a = 0 →
      m.orientValue (List.ofFn (fun a => if a = i then 0 else v a) ++ []) =
        d i * m.orientValue (List.ofFn v ++ []) := fun d hd => by
    have hrow : (fun r => ∑ j, Matrix.updateRow (1 : Matrix (Fin k) (Fin k) ℝ) i d r j • v j) =
        fun a => if a = i then 0 else v a := funext fun r => by
      by_cases hr : r = i
      · subst hr; simp [hd]
      · simp [hr, Matrix.one_apply]
    have hdet : (Matrix.updateRow (1 : Matrix (Fin k) (Fin k) ℝ) i d).det = d i := by
      rw [show d = ∑ j, d j • (1 : Matrix (Fin k) (Fin k) ℝ) j from funext fun r => by
        simp [Finset.sum_apply, Matrix.one_apply], Matrix.det_updateRow_sum]
      simp [Finset.sum_apply, Matrix.one_apply]
    rw [← hrow, Mark.orientValue_linearChange, hdet]
  have h₀ := key 0 (by simp)
  rw [key c hcv, Pi.zero_apply, zero_mul, mul_eq_zero] at h₀
  exact h (h₀.resolve_left hi)

/-- An inverse keeps marks if the source is tame. -/
theorem KeepsMarks.symm (hT : KeepsMarks T X μ μ') (htame : IsTame X μ (fun _ => []) 0)
    (hY : T '' X = Y) : KeepsMarks T.symm Y μ' μ where
  isPiecewiseAffine := hT.isPiecewiseAffine_symm
  isPiecewiseAffine_symm := hT.isPiecewiseAffine
  stratum_eq := by
    subst hY
    rintro _ ⟨v, hv, rfl⟩
    rw [T.symm_apply_apply, hT.stratum_eq v hv]
  pos := by
    subst hY
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    set p := fun a => T.symm (q a)
    have hTp : (fun a => T (p a)) = q := funext fun a => T.apply_symm_apply (q a)
    have hp : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), (∑ a, w a • p a) ∈ X ∧
        (μ (∑ a, w a • p a)).stratum = σ ∧ T (∑ a, w a • p a) = ∑ a, w a • T (p a) := by
      intro w hw
      obtain ⟨⟨v, hv, hve⟩, hs, haff⟩ := hq w hw
      rw [← haff, show T.symm (∑ a, w a • q a) = v by rw [← hve, T.symm_apply_apply]]
      refine ⟨hv, ?_, ?_⟩
      · rwa [← hT.stratum_eq v hv, hve]
      · rw [hve]
        exact Finset.sum_congr rfl fun a _ => by rw [show T (p a) = q a from congrFun hTp a]
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    have hdim : k + 1 + 0 = σ.1 + 1 := by
      have h := Mark.length_of_orientValue_ne_zero _ h0
      simp only [List.length_append, List.length_ofFn, List.length_nil, add_zero,
        (hq _ he).2.1] at h
      omega
    have hne := htame.ne_zero σ (k + 1) p (Nat.succ_pos k) hdim
      (fun w hw _ => ⟨(hp w hw).1, (hp w hw).2.1⟩) fun b hb hbp => by
        refine eq_zero_of_markVolume_ne_zero h0 b hb ?_
        set t : ℝ := ((k : ℝ) + 1)⁻¹ / (∑ i, |b i| + 1)
        have hS : (0 : ℝ) < ∑ i, |b i| + 1 :=
          add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => abs_nonneg (b i)) one_pos
        have ht : 0 < t := div_pos (by positivity) hS
        set e : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
        have he' : e + t • b ∈ stdSimplex ℝ (Fin (k + 1)) := by
          refine ⟨fun i => ?_, by
            simp [Finset.sum_add_distrib, ← Finset.mul_sum, hb, e]; field_simp⟩
          have h1 : |b i| ≤ ∑ j, |b j| + 1 := (Finset.single_le_sum (fun j _ => abs_nonneg (b j))
            (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
          have h2 : t * |b i| ≤ ((k : ℝ) + 1)⁻¹ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hS]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          show 0 ≤ ((k : ℝ) + 1)⁻¹ + t * b i
          nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (b i)) ht.le]
        have hb1 := (hp _ he').2.2
        have hb2 := (hp _ he).2.2
        have split : ∀ r : Fin (k + 1) → Fin 3 → ℝ,
            ∑ a, (e + t • b) a • r a = ∑ a, e a • r a + t • ∑ a, b a • r a := fun r => by
          simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
        rw [split p, hbp, smul_zero, add_zero, split, hb2] at hb1
        rw [← hTp]
        simpa [ht.ne', funext_iff] using hb1
    have h := hT.pos σ (k + 1) p hp hne
    rw [hTp, mul_comm] at h
    exact h

end DefectTQFT

end
