/-
Triangular homeomorphisms of space.
-/
import Canon.Lemmas.DefectTQFT.Gray.AxisOrientation
import Canon.Lemmas.DefectTQFT.Gray.Engine.Flat
import Canon.Lemmas.DefectTQFT.Gray.Grid.Margin

/-!
# Triangular homeomorphisms of space

A piecewise affine homeomorphism of space is triangular when it moves the level increasingly by
itself, at each level the middle coordinate increasingly, and on each line along the first axis
the height increasingly. Such maps form a group containing the axis maps; they carry lines along
the first axis to such lines and keep the orientations that marks prescribe, so they keep every
picture that they carry along.

## Main definitions and results

* `DefectTQFT.IsTriangular`, `DefectTQFT.IsTriangular.trans`, `DefectTQFT.IsTriangular.symm`.
* `DefectTQFT.IsTriangular.keepsMarks`.
* `DefectTQFT.exists_triangular`: triangular maps from their three components.
-/

noncomputable section

open Function Set Matrix

namespace DefectTQFT

universe u

/-- A piecewise affine homeomorphism that moves each coordinate increasingly where the later
coordinates are fixed. -/
structure IsTriangular (T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) : Prop where
  isPiecewiseAffine : IsPiecewiseAffine T
  isPiecewiseAffine_symm : IsPiecewiseAffine T.symm
  le_iff : ∀ i q r, (∀ j, i < j → q j = r j) → (T q i ≤ T r i ↔ q i ≤ r i)

namespace IsTriangular

variable {T T' : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}

/-- Where the later coordinates agree, a coordinate of the images agrees exactly if that of the
points does. -/
theorem eq_iff (h : IsTriangular T) (i : Fin 3) (q r : Fin 3 → ℝ)
    (e : ∀ j, i < j → q j = r j) : T q i = T r i ↔ q i = r i := by
  simp only [le_antisymm_iff, h.le_iff i q r e, h.le_iff i r q fun j hj => (e j hj).symm]

/-- Where the later coordinates agree, a coordinate of the images is smaller exactly if that of
the points is. -/
theorem lt_iff (h : IsTriangular T) (i : Fin 3) (q r : Fin 3 → ℝ)
    (e : ∀ j, i < j → q j = r j) : T q i < T r i ↔ q i < r i := by
  simp only [lt_iff_not_ge, h.le_iff i r q fun j hj => (e j hj).symm]

/-- A coordinate of the image only depends on the same and the later coordinates. -/
theorem apply_eq (h : IsTriangular T) (i : Fin 3) (q r : Fin 3 → ℝ)
    (e : ∀ j, i ≤ j → q j = r j) : T q i = T r i :=
  (h.eq_iff i q r fun j hj => e j hj.le).2 (e i le_rfl)

/-- Points whose images agree from a coordinate on agree there. -/
theorem apply_symm_eq (h : IsTriangular T) (i : Fin 3) (q r : Fin 3 → ℝ)
    (e : ∀ j, i ≤ j → T q j = T r j) : q i = r i := by
  have k2 : T q 2 = T r 2 → q 2 = r 2 := fun e => (h.eq_iff 2 q r fun j hj => by omega).1 e
  have k1 : T q 2 = T r 2 → T q 1 = T r 1 → q 1 = r 1 := fun e e' =>
    (h.eq_iff 1 q r fun j hj => by fin_cases j <;> simp at hj ⊢; exact k2 e).1 e'
  fin_cases i
  · exact (h.eq_iff 0 q r fun j hj => by
      fin_cases j <;> simp at hj ⊢
      exacts [k1 (e 2 (by decide)) (e 1 (by decide)), k2 (e 2 (by decide))]).1 (e 0 le_rfl)
  · exact k1 (e 2 (by decide)) (e 1 le_rfl)
  · exact k2 (e 2 le_rfl)

/-- The inverse of a triangular map is triangular. -/
theorem symm (h : IsTriangular T) : IsTriangular T.symm where
  isPiecewiseAffine := h.isPiecewiseAffine_symm
  isPiecewiseAffine_symm := h.isPiecewiseAffine
  le_iff i q r e := by
    have := h.le_iff i (T.symm q) (T.symm r) fun j hj => h.apply_symm_eq j _ _ fun l hl => by
      simpa using e l (hj.trans_le hl)
    simpa using this.symm

/-- Composites of triangular maps are triangular. -/
theorem trans (h : IsTriangular T) (h' : IsTriangular T') : IsTriangular (T.trans T') where
  isPiecewiseAffine := h'.isPiecewiseAffine.comp h.isPiecewiseAffine
  isPiecewiseAffine_symm := h.isPiecewiseAffine_symm.comp h'.isPiecewiseAffine_symm
  le_iff i q r e := (h'.le_iff i (T q) (T r) fun j hj =>
    h.apply_eq j q r fun l hl => e l (hj.trans_le hl)).trans (h.le_iff i q r e)

variable {L : Fin 4 → Type u}

/-- A triangular map keeps the orientation that a mark gives to a tuple on which it is affine. -/
theorem orientValue_pos (h : IsTriangular T) (m : Mark L) {k : ℕ}
    (q : Fin (k + 1) → Fin 3 → ℝ)
    (haff : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), T (∑ a, w a • q a) = ∑ a, w a • T (q a))
    (h0 : m.orientValue (List.ofFn fun i : Fin k => q i.succ - q 0) ≠ 0) :
    0 < m.orientValue (List.ofFn fun i : Fin k => q i.succ - q 0) *
      m.orientValue (List.ofFn fun i : Fin k => T (q i.succ) - T (q 0)) := by
  have hd : ∀ (i : Fin 3) (p r : Fin 3 → ℝ), (∀ j, i ≤ j → p j = r j) → T p i = T r i := h.apply_eq
  have hmono : ∀ (i : Fin 3) (p : Fin 3 → ℝ),
      StrictMono fun t : ℝ => T (p + t • Pi.single i 1) i := fun i p t t' ht =>
    (h.lt_iff i _ _ fun j hj => by simp [hj.ne']).2 (by simpa using ht)
  rcases k with _ | _ | _ | _ | k
  · cases m <;> simp [Mark.orientValue] at h0 ⊢
  · cases m <;> simp [Mark.orientValue] at h0 ⊢
    have key := fun a b : Fin 2 => h.lt_iff 2 (q a) (q b) fun j hj => absurd hj (by omega)
    rw [mul_mul_mul_comm]
    refine mul_pos (mul_self_pos.2 (by simp)) ?_
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact mul_pos_of_neg_of_neg h1 (sub_neg.2 ((key 1 0).2 (sub_neg.1 h1)))
    · exact mul_pos h1 (sub_pos.2 ((key 0 1).2 (sub_pos.1 h1)))
  · cases m with
    | surface x =>
      set p : Fin 3 → Fin 2 → ℝ := fun a => ![q a 1, q a 2]
      set p' : Fin 3 → Fin 2 → ℝ := fun a => ![T (q a) 1, q a 2]
      have hv : ∀ r : Fin 3 → Fin 3 → ℝ,
          Mark.orientValue (L := L) (.surface x) (List.ofFn fun i : Fin 2 => r i.succ - r 0) =
            -((x.2 : ℤ) : ℝ) *
              (Matrix.of fun i : Fin 2 => ![r i.succ 1, r i.succ 2] - ![r 0 1, r 0 2]).det := by
        intro r
        simp [Mark.orientValue, det_fin_two]
        ring
      rw [hv q] at h0 ⊢
      rw [hv fun a => T (q a)]
      obtain ⟨hx, hdet⟩ := mul_ne_zero_iff.1 h0
      have step₁ := det_updateCol_pos p 0 (f := fun r => T ![0, r 0, r 1] 1)
        (fun w hw => by
          have e := congrFun (haff w hw) 1
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
          rw [hd 1 _ (∑ a, w a • q a) fun j hj => by
            fin_cases j <;> simp at hj <;> simp [p, Finset.sum_apply], e]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hd 1 ![0, p a 0, p a 1] (q a) fun j hj => by fin_cases j <;> simp at hj <;> simp [p]])
        (fun r t t' ht => by
          refine (h.lt_iff 1 _ _ fun j hj => ?_).2 ?_
          · fin_cases j <;> simp at hj ⊢
          · simpa using ht) hdet
      have h1 : (Matrix.of fun i : Fin 2 => p i.succ - p 0).updateCol 0
          (fun i => T ![0, p i.succ 0, p i.succ 1] 1 - T ![0, p 0 0, p 0 1] 1) =
          Matrix.of fun i : Fin 2 => p' i.succ - p' 0 := by
        have e : ∀ a, T ![0, p a 0, p a 1] 1 = T (q a) 1 := fun a =>
          hd 1 _ (q a) fun j hj => by fin_cases j <;> simp at hj <;> simp [p]
        ext i j; fin_cases j <;> simp [p, p'] at e ⊢; simp [e]
      rw [h1] at step₁
      have step₂ := det_updateCol_pos p' 1 (f := fun r => T ![0, 0, r 1] 2)
        (fun w hw => by
          have e := congrFun (haff w hw) 2
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
          rw [hd 2 _ (∑ a, w a • q a) fun j hj => by
            fin_cases j <;> simp at hj; simp [p', Finset.sum_apply], e]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hd 2 ![0, 0, p' a 1] (q a) fun j hj => by fin_cases j <;> simp at hj; simp [p']])
        (fun r t t' ht => by
          refine (h.lt_iff 2 _ _ fun j hj => absurd hj (by omega)).2 ?_
          simpa using ht)
        (right_ne_zero_of_mul step₁.ne')
      have h2 : (Matrix.of fun i : Fin 2 => p' i.succ - p' 0).updateCol 1
          (fun i => T ![0, 0, p' i.succ 1] 2 - T ![0, 0, p' 0 1] 2) =
          Matrix.of fun i : Fin 2 =>
            ![T (q i.succ) 1, T (q i.succ) 2] - ![T (q 0) 1, T (q 0) 2] := by
        have e : ∀ a, T ![0, 0, p' a 1] 2 = T (q a) 2 := fun a =>
          hd 2 _ (q a) fun j hj => by fin_cases j <;> simp at hj; simp [p']
        ext i j; fin_cases j <;> simp [p'] at e ⊢; simp [e]
      rw [h2] at step₂
      rw [mul_mul_mul_comm]
      refine mul_pos (mul_self_pos.2 hx) ?_
      rcases lt_or_gt_of_ne hdet with h' | h'
      · exact mul_pos_of_neg_of_neg h' (by nlinarith [step₁, step₂])
      · exact mul_pos h' (by nlinarith [step₁, step₂])
    | _ => simp [Mark.orientValue] at h0
  · cases m with
    | bulk v =>
      have hv : ∀ r : Fin 4 → Fin 3 → ℝ,
          Mark.orientValue (L := L) (.bulk v) (List.ofFn fun i : Fin 3 => r i.succ - r 0) =
            (Matrix.of fun i : Fin 3 => r i.succ - r 0).det := by
        intro r
        simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue]
        congr 1
        ext i j
        fin_cases i <;> rfl
      rw [hv q] at h0 ⊢
      rw [hv fun a => T (q a)]
      -- move the coordinates one after another
      set p : ℕ → Fin 4 → Fin 3 → ℝ :=
        fun n a i => if (i : ℕ) < n then T (q a) i else q a i with hp
      have step : ∀ i : Fin 3, (Matrix.of fun a : Fin 3 => p i a.succ - p i 0).det ≠ 0 →
          0 < (Matrix.of fun a : Fin 3 => p i a.succ - p i 0).det *
            (Matrix.of fun a : Fin 3 => p (i + 1) a.succ - p (i + 1) 0).det := by
        intro i hne
        have hf : ∀ r : Fin 3 → ℝ, ∀ r', (∀ j, i ≤ j → r j = r' j) → T r i = T r' i := hd i
        have hpi : ∀ a j, i ≤ j → p i a j = q a j := fun a j hj =>
          if_neg (Nat.not_lt.2 (Fin.le_def.1 hj))
        have s := det_updateCol_pos (p i) i (f := fun r => T r i)
          (fun w hw => by
            have e := congrFun (haff w hw) i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
            rw [hf _ (∑ a, w a • q a) fun j hj => by
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpi _ j hj], e]
            exact Finset.sum_congr rfl fun a _ => by rw [hf (p i a) (q a) fun j => hpi a j])
          (hmono i) hne
        refine s.trans_eq ?_
        congr 2
        ext a j
        rw [updateCol_apply]
        simp only [Matrix.of_apply, Pi.sub_apply]
        by_cases hj : j = i
        · subst hj
          rw [if_pos rfl, hf (p j a.succ) (q a.succ) (hpi _), hf (p j 0) (q 0) (hpi _)]
          simp [hp]
        · have : ((j : ℕ) < i + 1 ↔ (j : ℕ) < i) := by
            have := fun e => hj (Fin.ext e)
            omega
          simp [hp, hj, this]
      have e3 : (Matrix.of fun a : Fin 3 => p 3 a.succ - p 3 0) =
          Matrix.of fun a : Fin 3 => T (q a.succ) - T (q 0) := by
        ext a j; simp [hp]
      have e0 : (Matrix.of fun a : Fin 3 => p 0 a.succ - p 0 0) =
          Matrix.of fun a : Fin 3 => q a.succ - q 0 := by
        ext a j; simp [hp]
      rw [← e0] at h0 ⊢
      rw [← e3]
      have s0 := step 0 h0
      have s1 := step 1 (right_ne_zero_of_mul s0.ne')
      have s2 := step 2 (right_ne_zero_of_mul s1.ne')
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd] at s0 s1 s2
      nlinarith [mul_pos (mul_pos s0 s1) s2, mul_self_nonneg
        ((Matrix.of fun a : Fin 3 => p 1 a.succ - p 1 0).det *
          (Matrix.of fun a : Fin 3 => p 2 a.succ - p 2 0).det)]
    | _ => simp [Mark.orientValue] at h0
  · cases m <;> simp [Mark.orientValue] at h0

/-- A triangular map keeps the pictures that it carries along. -/
theorem keepsMarks (h : IsTriangular T) {X : Set (Fin 3 → ℝ)} {μ μ' : (Fin 3 → ℝ) → Mark L}
    (e : ∀ v ∈ X, μ' (T v) = μ v) : KeepsMarks T X μ μ' where
  isPiecewiseAffine := h.isPiecewiseAffine
  isPiecewiseAffine_symm := h.isPiecewiseAffine_symm
  stratum_eq v hv := by rw [e v hv]
  pos := by
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    simp only [markVolume, List.append_nil] at h0 ⊢
    rw [← (hq _ he).2.2, e _ (hq _ he).1]
    exact h.orientValue_pos _ q (fun w hw => (hq w hw).2.2) h0

end IsTriangular

/-- Increasing piecewise affine bijections, of the level, of the middle coordinate at each level
and of the height on each line along the first axis, give a triangular map. -/
theorem exists_triangular {a : ℝ × ℝ × ℝ → ℝ} {b : ℝ × ℝ → ℝ} {c : ℝ → ℝ}
    (ha : IsPiecewiseAffine a) (hma : ∀ y z, StrictMono fun x => a (x, y, z))
    (hsa : ∀ y z, Surjective fun x => a (x, y, z))
    (hb : IsPiecewiseAffine b) (hmb : ∀ z, StrictMono fun y => b (y, z))
    (hsb : ∀ z, Surjective fun y => b (y, z))
    (hc : IsPiecewiseAffine c) (hmc : StrictMono c) (hsc : Surjective c) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧
      ∀ q, T q = ![a (q 0, q 1, q 2), b (q 1, q 2), c (q 2)] := by
  have hco : ∀ i, IsPiecewiseAffine fun p : ℝ × (Fin 3 → ℝ) => p.2 i := fun i =>
    IsPiecewiseAffine.snd.apply i
  obtain ⟨S₀, S01, S02, e₀⟩ := exists_axisHomeomorph (0 : Fin 3)
    (f := fun p => a (p.1, p.2 1, p.2 2))
    (ha.comp (IsPiecewiseAffine.fst.prodMk ((hco 1).prodMk (hco 2)))) (fun q => hma _ _)
    (fun q => hsa _ _) fun s q r => by simp
  obtain ⟨S₁, S11, S12, e₁⟩ := exists_axisHomeomorph (1 : Fin 3)
    (f := fun p => b (p.1, p.2 2))
    (hb.comp (IsPiecewiseAffine.fst.prodMk (hco 2))) (fun q => hmb _)
    (fun q => hsb _) fun s q r => by simp
  obtain ⟨S₂, S21, S22, e₂⟩ := exists_axisHomeomorph (2 : Fin 3)
    (f := fun p : ℝ × (Fin 3 → ℝ) => c p.1) (hc.comp IsPiecewiseAffine.fst) (fun q => hmc)
    (fun q => hsc) fun s q r => rfl
  have hT : ∀ q, (S₀.trans (S₁.trans S₂)) q = ![a (q 0, q 1, q 2), b (q 1, q 2), c (q 2)] :=
    fun q => by
      funext i
      fin_cases i <;> simp [e₀, e₁, e₂]
  refine ⟨S₀.trans (S₁.trans S₂), ⟨S21.comp (S11.comp S01), S02.comp (S12.comp S22),
    fun i q r e => ?_⟩, hT⟩
  rw [hT, hT]
  fin_cases i
  · obtain ⟨e1, e2⟩ := And.intro (e 1 (by decide)) (e 2 (by decide))
    simp only [Fin.zero_eta, Matrix.cons_val_zero, e1, e2]
    exact (hma _ _).le_iff_le
  · have e2 := e 2 (by decide)
    simp only [Fin.mk_one, Matrix.cons_val_one, e2, Matrix.cons_val_zero]
    exact (hmb _).le_iff_le
  · exact hmc.le_iff_le

end DefectTQFT

end
