/-
Gluing triangular maps along a plane.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Triangular

/-!
# Gluing triangular maps along a plane

Two triangular maps that agree on a plane of constant coordinate glue to a triangular map, the
first on one side of the plane and the second on the other.

## Main results

* `DefectTQFT.IsTriangular.exists_line`, `DefectTQFT.IsTriangular.exists_glue`.
-/

noncomputable section

open Function Set

namespace DefectTQFT

namespace IsTriangular

variable {A B : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}

/-- On every line along an axis a triangular map takes every value of that coordinate. -/
theorem exists_line (h : IsTriangular A) (j : Fin 3) (q : Fin 3 → ℝ) (w : ℝ) :
    ∃ r, (∀ l, j < l → r l = q l) ∧ A r j = w := by
  refine ⟨A.symm (update (A q) j w), fun l hl => ?_, by simp⟩
  refine h.apply_symm_eq l _ q fun m hm => ?_
  simp [(hl.trans_le hm).ne']

/-- Two triangular maps that agree on a plane glue along it. -/
theorem exists_glue (hA : IsTriangular A) (hB : IsTriangular B) (i : Fin 3) (t : ℝ)
    (h : ∀ r, r i = t → A r = B r) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧ (∀ r, r i ≤ t → T r = A r) ∧
      ∀ r, t ≤ r i → T r = B r := by
  classical
  set T₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun r => if r i ≤ t then A r else B r with hT₀
  have lo : ∀ r, r i ≤ t → T₀ r = A r := fun r hr => if_pos hr
  have hi : ∀ r, t ≤ r i → T₀ r = B r := fun r hr => by
    rcases hr.eq_or_lt with e | e
    · rw [lo r e.ge, h r e.symm]
    · exact if_neg (not_le.2 e)
  have dep : ∀ (j : Fin 3) q q', (∀ l, j ≤ l → q l = q' l) → T₀ q j = T₀ q' j := by
    intro j q q' e
    -- where the coordinate of the plane does not count, the maps agree
    have cross : ∀ r, i < j → A r j = B r j := fun r hij => by
      rw [hA.apply_eq j r (update r i t) fun l hl => by simp [(hij.trans_le hl).ne'],
        hB.apply_eq j r (update r i t) fun l hl => by simp [(hij.trans_le hl).ne'],
        h _ (update_self ..)]
    rcases le_or_gt j i with hji | hij
    · simp only [hT₀, e i hji]
      split_ifs
      exacts [hA.apply_eq j q q' e, hB.apply_eq j q q' e]
    · have side : ∀ r, T₀ r j = A r j := fun r => by
        simp only [hT₀]
        split_ifs
        exacts [rfl, (cross r hij).symm]
      rw [side, side, hA.apply_eq j q q' e]
  have mono : ∀ (j : Fin 3) q q', (∀ l, j < l → q l = q' l) → q j < q' j →
      T₀ q j < T₀ q' j := by
    intro j q q' e hlt
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp only [hT₀, e i hji]
      split_ifs
      exacts [(hA.lt_iff j q q' e).2 hlt, (hB.lt_iff j q q' e).2 hlt]
    · rcases le_or_gt (q' j) t with h' | h'
      · rw [lo q (hlt.le.trans h'), lo q' h']
        exact (hA.lt_iff j q q' e).2 hlt
      rcases le_or_gt t (q j) with h'' | h''
      · rw [hi q h'', hi q' (h''.trans hlt.le)]
        exact (hB.lt_iff j q q' e).2 hlt
      set m := update q j t
      have em : ∀ l, j < l → m l = q l := fun l hl => update_of_ne hl.ne' _ _
      have hm : m j = t := update_self ..
      calc T₀ q j = A q j := by rw [lo q h''.le]
        _ < A m j := (hA.lt_iff j q m fun l hl => (em l hl).symm).2 (by rw [hm]; exact h'')
        _ = B m j := by rw [h m hm]
        _ < B q' j := (hB.lt_iff j m q' fun l hl => (em l hl).trans (e l hl)).2 (by rwa [hm])
        _ = T₀ q' j := by rw [hi q' h'.le]
    · rw [dep j q' (update q' i (q i)) fun l hl => by simp [(hij.trans_le hl).ne']]
      simp only [hT₀, update_self]
      have e' : ∀ l, j < l → q l = update q' i (q i) l := fun l hl => by
        simp [(hij.trans hl).ne', e l hl]
      have hlt' : q j < update q' i (q i) j := by simpa [hij.ne'] using hlt
      split_ifs
      exacts [(hA.lt_iff j q _ e').2 hlt', (hB.lt_iff j q _ e').2 hlt']
  have surj : ∀ (j : Fin 3) (q : Fin 3 → ℝ) (w : ℝ), ∃ r, (∀ l, j < l → r l = q l) ∧
    T₀ r j = w := by
    intro j q w
    rcases lt_trichotomy j i with hji | rfl | hij
    · by_cases hq : q i ≤ t
      · obtain ⟨r, e, hr⟩ := hA.exists_line j q w
        exact ⟨r, e, by rw [lo r ((e i hji).trans_le hq), hr]⟩
      · obtain ⟨r, e, hr⟩ := hB.exists_line j q w
        exact ⟨r, e, by rw [hi r ((not_le.1 hq).le.trans_eq (e i hji).symm), hr]⟩
    · set m := update q j t
      have em : ∀ l, j < l → m l = q l := fun l hl => update_of_ne hl.ne' _ _
      have hm : m j = t := update_self ..
      rcases le_total w (A m j) with hw | hw
      · obtain ⟨r, e, hr⟩ := hA.exists_line j q w
        have hrt : r j ≤ t := hm ▸ (hA.le_iff j r m fun l hl => (e l hl).trans (em l hl).symm).1
          (hr.trans_le hw)
        exact ⟨r, e, by rw [lo r hrt, hr]⟩
      · obtain ⟨r, e, hr⟩ := hB.exists_line j q w
        have hrt : t ≤ r j := hm ▸ (hB.le_iff j m r fun l hl => (em l hl).trans (e l hl).symm).1
          (by rwa [← h m hm, hr])
        exact ⟨r, e, by rw [hi r hrt, hr]⟩
    · obtain ⟨r, e, hr⟩ := hA.exists_line j q w
      refine ⟨update r i t, fun l hl => by simp [(hij.trans hl).ne', e l hl], ?_⟩
      rw [lo _ (update_self ..).le, hA.apply_eq j _ r fun l hl => by simp [(hij.trans_le hl).ne'],
        hr]
  have paT : IsPiecewiseAffine T₀ :=
    hA.isPiecewiseAffine.if_le hB.isPiecewiseAffine (continuous_apply i) continuous_const h
  obtain ⟨T, hT, e⟩ := exists_triangular (a := fun p => T₀ ![p.1, p.2.1, p.2.2] 0)
    (b := fun p => T₀ ![0, p.1, p.2] 1) (c := fun z => T₀ ![0, 0, z] 2)
    ((paT.comp (IsPiecewiseAffine.pi fun l => by
      fin_cases l <;> simp
      exacts [IsPiecewiseAffine.fst, IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd,
        IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd])).apply 0)
    (fun y z x x' hx =>
      mono 0 _ _ (fun l hl => by fin_cases l <;> simp at hl ⊢) (by simpa using hx))
    (fun y z w => by
      obtain ⟨r, e, hr⟩ := surj 0 ![0, y, z] w
      refine ⟨r 0, (dep 0 _ r fun l _ => ?_).trans hr⟩
      fin_cases l <;> simp [e])
    ((paT.comp (IsPiecewiseAffine.pi fun l => by
      fin_cases l <;> simp
      exacts [IsPiecewiseAffine.const 0, IsPiecewiseAffine.fst,
        IsPiecewiseAffine.snd])).apply 1)
    (fun z x x' hx => mono 1 _ _ (fun l hl => by fin_cases l <;> simp at hl ⊢) (by simpa using hx))
    (fun z w => by
      obtain ⟨r, e, hr⟩ := surj 1 ![0, 0, z] w
      refine ⟨r 1, (dep 1 _ r fun l hl => ?_).trans hr⟩
      fin_cases l <;> simp [e] at hl ⊢)
    ((paT.comp (IsPiecewiseAffine.pi fun l => by
      fin_cases l <;> simp
      exacts [IsPiecewiseAffine.const 0, IsPiecewiseAffine.const 0,
        IsPiecewiseAffine.id])).apply 2)
    (fun x x' hx => mono 2 _ _ (fun l hl => absurd hl (by omega)) (by simpa using hx))
    (fun w => by
      obtain ⟨r, e, hr⟩ := surj 2 0 w
      refine ⟨r 2, (dep 2 _ r fun l hl => ?_).trans hr⟩
      fin_cases l <;> simp at hl ⊢)
  have eT : ∀ r, T r = T₀ r := fun r => funext fun j => by
    rw [e]
    fin_cases j <;> simp <;> refine dep _ _ _ fun l hl => ?_ <;> fin_cases l <;> simp at hl ⊢
  exact ⟨T, hT, fun r hr => (eT r).trans (lo r hr), fun r hr => (eT r).trans (hi r hr)⟩

end IsTriangular

end DefectTQFT

end
