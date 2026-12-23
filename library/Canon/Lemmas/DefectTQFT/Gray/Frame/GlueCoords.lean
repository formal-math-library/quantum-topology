/-
Gluing triangular maps coordinate by coordinate.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Glue

/-!
# Gluing triangular maps coordinate by coordinate

Two triangular maps whose coordinates of an axis agree where the coordinate of that axis takes a
given value glue to a triangular map that takes each coordinate from the first below this value
and from the second above.

## Main results

* `DefectTQFT.IsTriangular.exists_glueCoords`.
-/

noncomputable section

open Function Set

namespace DefectTQFT

namespace IsTriangular

variable {A B : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}

/-- Two triangular maps that agree axis by axis at one value glue axis by axis. -/
theorem exists_glueCoords (hA : IsTriangular A) (hB : IsTriangular B) (s : ℝ)
    (h : ∀ r i, r i = s → A r i = B r i) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧ (∀ r i, r i ≤ s → T r i = A r i) ∧
      ∀ r i, s ≤ r i → T r i = B r i := by
  classical
  set T₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun r i => if r i ≤ s then A r i else B r i with hT₀
  have lo : ∀ r i, r i ≤ s → T₀ r i = A r i := fun r i hr => if_pos hr
  have hi : ∀ r i, s ≤ r i → T₀ r i = B r i := fun r i hr => by
    rcases hr.eq_or_lt with e | e
    · rw [lo r i e.ge, h r i e.symm]
    · exact if_neg (not_le.2 e)
  have dep : ∀ (j : Fin 3) q q', (∀ l, j ≤ l → q l = q' l) → T₀ q j = T₀ q' j := fun j q q' e => by
    simp only [hT₀, e j le_rfl, hA.apply_eq j q q' e, hB.apply_eq j q q' e]
  have mono : ∀ (j : Fin 3) q q', (∀ l, j < l → q l = q' l) → q j < q' j →
      T₀ q j < T₀ q' j := by
    intro j q q' e hlt
    rcases le_or_gt (q' j) s with h' | h'
    · rw [lo q j (hlt.le.trans h'), lo q' j h']
      exact (hA.lt_iff j q q' e).2 hlt
    rcases le_or_gt s (q j) with h'' | h''
    · rw [hi q j h'', hi q' j (h''.trans hlt.le)]
      exact (hB.lt_iff j q q' e).2 hlt
    set m := update q j s
    have em : ∀ l, j < l → m l = q l := fun l hl => update_of_ne hl.ne' _ _
    have hm : m j = s := update_self ..
    calc T₀ q j = A q j := lo q j h''.le
      _ < A m j := (hA.lt_iff j q m fun l hl => (em l hl).symm).2 (by rw [hm]; exact h'')
      _ = B m j := h m j hm
      _ < B q' j := (hB.lt_iff j m q' fun l hl => (em l hl).trans (e l hl)).2 (by rwa [hm])
      _ = T₀ q' j := (hi q' j h'.le).symm
  have surj : ∀ (j : Fin 3) (q : Fin 3 → ℝ) (w : ℝ),
      ∃ r, (∀ l, j < l → r l = q l) ∧ T₀ r j = w := fun j q w => by
    set m := update q j s
    have em : ∀ l, j < l → m l = q l := fun l hl => update_of_ne hl.ne' _ _
    have hm : m j = s := update_self ..
    rcases le_total w (A m j) with hw | hw
    · obtain ⟨r, e, hr⟩ := hA.exists_line j q w
      have hrs : r j ≤ s := hm ▸ (hA.le_iff j r m fun l hl => (e l hl).trans (em l hl).symm).1
        (hr.trans_le hw)
      exact ⟨r, e, (lo r j hrs).trans hr⟩
    · obtain ⟨r, e, hr⟩ := hB.exists_line j q w
      have hsr : s ≤ r j := hm ▸ (hB.le_iff j m r fun l hl => (em l hl).trans (e l hl).symm).1
        (by rwa [← h m j hm, hr])
      exact ⟨r, e, (hi r j hsr).trans hr⟩
  have paT : ∀ j, IsPiecewiseAffine fun r => T₀ r j := fun j =>
    (hA.isPiecewiseAffine.apply j).if_le (hB.isPiecewiseAffine.apply j) (continuous_apply j)
      continuous_const fun r hr => h r j hr
  obtain ⟨T, hT, e⟩ := exists_triangular (a := fun p => T₀ ![p.1, p.2.1, p.2.2] 0)
    (b := fun p => T₀ ![0, p.1, p.2] 1) (c := fun z => T₀ ![0, 0, z] 2)
    ((paT 0).comp (IsPiecewiseAffine.pi fun l => by
      fin_cases l <;> simp
      exacts [IsPiecewiseAffine.fst, IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd,
        IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd]))
    (fun y z x x' hx =>
      mono 0 _ _ (fun l hl => by fin_cases l <;> simp at hl ⊢) (by simpa using hx))
    (fun y z w => by
      obtain ⟨r, e, hr⟩ := surj 0 ![0, y, z] w
      refine ⟨r 0, (dep 0 _ r fun l _ => ?_).trans hr⟩
      fin_cases l <;> simp [e])
    ((paT 1).comp (IsPiecewiseAffine.pi fun l => by
      fin_cases l <;> simp
      exacts [IsPiecewiseAffine.const 0, IsPiecewiseAffine.fst,
        IsPiecewiseAffine.snd]))
    (fun z x x' hx => mono 1 _ _ (fun l hl => by fin_cases l <;> simp at hl ⊢) (by simpa using hx))
    (fun z w => by
      obtain ⟨r, e, hr⟩ := surj 1 ![0, 0, z] w
      refine ⟨r 1, (dep 1 _ r fun l hl => ?_).trans hr⟩
      fin_cases l <;> simp [e] at hl ⊢)
    ((paT 2).comp (IsPiecewiseAffine.pi fun l => by
      fin_cases l <;> simp
      exacts [IsPiecewiseAffine.const 0, IsPiecewiseAffine.const 0,
        IsPiecewiseAffine.id]))
    (fun x x' hx => mono 2 _ _ (fun l hl => absurd hl (by omega)) (by simpa using hx))
    (fun w => by
      obtain ⟨r, e, hr⟩ := surj 2 0 w
      refine ⟨r 2, (dep 2 _ r fun l hl => ?_).trans hr⟩
      fin_cases l <;> simp at hl ⊢)
  have eT : ∀ r, T r = T₀ r := fun r => funext fun j => by
    rw [e]
    fin_cases j <;> simp <;> refine dep _ _ _ fun l hl => ?_ <;> fin_cases l <;> simp at hl ⊢
  exact ⟨T, hT, fun r i hr => (congrFun (eT r) i).trans (lo r i hr),
    fun r i hr => (congrFun (eT r) i).trans (hi r i hr)⟩

end IsTriangular

end DefectTQFT

end
