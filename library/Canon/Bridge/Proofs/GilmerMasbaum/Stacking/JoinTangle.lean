/-
Two disjoint tangles as one tangle on complementary ends.
-/
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SubTangle

/-!
# Joining tangles

Two disjoint tangles without circles whose ends are complementary sets of ends make together a
tangle of any matching that pairs each set as they do.  This is converse to splitting.

## Main results

* `Canon.Skein.IsPlanarTangle.join`
-/

noncomputable section

open Set Function Sum

namespace Canon.Skein

variable {m n m₁ n₁ m₂ n₂ : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b : ℝ}

/-- Disjoint tangles on complementary ends join to a tangle of their joint matching. -/
theorem IsPlanarTangle.join {T₁ T₂ : Set (ℝ × ℝ)} {D₁ : PlanarMatching m₁ n₁}
    {D₂ : PlanarMatching m₂ n₂} {D : PlanarMatching m n} (em : Fin m₁ ⊕ Fin m₂ ≃ Fin m)
    (en : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h : IsPlanarTangle (x ∘ em ∘ inl) (y ∘ en ∘ inl) a b T₁ D₁ 0)
    (h' : IsPlanarTangle (x ∘ em ∘ inr) (y ∘ en ∘ inr) a b T₂ D₂ 0) (hd : Disjoint T₁ T₂)
    (h₁ : ∀ z, D.partner (z.map (em ∘ inl) (en ∘ inl)) =
      (D₁.partner z).map (em ∘ inl) (en ∘ inl))
    (h₂ : ∀ z, D.partner (z.map (em ∘ inr) (en ∘ inr)) =
      (D₂.partner z).map (em ∘ inr) (en ∘ inr)) :
    IsPlanarTangle x y a b (T₁ ∪ T₂) D 0 := by
  obtain ⟨K, O, hT, hK, -, hKK, -, -⟩ := h.exists_pieces
  obtain ⟨K', O', hT', hK', -, hKK', -, -⟩ := h'.exists_pieces
  set E : (Fin m₁ ⊕ Fin n₁) ⊕ (Fin m₂ ⊕ Fin n₂) ≃ Fin m ⊕ Fin n :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr em en) with hE
  have hEl : ∀ z, E (inl z) = z.map (em ∘ inl) (en ∘ inl) := by rintro (i | i) <;> rfl
  have hEr : ∀ z, E (inr z) = z.map (em ∘ inr) (en ∘ inr) := by rintro (i | i) <;> rfl
  have hpart : ∀ z, D.partner (E z) = E (Sum.map D₁.partner D₂.partner z) := by
    rintro (z | z)
    · rw [hEl, h₁, Sum.map_inl, hEl]
    · rw [hEr, h₂, Sum.map_inr, hEr]
  let P : (Fin m₁ ⊕ Fin n₁) ⊕ (Fin m₂ ⊕ Fin n₂) → Set (ℝ × ℝ) := Sum.elim K K'
  have hT₁ : T₁ = ⋃ z, K z := by simpa using hT
  have hT₂ : T₂ = ⋃ z, K' z := by simpa using hT'
  refine ⟨⟨fun z => P (E.symm z), fun i => i.elim0, ?_, fun z => ?_, fun i => i.elim0,
    fun z w hw hw' => ?_, fun _ i => i.elim0, fun i => i.elim0⟩⟩
  · rw [iUnion_of_empty (fun i : Fin 0 => _), union_empty,
      Surjective.iUnion_comp E.symm.surjective P, iUnion_sum, hT₁, hT₂]
    rfl
  · obtain ⟨z, rfl⟩ := E.surjective z
    simp only [hpart, Equiv.symm_apply_apply]
    have hend : ∀ u, stripEnd x y a b (E u) = Sum.elim (stripEnd (x ∘ em ∘ inl) (y ∘ en ∘ inl) a b)
        (stripEnd (x ∘ em ∘ inr) (y ∘ en ∘ inr) a b) u := by
      rintro ((i | i) | (i | i)) <;> rfl
    simp only [hend]
    rcases z with z | z
    exacts [hK z, hK' z]
  · obtain ⟨z, rfl⟩ := E.surjective z
    obtain ⟨w, rfl⟩ := E.surjective w
    rw [hpart, ne_eq, E.apply_eq_iff_eq] at hw'
    rw [ne_eq, E.apply_eq_iff_eq] at hw
    simp only [Equiv.symm_apply_apply]
    rcases z with z | z <;> rcases w with w | w
    · exact hKK z w (fun e => hw (congrArg inl e)) fun e => hw' (congrArg inl e)
    · exact hd.mono (hT₁ ▸ subset_iUnion K z) (hT₂ ▸ subset_iUnion K' w)
    · exact hd.symm.mono (hT₂ ▸ subset_iUnion K' z) (hT₁ ▸ subset_iUnion K w)
    · exact hKK' z w (fun e => hw (congrArg inr e)) fun e => hw' (congrArg inr e)

end Canon.Skein

end
