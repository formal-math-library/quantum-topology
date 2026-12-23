/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteUnion
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Reindex

/-!
# Systems made of the tetrahedra of two pieces

A system whose tetrahedra are those of systems in two pieces of its space, with their signs, is
the pasted system of the pieces, counted in another order.

## Main results

* `DefectTQFT.TetraSystem.exists_canPaste_isReindex`: the pieces paste to the system.
-/

open Set Function

noncomputable section

namespace DefectTQFT.TetraSystem

variable {W₁ W₂ W : Type} [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace W]
  {B₁ : Set W₁} {B₂ : Set W₂} {B : Set W} {T₁ : TetraSystem W₁ B₁} {T₂ : TetraSystem W₂ B₂}
  {T : TetraSystem W B} {j₁ : C(W₁, W)} {j₂ : C(W₂, W)}

/-- **A system made of two pieces is their pasting.** -/
theorem exists_canPaste_isReindex (hB : IsClosed B) (hj₁ : Injective j₁) (hj₂ : Injective j₂)
    (meet : ∀ x y, j₁ x = j₂ y → x ∈ B₁ ∧ y ∈ B₂ ∧ j₁ x ∉ B)
    (mem₁ : ∀ x, j₁ x ∈ B → x ∈ B₁) (mem₂ : ∀ y, j₂ y ∈ B → y ∈ B₂)
    (σ : Fin T₁.card ⊕ Fin T₂.card ≃ Fin T.card)
    (cell₁ : ∀ t, T.cell (σ (.inl t)) = j₁.comp (T₁.cell t))
    (cell₂ : ∀ t, T.cell (σ (.inr t)) = j₂.comp (T₂.cell t))
    (pos₁ : ∀ t, T.positive (σ (.inl t)) = T₁.positive t)
    (pos₂ : ∀ t, T.positive (σ (.inr t)) = T₂.positive t) :
    ∃ h : CanPaste T₁ T₂ j₁ j₂ B, IsReindex h.paste T (finSumFinEquiv.symm.trans σ) := by
  have side : ∀ (t : Fin T.card), (∃ t₁, σ (.inl t₁) = t) ∨ ∃ t₂, σ (.inr t₂) = t := fun t => by
    obtain ⟨t₁ | t₂, rfl⟩ := σ.surjective t
    · exact Or.inl ⟨t₁, rfl⟩
    · exact Or.inr ⟨t₂, rfl⟩
  have cover : range j₁ ∪ range j₂ = univ := eq_univ_of_forall fun z => by
    obtain ⟨t, y, rfl⟩ := T.cell_surjective z
    rcases side t with ⟨t₁, rfl⟩ | ⟨t₂, rfl⟩
    · exact Or.inl ⟨T₁.cell t₁ y, by rw [cell₁]; rfl⟩
    · exact Or.inr ⟨T₂.cell t₂ y, by rw [cell₂]; rfl⟩
  have free₁ : ∀ a, T₁.mate a = none →
      (∀ q, j₁ (T₁.cell a.1 (stdSimplex.map a.2.succAbove q)) ∈ B) ∨
        ∃ b, IsSeamPair T₁ T₂ j₁ j₂ a b := fun a ha => by
    cases hm : T.mate (σ (.inl a.1), a.2) with
    | none =>
      refine Or.inl fun q => ?_
      have h := T.free_face_mem hB hm q
      rwa [cell₁] at h
    | some c =>
      obtain ⟨q₀, hq₀, hz₀⟩ := exists_card_zero_le_one a.2
      have hq := T.cell_face _ _ hm
      rcases side c.1 with ⟨t₁, hc⟩ | ⟨t₂, hc⟩
      · have e : T₁.cell a.1 (stdSimplex.map a.2.succAbove q₀) =
            T₁.cell t₁ (stdSimplex.map c.2.succAbove q₀) := hj₁ <| by
          have h := hq q₀
          rw [← hc, cell₁, cell₁] at h
          exact h
        rcases T₁.cell_injective _ _ _ _ hq₀ e with ⟨e₁, e₂⟩ | ⟨j, j', hm', hj, -, -⟩
        · refine absurd hm ?_
          have h2 := hz₀ c.2 (by rw [e₂]; exact stdSimplex.map_succAbove_apply_self _ _)
          rw [show c = (σ (.inl a.1), a.2) from Prod.ext (e₁ ▸ hc.symm) h2]
          exact T.mate_ne _
        · obtain rfl := hz₀ j hj
          rw [ha] at hm'
          exact absurd hm' (Option.some_ne_none _).symm
      · have hq' : ∀ q : stdSimplex ℝ (Fin 3), j₁ (T₁.cell a.1 (stdSimplex.map a.2.succAbove q)) =
            j₂ (T₂.cell t₂ (stdSimplex.map c.2.succAbove q)) := fun q => by
          have h := hq q
          rw [← hc, cell₁, cell₂] at h
          exact h
        refine Or.inr ⟨(t₂, c.2), ha, ?_, ?_, hq'⟩
        · have hc₀ := card_zero_le_one_face (j' := c.2) hq₀
          obtain ⟨j, hj, hjm⟩ := (T₂.mem_boundary _ _ hc₀).1 (meet _ _ (hq' q₀)).2.1
          obtain rfl : j = c.2 := Finset.card_le_one.1 hc₀ _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩) _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self _ _⟩)
          exact hjm
        · have hd := T.outgoing_mate hm
          simpa [outgoing, ← hc, pos₁, pos₂] using hd
  have free₂ : ∀ b, T₂.mate b = none →
      (∀ q, j₂ (T₂.cell b.1 (stdSimplex.map b.2.succAbove q)) ∈ B) ∨
        ∃ a, IsSeamPair T₁ T₂ j₁ j₂ a b := fun b hb => by
    cases hm : T.mate (σ (.inr b.1), b.2) with
    | none =>
      refine Or.inl fun q => ?_
      have h := T.free_face_mem hB hm q
      rwa [cell₂] at h
    | some c =>
      obtain ⟨q₀, hq₀, hz₀⟩ := exists_card_zero_le_one b.2
      have hq := T.cell_face _ _ hm
      rcases side c.1 with ⟨t₁, hc⟩ | ⟨t₂, hc⟩
      · have hq' : ∀ q : stdSimplex ℝ (Fin 3), j₁ (T₁.cell t₁ (stdSimplex.map c.2.succAbove q)) =
            j₂ (T₂.cell b.1 (stdSimplex.map b.2.succAbove q)) := fun q => by
          have h := hq q
          rw [← hc, cell₁, cell₂] at h
          exact h.symm
        refine Or.inr ⟨(t₁, c.2), ?_, hb, ?_, hq'⟩
        · have hc₀ := card_zero_le_one_face (j' := c.2) hq₀
          obtain ⟨j, hj, hjm⟩ := (T₁.mem_boundary _ _ hc₀).1 (meet _ _ (hq' q₀)).1
          obtain rfl : j = c.2 := Finset.card_le_one.1 hc₀ _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩) _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self _ _⟩)
          exact hjm
        · have hd := T.outgoing_mate (T.mate_symm _ _ hm)
          simpa [outgoing, ← hc, pos₁, pos₂] using hd
      · have e : T₂.cell b.1 (stdSimplex.map b.2.succAbove q₀) =
            T₂.cell t₂ (stdSimplex.map c.2.succAbove q₀) := hj₂ <| by
          have h := hq q₀
          rw [← hc, cell₂, cell₂] at h
          exact h
        rcases T₂.cell_injective _ _ _ _ hq₀ e with ⟨e₁, e₂⟩ | ⟨j, j', hm', hj, -, -⟩
        · refine absurd hm ?_
          have h2 := hz₀ c.2 (by rw [e₂]; exact stdSimplex.map_succAbove_apply_self _ _)
          rw [show c = (σ (.inr b.1), b.2) from Prod.ext (e₁ ▸ hc.symm) h2]
          exact T.mate_ne _
        · obtain rfl := hz₀ j hj
          rw [hb] at hm'
          exact absurd hm' (Option.some_ne_none _).symm
  let h : CanPaste T₁ T₂ j₁ j₂ B := ⟨hj₁, hj₂, cover, meet, mem₁, mem₂, free₁, free₂⟩
  refine ⟨h, fun t => ?_⟩
  induction t using Fin.addCases with
  | left t =>
    have e : (finSumFinEquiv.symm.trans σ) (Fin.castAdd T₂.card t) = σ (.inl t) :=
      congrArg σ (finSumFinEquiv_symm_apply_castAdd t)
    refine ⟨((congrArg T.cell e).trans (cell₁ t)).trans ?_,
      ((congrArg T.positive e).trans (pos₁ t)).trans ?_⟩ <;> simp [CanPaste.paste]
  | right t =>
    have e : (finSumFinEquiv.symm.trans σ) (Fin.natAdd T₁.card t) = σ (.inr t) :=
      congrArg σ (finSumFinEquiv_symm_apply_natAdd t)
    refine ⟨((congrArg T.cell e).trans (cell₂ t)).trans ?_,
      ((congrArg T.positive e).trans (pos₂ t)).trans ?_⟩ <;> simp [CanPaste.paste]

end DefectTQFT.TetraSystem

end
