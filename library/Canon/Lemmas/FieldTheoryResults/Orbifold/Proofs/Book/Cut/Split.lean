/-
A system of tetrahedra cut along a seam is a pasting.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteCover
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.Part

/-!
# Cutting systems

When a space is the union of two pieces that meet in their boundaries and every tetrahedron of a
system lies in one of the pieces, the tetrahedra of each piece form a system and the whole system
is their pasting.

## Main results

* `FieldTheoryResults.Orbifold.exists_split`: the whole system is the pasting of the two.
-/

open Set Function Topology
open DefectTQFT DefectTQFT.TetraSystem

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {W₁ W₂ W : Type} [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace W]
  [T2Space W] [CompactSpace W₁] {B₁ : Set W₁} {B₂ : Set W₂} {B : Set W}
  {T : TetraSystem W B} {j : C(W₁, W)}

/-- **A system cut along a seam is the pasting of the parts.** -/
theorem exists_split [CompactSpace W₂] {j₂ : C(W₂, W)} (hB : IsClosed B)
    (hj : Injective j) (hj₂ : Injective j₂) (hd : Dense B₁ᶜ) (hd₂ : Dense B₂ᶜ)
    (meet : ∀ x y, j x = j₂ y → x ∈ B₁ ∧ y ∈ B₂ ∧ j x ∉ B)
    (mem₁ : ∀ x, j x ∈ B → x ∈ B₁) (mem₂ : ∀ y, j₂ y ∈ B → y ∈ B₂)
    (bd₁ : ∀ x ∈ B₁, j x ∈ B ∨ j x ∈ range j₂) (bd₂ : ∀ y ∈ B₂, j₂ y ∈ B ∨ j₂ y ∈ range j)
    (P : Fin T.card → Prop) (hP : ∀ t, P t → ∀ y, T.cell t y ∈ range j)
    (hP₂ : ∀ t, ¬P t → ∀ y, T.cell t y ∈ range j₂) :
    ∃ (T₁ : TetraSystem W₁ B₁) (T₂ : TetraSystem W₂ B₂)
      (σ : Fin T₁.card ⊕ Fin T₂.card ≃ Fin T.card) (h : CanPaste T₁ T₂ j j₂ B),
      (∀ a, P (σ (.inl a))) ∧ (∀ b, ¬P (σ (.inr b))) ∧
        (∀ a, T.cell (σ (.inl a)) = j.comp (T₁.cell a)) ∧
        (∀ b, T.cell (σ (.inr b)) = j₂.comp (T₂.cell b)) ∧
        IsReindex h.paste T (finSumFinEquiv.symm.trans σ) := by
  classical
  have hoff : ∀ t, ¬P t → ∀ y x, T.cell t y = j x → x ∈ B₁ := fun t ht y x e => by
    obtain ⟨z, hz⟩ := hP₂ t ht y
    exact (meet x z (e.symm.trans hz.symm)).1
  have hoff₂ : ∀ t, ¬¬P t → ∀ y x, T.cell t y = j₂ x → x ∈ B₂ := fun t ht y x e => by
    obtain ⟨z, hz⟩ := hP t (not_not.1 ht) y
    exact (meet z x (hz.trans e)).2.1
  obtain ⟨T₁, f₁, hc₁, hp₁⟩ := exists_part hj hd P hP hoff mem₁ fun x hx =>
    (bd₁ x hx).imp_right fun ⟨z, hz⟩ => by
      obtain ⟨t, y, ht, e⟩ := exists_cell_of_piece hd₂ (fun t => ¬P t) hoff₂ z
      exact ⟨t, y, ht, e.trans hz⟩
  obtain ⟨T₂, f₂, hc₂, hp₂⟩ := exists_part hj₂ hd₂ (fun t => ¬P t) hP₂ hoff₂ mem₂ fun x hx =>
    (bd₂ x hx).imp_right fun ⟨z, hz⟩ => by
      obtain ⟨t, y, ht, e⟩ := exists_cell_of_piece hd P hoff z
      exact ⟨t, y, not_not.2 ht, e.trans hz⟩
  let σ := (Equiv.sumCongr f₁ f₂).trans (Equiv.sumCompl P)
  obtain ⟨h, hR⟩ := exists_canPaste_isReindex (T := T) hB hj hj₂ meet mem₁ mem₂ σ hc₁ hc₂ hp₁ hp₂
  exact ⟨T₁, T₂, σ, h, fun a => (f₁ a).2, fun b => (f₂ b).2, hc₁, hc₂, hR⟩

end FieldTheoryResults.Orbifold

end
