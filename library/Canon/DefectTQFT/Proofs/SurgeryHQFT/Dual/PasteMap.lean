/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Reindex
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map

/-!
# Pasted systems carried piece by piece

Homeomorphisms of two pieces that agree across the seam glue to one of the whole, and carry a
pasted system to the pasted carried systems.

## Main results

* `DefectTQFT.exists_homeomorph_of_pieces`: the glued homeomorphism.
* `DefectTQFT.TetraSystem.CanPaste.exists_map`: carried systems paste.
-/

open Set Function Topology

noncomputable section

namespace DefectTQFT

/-- Two compact spaces embedded with the same coincidences in two covered spaces give a
homeomorphism of these. -/
theorem exists_homeomorph_of_pieces {K₁ K₂ W X : Type*} [TopologicalSpace K₁] [CompactSpace K₁]
    [TopologicalSpace K₂] [CompactSpace K₂] [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [TopologicalSpace X] [T2Space X] {a₁ : C(K₁, W)} {a₂ : C(K₂, W)} {b₁ : C(K₁, X)}
    {b₂ : C(K₂, X)} (ha₁ : Injective a₁) (ha₂ : Injective a₂) (hb₁ : Injective b₁)
    (hb₂ : Injective b₂) (ha : range a₁ ∪ range a₂ = univ) (hb : range b₁ ∪ range b₂ = univ)
    (hab : ∀ x y, a₁ x = a₂ y ↔ b₁ x = b₂ y) :
    ∃ Φ : W ≃ₜ X, (∀ x, Φ (a₁ x) = b₁ x) ∧ ∀ y, Φ (a₂ y) = b₂ y := by
  let π : C(K₁ ⊕ K₂, W) := ⟨Sum.elim a₁ a₂, a₁.continuous.sumElim a₂.continuous⟩
  let h : C(K₁ ⊕ K₂, X) := ⟨Sum.elim b₁ b₂, b₁.continuous.sumElim b₂.continuous⟩
  have hπs : Surjective π := fun w => by
    rcases ha.symm ▸ mem_univ w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨.inl x, rfl⟩, ⟨.inr y, rfl⟩]
  have hπ : IsQuotientMap π := IsQuotientMap.of_surjective_continuous hπs π.continuous
  have hfac : ∀ z z', π z = π z' ↔ h z = h z' := by
    rintro (x | y) (x' | y')
    · exact ha₁.eq_iff.trans hb₁.eq_iff.symm
    · exact hab x y'
    · exact eq_comm.trans ((hab x' y).trans eq_comm)
    · exact ha₂.eq_iff.trans hb₂.eq_iff.symm
  have hh : FactorsThrough h π := fun z z' e => (hfac z z').1 e
  let Ψ : C(W, X) := hπ.lift h hh
  have hΨ : ∀ z, Ψ (π z) = h z := fun z => DFunLike.congr_fun (hπ.lift_comp h hh) z
  have hbij : Bijective Ψ := by
    constructor
    · intro w w' e
      obtain ⟨z, rfl⟩ := hπs w
      obtain ⟨z', rfl⟩ := hπs w'
      exact (hfac z z').2 ((hΨ z).symm.trans (e.trans (hΨ z')))
    · intro v
      rcases hb.symm ▸ mem_univ v with ⟨x, rfl⟩ | ⟨y, rfl⟩
      exacts [⟨π (.inl x), hΨ _⟩, ⟨π (.inr y), hΨ _⟩]
  have hc : Continuous (Equiv.ofBijective Ψ hbij) := Ψ.continuous
  exact ⟨hc.homeoOfEquivCompactToT2, fun x => hΨ (.inl x), fun y => hΨ (.inr y)⟩

namespace TetraSystem

variable {W₁ W₂ W W₁' W₂' W' : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
  [TopologicalSpace W] [TopologicalSpace W₁'] [TopologicalSpace W₂'] [TopologicalSpace W']
  {B₁ : Set W₁} {B₂ : Set W₂} {B : Set W} {B₁' : Set W₁'} {B₂' : Set W₂'} {B' : Set W'}
  {T₁ : TetraSystem W₁ B₁} {T₂ : TetraSystem W₂ B₂} {j₁ : C(W₁, W)} {j₂ : C(W₂, W)}
  {k₁ : C(W₁', W')} {k₂ : C(W₂', W')}

/-- The tetrahedra of the first piece in a pasted system. -/
theorem CanPaste.cell_paste_left (h : CanPaste T₁ T₂ j₁ j₂ B) (t : Fin T₁.card) :
    h.paste.cell (Fin.castAdd T₂.card t) = j₁.comp (T₁.cell t) := by
  simp [CanPaste.paste]

/-- The tetrahedra of the second piece in a pasted system. -/
theorem CanPaste.cell_paste_right (h : CanPaste T₁ T₂ j₁ j₂ B) (t : Fin T₂.card) :
    h.paste.cell (Fin.natAdd T₁.card t) = j₂.comp (T₂.cell t) := by
  simp [CanPaste.paste]

/-- **Carried systems paste**, and to the carried pasted system. -/
theorem CanPaste.exists_map (h : CanPaste T₁ T₂ j₁ j₂ B) (e₁ : W₁ ≃ₜ W₁') (he₁ : e₁ '' B₁ = B₁')
    (e₂ : W₂ ≃ₜ W₂') (he₂ : e₂ '' B₂ = B₂') (Φ : W ≃ₜ W') (hΦ : Φ '' B = B')
    (h₁ : ∀ x, Φ (j₁ x) = k₁ (e₁ x)) (h₂ : ∀ y, Φ (j₂ y) = k₂ (e₂ y)) :
    ∃ h' : CanPaste (T₁.map e₁ he₁) (T₂.map e₂ he₂) k₁ k₂ B',
      IsReindex (h.paste.map Φ hΦ) h'.paste (Equiv.refl _) := by
  have hk₁ : ∀ x', k₁ x' = Φ (j₁ (e₁.symm x')) := fun x' => by
    rw [h₁, e₁.apply_symm_apply]
  have hk₂ : ∀ y', k₂ y' = Φ (j₂ (e₂.symm y')) := fun y' => by
    rw [h₂, e₂.apply_symm_apply]
  have hB : ∀ w, Φ w ∈ B' ↔ w ∈ B := fun w => by rw [← hΦ, Φ.injective.mem_set_image]
  have hpair : ∀ a b, IsSeamPair T₁ T₂ j₁ j₂ a b →
      IsSeamPair (T₁.map e₁ he₁) (T₂.map e₂ he₂) k₁ k₂ a b := fun a b hab =>
    ⟨hab.1, hab.2.1, hab.2.2.1, fun q => by
      show k₁ (e₁ _) = k₂ (e₂ _)
      rw [← h₁, ← h₂]
      exact congrArg Φ (hab.2.2.2 q)⟩
  have h' : CanPaste (T₁.map e₁ he₁) (T₂.map e₂ he₂) k₁ k₂ B' :=
    { injective₁ := fun x y e => e₁.symm.injective (h.injective₁ (Φ.injective
        ((hk₁ x).symm.trans (e.trans (hk₁ y)))))
      injective₂ := fun x y e => e₂.symm.injective (h.injective₂ (Φ.injective
        ((hk₂ x).symm.trans (e.trans (hk₂ y)))))
      cover := eq_univ_of_forall fun v => by
        rcases h.cover.symm ▸ mem_univ (Φ.symm v) with ⟨x, hx⟩ | ⟨y, hy⟩
        · exact Or.inl ⟨e₁ x, by rw [← h₁, hx, Φ.apply_symm_apply]⟩
        · exact Or.inr ⟨e₂ y, by rw [← h₂, hy, Φ.apply_symm_apply]⟩
      meet := fun x y e => by
        rw [hk₁, hk₂] at e
        obtain ⟨hx, hy, hn⟩ := h.meet _ _ (Φ.injective e)
        refine ⟨?_, ?_, ?_⟩
        · rw [← he₁]
          exact ⟨_, hx, e₁.apply_symm_apply x⟩
        · rw [← he₂]
          exact ⟨_, hy, e₂.apply_symm_apply y⟩
        · rwa [hk₁, hB]
      mem₁ := fun x hx => by
        rw [hk₁, hB] at hx
        rw [← he₁]
        exact ⟨_, h.mem₁ _ hx, e₁.apply_symm_apply x⟩
      mem₂ := fun y hy => by
        rw [hk₂, hB] at hy
        rw [← he₂]
        exact ⟨_, h.mem₂ _ hy, e₂.apply_symm_apply y⟩
      free₁ := fun a ha => (h.free₁ a ha).imp
        (fun hq q => by
          show k₁ (e₁ _) ∈ B'
          rw [← h₁, hB]
          exact hq q)
        fun ⟨b, hb⟩ => ⟨b, hpair a b hb⟩
      free₂ := fun b hb => (h.free₂ b hb).imp
        (fun hq q => by
          show k₂ (e₂ _) ∈ B'
          rw [← h₂, hB]
          exact hq q)
        fun ⟨a, ha⟩ => ⟨a, hpair a b ha⟩ }
  refine ⟨h', fun (t : Fin (T₁.card + T₂.card)) => ⟨ContinuousMap.ext fun y => ?_, ?_⟩⟩
  · induction t using Fin.addCases with
    | left t =>
      show ((h'.paste).cell (Fin.castAdd T₂.card t)) y = Φ (h.paste.cell (Fin.castAdd T₂.card t) y)
      exact (DFunLike.congr_fun (h'.cell_paste_left t) y).trans
        ((h₁ _).symm.trans (congrArg Φ (DFunLike.congr_fun (h.cell_paste_left t) y).symm))
    | right t =>
      show ((h'.paste).cell (Fin.natAdd T₁.card t)) y = Φ (h.paste.cell (Fin.natAdd T₁.card t) y)
      exact (DFunLike.congr_fun (h'.cell_paste_right t) y).trans
        ((h₂ _).symm.trans (congrArg Φ (DFunLike.congr_fun (h.cell_paste_right t) y).symm))
  · rfl

end TetraSystem

end DefectTQFT

end
