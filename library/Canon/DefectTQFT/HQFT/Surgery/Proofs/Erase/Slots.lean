/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.ImageLabels
import Canon.DefectTQFT.HQFT.Surgery.Proofs.ArcImage
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Family
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.PresentationChains

/-!
# The kept slots of a presentation without a link

The graph of a filling is the image of a part of the graph of a second one.  In a presentation of
the second without surgery link the slots of the strands of the part are kept along every turn,
and the word of the kept strands carries the arcs of the part with their numbers of turns.

## Main definitions

* `ShortProofs.SurgeryHQFT.keptLabel I`: the labels of the part.
* `ShortProofs.SurgeryHQFT.keptStrands I Q`: the kept slots.

## Main results

* `ShortProofs.SurgeryHQFT.keptStrands_strandPerm`: they are kept along every turn.
* `ShortProofs.SurgeryHQFT.exists_keptSlot_data`: slots and turns of the arcs of the part.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid
open FieldTheoryResults.SurgeryHQFT FurtherProofs.HQFTComparison

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P Pu : Filling S φ}
  {j : P.bare.W → Pu.bare.W} (I : P.GraphImage Pu j)

/-- A label of an arc at the image of a coupon, or of a component of the link. -/
def keptLabel {l : ℕ} : Pu.graph.Arc ⊕ Fin l → Bool :=
  Sum.elim (fun a => decide (∃ c, I.index c = a.1)) fun _ => true

/-- Exactly the images of arcs are kept. -/
theorem keptLabel_inl_iff {l : ℕ} (a : Pu.graph.Arc) :
    keptLabel I (l := l) (.inl a) ↔ ∃ a', arcImage I a' = a :=
  ⟨fun h => exists_arcImage I a (by simpa [keptLabel] using h), fun ⟨a', e⟩ => by
    simp [keptLabel, ← e, arcImage]⟩

/-- Kept arcs go on in kept arcs, the others in others. -/
theorem keptLabel_perm {l : ℕ} (a : Pu.graph.Arc) :
    keptLabel I (l := l) (.inl (Pu.graph.perm a)) = keptLabel I (l := l) (.inl a) := by
  have hperm : ∀ a', Pu.graph.perm (arcImage I a') = arcImage I (P.graph.perm a') := I.perm_eq
  rw [Bool.eq_iff_iff, keptLabel_inl_iff, keptLabel_inl_iff]
  refine ⟨fun ⟨a', e⟩ => ⟨P.graph.perm.symm a', Pu.graph.perm.injective ?_⟩,
    fun ⟨a', e⟩ => ⟨P.graph.perm a', ?_⟩⟩
  · rw [hperm, Equiv.apply_symm_apply, e]
  · rw [← hperm, e]

variable (Q : SurgeryPresentation Pu)

/-- The slots of the strands of the image. -/
def keptStrands (i : Fin Q.slots) : Bool :=
  keptLabel I ((layerTop Pu.drawnInputs Q.shift Q.segments)[i.val]'(Q.length_eq.symm ▸ i.isLt)).2

/-- A label read by a slot decides whether it is kept. -/
theorem keptStrands_of_label {i : Fin Q.slots} {a : Pu.graph.Arc ⊕ Fin Q.components}
    (h : (layerTop Pu.drawnInputs Q.shift Q.segments)[i.val]?.map Prod.snd = some a) :
    keptStrands I Q i = keptLabel I a := by
  rw [List.getElem?_eq_getElem (Q.length_eq.symm ▸ i.isLt), Option.map_some] at h
  exact congrArg (keptLabel I) (Option.some_injective _ h)

/-- On its way an arc keeps its label. -/
theorem label_pow_slot (a : Pu.graph.Arc) : ∀ t, t < Q.turns a →
    (layerTop Pu.drawnInputs Q.shift Q.segments)[((strandPerm Q.word ^ t) (Q.slot a)).val]?.map
      Prod.snd = some (Sum.inl a)
  | 0, _ => Q.label_slot a
  | t + 1, h => by
    have hp : IsPassing Pu.drawnInputs Q.segments
        ((strandPerm Q.word ^ (t + 1)) (Q.slot a) : Fin Q.slots) :=
      (Q.isPassing_iff _).2 fun a' e => Q.turns_between a (t + 1) t.succ_pos h a' e.symm
    rw [pow_succ', Equiv.Perm.mul_apply] at hp ⊢
    rw [← Q.label_of_isPassing hp]
    exact label_pow_slot a t (by omega)

variable (hQ : Q.components = 0)

include hQ in
/-- Without a link every slot is on the way of an arc. -/
theorem exists_pow_slot_eq (i : Fin Q.slots) :
    ∃ a t, t < Q.turns a ∧ (strandPerm Q.word ^ t) (Q.slot a) = i :=
  (Q.cover i).resolve_right fun ⟨c, _⟩ => (hQ ▸ c : Fin 0).elim0

include hQ in
/-- **The kept strands stay kept on every turn.** -/
theorem keptStrands_strandPerm (i : Fin Q.slots) :
    keptStrands I Q (strandPerm Q.word i) = keptStrands I Q i := by
  obtain ⟨a, t, ht, rfl⟩ := exists_pow_slot_eq Q hQ i
  rw [keptStrands_of_label I Q (label_pow_slot Q a t ht)]
  rcases Nat.lt_or_ge (t + 1) (Q.turns a) with h | h
  · refine keptStrands_of_label I Q ?_
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    exact label_pow_slot Q a (t + 1) h
  · rw [← Equiv.Perm.mul_apply, ← pow_succ', show t + 1 = Q.turns a by omega, Q.turns_end]
    exact (keptStrands_of_label I Q (Q.label_slot _)).trans (keptLabel_perm I a)

/-- The images of arcs start at kept slots. -/
theorem keptStrands_slot (a : P.graph.Arc) : keptStrands I Q (Q.slot (arcImage I a)) :=
  (keptStrands_of_label I Q (Q.label_slot _)).trans ((keptLabel_inl_iff I _).2 ⟨a, rfl⟩)

variable {n' : ℕ} (hn : slotRank (keptStrands I Q) Q.slots = n')

include hQ in
/-- **The arcs of the part among the kept strands**: they start at the ranks of their slots, take
as many turns, and go through all slots. -/
theorem exists_keptSlot_data : ∃ slot : P.graph.Arc → Fin n',
    (∀ a, (slot a).val = slotRank (keptStrands I Q) (Q.slot (arcImage I a))) ∧
    (∀ a, keptSlot hn (slot a) = Q.slot (arcImage I a)) ∧
    (∀ a, (strandPerm (dropWord n' Q.word (keptStrands I Q)) ^ Q.turns (arcImage I a)) (slot a) =
      slot (P.graph.perm a)) ∧
    (∀ a t, 0 < t → t < Q.turns (arcImage I a) → ∀ a',
      (strandPerm (dropWord n' Q.word (keptStrands I Q)) ^ t) (slot a) ≠ slot a') ∧
    ∀ i, ∃ a t, t < Q.turns (arcImage I a) ∧
      (strandPerm (dropWord n' Q.word (keptStrands I Q)) ^ t) (slot a) = i := by
  have hlt : ∀ a, slotRank (keptStrands I Q) (Q.slot (arcImage I a)) < n' := fun a =>
    (slotRank_lt (keptStrands_slot I Q a) (Q.slot (arcImage I a)).isLt).trans_eq hn
  have hk : ∀ a, keptSlot hn ⟨_, hlt a⟩ = Q.slot (arcImage I a) := fun a =>
    keptSlot_eq hn (keptStrands_slot I Q a) rfl
  have hpow : ∀ (t : ℕ) a, keptSlot hn
      ((strandPerm (dropWord n' Q.word (keptStrands I Q)) ^ t) ⟨_, hlt a⟩) =
        (strandPerm Q.word ^ t) (Q.slot (arcImage I a)) := fun t a => by
    rw [← zpow_natCast, keptSlot_strandPerm_zpow hn Q.word (keptStrands_strandPerm I Q hQ),
      hk, zpow_natCast]
  have hinj := (strictMono_keptSlot hn).injective
  refine ⟨fun a => ⟨_, hlt a⟩, fun a => rfl, hk, fun a => hinj ?_, fun a t h₀ h₁ a' e => ?_,
    fun i => ?_⟩
  · rw [hpow, hk, Q.turns_end]
    exact congrArg Q.slot (I.perm_eq a)
  · have := congrArg (keptSlot hn) e
    rw [hpow, hk] at this
    exact Q.turns_between _ t h₀ h₁ _ this
  · obtain ⟨b, t, ht, e⟩ := exists_pow_slot_eq Q hQ (keptSlot hn i)
    have hb := keptSlot_kept hn i
    rw [← e, keptStrands_of_label I Q (label_pow_slot Q b t ht), keptLabel_inl_iff] at hb
    obtain ⟨a, rfl⟩ := hb
    exact ⟨a, t, ht, hinj ((hpow t a).trans e)⟩

end ShortProofs.SurgeryHQFT
