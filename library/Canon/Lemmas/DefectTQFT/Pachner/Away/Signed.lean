/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Away.Cycles

/-!
# Moves carrying orientations

A chain of moves away from `o` carries each top cycle to one on the last complex. When the moves
keep some simplices, the cycle keeps its values there, and this is what identifies the carried
orientation.

* `DefectTQFT.Away.SignedMoves`: chains of moves with cycles.
* `DefectTQFT.Away.Moves.exists_signedMoves`: every chain carries every cycle.
* `DefectTQFT.Away.KeepingMoves`: chains keeping some faces; they keep the values of cycles
  there.
* `DefectTQFT.Away.Carries`: a change of complexes that moves carry, cycles included.
-/

open Finset Function

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V] {o : V} {d : ℕ}

/-- One move away from `o` together with cycles before and after that agree off the move. -/
def SignedMove (o : V) (d : ℕ) (s t : Set (Finset V) × ((Fin (d + 1) → V) → ℤ)) : Prop :=
  Pachner.IsFiniteComplex s.1 ∧ IsTopCycle d s.1 s.2 ∧ IsTopCycle d t.1 t.2 ∧
    ∃ A Q, Pachner.IsExchange s.1 A Q ∧ Pachner.IsAdmissible (some (d + 1)) s.1 A Q ∧
      o ∉ A ∧ o ∉ Q ∧ t.1 = Pachner.exchange s.1 A Q ∧ Agree A Q s.2 t.2

/-- Chains of moves away from `o` carrying cycles. -/
def SignedMoves (o : V) (d : ℕ) (s t : Set (Finset V) × ((Fin (d + 1) → V) → ℤ)) : Prop :=
  Relation.ReflTransGen (SignedMove o d) s t

/-- A signed move can be reversed. -/
theorem SignedMove.symm {s t : Set (Finset V) × ((Fin (d + 1) → V) → ℤ)}
    (h : SignedMove o d s t) : SignedMove o d t s := by
  obtain ⟨hK, hs, ht, A, Q, hAQ, hadm, hoA, hoQ, he, hag⟩ := h
  exact ⟨he ▸ hK.exchange hAQ.nonempty_left Q, ht, hs, Q, A, he ▸ hAQ.symm hK,
    he ▸ isAdmissible_symm hadm hAQ hK, hoQ, hoA,
    (he ▸ (hAQ.exchange_exchange hK).symm), hag.symm⟩

/-- A signed move can be renamed. -/
theorem SignedMove.rename {s t : Set (Finset V) × ((Fin (d + 1) → V) → ℤ)}
    (h : SignedMove o d s t) (π : Equiv.Perm V) :
    SignedMove (π o) d (Pachner.rename π s.1, pushCycle π s.2)
      (Pachner.rename π t.1, pushCycle π t.2) := by
  obtain ⟨hK, hs, ht, A, Q, hAQ, hadm, hoA, hoQ, he, hag⟩ := h
  have hinj : Set.InjOn π (Set.univ : Set V) := π.injective.injOn
  have hU : ∀ t ∈ s.1, (t : Set V) ⊆ Set.univ := fun _ _ => Set.subset_univ _
  refine ⟨hK.rename π, hs.push π, ht.push π, A.image π, Q.image π,
    hAQ.rename hinj hU (Set.subset_univ _), isAdmissible_rename hadm π, by simpa using hoA,
    by simpa using hoQ, ?_, hag.push π⟩
  show Pachner.rename π t.1 = _
  rw [he]
  exact Pachner.rename_exchange hinj hU (Set.subset_univ _) (Set.subset_univ _)

namespace SignedMoves

variable {s t u : Set (Finset V) × ((Fin (d + 1) → V) → ℤ)}

/-- The empty chain. -/
protected theorem refl : SignedMoves o d s s :=
  Relation.ReflTransGen.refl

/-- One move is a chain. -/
theorem single (h : SignedMove o d s t) : SignedMoves o d s t :=
  Relation.ReflTransGen.single h

/-- Chains compose. -/
theorem trans (h : SignedMoves o d s t) (h' : SignedMoves o d t u) : SignedMoves o d s u :=
  Relation.ReflTransGen.trans h h'

/-- Chains can be reversed. -/
theorem symm (h : SignedMoves o d s t) : SignedMoves o d t s := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (single hstep.symm).trans ih

/-- Chains can be renamed. -/
theorem rename (h : SignedMoves o d s t) (π : Equiv.Perm V) :
    SignedMoves (π o) d (Pachner.rename π s.1, pushCycle π s.2)
      (Pachner.rename π t.1, pushCycle π t.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (single (hstep.rename π))

/-- Forgetting the cycles leaves a chain of moves. -/
theorem moves (h : SignedMoves o d s t) : Moves o (d + 1) s.1 t.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨hK, -, -, A, Q, hAQ, hadm, hoA, hoQ, he, -⟩ := hstep
    exact ih.trans (.single ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, he⟩)

/-- A chain from a cycle ends in a cycle. -/
theorem isTopCycle (h : SignedMoves o d s t) (hs : IsTopCycle d s.1 s.2) :
    IsTopCycle d t.1 t.2 := by
  induction h with
  | refl => exact hs
  | tail _ hstep _ => exact hstep.2.2.1

end SignedMoves

/-- A move away from `o` whose face lies in none of the kept faces. -/
def KeepingMove (o : V) (D : ℕ) (C : Set (Finset V)) (K L : Set (Finset V)) : Prop :=
  Pachner.IsFiniteComplex K ∧ ∃ A Q, Pachner.IsExchange K A Q ∧
    Pachner.IsAdmissible (some D) K A Q ∧ o ∉ A ∧ o ∉ Q ∧
      (∀ c ∈ C, c ∈ K ∧ ¬A ⊆ c) ∧ L = Pachner.exchange K A Q

/-- Chains of moves away from `o` that keep the faces in `C`. -/
def KeepingMoves (o : V) (D : ℕ) (C : Set (Finset V)) (K L : Set (Finset V)) : Prop :=
  Relation.ReflTransGen (KeepingMove o D C) K L

namespace KeepingMoves

variable {D : ℕ} {C K L M : Set (Finset V)}

/-- The empty chain. -/
protected theorem refl : KeepingMoves o D C K K :=
  Relation.ReflTransGen.refl

/-- Chains compose. -/
theorem trans (h : KeepingMoves o D C K L) (h' : KeepingMoves o D C L M) :
    KeepingMoves o D C K M :=
  Relation.ReflTransGen.trans h h'

/-- A chain that keeps faces is a chain of moves. -/
theorem moves (h : KeepingMoves o D C K L) : Moves o D K L := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, -, rfl⟩ := hstep
    exact ih.trans (.single ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, rfl⟩)

/-- A chain keeping faces keeps fewer faces. -/
theorem mono (h : KeepingMoves o D C K L) {C' : Set (Finset V)} (hC' : C' ⊆ C) :
    KeepingMoves o D C' K L := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, hC, e⟩ := hstep
    exact Relation.ReflTransGen.tail ih
      ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, fun c hc => hC c (hC' hc), e⟩

/-- A chain that keeps faces can be reversed. -/
theorem symm (h : KeepingMoves o D C K L) : KeepingMoves o D C L K := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ?_) ih
    obtain ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, hC, rfl⟩ := hstep
    exact ⟨hK.exchange hAQ.nonempty_left Q, Q, A, hAQ.symm hK,
      isAdmissible_symm hadm hAQ hK, hoQ, hoA,
      fun c hc => ⟨⟨(hC c hc).2, Or.inl (hC c hc).1⟩, hAQ.not_subset hK (hC c hc).1⟩,
      (hAQ.exchange_exchange hK).symm⟩

/-- A chain that keeps faces can be renamed. -/
theorem rename (h : KeepingMoves o D C K L) (π : Equiv.Perm V) :
    KeepingMoves (π o) D (Pachner.rename π C) (Pachner.rename π K) (Pachner.rename π L) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine ih.trans (Relation.ReflTransGen.single ?_)
    obtain ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, hC, rfl⟩ := hstep
    have hinj : Set.InjOn π (Set.univ : Set V) := π.injective.injOn
    refine ⟨hK.rename π, A.image π, Q.image π,
      hAQ.rename hinj (fun _ _ => Set.subset_univ _) (Set.subset_univ _),
      isAdmissible_rename hadm π, by simpa using hoA, by simpa using hoQ, ?_,
      Pachner.rename_exchange hinj (fun _ _ => Set.subset_univ _) (Set.subset_univ _)
        (Set.subset_univ _)⟩
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨⟨c, (hC c hc).1, rfl⟩,
      fun hs => (hC c hc).2 ((image_subset_image_iff π.injective).1 hs)⟩

/-- A chain that keeps faces carries each cycle to one with the same values at those faces. -/
theorem exists_signedMoves (h : KeepingMoves o (d + 1) C K L) {ω : (Fin (d + 1) → V) → ℤ}
    (hω : IsTopCycle d K ω) :
    ∃ ω', SignedMoves o d (K, ω) (L, ω') ∧ IsTopCycle d L ω' ∧
      ∀ g : Fin (d + 1) → V, univ.image g ∈ C → ω' g = ω g := by
  induction h with
  | refl => exact ⟨ω, .refl, hω, fun _ _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨ω₁, h₁, hω₁, hC₁⟩ := ih
    obtain ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, hC, rfl⟩ := hstep
    obtain ⟨ω₂, hω₂, hag⟩ := hω₁.exists_agree hK hAQ hadm
    refine ⟨ω₂, h₁.trans (SignedMoves.single ⟨hK, hω₁, hω₂, A, Q, hAQ, hadm, hoA, hoQ, rfl, hag⟩),
      hω₂, fun g hg => ?_⟩
    rw [hag g (hC _ hg).2 (hAQ.not_subset hK (hC _ hg).1), hC₁ g hg]

end KeepingMoves

/-- Every chain of moves carries every cycle. -/
theorem Moves.exists_signedMoves {K L : Set (Finset V)} (h : Moves o (d + 1) K L)
    {ω : (Fin (d + 1) → V) → ℤ} (hω : IsTopCycle d K ω) :
    ∃ ω', SignedMoves o d (K, ω) (L, ω') ∧ IsTopCycle d L ω' := by
  induction h with
  | refl => exact ⟨ω, .refl, hω⟩
  | tail _ hstep ih =>
    obtain ⟨ω₁, h₁, hω₁⟩ := ih
    obtain ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, rfl⟩ := hstep
    obtain ⟨ω₂, hω₂, hag⟩ := hω₁.exists_agree hK hAQ hadm
    exact ⟨ω₂, h₁.trans (SignedMoves.single ⟨hK, hω₁, hω₂, A, Q, hAQ, hadm, hoA, hoQ, rfl, hag⟩),
      hω₂⟩

/-- The change from `K` to `L` at the faces `A` and `Q` is carried by moves in both directions,
each cycle going to one that agrees off `A` and `Q`. -/
def Carries (o : V) (d : ℕ) (K L : Set (Finset V)) (A Q : Finset V) : Prop :=
  (∀ ω, IsTopCycle d K ω →
    ∃ ω', IsTopCycle d L ω' ∧ Agree A Q ω ω' ∧ SignedMoves o d (K, ω) (L, ω')) ∧
  ∀ ω', IsTopCycle d L ω' →
    ∃ ω, IsTopCycle d K ω ∧ Agree A Q ω ω' ∧ SignedMoves o d (K, ω) (L, ω')

/-- The renaming of the whole complex by `π` is carried by moves, cycles being renamed. -/
def CarriesRename (o : V) (d : ℕ) (π : Equiv.Perm V) (K : Set (Finset V)) : Prop :=
  Moves o (d + 1) K (Pachner.rename π K) ∧
    ∀ ω, IsTopCycle d K ω → SignedMoves o d (K, ω) (Pachner.rename π K, pushCycle π ω)

end DefectTQFT.Away
