import Canon.Lemmas.AltlandZirnbauer.PairSums
import Canon.Lemmas.FreeFermion.MomentumRelations
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Congruence.Basic

/-!
# Phases are Hamiltonians up to homotopy and augmentation

Two gapped Hamiltonians on momentum space have the same phase exactly when they become homotopic
after adding trivial ones, and every phase is the phase of a Hamiltonian.

## Main results

* `AltlandZirnbauer.MomentumPhases.mk_eq_mk_iff`: equality of phases.
* `AltlandZirnbauer.MomentumPhases.mk_surjective`: every phase is that of a pair.
-/

universe u

namespace AltlandZirnbauer

/-- Classes of objects with a sum and trivial objects form a group if every object has a complement.
Two objects have the same class exactly when sums of them with trivial objects are equivalent. -/
lemma exists_addCommGroup {α : Type u} (s : Setoid α) (op : α → α → α)
    (hop : ∀ ⦃a a'⦄, s a a' → ∀ ⦃b b'⦄, s b b' → s (op a b) (op a' b'))
    (hassoc : ∀ a b c, s (op (op a b) c) (op a (op b c))) (hcomm : ∀ a b, s (op a b) (op b a))
    {N : α → Prop} {z : α} (hz : N z) (hN : ∀ {a b}, N a → N b → N (op a b))
    (hneg : ∀ a, ∃ b n, N n ∧ s (op b a) n) :
    ∃ (G : Type u) (_ : AddCommGroup G) (f : α → G), (∀ a b, s a b → f a = f b) ∧
      (∀ a b, f (op a b) = f a + f b) ∧ (∀ n, N n → f n = 0) ∧
      ∀ a b, f a = f b → ∃ n n', N n ∧ N n' ∧ s (op a n) (op b n') := by
  let _ : AddCommSemigroup (Quotient s) :=
    { add := Quotient.map₂ op hop
      add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact Quotient.sound (hassoc a b c)
      add_comm := by rintro ⟨a⟩ ⟨b⟩; exact Quotient.sound (hcomm a b) }
  have add_mk (a b : α) : (⟦op a b⟧ : Quotient s) = ⟦a⟧ + ⟦b⟧ := rfl
  let c : AddCon (Quotient s) :=
    { r := fun a b => ∃ n n', N n ∧ N n' ∧ a + ⟦n⟧ = b + ⟦n'⟧
      iseqv := ⟨fun a => ⟨z, z, hz, hz, rfl⟩, fun ⟨n, n', h, h', e⟩ => ⟨n', n, h', h, e.symm⟩,
        fun {a b d} ⟨n, n', h, h', e⟩ ⟨m, m', i, i', e'⟩ => ⟨op n m, op m' n', hN h i, hN i' h', by
          rw [add_mk, add_mk, ← add_assoc, e, add_right_comm, e', add_assoc]⟩⟩
      add' := fun {a a' b b'} ⟨n, n', h, h', e⟩ ⟨m, m', i, i', e'⟩ =>
        ⟨op n m, op n' m', hN h i, hN h' i', by
          rw [add_mk, add_mk, add_add_add_comm, e, e', add_add_add_comm]⟩ }
  have zero {n : α} (hn : N n) (a : c.Quotient) : a + ((⟦n⟧ : Quotient s) : c.Quotient) = a := by
    induction a using AddCon.induction_on with | _ a
    exact (AddCon.eq c).2 ⟨z, op n z, hz, hN hn hz, by rw [add_mk, add_assoc]⟩
  have neg (a : c.Quotient) : ∃ b, b + a = ((⟦z⟧ : Quotient s) : c.Quotient) := by
    induction a using AddCon.induction_on with | _ a
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨b, n, hn, h⟩ := hneg a
    refine ⟨((⟦b⟧ : Quotient s) : c.Quotient), (AddCon.eq c).2 ⟨z, n, hz, hn, ?_⟩⟩
    exact (congrArg (· + ⟦z⟧) (Quotient.sound h)).trans (add_comm _ _)
  choose ν hν using neg
  let _ : Zero c.Quotient := ⟨((⟦z⟧ : Quotient s) : c.Quotient)⟩
  let _ : Neg c.Quotient := ⟨ν⟩
  let _ : AddCommGroup c.Quotient :=
    { AddGroup.ofLeftAxioms (add_assoc (G := c.Quotient))
        (fun a => (add_comm _ _).trans (zero hz a)) hν with
      add_comm := add_comm }
  refine ⟨c.Quotient, inferInstance, fun a => ((⟦a⟧ : Quotient s) : c.Quotient),
    fun a b h => congrArg _ (Quotient.sound h), fun _ _ => rfl, fun n hn => ?_, fun a b h => ?_⟩
  · exact (zero_add _).symm.trans (zero hn 0)
  · obtain ⟨n, n', h, h', e⟩ := (AddCon.eq c).1 h
    exact ⟨n, n', h, h', Quotient.exact e⟩

open FreeFermion

variable {L : CartanLabel} {d : ℕ}

namespace MomentumPhases

open MomentumPair

/-- Two pairs have the same phase exactly when sums of them with trivial pairs are homotopic. -/
theorem mk_eq_mk_iff {P Q : MomentumPair L d} :
    mk P = mk Q ↔ ∃ N N' S T : MomentumPair L d, N.IsTrivial ∧ N'.IsTrivial ∧
      S.IsDirectSum P N ∧ T.IsDirectSum Q N' ∧ S.Homotopic T := by
  constructor
  · intro h
    obtain ⟨G, _, f, hf, hadd, hN, H⟩ := exists_addCommGroup ⟨_, equivalence_exists_isIsometric⟩
      MomentumPair.sum (fun _ _ ⟨_, h, h'⟩ _ _ ⟨_, i, i'⟩ => ⟨_, h.sum i, h'.sum i'⟩)
      (fun P Q R => ⟨_, isIsometric_sum_assoc P Q R, equivalence_homotopic.refl _⟩)
      (fun P Q => ⟨_, isIsometric_sum_comm P Q, equivalence_homotopic.refl _⟩)
      (N := IsTrivial) (z := ofMatrix (isMomPair_zero L d)) (fun _ => rfl)
      (fun h h' k => congrArg₂ ClassSpace.diag (h k) (h' k)) fun P => by
        obtain ⟨N, hN, h⟩ := P.exists_isTrivial_homotopic
        exact ⟨P.opposite, N, hN, _, isIsometric_sum_comm _ _, h⟩
    have key : phaseRelations L d ≤ (FreeAbelianGroup.lift f).ker := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ((⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩) | ⟨P, h, rfl⟩)
      · show FreeAbelianGroup.lift f _ = 0
        rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          hf P Q ⟨P, .refl P, h⟩, sub_self]
      · show FreeAbelianGroup.lift f _ = 0
        rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of, hf P _ ⟨_, isDirectSum_iff_isIsometric.1 h,
            equivalence_homotopic.refl _⟩, hadd, add_sub_cancel_left, sub_self]
      · show FreeAbelianGroup.lift f _ = 0
        rw [FreeAbelianGroup.lift_apply_of, hN P h]
    have e := congrArg (QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) key) h
    obtain ⟨N, N', hN, hN', R, i, i'⟩ := H P Q (by simpa [mk] using e)
    exact ⟨N, N', R, Q.sum N', hN, hN', isDirectSum_iff_isIsometric.2 i.symm,
      isDirectSum_iff_isIsometric.2 (.refl _), i'⟩
  · rintro ⟨N, N', S, T, hN, hN', hS, hT, h⟩
    have e := mk_homotopic h
    rwa [mk_directSum hS, mk_directSum hT, mk_trivial hN, mk_trivial hN', add_zero, add_zero] at e

/-- Every phase is the phase of a pair. -/
theorem mk_surjective : Function.Surjective (mk : MomentumPair L d → MomentumPhases L d) := by
  have add (P Q : MomentumPair L d) : mk (P.sum Q) = mk P + mk Q :=
    mk_directSum (isDirectSum_iff_isIsometric.2 (.refl _))
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction a using FreeAbelianGroup.induction_on with
  | zero => exact ⟨ofMatrix (isMomPair_zero L d), mk_trivial fun _ => rfl⟩
  | of P => exact ⟨P, rfl⟩
  | neg P _ =>
    obtain ⟨N, hN, h⟩ := P.exists_isTrivial_homotopic
    exact ⟨P.opposite, eq_neg_of_add_eq_zero_right
      ((add P P.opposite).symm.trans ((mk_homotopic h).trans (mk_trivial hN)))⟩
  | add a b ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    exact ⟨P.sum Q, (add P Q).trans (congrArg₂ (· + ·) hP hQ)⟩

end MomentumPhases

end AltlandZirnbauer
