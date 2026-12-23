/-
The tree of a set nested with each of its translates.
-/
import Canon.Bridge.Proofs.TorusTheorem.NestedFamily
import Canon.Other.Proofs.Lemmas.Combinatorics.OptimalCut
import Mathlib.Algebra.Group.Action.Sum

/-!
# The tree of a nested cut of a group

A subset of a group with finitely many jumps under each right translation, nested with its left
translates, has a dual tree: its translates and their complements form a nested family.  The
group acts without inversion, and the stabilisers of edges are finite.

Route: Dunwoody's construction of a tree from a nested set of cuts.

## Main results

* `TorusTheorem.exists_tree_of_isNested`: the tree.
-/

open Set Canon Canon.OptimalCut
open scoped Pointwise

universe u

noncomputable section

namespace TorusTheorem

namespace NestedTree

variable {Q : Type u} [Group Q] {C k : Set Q}

/-- The sides of a cut: its translates and their complements. -/
def sides (C : Set Q) : Set (Set Q) := {k | ∃ g : Q, k = g • C ∨ k = (g • C)ᶜ}

/-- The sides of a nested cut with finite jumps form a nested family. -/
theorem isNestedFamily (hC : C.Nonempty) (hC' : Cᶜ.Nonempty)
    (hnest : ∀ g : Q, IsNested C (g • C))
    (hjump : ∀ s : Q, {q | ¬(q ∈ C ↔ q * s ∈ C)}.Finite) : IsNestedFamily Q (sides C) where
  smul_mem g := by
    rintro _ ⟨a, rfl | rfl⟩
    exacts [⟨g * a, .inl (smul_smul _ _ _)⟩, ⟨g * a, .inr (by rw [smul_set_compl, smul_smul])⟩]
  compl_mem := by
    rintro _ ⟨g, rfl | rfl⟩
    exacts [⟨g, .inr rfl⟩, ⟨g, .inl (compl_compl _)⟩]
  nonempty := by
    rintro _ ⟨g, rfl | rfl⟩ <;> simp only [← smul_set_compl, smul_set_nonempty]
    exacts [hC, hC']
  nested := by
    have key : ∀ a b : Q, IsNested (a • C) (b • C) := fun a b => by
      simpa [smul_smul] using isNested_smul a (hnest (a⁻¹ * b))
    intro k hk j hj
    have h : IsNested k j := by
      obtain ⟨a, rfl | rfl⟩ := hk <;> obtain ⟨b, rfl | rfl⟩ := hj
      · exact key a b
      · exact isNested_compl_right.2 (key a b)
      · exact isNested_comm.1 (isNested_compl_right.2 (key b a))
      · exact isNested_compl_right.2 (isNested_comm.1 (isNested_compl_right.2 (key b a)))
    rcases h with e | e | e | e
    exacts [.inr (.inr (.inl e)), .inl e, .inr (.inl e), .inr (.inr (.inr e))]
  finite_separating a b := by
    refine ((hjump (a⁻¹ * b)).image fun q => (a * q⁻¹) • C).union
      ((hjump (a⁻¹ * b)).image fun q => ((a * q⁻¹) • C)ᶜ) |>.subset ?_
    rintro j ⟨⟨g, rfl | rfl⟩, ha, hb⟩
    · refine .inl ⟨g⁻¹ * a, ?_, by simp⟩
      simp only [mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at ha hb
      simp [mul_assoc, ha, hb]
    · refine .inr ⟨g⁻¹ * a, ?_, by simp⟩
      simp only [mem_compl_iff, not_not, mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at ha hb
      simp [mul_assoc, ha, hb]

/-- Finitely many elements carry a side to itself or to its complement. -/
theorem finite_smul_eq (hC : C.Nonempty) (hC' : Cᶜ.Nonempty)
    (hjump : ∀ s : Q, {q | ¬(q ∈ C ↔ q * s ∈ C)}.Finite) (hk : k ∈ sides C) :
    {g : Q | g • k = k ∨ g • k = kᶜ}.Finite := by
  obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ : k.Nonempty ∧ kᶜ.Nonempty := by
    obtain ⟨g, rfl | rfl⟩ := hk <;>
      simp only [compl_compl, ← smul_set_compl, smul_set_nonempty]
    exacts [⟨hC, hC'⟩, ⟨hC', hC⟩]
  have hj : {p | ¬(p ∈ k ↔ p * (q⁻¹ * q') ∈ k)}.Finite := by
    obtain ⟨g, hg⟩ := hk
    refine ((hjump (q⁻¹ * q')).image (g * ·)).subset fun p hp => ⟨g⁻¹ * p, ?_, by simp⟩
    rcases hg with rfl | rfl <;>
      simpa [mem_smul_set_iff_inv_smul_mem, mul_assoc, not_iff_not] using hp
  refine Set.Finite.of_finite_image (f := (· * q)) (hj.subset ?_) (mul_left_injective q).injOn
  rintro _ ⟨g, hg, rfl⟩
  have hone : ∀ x, (g * x ∈ g • k) ↔ x ∈ k := fun x => smul_mem_smul_set_iff (a := g)
  rcases hg with e | e
  · show ¬(g * q ∈ k ↔ g * q * (q⁻¹ * q') ∈ k)
    rw [← e, mul_assoc, hone, hone, mul_inv_cancel_left]
    exact fun h => hq' (h.1 hq)
  · have e' : k = (g • k)ᶜ := by rw [e, compl_compl]
    show ¬(g * q ∈ k ↔ g * q * (q⁻¹ * q') ∈ k)
    rw [e', mem_compl_iff, mem_compl_iff, mul_assoc, hone, hone, mul_inv_cancel_left]
    exact fun h => h.2 hq' hq

end NestedTree

open NestedTree

/-- **The tree of a nested cut.** A set of a group with finitely many jumps under each right
translation, infinite with infinite complement and nested with its left translates, gives an
action on a tree without inversion and without fixed vertex in which edges have finite
stabilisers. -/
theorem exists_tree_of_isNested {Q : Type u} [Group Q] (C : Set Q) (hinf : C.Infinite)
    (hinf' : Cᶜ.Infinite) (hnest : ∀ g : Q, IsNested C (g • C))
    (hjump : ∀ s : Q, {q | ¬(q ∈ C ↔ q * s ∈ C)}.Finite) :
    ∃ (V : Type u) (_ : MulAction Q V) (T : SimpleGraph V), T.IsTree ∧
      TreeSplitting.PreservesAdj Q T ∧ TreeSplitting.NoInversion Q T ∧
      (∀ v : V, ∃ g : Q, g • v ≠ v) ∧
      ∀ u v : V, T.Adj u v → {g : Q | g • u = u ∧ g • v = v}.Finite := by
  have hfin : ∀ {k : Set Q}, k ∈ sides C → {g : Q | g • k = k ∨ g • k = kᶜ}.Finite :=
    fun hk => finite_smul_eq hinf.nonempty hinf'.nonempty hjump hk
  have hCs : C ∈ sides C := ⟨1, .inl (one_smul _ _).symm⟩
  refine (exists_tree_of_isNestedFamily
    (isNestedFamily hinf.nonempty hinf'.nonempty hnest hjump) ⟨C, hCs⟩
    (fun E hE => by
      by_contra h
      push Not at h
      exact hinf ((hfin hE).subset fun g _ => or_iff_not_imp_left.2 (h g)))
    fun s hs hcons _ hinvariant hsep => ?_).elim fun V ⟨act, T, hT, hadj, hinv, _, hmove, hedge⟩ =>
      ⟨V, act, T, hT, hadj, hinv, hmove, fun u v h => by
        obtain ⟨E, hE, hfix⟩ := hedge u v h
        exact (hfin hE).subset fun g hg => .inl (hfix g hg.1 hg.2)⟩
  obtain ⟨D, hDs, hDinf⟩ : ∃ D, D ∈ s ∧ Dᶜ.Infinite := by
    by_cases h : C ∈ s
    · exact ⟨C, h, hinf'⟩
    · exact ⟨Cᶜ, by_contra fun h' => h ((hcons C hCs).2 h'), by rwa [compl_compl]⟩
  have hfib : ∀ g : Q, {g' : Q | g' • D = g • D}.Finite := fun g => by
    refine ((hfin (hs hDs)).image (g * ·)).subset fun g' hg' => ⟨g⁻¹ * g', .inl ?_, by simp⟩
    rw [mul_smul, hg', inv_smul_smul]
  have hfin' : {g : Q | (1 : Q) ∉ g • D}.Finite := by
    refine Set.Finite.of_finite_fibers (fun g => g • D) ((hsep 1).subset ?_)
      fun j ⟨g, hg, e⟩ => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨hinvariant g D hDs, hg⟩
    · exact (hfib g).subset fun g' hg' => (show g' • D = j from hg'.2).trans e.symm
  refine hDinf ((hfin'.image (·⁻¹)).subset fun q hq => ⟨q⁻¹, ?_, inv_inv q⟩)
  simpa [mem_smul_set_iff_inv_smul_mem] using hq

end TorusTheorem
