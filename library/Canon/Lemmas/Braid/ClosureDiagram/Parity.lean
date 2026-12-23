import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.Diagram.Component
import Canon.Diagram.Linking
import Mathlib.Data.ZMod.Basic

/-!
# The parity of the number of components of a closed braid with vanishing framings
-/

namespace Braid

open Equiv Diagram

variable {n : ℕ}

/-- Multiplying a permutation by a transposition changes the parity of its number of cycles. -/
theorem even_numCycles_mul_swap_add {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α)
    {x y : α} (hxy : x ≠ y) : Even (numCycles (f * swap x y) + numCycles f + 1) := by
  rw [numCycles_eq_natCard, numCycles_eq_natCard]
  by_cases h : f.SameCycle x y
  · rw [Equiv.Perm.card_cycles_mul_swap_of_sameCycle f h hxy]
    exact ⟨Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) + 1, by ring⟩
  · have h1 := Equiv.Perm.card_cycles_mul_swap_of_not_sameCycle f h
    rw [← h1]
    exact ⟨Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (f * swap x y))) + 1, by ring⟩

/-- The number of cycles of the permutation of the braid of a word on `n` strands has the parity
of `n` plus the length of the word. -/
theorem even_numCycles_toPerm_add (w : List (Fin (n - 1) × Bool)) :
    Even (numCycles (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) + n + w.length) := by
  induction w using List.reverseRecOn with
  | nil =>
    have h1 : (FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) : FreeGroup (Fin (n - 1))) = 1 := rfl
    rw [h1, map_one, map_one, numCycles_eq_natCard, Equiv.Perm.card_cycles_one]
    simp
  | append_singleton w a ih =>
    have h1 : (FreeGroup.mk (w ++ [a]) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk w * FreeGroup.mk [a] := FreeGroup.mul_mk.symm
    rw [h1, map_mul, map_mul, toPerm_mk_singleton]
    have hne : (⟨a.1.val, by omega⟩ : Fin n) ≠ ⟨a.1.val + 1, by omega⟩ := by
      rw [Ne, Fin.ext_iff]
      simp
    have h2 := even_numCycles_mul_swap_add
      (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) hne
    rw [List.length_append, List.length_singleton]
    rw [Nat.even_iff] at ih h2 ⊢
    unfold BraidGroup.adjSwap
    omega

/-- The entries of the linking matrix of an oriented diagram add up to its writhe. -/
theorem sum_sum_linking_eq_writhe (D : PD) (o : D.Orientation) :
    ∑ a, ∑ b, D.linking o a b = D.writhe o := by
  have h : ∀ a b, D.linking o a b =
      ∑ c, if D.overComponent c = a ∧ D.underComponent c = b then D.sign o c else 0 := by
    intro a b
    unfold PD.linking
    rw [Finset.sum_filter]
  have h2 : ∀ a, (∑ b, ∑ c,
      if D.overComponent c = a ∧ D.underComponent c = b then D.sign o c else 0) =
        ∑ c, if D.overComponent c = a then D.sign o c else 0 := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : D.overComponent c = a <;> simp [hc]
  simp only [h, h2]
  unfold PD.writhe
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp

/-- A symmetric integer matrix with zero diagonal has an even sum of entries. -/
theorem even_sum_sum_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℤ)
    (hs : ∀ a b, f a b = f b a) (hd : ∀ a, f a a = 0) : Even (∑ a, ∑ b, f a b) := by
  have key : ((∑ a, ∑ b, f a b : ℤ) : ZMod 2) = 0 := by
    push_cast
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_involution (fun p _ => Prod.swap p) ?_ ?_ (fun _ _ => Finset.mem_univ _)
      (fun p _ => Prod.swap_swap p)
    · rintro ⟨a, b⟩ -
      simp only [Prod.swap_prod_mk]
      rw [hs b a]
      exact CharTwo.add_self_eq_zero _
    · rintro ⟨a, b⟩ - hne heq
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      exact hne (by simp [hd])
  rw [even_iff_two_dvd]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 key

/-- If all the components of the closure of a braid word on `n` strands have blackboard framing
zero, then the number of its components has the parity of `n`. -/
theorem even_add_card_component_closureDiagram (w : List (Fin (n - 1) × Bool))
    (h : ∀ a, (closureDiagram w).linkingMatrix (closureOrientation w) a a = 0) :
    Even (n + Fintype.card (closureDiagram w).Component) := by
  have hP := isPlanar_closureDiagram w
  have hsymm : ∀ a b, (closureDiagram w).linking (closureOrientation w) a b =
      (closureDiagram w).linking (closureOrientation w) b a := by
    intro a b
    unfold PD.linking PD.overComponent PD.underComponent
    exact hP.sum_sign_comm _ (fun d => (closureDiagram w).componentOf d = a)
      (fun d => (closureDiagram w).componentOf d = b)
      (fun d => by rw [(closureDiagram w).componentOf_edge])
      (fun d => by rw [(closureDiagram w).componentOf_opp])
      (fun d => by rw [(closureDiagram w).componentOf_edge])
      (fun d => by rw [(closureDiagram w).componentOf_opp])
  have h1 := even_sum_sum_of_symm _ hsymm h
  rw [sum_sum_linking_eq_writhe, writhe_closureOrientation, BraidGroup.toAdd_exponentSum_mk] at h1
  have h2 : w.length = (w.countP fun x => x.2 = true) + (w.countP fun x => x.2 = false) := by
    rw [List.length_eq_countP_add_countP (fun x : Fin (n - 1) × Bool => x.2 = true) (l := w)]
    congr 1
    refine List.countP_congr fun x _ => ?_
    simp
  have h3 := even_numCycles_toPerm_add w
  rw [PD.card_component, numComponents_closureDiagram]
  rw [Int.even_iff] at h1
  rw [Nat.even_iff] at h3 ⊢
  omega

end Braid

