/-
The braid of a clasp.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetStrands

/-!
# The braid of a clasp

The negative clasp of two strands, the first carried over those between, is the inverse of the
generator of the pure braid group for these strands.

## Main results

* `FiniteTypeFoundations.CylinderLie.mk_claspAt`.
-/

open Braid Braid.BraidGroup Braid.PureBraidGroup Braid.Combing

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

/-- Carrying the first strand over one more. -/
theorem claspAt_succ (p d : ℕ) :
    claspAt p (p + 1 + d + 1) =
      (p, true) :: claspAt (p + 1) (p + 1 + d + 1) ++ [(p, false)] := by
  have h1 : p + 1 + d + 1 - 1 - p = d + 1 := by omega
  have h2 : p + 1 + d + 1 - 1 - (p + 1) = d := by omega
  simp only [claspAt, undoCrossings, h1, h2, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.add_zero, List.reverse_cons, List.map_append, List.map_reverse, List.cons_append,
    List.append_assoc, Bool.not_true, List.map_nil]
  simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- **A clasp is an inverse generator** `(A p q)⁻¹` of the pure braid group. -/
theorem mk_claspAt {N : ℕ} (p q : Fin N) (h : p < q) :
    ∃ v : List (Fin (N - 1) × Bool), positions v = claspAt p q ∧
      BraidGroup.mk N (FreeGroup.mk v) = (A p q)⁻¹ := by
  obtain ⟨d, hd⟩ : ∃ d, q.val = p.val + d + 1 :=
    ⟨q.val - p.val - 1, by have := Fin.lt_def.1 h; omega⟩
  clear h
  induction d generalizing p with
  | zero =>
    have hp : p.val < N - 1 := by omega
    refine ⟨[(⟨p, hp⟩, false), (⟨p, hp⟩, false)], ?_, ?_⟩
    · rw [show (q : ℕ) = p + 1 by omega]
      simp [positions, claspAt, undoCrossings]
    · rw [A_eq_pureGen p.val 0 rfl (by omega), pureGen_zero,
        show ([(⟨p, hp⟩, false), (⟨p, hp⟩, false)] : List (Fin (N - 1) × Bool)) =
          FreeGroup.invRev ([(⟨p, hp⟩, true)] ++ [(⟨p, hp⟩, true)]) from rfl,
        ← FreeGroup.inv_mk, ← FreeGroup.mul_mk, map_inv, map_mul, gen_of_lt hp]
      rfl
  | succ d ih =>
    have hp : p.val < N - 1 := by omega
    set p' : Fin N := ⟨p + 1, by omega⟩ with hp'
    obtain ⟨v, hv, hmk⟩ := ih p' (by show q.val = p.val + 1 + d + 1; omega)
    refine ⟨[(⟨p, hp⟩, false)] ++ v ++ [(⟨p, hp⟩, true)], ?_, ?_⟩
    · rw [show (q : ℕ) = p + 1 + d + 1 by omega, claspAt_succ,
        ← show (q : ℕ) = p + 1 + d + 1 by omega, ← show (p' : ℕ) = p + 1 from rfl, ← hv]
      simp [positions, List.map_reverse]
    · have hA : gen N p * A p q * (gen N p)⁻¹ = A p' q := by
        rw [PureBraid.gen_conj_A_of_ne p.val hp (by omega) (by omega), toPerm_gen hp]
        congr 1
        · exact Equiv.swap_apply_left _ _
        · exact Equiv.swap_apply_of_ne_of_ne (fun e => by simp [Fin.ext_iff] at e; omega)
            (fun e => by simp [Fin.ext_iff] at e; omega)
      have hg : BraidGroup.mk N (FreeGroup.mk [(⟨p, hp⟩, true)]) = gen N p :=
        (gen_of_lt hp).symm
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
        show ([(⟨p, hp⟩, false)] : List (Fin (N - 1) × Bool)) =
          FreeGroup.invRev [(⟨p, hp⟩, true)] from rfl,
        ← FreeGroup.inv_mk, map_mul, map_mul, map_inv, hg, hmk, ← hA]
      group

end FiniteTypeFoundations.CylinderLie
