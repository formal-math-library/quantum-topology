/-
The class of the Brunnian braid.
-/
import Canon.Knot.GoussarovMove
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.PureGenerators
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidNaturality
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordMonomials

/-!
# The class of the Brunnian braid

The braid of the Brunnian word on `n + 2` strands lies in the term `n` of the lower central series
of the pure braids and its class in the Drinfeld–Kohno Lie algebra is the element of a tree: a
bracketing of the first `n + 1` strands read from the last one.

## Main results

* `DeepBraid.exists_pure_brunnianWord`: the pure braid and its class.
-/

open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.DeepBraid

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra Braid ChordRoot
open Knot.IsGoussarovMove (brunnianWord)

variable (F : Type*) [Field F] [CharZero F]

/-- The braid of the next Brunnian word is the commutator of the one before it and the last
clasp. -/
theorem mk_brunnianWord_add_one (n : ℕ) :
    BraidGroup.mk (n + 1 + 2) (FreeGroup.mk (brunnianWord (n + 1))) =
      ⁅BraidGroup.inclSucc (n + 2) (BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n))),
        BraidGroup.σ (⟨n + 1, by omega⟩ : Fin (n + 1 + 2 - 1)) ^ 2⁆ := by
  have hc : BraidGroup.mk (n + 1 + 2) (FreeGroup.mk ((brunnianWord n).map
      fun a => ((⟨a.1.val, by omega⟩ : Fin (n + 1 + 2 - 1)), a.2))) =
      BraidGroup.inclSucc (n + 2) (BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n))) := by
    rw [← MonoidHom.comp_apply, show (BraidGroup.inclSucc (n + 2)).comp (BraidGroup.mk (n + 2)) =
      (BraidGroup.mk (n + 1 + 2)).comp (FreeGroup.map fun i : Fin (n + 2 - 1) =>
        (⟨i.val, by omega⟩ : Fin (n + 1 + 2 - 1))) from FreeGroup.ext_hom _ _ fun i => by
          simp only [MonoidHom.comp_apply, FreeGroup.map.of, BraidGroup.mk_of,
            BraidGroup.inclSucc_σ],
      MonoidHom.comp_apply, FreeGroup.map.mk]
  rw [brunnianWord]
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv]
  rw [hc, commutatorElement_def]
  rfl

/-- **The class of the Brunnian braid** is a bracketing read from its last strand. -/
theorem exists_pure_brunnianWord (n : ℕ) :
    ∃ p : ↥(PureBraidGroup (n + 2)),
      (p : BraidGroup (n + 2)) = BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n)) ∧
      p ∈ pureLCS (n + 2) n ∧
      ∃ K : FreeLieAlgebra F (Fin (n + 2)), Bracketing (Finset.univ.erase (Fin.last (n + 1))) K ∧
        infinitesimalClass F n p = fromRoot (genFamily F) (Fin.last (n + 1)) K := by
  induction n with
  | zero =>
    refine ⟨pureA 0 1, ?_, Subgroup.mem_top _, FreeLieAlgebra.of F 0, ?_, ?_⟩
    · exact (PureBraidGroup.A_adjacent (n := 2) ⟨0, by omega⟩).trans rfl
    · rw [show (Finset.univ.erase (Fin.last 1) : Finset (Fin 2)) = {0} by decide]
      exact Bracketing.of 0
    · rw [infinitesimalClass_pureA (by decide), FreeLieAlgebra.lift_of_apply,
        ← genFamily_of_ne F (by decide : (0 : Fin 2) ≠ 1), genFamily_comm]
      rfl
  | succ n ih =>
    obtain ⟨p, hp, hmem, K, hK, hcls⟩ := ih
    obtain ⟨φ, hgen, hroot⟩ := exists_rename (R := F) (Fin.castSucc_injective (n + 2))
    set q := PureBraidGroup.inclSucc (n + 2) p with hq
    have hqmem : q ∈ pureLCS (n + 2 + 1) n :=
      Subgroup.map_mem_lowerCentralSeries _ le_top hmem
    have hqcls : infinitesimalClass F n q = fromRoot (genFamily F) (Fin.last (n + 1)).castSucc
        (FreeLieAlgebra.lift F (fun i => FreeLieAlgebra.of F i.castSucc) K) := by
      rw [hq, infinitesimalClass_map (PureBraidGroup.inclSucc (n + 2)) φ (fun s t hst => ?_) n p
        hmem, hcls, hroot]
      rw [show PureBraidGroup.inclSucc (n + 2) (pureA s t) = pureA s.castSucc t.castSucc from
          PureBraidGroup.inclSucc_mk_A s t,
        infinitesimalClass_pureA (fun e => hst.ne (Fin.castSucc_injective _ e)),
        infinitesimalClass_pureA hst.ne, ← genFamily_of_ne F hst.ne, hgen,
        genFamily_of_ne F (fun e => hst.ne (Fin.castSucc_injective _ e))]
    set v : Fin (n + 2 + 1) := (Fin.last (n + 1)).castSucc with hv
    set w : Fin (n + 2 + 1) := Fin.last (n + 2) with hw
    have hvw : v ≠ w := (Fin.castSucc_lt_last _).ne
    have hK' := bracketing_map (f := Fin.castSucc) (Fin.castSucc_injective (n + 2)) hK
    obtain ⟨K', hK'', he⟩ := exists_bracketing_lie_gen hvw hK'
      (by simp [hv])
      (by simp [hw, (Fin.castSucc_lt_last _).ne])
    have hc : ⁅q, pureA v w⁆ ∈ pureLCS (n + 2 + 1) (n + 1) :=
      Subgroup.commutator_mem_commutator hqmem (Subgroup.mem_top _)
    refine ⟨⁅q, pureA v w⁆, ?_, hc, K', ?_, ?_⟩
    · have hA : ((pureA v w : ↥(PureBraidGroup (n + 2 + 1))) : BraidGroup (n + 2 + 1)) =
          BraidGroup.σ (⟨n + 1, by omega⟩ : Fin (n + 1 + 2 - 1)) ^ 2 :=
        PureBraidGroup.A_adjacent (n := n + 2 + 1) ⟨n + 1, by omega⟩
      rw [mk_brunnianWord_add_one, ← hp, ← hA]
      rfl
    · convert hK'' using 1
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hv, hw, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
      · simp [hv, hw, (Fin.castSucc_lt_last _).ne, Fin.castSucc_inj, em]
    · rw [infinitesimalClass_commutator (b := 0) hqmem (Subgroup.mem_top _) hc, hqcls,
        infinitesimalClass_pureA hvw, ← genFamily_of_ne F hvw, he]

end FiniteTypeFoundations.DeepBraid
