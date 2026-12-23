/-
The classes of products of conjugates of tree words.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TreeBraids
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.TreeSubgroup
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word

/-!
# The classes of products of conjugates of tree words

A tree word of degree `k` spells a pure braid of depth `k` whose class is the element of a tree.
So a product of conjugates of tree words on some of the strands has depth `k`, and its class is
an integral combination of elements of trees.

## Main results

* `TreeClasses.exists_pure_treeWord`: the braid of a tree word.
* `TreeClasses.mem_pureLCS_and_infinitesimalClass_mem`: products of conjugates.
-/

open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.TreeClasses

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra ChordRoot Braid
open Canon (BraidWord)

variable {m n k : ℕ}

/-- The isomorphism of the presentations carries straight strands to straight strands. -/
theorem groupEquiv_inclSucc (x : BraidGroup n) :
    Bridge.Braid.groupEquiv (n + 1) (BraidGroup.inclSucc n x) =
      Canon.BraidGroup.inclusion n.le_succ (Bridge.Braid.groupEquiv n x) :=
  DFunLike.congr_fun (BraidGroup.hom_ext
    (φ := (Bridge.Braid.groupEquiv (n + 1)).toMonoidHom.comp (BraidGroup.inclSucc n))
    (ψ := (Canon.BraidGroup.inclusion n.le_succ).comp (Bridge.Braid.groupEquiv n).toMonoidHom)
    fun i => by simp [BraidGroup.inclSucc_σ, Canon.BraidGroup.inclusion_σ]) x

/-- Several straight strands. -/
theorem groupEquiv_inclLE (h : n ≤ m) (x : ↥(PureBraidGroup n)) :
    Bridge.Braid.groupEquiv m ↑(PureBraidGroup.inclLE h x) =
      Canon.BraidGroup.inclusion h (Bridge.Braid.groupEquiv n ↑x) := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [PureBraidGroup.inclLE_self, MonoidHom.id_apply]
    exact (DFunLike.congr_fun (Canon.BraidGroup.hom_ext
      (φ := Canon.BraidGroup.inclusion le_rfl) (ψ := MonoidHom.id _)
      fun i => by simp) _).symm
  | succ m h ih =>
    rw [PureBraidGroup.inclLE_succ_apply h, PureBraidGroup.coe_inclSucc, groupEquiv_inclSucc, ih,
      Canon.BraidGroup.inclusion_inclusion]

/-- The loop of the strand `i` round a new last strand is `A i (last)`. -/
theorem groupEquiv_A_last (i : Fin n) :
    Bridge.Braid.groupEquiv (n + 1) (PureBraidGroup.A i.castSucc (Fin.last n)) =
      Canon.BraidGroup.lastLoop n i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Canon.BraidGroup.lastLoop_last,
        show (Fin.last n).castSucc = (⟨n, by omega⟩ : Fin (n + 2)) from rfl,
        show Fin.last (n + 1) = (⟨n + 1, by omega⟩ : Fin (n + 2)) from rfl,
        PureBraidGroup.A_adjacent (n := n + 2) ⟨n, by omega⟩, map_pow, Bridge.Braid.groupEquiv_σ,
        Canon.BraidGroup.natGen_of_lt]
    · have hlt : j.castSucc.castSucc < (⟨n, by omega⟩ : Fin (n + 2)) := by
        simp [Fin.lt_def]
      rw [Canon.BraidGroup.lastLoop_castSucc, ← ih j, ← groupEquiv_inclSucc,
        Combing.inclSucc_A,
        show Fin.last (n + 1) = (⟨n + 1, by omega⟩ : Fin (n + 2)) from rfl,
        PureBraidGroup.A_succ_right hlt (by show n + 1 < n + 2; omega), map_mul, map_mul, map_inv,
        Bridge.Braid.groupEquiv_σ,
        Canon.BraidGroup.natGen_of_lt (show n < n + 2 - 1 by omega)]
      rfl

/-- **The braid of a tree word** has depth its degree and the class of a tree. -/
theorem exists_pure_treeWord {t : BraidWord (k + 2)} (ht : BraidWord.IsTreeWord k t) :
    ∃ p : ↥(PureBraidGroup (k + 2)),
      Bridge.Braid.groupEquiv (k + 2) ↑p = Canon.BraidGroup.ofWord t ∧ p ∈ pureLCS (k + 2) k ∧
        infinitesimalClass ℚ k p ∈ treeElements ℚ (k + 2) k := by
  induction ht with
  | clasp =>
    refine ⟨pureA 0 1, ?_, Subgroup.mem_top _, ?_⟩
    · rw [show ((pureA 0 1 : ↥(PureBraidGroup 2)) : BraidGroup 2) = BraidGroup.σ 0 ^ 2 from
        PureBraidGroup.A_adjacent (n := 2) ⟨0, by omega⟩, map_pow, Bridge.Braid.groupEquiv_σ]
      simp [Canon.BraidWord.brunnianWord, Canon.BraidGroup.ofWord, pow_two]
    · obtain ⟨D, hc, hD, e⟩ := exists_tree_fromRoot_eq (R := ℚ) (k := 0) (1 : Fin 2)
        (K := FreeLieAlgebra.of ℚ 0)
        (by rw [show (Finset.univ.erase 1 : Finset (Fin 2)) = {0} by decide]; exact Bracketing.of 0)
      refine ⟨D, id, 1, hc, hD, Function.injective_id, ?_⟩
      simp only [id_eq]
      rw [← e, infinitesimalClass_pureA (by decide), FreeLieAlgebra.lift_of_apply,
        ← genFamily_of_ne ℚ (by decide : (0 : Fin 2) ≠ 1), genFamily_comm]
  | @grow n x _ i ih =>
    obtain ⟨p, hp, hdeep, hcls⟩ := ih
    refine ⟨⁅PureBraidGroup.inclSucc (n + 2) p, pureA i.castSucc (Fin.last (n + 2))⁆, ?_,
      DeepBraid.commutator_mem_treeElements hdeep hcls i⟩
    rw [BraidWord.ofWord_grow, ← hp, ← groupEquiv_inclSucc, ← groupEquiv_A_last i,
      ← map_commutatorElement]
    congr 1

/-- **Products of conjugates of tree words** have depth the degree and classes which are integral
combinations of the elements of trees. -/
theorem mem_pureLCS_and_infinitesimalClass_mem {c : BraidGroup m}
    (hc : Bridge.Braid.groupEquiv m c ∈ Subgroup.closure
      {x | ∃ (h : k + 2 ≤ m) (v : Canon.BraidGroup m) (t : BraidWord (k + 2)),
        BraidWord.IsTreeWord k t ∧
          x = v * Canon.BraidGroup.inclusion h (Canon.BraidGroup.ofWord t) * v⁻¹}) :
    ∃ p : ↥(PureBraidGroup m), (p : BraidGroup m) = c ∧ p ∈ pureLCS m k ∧
      infinitesimalClass ℚ k p ∈ AddSubgroup.closure (treeElements ℚ m k) := by
  suffices h : ∀ x, x ∈ Subgroup.closure _ → ∃ p : ↥(PureBraidGroup m),
      Bridge.Braid.groupEquiv m ↑p = x ∧ p ∈ pureLCS m k ∧
        infinitesimalClass ℚ k p ∈ AddSubgroup.closure (treeElements ℚ m k) by
    obtain ⟨p, hp, rest⟩ := h _ hc
    exact ⟨p, (Bridge.Braid.groupEquiv m).injective hp, rest⟩
  intro x hx
  clear hc c
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, v, t, ht, rfl⟩ := hx
    obtain ⟨q, hq, hdeep, hcls⟩ := exists_pure_treeWord ht
    obtain ⟨β, rfl⟩ := (Bridge.Braid.groupEquiv m).surjective v
    have hmem : PureBraidGroup.inclLE h q ∈ pureLCS m k :=
      Subgroup.map_mem_lowerCentralSeries _ le_top hdeep
    refine ⟨MulAut.conjNormal β (PureBraidGroup.inclLE h q), ?_,
      Subgroup.map_mem_lowerCentralSeries (MulAut.conjNormal β).toMonoidHom le_top hmem,
      AddSubgroup.subset_closure (DeepBraid.infinitesimalClass_conjNormal_mem_treeElements β hmem
        (DeepBraid.infinitesimalClass_inclLE_mem_treeElements h hdeep hcls))⟩
    rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv, groupEquiv_inclLE, hq]
  | one =>
    exact ⟨1, by simp, one_mem _, by
      rw [infinitesimalClass_eq_zero (one_mem _)]; exact zero_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp, hp', hpc⟩ := hx
    obtain ⟨q, hq, hq', hqc⟩ := hy
    exact ⟨p * q, by rw [Subgroup.coe_mul, map_mul, hp, hq], mul_mem hp' hq', by
      rw [infinitesimalClass_mul hp' hq']; exact add_mem hpc hqc⟩
  | inv x _ hx =>
    obtain ⟨p, hp, hp', hpc⟩ := hx
    exact ⟨p⁻¹, by rw [Subgroup.coe_inv, map_inv, hp], inv_mem hp', by
      rw [DeepBraid.apply_inv_eq_neg (infinitesimalClass ℚ k)
        (fun _ hx _ hy => infinitesimalClass_mul hx hy) hp']
      exact neg_mem hpc⟩

end FiniteTypeFoundations.TreeClasses
