/-
Fixed states of a braid on pairs of group elements, counted by homomorphisms killing loops.
-/
import Canon.Lemmas.Braid.StrandConjugator
import Canon.ReshetikhinTuraev.LinkingMatrix
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fixed states of a braid on pairs of group elements

A state gives every slot a pair `(g, ψ)` in a group `G`.  A braid word acts on the `ψ` by Artin's
action and carries `g` along the strands, divided by the value of the conjugator of the strand.
The fixed states are counted: for `m` components there are `|G| ^ m` of them for every fixed `ψ`
that kills the product of the conjugators around every component, and none otherwise.

## Main results

* `Dichromatic.stateMap_cons`: the letters act one after the other, the last letter first.
* `Dichromatic.natCard_fixed_stateMap`: the count.
-/

namespace Dichromatic

open Braid ReshetikhinTuraev

variable {n : ℕ} {G : Type*} [Group G]

/-- The action of a braid word on states: `ψ` by Artin's action, `g` along the strands. -/
def stateMap (w : List (Fin (n - 1) × Bool)) (b : Fin n → G × G) (k : Fin n) : G × G :=
  ((b (strandPerm w k)).1 * (FreeGroup.lift (fun l => (b l).2) (strandConjugator w k))⁻¹,
    FreeGroup.lift (fun l => (b l).2) (artinWordEquiv w (FreeGroup.of k)))

/-- The empty word fixes every state. -/
theorem stateMap_nil (b : Fin n → G × G) :
    stateMap ([] : List (Fin (n - 1) × Bool)) b = b := by
  funext k
  simp [stateMap]

/-- A word with one more letter at the front acts by the word, then by the letter. -/
theorem stateMap_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (b : Fin n → G × G) : stateMap (a :: w) b = stateMap [a] (stateMap w b) := by
  funext k
  refine Prod.ext ?_ ?_
  · simp only [stateMap, strandPerm_cons, strandPerm_nil, one_mul, Equiv.Perm.mul_apply,
      strandConjugator_cons, strandConjugator_nil, artinWordEquiv_nil, mul_one, map_mul]
    rw [lift_artinWordEquiv_eq_lift (fun l => (b l).2) w, mul_inv_rev, mul_assoc]
  · simp only [stateMap, artinWordEquiv_cons, artinWordEquiv_nil]
    rw [lift_artinWordEquiv_eq_lift (fun l => (b l).2) w]

/-- The product of the conjugators along the cycle of the strand at `k`: the blackboard parallel
of its component, read from `k`. -/
noncomputable def loopWord (w : List (Fin (n - 1) × Bool)) (k : Fin n) : FreeGroup (Fin n) :=
  ((List.range (Function.minimalPeriod (strandPerm w) k)).map fun i =>
    strandConjugator w ((strandPerm w)^[i] k)).prod

section Orbit

variable {ι : Type*} (σ : Equiv.Perm ι) (u : ι → G)

/-- The product of `N` values along the orbit of `k`. -/
private def orbitProd (k : ι) (N : ℕ) : G := ((List.range N).map fun i => u (σ^[i] k)).prod

private theorem orbitProd_succ (k : ι) (N : ℕ) :
    orbitProd σ u k (N + 1) = orbitProd σ u k N * u (σ^[N] k) := by
  simp [orbitProd, List.range_succ]

private theorem apply_iterate {g : ι → G} (hg : ∀ k, g (σ k) = g k * u k) (k : ι) :
    ∀ N, g (σ^[N] k) = g k * orbitProd σ u k N
  | 0 => by simp [orbitProd]
  | N + 1 => by
    rw [Function.iterate_succ_apply', hg, apply_iterate hg k N, orbitProd_succ, mul_assoc]

private theorem orbitProd_add {k : ι} {p : ℕ} (hk : σ^[p] k = k) (N : ℕ) :
    orbitProd σ u k (p + N) = orbitProd σ u k p * orbitProd σ u k N := by
  induction N with
  | zero => simp [orbitProd]
  | succ N ih =>
    rw [← Nat.add_assoc, orbitProd_succ, ih, orbitProd_succ, mul_assoc, Nat.add_comm p N,
      Function.iterate_add_apply, hk]

private theorem orbitProd_mod {k : ι} {p : ℕ} (hk : σ^[p] k = k)
    (hu : orbitProd σ u k p = 1) (N : ℕ) : orbitProd σ u k N = orbitProd σ u k (N % p) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos p with hp | hp
    · simp [hp]
    rcases Nat.lt_or_ge N p with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [orbitProd_add σ u hk, hu, one_mul, ih M (by omega), Nat.add_mod_left]

/-- A twisted-periodic function on the points of a permutation is free on one point of every
cycle when every cycle has product one, and does not exist otherwise. -/
private theorem natCard_twistedPeriodic [Finite ι] :
    Nat.card {g : ι → G // ∀ k, g (σ k) = g k * u k} =
      open scoped Classical in
      if ∀ k, orbitProd σ u k (Function.minimalPeriod σ k) = 1 then
        Nat.card G ^ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) else 0 := by
  classical
  split_ifs with hu
  · have : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
    rw [← Nat.card_fun]
    have hreach : ∀ a : ι, ∃ i : ℕ,
        σ^[i] (Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a)) = a := fun a => by
      obtain ⟨i, hi⟩ :=
        (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) a).exists_nat_pow_eq
      exact ⟨i, by rw [← Equiv.Perm.coe_pow]; exact hi⟩
    choose idx hidx using hreach
    have hclass : ∀ (i : ℕ) (a : ι), Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ^[i] a) =
        Quotient.mk _ a := fun i a =>
      Quotient.sound (Equiv.Perm.SameCycle.symm ⟨i, by simp [Equiv.Perm.coe_pow]⟩)
    let sol : (Quotient (Equiv.Perm.SameCycle.setoid σ) → G) → ι → G := fun c a =>
      c (Quotient.mk _ a) *
        orbitProd σ u (Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a)) (idx a)
    have hwd : ∀ (a : ι) (i j : ℕ), σ^[i] a = σ^[j] a →
        orbitProd σ u a i = orbitProd σ u a j := fun a i j h => by
      have hp : σ^[Function.minimalPeriod σ a] a = a := Function.iterate_minimalPeriod
      have hpos : 0 < Function.minimalPeriod σ a :=
        Function.IsPeriodicPt.minimalPeriod_pos (n := orderOf σ) (orderOf_pos σ) (by
          change σ^[orderOf σ] a = a
          rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
          rfl)
      rw [orbitProd_mod σ u hp (hu a) i, orbitProd_mod σ u hp (hu a) j]
      congr 1
      refine Function.iterate_injOn_Iio_minimalPeriod (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) ?_
      simp only [Function.iterate_mod_minimalPeriod_eq, h]
    refine Nat.card_congr
      { toFun := fun g c => g.1 (Quotient.out c)
        invFun := fun c => ⟨sol c, fun k => ?_⟩
        left_inv := fun g => Subtype.ext (funext fun a => ?_)
        right_inv := fun c => funext fun q => ?_ }
    · have hq := hclass 1 k
      simp only [Function.iterate_one] at hq
      simp only [sol, hq, mul_assoc]
      congr 1
      rw [hwd _ (idx (σ k)) (idx k + 1) ?_, orbitProd_succ, hidx k]
      rw [Function.iterate_succ_apply', hidx k]
      have := hidx (σ k)
      rwa [hq] at this
    · change g.1 _ * orbitProd σ u _ (idx a) = g.1 a
      rw [← apply_iterate σ u g.2, hidx a]
    · change c (Quotient.mk _ (Quotient.out q)) * _ = c q
      rw [Quotient.out_eq]
      have h := hwd (Quotient.out q) (idx (Quotient.out q)) 0 (by
        have := hidx (Quotient.out q)
        rwa [Quotient.out_eq] at this)
      rw [h]
      simp [orbitProd]
  · refine @Nat.card_of_isEmpty _ ⟨fun g => hu fun k => ?_⟩
    have h := apply_iterate σ u g.2 k (Function.minimalPeriod σ k)
    rw [Function.iterate_minimalPeriod] at h
    exact mul_eq_left.mp h.symm

end Orbit

/-- **The fixed states.** The states fixed by a word whose `ψ` is trivial on some components are
`|G| ^ (number of components)` for every such `ψ` that the word fixes and that kills the loops
of the components. -/
theorem natCard_fixed_stateMap [Finite G] (w : List (Fin (n - 1) × Bool))
    (free : Component w → Prop) :
    Nat.card {b : Fin n → G × G //
        (∀ k, free (Component.mk w k) ∨ (b k).2 = 1) ∧ stateMap w b = b} =
      Nat.card G ^ Fintype.card (Component w) *
        Nat.card {ψ : Fin n → G //
          (∀ k, FreeGroup.lift ψ (artinWordEquiv w (FreeGroup.of k)) = ψ k) ∧
            (∀ k, free (Component.mk w k) ∨ ψ k = 1) ∧
            ∀ k, FreeGroup.lift ψ (loopWord w k) = 1} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let P : (Fin n → G) → Prop := fun ψ =>
    (∀ k, FreeGroup.lift ψ (artinWordEquiv w (FreeGroup.of k)) = ψ k) ∧
      ∀ k, free (Component.mk w k) ∨ ψ k = 1
  let Sol : (Fin n → G) → Type _ := fun ψ =>
    {g : Fin n → G // ∀ k, g (strandPerm w k) = g k * FreeGroup.lift ψ (strandConjugator w k)}
  let e : {b : Fin n → G × G //
      (∀ k, free (Component.mk w k) ∨ (b k).2 = 1) ∧ stateMap w b = b} ≃
      Σ ψ : {ψ : Fin n → G // P ψ}, Sol ψ.1 :=
    { toFun := fun b => ⟨⟨fun l => (b.1 l).2,
          fun k => congrArg Prod.snd (congrFun b.2.2 k), b.2.1⟩,
        ⟨fun l => (b.1 l).1, fun k =>
          mul_inv_eq_iff_eq_mul.mp (congrArg Prod.fst (congrFun b.2.2 k))⟩⟩
      invFun := fun x => ⟨fun l => (x.2.1 l, x.1.1 l), x.1.2.2, funext fun k =>
        Prod.ext (mul_inv_eq_iff_eq_mul.mpr (x.2.2 k)) (x.1.2.1 k)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hloop : ∀ ψ : Fin n → G, ∀ k,
      FreeGroup.lift ψ (loopWord w k) = orbitProd (strandPerm w)
        (fun l => FreeGroup.lift ψ (strandConjugator w l)) k
        (Function.minimalPeriod (strandPerm w) k) := fun ψ k => by
    simp [loopWord, orbitProd, map_list_prod, List.map_map, Function.comp_def]
  rw [Nat.card_congr e, Nat.card_sigma]
  rw [Finset.sum_congr rfl fun ψ _ => natCard_twistedPeriodic (strandPerm w) _,
    ]
  let _ : DecidablePred fun ψ : {ψ : Fin n → G // P ψ} => ∀ k, orbitProd (strandPerm w)
      (fun l => FreeGroup.lift ψ.1 (strandConjugator w l)) k
        (Function.minimalPeriod (strandPerm w) k) = 1 := fun _ => Classical.propDecidable _
  refine (Finset.sum_filter (fun ψ : {ψ : Fin n → G // P ψ} => ∀ k, orbitProd (strandPerm w)
      (fun l => FreeGroup.lift ψ.1 (strandConjugator w l)) k
        (Function.minimalPeriod (strandPerm w) k) = 1) _).symm.trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  · rw [← Nat.card_eq_fintype_card]
    rfl
  · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter P fun ψ => ∀ k,
      orbitProd (strandPerm w) (fun l => FreeGroup.lift ψ (strandConjugator w l)) k
        (Function.minimalPeriod (strandPerm w) k) = 1).trans (Equiv.subtypeEquivRight fun ψ => ?_))
    simp only [P, hloop, and_assoc]

end Dichromatic
