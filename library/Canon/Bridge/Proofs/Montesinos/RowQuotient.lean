/-
The orbifold quotient of the group of a closed row with a band.
-/
import Canon.Bridge.Proofs.Montesinos.Classification.Transport
import Canon.Lemmas.Montesinos.Polygon.Incircle
import Mathlib.GroupTheory.Coxeter.Basic

/-!
# The orbifold quotient of the group of a closed row with a band

A closed row with `k` tangles of denominators `αᵢ` and a band has `k + 1` cuts.  Modulo the twist
its group is the Coxeter group of the `k`-cycle with labels `αᵢ`: the top at a cut goes to the
reflection with that number modulo `k`, so the cut after the band to that at the start.

## Main results

* `Diagram.RowGroup.exists_cycleQuotient`
* `Diagram.RowGroup.hom_ext_of_twist`
-/

noncomputable section

namespace Diagram.RowGroup

open PolygonPlane (cycleCoxeter cycleCoxeter_apply add_one_ne_self)

variable {k : ℕ} [NeZero k] {α : ZMod k → ℕ} {c : List (ℤ × ℤ)}

omit [NeZero k] in
/-- The cut after the band is the first one. -/
theorem rowSucc_band (hlen : c.length = k + 1) (j : Fin c.length) (hj : (j : ℕ) = k) :
    rowSucc c j = ⟨0, j.pos⟩ :=
  Fin.ext (by simp [rowSucc, hlen, hj])

omit [NeZero k] in
/-- The cut after a tangle. -/
theorem rowSucc_tangle (hlen : c.length = k + 1) (j : Fin c.length) (hj : (j : ℕ) < k) :
    (rowSucc c j : ℕ) = j + 1 := by
  simp only [rowSucc]
  exact Nat.mod_eq_of_lt (by omega)

omit [NeZero k] in
/-- The top after the band is that at the start times a power of the twist. -/
theorem top_band_mul_top_zero (hlen : c.length = k + 1)
    (hq : ∀ j : Fin c.length, c[j].2 = if (j : ℕ) < k then (α (j : ℕ) : ℤ) else 1)
    (j : Fin c.length) (hj : (j : ℕ) = k) :
    top j * top ⟨0, j.pos⟩ = twist c ^ c[j].1 := by
  have h := top_mul_top_zpow j
  rwa [hq j, if_neg (by omega), zpow_one, rowSucc_band hlen j hj] at h

/-- Homomorphisms that kill the twist and agree on the tops of the tangles are equal. -/
theorem hom_ext_of_twist (hlen : c.length = k + 1)
    (hq : ∀ j : Fin c.length, c[j].2 = if (j : ℕ) < k then (α (j : ℕ) : ℤ) else 1)
    {G : Type} [Group G] {f g : RowGroup c →* G}
    (h : ∀ j : Fin c.length, (j : ℕ) < k → f (top j) = g (top j))
    (hf : f (twist c) = 1) (hg : g (twist c) = 1) : f = g := by
  refine hom_ext (fun j => ?_) (hf.trans hg.symm)
  rcases lt_or_ge (j : ℕ) k with hj | hj
  · exact h j hj
  · have e := top_band_mul_top_zero hlen hq j (by omega)
    have ef := congrArg f e
    have eg := congrArg g e
    rw [map_mul, map_zpow, hf, one_zpow] at ef
    rw [map_mul, map_zpow, hg, one_zpow, ← h ⟨0, j.pos⟩ (NeZero.pos k)] at eg
    exact mul_right_cancel (ef.trans eg.symm)

/-- **The orbifold quotient.**  The group of a row with a band maps onto the cycle group, tops to
reflections and the twist to `1`, with kernel the powers of the twist. -/
theorem exists_cycleQuotient (hk : 3 ≤ k) (hα : ∀ i, 2 ≤ α i) (hlen : c.length = k + 1)
    (hq : ∀ j : Fin c.length, c[j].2 = if (j : ℕ) < k then (α (j : ℕ) : ℤ) else 1) :
    ∃ π : RowGroup c →* (cycleCoxeter hk α hα).Group,
      (∀ j : Fin c.length, π (top j) = (cycleCoxeter hk α hα).simple ((j : ℕ) : ZMod k)) ∧
      π (twist c) = 1 ∧ Function.Surjective π ∧ π.ker = Subgroup.zpowers (twist c) := by
  have : Fact (1 < k) := ⟨by omega⟩
  set M := cycleCoxeter hk α hα
  set cs := M.toCoxeterSystem
  have hM : ∀ i : ZMod k, M i (i + 1) = α i := fun i => by
    simp only [M, cycleCoxeter_apply, if_neg (add_one_ne_self i), if_pos]
  have hself : ∀ i, M.simple i * M.simple i = 1 := cs.simple_mul_simple_self
  obtain ⟨π, hπ, hπh⟩ := exists_hom (c := c)
    (fun j => M.simple ((j : ℕ) : ZMod k)) 1 (fun j => hself _)
    (fun j => by simpa using hself _) fun j => by
      rw [one_zpow, hq j]
      split_ifs with hj
      · rw [zpow_natCast, rowSucc_tangle hlen j hj, Nat.cast_succ, ← hM]
        exact cs.simple_mul_simple_pow _ _
      · rw [zpow_one, rowSucc_band hlen j (by omega), show (j : ℕ) = k by omega,
          ZMod.natCast_self, Nat.cast_zero]
        exact hself 0
  -- the inverse on the quotient by the twist
  have := FibredBoundary.normal_zpowers_twist c
  let K := Subgroup.zpowers (twist c)
  let mk : RowGroup c →* RowGroup c ⧸ K := QuotientGroup.mk' K
  have hmk : ∀ n : ℤ, mk (twist c ^ n) = 1 := fun n =>
    (QuotientGroup.eq_one_iff _).2 (zpow_mem (Subgroup.mem_zpowers _) n)
  let cut : ZMod k → Fin c.length := fun i => ⟨i.val, by have := ZMod.val_lt i; omega⟩
  have hinv : ∀ i, mk (top (cut i)) * mk (top (cut i)) = 1 := fun i => by
    rw [← map_mul, top_mul_self, map_one]
  have hnext : ∀ i, mk (top (rowSucc c (cut i))) = mk (top (cut (i + 1))) := fun i => by
    have hi := ZMod.val_lt i
    have h1 : (rowSucc c (cut i) : ℕ) = i.val + 1 := rowSucc_tangle hlen _ hi
    rcases lt_or_ge (i.val + 1) k with h | h
    · congr 2
      refine Fin.ext ?_
      rw [h1]
      show i.val + 1 = (i + 1).val
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt h]
    · have e := congrArg mk (top_band_mul_top_zero hlen hq (rowSucc c (cut i)) (by omega))
      rw [map_mul, hmk] at e
      have h0 : cut (i + 1) = ⟨0, (cut i).pos⟩ := Fin.ext (by
        show (i + 1).val = 0
        rw [ZMod.val_add, ZMod.val_one, show i.val + 1 = k by omega, Nat.mod_self])
      rw [h0]
      refine (eq_inv_of_mul_eq_one_left e).trans (inv_eq_of_mul_eq_one_right ?_)
      rw [← map_mul, top_mul_self, map_one]
  have hrel : ∀ i, (mk (top (cut i)) * mk (top (cut (i + 1)))) ^ α i = 1 := fun i => by
    have hi : (cut i : ℕ) < k := ZMod.val_lt i
    have e := congrArg mk (top_mul_top_zpow (cut i))
    rw [hq, if_pos hi, ZMod.natCast_zmod_val, zpow_natCast, map_pow, map_mul, hmk, hnext] at e
    exact e
  have hlift : M.IsLiftable fun i => mk (top (cut i)) := fun i i' => by
    simp only [M, cycleCoxeter_apply]
    split_ifs with h h' h''
    · rw [h, pow_one, hinv]
    · rw [h', hrel]
    · rw [h'', ← inv_inj, inv_one, ← inv_pow, mul_inv_rev,
        inv_eq_of_mul_eq_one_right (hinv _), inv_eq_of_mul_eq_one_right (hinv _)]
      exact hrel i'
    · rw [pow_zero]
  set ψ := cs.lift ⟨_, hlift⟩ with hψ
  have hψs : ∀ i, ψ (M.simple i) = mk (top (cut i)) := cs.lift_apply_simple hlift
  have hψπ : ψ.comp π = mk := hom_ext_of_twist hlen hq
    (fun j hj => by
      rw [MonoidHom.comp_apply, hπ, hψs]
      congr 2
      exact Fin.ext (ZMod.val_natCast_of_lt hj))
    (by rw [MonoidHom.comp_apply, hπh, map_one]) (by simpa using hmk 1)
  refine ⟨π, hπ, hπh, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · refine MonoidHom.range_eq_top.1 (top_unique ?_)
    rw [← cs.subgroup_closure_range_simple, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨top (cut i), (hπ _).trans (by rw [ZMod.natCast_zmod_val]; rfl)⟩
  · refine (QuotientGroup.eq_one_iff x).1 ?_
    rw [show (x : RowGroup c ⧸ K) = ψ (π x) from (DFunLike.congr_fun hψπ x).symm,
      MonoidHom.mem_ker.1 hx, map_one]
  · exact Subgroup.zpowers_le.2 hπh

end Diagram.RowGroup

end
