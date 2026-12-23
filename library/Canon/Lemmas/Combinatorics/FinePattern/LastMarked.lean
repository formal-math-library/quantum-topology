/-
The last marked point along a permutation.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The last marked point along a permutation

If every orbit of a permutation has a marked point, and a group that commutes with it and keeps
the marks has finitely many orbits, then going backwards one meets a marked point from every
point.  The last marked point cuts each orbit into runs, each ending just before the next marked
point.  This makes labels along the boundary of a region from values at some of its positions.

## Main results

* `FinePattern.exists_iterate_symm_marked`: going backwards one meets a mark.
* `FinePattern.lastMarked`, `FinePattern.reflTransGen_lastMarked`: a run is connected.
* `FinePattern.eq_of_lastMarked_eq`: a run has one last point.
-/

namespace FinePattern

variable {α G : Type*} [Group G] (σ : Equiv.Perm α) (P : α → Prop)

/-- **Going backwards one meets a marked point.** -/
theorem exists_iterate_symm_marked (act : G →* Equiv.Perm α)
    (hσ : ∀ g x, act g (σ x) = σ (act g x)) (hP : ∀ g x, P x → P (act g x))
    (hfin : ∃ E : Finset α, ∀ x, ∃ g, act g x ∈ E) {x y : α} (hxy : σ.SameCycle x y) (hy : P y) :
    ∃ k : ℕ, P ((⇑σ.symm)^[k] x) := by
  have comm : ∀ g (k : ℤ) z, act g ((σ ^ k) z) = (σ ^ k) (act g z) := fun g k z => by
    have h : Commute (act g) σ := Equiv.ext fun z => hσ g z
    exact Equiv.congr_fun (h.zpow_right k) z
  obtain ⟨E, hE⟩ := hfin
  choose γ hγ using hE
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    fun n : ℕ => (⟨_, hγ ((σ ^ (n : ℤ)) x)⟩ : E)
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm he.symm ((Nat.lt_or_ge i j).resolve_left hij |>.lt_of_ne' hne)
  replace he : act (γ ((σ ^ (i : ℤ)) x)) ((σ ^ (i : ℤ)) x) =
      act (γ ((σ ^ (j : ℤ)) x)) ((σ ^ (j : ℤ)) x) := congrArg Subtype.val he
  set g := (γ ((σ ^ (i : ℤ)) x))⁻¹ * γ ((σ ^ (j : ℤ)) x)
  have hstep : x = act g ((σ ^ ((j : ℤ) - i)) x) := by
    have h : (σ ^ (i : ℤ)) x = act g ((σ ^ (j : ℤ)) x) := by
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← he, ← Equiv.Perm.mul_apply, inv_mul_cancel,
        Equiv.Perm.one_apply]
    refine (σ ^ (i : ℤ)).injective (h.trans ?_)
    rw [← comm, ← Equiv.Perm.mul_apply (σ ^ (i : ℤ)), ← zpow_add, add_sub_cancel]
  have hpow : ∀ n : ℕ, act (g ^ n) ((σ ^ ((n : ℤ) * ((j : ℤ) - i))) x) = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℤ) * ((j : ℤ) - i) = (n : ℤ) * ((j : ℤ) - i) + ((j : ℤ) - i) by
        push_cast; ring, zpow_add, Equiv.Perm.mul_apply, pow_succ, map_mul, Equiv.Perm.mul_apply,
        comm g, ← hstep, ih]
  obtain ⟨k, hk⟩ := hxy
  have hle : k - (k.toNat : ℤ) * ((j : ℤ) - i) ≤ 0 := by
    have h1 : (1 : ℤ) ≤ (j : ℤ) - i := by omega
    nlinarith [Int.self_le_toNat k, Int.natCast_nonneg k.toNat]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k - (k.toNat : ℤ) * ((j : ℤ) - i) = -(m : ℤ) :=
    ⟨(-(k - (k.toNat : ℤ) * ((j : ℤ) - i))).toNat, by omega⟩
  refine ⟨m, ?_⟩
  have hmark := hP (g ^ k.toNat) y hy
  rw [← hk, comm] at hmark
  have hx : (σ ^ k) (act (g ^ k.toNat) x) = (σ ^ (-(m : ℤ))) x := by
    rw [← hm, sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply]
    refine congrArg _ ((σ ^ ((k.toNat : ℤ) * ((j : ℤ) - i))).injective ?_)
    rw [← comm, hpow, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  rw [hx] at hmark
  have hinv : σ ^ (-(m : ℤ)) = σ.symm ^ m := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    rfl
  rwa [hinv, Equiv.Perm.coe_pow] at hmark

variable (h : ∀ x, ∃ k : ℕ, P ((⇑σ.symm)^[k] x))

open scoped Classical in
/-- The marked point last passed on the way to a point. -/
noncomputable def lastMarked (x : α) : α := (⇑σ.symm)^[Nat.find (h x)] x

/-- It is marked. -/
theorem marked_lastMarked (x : α) : P (lastMarked σ P h x) := by
  classical
  exact Nat.find_spec (h x)

/-- A marked point is its own. -/
theorem lastMarked_of_marked {x : α} (hx : P x) : lastMarked σ P h x = x := by
  classical
  rw [lastMarked, (Nat.find_eq_zero (h x)).2 hx, Function.iterate_zero_apply]

/-- An unmarked point has that of the point before. -/
theorem lastMarked_apply {x : α} (hx : ¬ P (σ x)) :
    lastMarked σ P h (σ x) = lastMarked σ P h x := by
  classical
  have e : Nat.find (h (σ x)) = Nat.find (h x) + 1 := by
    refine (Nat.find_eq_iff _).2 ⟨?_, fun n hn => ?_⟩
    · rw [Function.iterate_succ_apply, Equiv.symm_apply_apply]
      exact Nat.find_spec (h x)
    · cases n with
      | zero => exact hx
      | succ n =>
        rw [Function.iterate_succ_apply, Equiv.symm_apply_apply]
        exact Nat.find_min (h x) (Nat.succ_lt_succ_iff.1 hn)
  rw [lastMarked, e, Function.iterate_succ_apply, Equiv.symm_apply_apply]
  rfl

/-- It is in the same orbit. -/
theorem sameCycle_lastMarked (x : α) : σ.SameCycle (lastMarked σ P h x) x := by
  classical
  refine Equiv.Perm.SameCycle.symm ⟨-(Nat.find (h x) : ℤ), ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact congrFun (Equiv.Perm.coe_pow σ.symm _) x

/-- **A run is connected.** -/
theorem reflTransGen_lastMarked (x : α) : Relation.ReflTransGen
    (fun a c => lastMarked σ P h c = lastMarked σ P h a ∧ c = σ a) (lastMarked σ P h x) x := by
  classical
  suffices ∀ n x, Nat.find (h x) = n → Relation.ReflTransGen
      (fun a c => lastMarked σ P h c = lastMarked σ P h a ∧ c = σ a) (lastMarked σ P h x) x from
    this _ x rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [lastMarked_of_marked σ P h (x := x) ((Nat.find_eq_zero (h x)).1 hx)]
  | succ n ih =>
    intro x hx
    obtain ⟨x, rfl⟩ := σ.surjective x
    have hm : ¬ P (σ x) := fun hP => by rw [(Nat.find_eq_zero (h (σ x))).2 hP] at hx; omega
    have hn : Nat.find (h x) = n := by
      refine (Nat.find_eq_iff _).2 ⟨?_, fun k hk => ?_⟩
      · have := Nat.find_spec (h (σ x))
        rwa [hx, Function.iterate_succ_apply, Equiv.symm_apply_apply] at this
      · have := Nat.find_min (h (σ x)) (show k + 1 < _ by omega)
        rwa [Function.iterate_succ_apply, Equiv.symm_apply_apply] at this
    rw [lastMarked_apply σ P h hm]
    exact (ih x hn).tail ⟨lastMarked_apply σ P h hm, rfl⟩

/-- **A run has one last point.** -/
theorem eq_of_lastMarked_eq {x y : α} (hx : P (σ x)) (hy : P (σ y))
    (he : lastMarked σ P h x = lastMarked σ P h y) : x = y := by
  classical
  wlog hle : Nat.find (h x) ≤ Nat.find (h y) generalizing x y
  · exact (this hy hx he.symm (le_of_not_ge hle)).symm
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hxy : x = (⇑σ.symm)^[d] y := (σ.symm.injective.iterate (Nat.find (h x))) (by
    rw [← Function.iterate_add_apply, ← hd]
    exact he)
  cases d with
  | zero => exact hxy
  | succ d =>
    refine absurd ?_ (Nat.find_min (h y) (show d < _ by omega))
    rw [hxy, Function.iterate_succ_apply', Equiv.apply_symm_apply] at hx
    exact hx

/-- It moves with a group that commutes with the permutation and keeps the marks. -/
theorem lastMarked_act (act : G →* Equiv.Perm α) (hσ : ∀ g x, act g (σ x) = σ (act g x))
    (hP : ∀ g x, P x → P (act g x)) (g : G) (x : α) :
    lastMarked σ P h (act g x) = act g (lastMarked σ P h x) := by
  have key : ∀ {c}, Relation.ReflTransGen
      (fun a c => lastMarked σ P h c = lastMarked σ P h a ∧ c = σ a) (lastMarked σ P h x) c →
      lastMarked σ P h c = lastMarked σ P h x ∧
        lastMarked σ P h (act g c) = act g (lastMarked σ P h x) := by
    intro c hc
    induction hc with
    | refl =>
      exact ⟨lastMarked_of_marked σ P h (marked_lastMarked σ P h x),
        lastMarked_of_marked σ P h (hP g _ (marked_lastMarked σ P h x))⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hl, rfl⟩ := hbc
      refine ⟨hl.trans ih.1, ?_⟩
      rw [hσ]
      by_cases hm : P (σ (act g b))
      · have hb : P (σ b) := by
          have := hP g⁻¹ _ hm
          rwa [← hσ, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
        rw [lastMarked_of_marked σ P h hm, ← hσ, ← ih.1, ← hl, lastMarked_of_marked σ P h hb]
      · rw [lastMarked_apply σ P h hm, ih.2]
  exact (key (reflTransGen_lastMarked σ P h x)).2

end FinePattern
