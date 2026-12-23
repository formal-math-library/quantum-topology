import Canon.Other.Proofs.Lemmas.GroupTheory.TreeFold
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TreePotential
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An element with commensurable conjugates and the stabiliser of a vertex

A group acts on a tree and the elements fixing both ends of an edge commute. Let a subgroup fix a
vertex, contain two elements whose squares do not commute, and conjugate some power of an element
`h` of infinite order to a power of `h`. Then a power of `h` other than `1` fixes the vertex: else
two squares would fix the first step of the geodesic to the image of the vertex by a power of `h`.

## Main results

* `Canon.TreeSplitting.dist_pow_smul`: an element without periodic vertex moves a vertex that it
  moves least along a line.
* `Canon.TreeSplitting.exists_zpow_smul_eq_of_commensurable`
-/

open SimpleGraph

namespace Canon.TreeSplitting

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V} (hT : T.IsTree)
  (hadj : PreservesAdj G T)
include hT hadj

/-- What fixes two vertices fixes the first step of the geodesic between them. -/
theorem smul_eq_of_step {g : G} {u x a : V} (hu : g • u = u) (hx : g • x = x) (ha : T.Adj u a)
    (had : T.dist a x + 1 = T.dist u x) : g • a = a :=
  eq_of_adj_of_dist_add_one hT (hu ▸ hadj g ha) ha
    (by rw [← had, ← TreePotential.dist_smul hT hadj g a x, hx]) had

/-- An element without a periodic vertex moves a vertex that it moves least along a line. -/
theorem dist_pow_smul {h : G} {u : V} (hmin : ∀ x, T.dist u (h • u) ≤ T.dist x (h • x))
    (hfree : ∀ x : V, h • h • x ≠ x) (k : ℕ) :
    T.dist u (h ^ k • u) = k * T.dist u (h • u) := by
  have hdist : ∀ (g : G) (x y : V), T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    TreePotential.dist_smul hT hadj g x y
  set l := T.dist u (h • u) with hl
  have hstep : ∀ i : ℕ, T.dist (h ^ i • u) (h ^ (i + 1) • u) = l := fun i => by
    rw [pow_succ, mul_smul, hdist]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp
    | 1, _ => simp [hl]
    | k + 2, ih =>
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      set p := h ^ k • u
      set r := h ^ (k + 1) • u with hr
      set t := h ^ (k + 2) • u with ht
      have hpr : h • p = r := by rw [hr, pow_succ', mul_smul]
      have hrt : h • r = t := by rw [ht, pow_succ' h (k + 1), mul_smul]
      have hl0 : 0 < l := hT.connected.pos_dist_of_ne fun e => hfree u (by rw [← e, ← e])
      by_contra hne
      obtain ⟨a, ha, has, hat⟩ := exists_adj_of_dist_ne hT (r := r) (s := u) (t := t) (by
        intro e
        refine hne (e.trans ?_)
        rw [dist_comm, h2, hstep (k + 1)]
        ring)
      -- the step back is also the step towards the last vertex but one
      obtain ⟨a', ha', had'⟩ := exists_adj_dist_add_one hT.connected (show r ≠ p from fun e => by
        have := hstep k
        rw [← hr, e, dist_self] at this
        omega)
      have has' : T.dist a' u + 1 = T.dist r u := by
        have h3 := hT.connected.dist_triangle (u := a') (v := p) (w := u)
        have h4 := hT.connected.dist_triangle (u := r) (v := a') (w := u)
        have h5 := dist_eq_one_iff_adj.2 ha'
        have h6 : T.dist p u = k * l := by rw [dist_comm, h1]
        have h7 : T.dist r p = l := by rw [dist_comm, hstep]
        have h8 : T.dist r u = k * l + l := by rw [dist_comm, h2]; ring
        omega
      obtain rfl := eq_of_adj_of_dist_add_one hT ha' ha has' has
      have hrt' : T.dist r t = l := hstep (k + 1)
      have har : T.dist r p = l := by rw [dist_comm, hstep]
      obtain hl1 | hl2 : l = 1 ∨ 2 ≤ l := by omega
      · obtain rfl := hT.connected.dist_eq_zero_iff.1 (show T.dist a' t = 0 by omega)
        exact hfree p (by rw [hpr, hrt]; exact
          hT.connected.dist_eq_zero_iff.1 (show T.dist t p = 0 by omega))
      · -- the translate of the step back shortens the displacement
        have hat' : T.Adj t (h • a') := hrt ▸ hadj h ha'
        have hbr : T.dist (h • a') r + 1 = l := by
          rw [← hpr, hdist, had', har]
        obtain ⟨c, hc, hcd⟩ := exists_adj_dist_add_one hT.connected (show t ≠ a' from fun e => by
          have h0 : T.dist a' t = 0 := by rw [e, dist_self]
          omega)
        have hcr : T.dist c r + 1 = T.dist t r := by
          have h3 := hT.connected.dist_triangle (u := c) (v := a') (w := r)
          have h4 := hT.connected.dist_triangle (u := t) (v := c) (w := r)
          have h5 := dist_eq_one_iff_adj.2 hc
          have h6 : T.dist a' r = 1 := by rw [dist_comm]; exact dist_eq_one_iff_adj.2 ha
          have h7 : T.dist t a' + 1 = l := by rw [dist_comm, hat, hrt']
          have h8 : T.dist t r = l := by rw [dist_comm, hrt']
          omega
        obtain rfl := eq_of_adj_of_dist_add_one hT hc hat' hcr (by rw [hbr, dist_comm, hrt'])
        have h9 := hmin a'
        rw [dist_comm (u := a'), dist_comm (u := t)] at *
        omega

/-- Two elements fixing a vertex and another one commute when those fixing an edge do. -/
theorem commute_of_fix_two
    (hcomm : ∀ ⦃a b : V⦄, T.Adj a b → ∀ g k : G, g • a = a → g • b = b → k • a = a → k • b = b →
      Commute g k)
    {g k : G} {u x : V} (hux : u ≠ x) (hgu : g • u = u) (hgx : g • x = x) (hku : k • u = u)
    (hkx : k • x = x) : Commute g k := by
  obtain ⟨a, ha, had⟩ := exists_adj_dist_add_one hT.connected hux
  exact hcomm ha g k hgu (smul_eq_of_step hT hadj hgu hgx ha had) hku
    (smul_eq_of_step hT hadj hku hkx ha had)

/-- A subgroup fixing a vertex, with two squares that do not commute, which conjugates powers of
an element of infinite order to its powers, forces a power of that element to fix the vertex. -/
theorem exists_zpow_smul_eq_of_commensurable
    (hcomm : ∀ ⦃a b : V⦄, T.Adj a b → ∀ g k : G, g • a = a → g • b = b → k • a = a → k • b = b →
      Commute g k)
    {H : Subgroup G} {w : V} (hw : ∀ g ∈ H, g • w = w)
    (hH : ∃ a ∈ H, ∃ b ∈ H, ¬Commute (a * a) (b * b)) {h : G}
    (hord : ∀ m : ℤ, h ^ m = 1 → m = 0)
    (hh : ∀ g ∈ H, ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, (g * h * g⁻¹) ^ n = h ^ j) :
    ∃ m : ℤ, m ≠ 0 ∧ h ^ m • w = w := by
  have hdist : ∀ (g : G) (x y : V), T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    TreePotential.dist_smul hT hadj g x y
  obtain ⟨a, haH, b, hbH, hab⟩ := hH
  -- the conjugates in the form of powers
  have hconj : ∀ g ∈ H, ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, j ≠ 0 ∧
      ∀ m : ℤ, g * h ^ ((n : ℤ) * m) * g⁻¹ = h ^ (j * m) := fun g hg => by
    obtain ⟨n, hn, j, hj⟩ := hh g hg
    have e : g * h ^ (n : ℤ) * g⁻¹ = h ^ j := by rw [zpow_natCast, ← conj_pow, hj]
    refine ⟨n, hn, j, fun hj0 => ?_, fun m => by rw [zpow_mul, zpow_mul, ← e, conj_zpow]⟩
    rw [hj0, zpow_zero, conj_eq_one_iff] at e
    exact hn.ne' (by exact_mod_cast hord _ e)
  by_contra hno
  rw [not_exists] at hno
  by_cases hper : ∃ u : V, ∃ m : ℤ, m ≠ 0 ∧ h ^ m • u = u
  · -- the nearest periodic vertex is fixed by the subgroup
    classical
    have hex : ∃ D, ∃ u : V, T.dist w u = D ∧ ∃ m : ℤ, m ≠ 0 ∧ h ^ m • u = u :=
      ⟨_, hper.choose, rfl, hper.choose_spec⟩
    obtain ⟨u, hud, m, hm, hmu⟩ := Nat.find_spec hex
    set D := Nat.find hex
    have hDmin : ∀ x : V, (∃ m : ℤ, m ≠ 0 ∧ h ^ m • x = x) → D ≤ T.dist w x := fun x hx =>
      Nat.find_min' hex ⟨x, rfl, hx⟩
    have hfix : ∀ g ∈ H, g • u = u := fun g hg => by
      obtain ⟨n, hn, j, hj, hc⟩ := hconj g hg
      have hk : h ^ (j * m) • g • u = g • u := by
        rw [← hc, mul_smul, mul_smul, inv_smul_smul, zpow_mul', zpow_natCast]
        exact congrArg (g • ·) (MulAction.mem_stabilizer_iff.1
          (Subgroup.pow_mem _ (MulAction.mem_stabilizer_iff.2 hmu) n))
      set M := m * (j * m) with hM
      have hMu : h ^ M • u = u := by
        rw [hM, zpow_mul]
        exact MulAction.mem_stabilizer_iff.1
          (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 hmu) _)
      have hMg : h ^ M • g • u = g • u := by
        rw [hM, zpow_mul']
        exact MulAction.mem_stabilizer_iff.1
          (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 hk) _)
      have hgd : T.dist w (g • u) = D := by rw [← hud, ← hdist g w u, hw g hg]
      by_contra hne
      by_cases hlin : T.dist w (g • u) = T.dist u w + T.dist u (g • u)
      · have := hT.connected.pos_dist_of_ne (Ne.symm hne)
        rw [hgd, dist_comm (u := u) (v := w), hud] at hlin
        omega
      · obtain ⟨c, hc', hcw, hcg⟩ := exists_adj_of_dist_ne hT hlin
        have hMc := smul_eq_of_step hT hadj hMu hMg hc' hcg
        have h1 := hDmin c ⟨M, mul_ne_zero hm (mul_ne_zero hj hm), hMc⟩
        rw [dist_comm (u := c), dist_comm (u := u), hud] at hcw
        omega
    have hwu : w ≠ u := fun e => hno m ⟨hm, e ▸ hmu⟩
    exact hab (commute_of_fix_two hT hadj hcomm hwu (hw _ (mul_mem haH haH))
      (hfix _ (mul_mem haH haH)) (hw _ (mul_mem hbH hbH)) (hfix _ (mul_mem hbH hbH)))
  · classical
    push Not at hper
    have hfree : ∀ x : V, h • h • x ≠ x := fun x hx =>
      hper x 2 (by norm_num) (by rw [zpow_two, mul_smul]; exact hx)
    have hex : ∃ d, ∃ x : V, T.dist x (h • x) = d := ⟨_, w, rfl⟩
    obtain ⟨u, hu⟩ := Nat.find_spec hex
    have hmin : ∀ x, T.dist u (h • u) ≤ T.dist x (h • x) := fun x =>
      hu.trans_le (Nat.find_min' hex ⟨x, rfl⟩)
    set l := T.dist u (h • u)
    have hl : 0 < l := hT.connected.pos_dist_of_ne fun e => hfree u (by rw [← e, ← e])
    have hline : ∀ k : ℤ, T.dist u (h ^ k • u) = k.natAbs * l := fun k => by
      obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg k
      · rw [zpow_natCast, Int.natAbs_natCast]
        exact dist_pow_smul hT hadj hmin hfree i
      · rw [← hdist (h ^ (i : ℤ)), smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul,
          dist_comm, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
        exact dist_pow_smul hT hadj hmin hfree i
    set D := T.dist w u
    have hnear : ∀ k : ℤ, T.dist w (h ^ k • w) ≤ k.natAbs * l + 2 * D ∧
        k.natAbs * l ≤ T.dist w (h ^ k • w) + 2 * D := fun k => by
      have h1 := hT.connected.dist_triangle (u := w) (v := u) (w := h ^ k • w)
      have h2 := hT.connected.dist_triangle (u := u) (v := h ^ k • u) (w := h ^ k • w)
      have h3 := hT.connected.dist_triangle (u := u) (v := w) (w := h ^ k • u)
      have h4 := hT.connected.dist_triangle (u := w) (v := h ^ k • w) (w := h ^ k • u)
      rw [hline, hdist, dist_comm (u := u) (v := w)] at h2
      rw [hline, dist_comm (u := u) (v := w)] at h3
      rw [hdist] at h4
      omega
    -- conjugation changes at most the sign of the exponent
    have hsq : ∀ g ∈ H, ∃ n : ℕ, 0 < n ∧ Commute (g * g) (h ^ n) := fun g hg => by
      obtain ⟨n, hn, j, -, hc⟩ := hconj g hg
      have hdj : ∀ m : ℤ, T.dist w (h ^ (j * m) • w) = T.dist w (h ^ ((n : ℤ) * m) • w) :=
        fun m => by
          have hgi : g⁻¹ • w = w := hw _ (inv_mem hg)
          rw [← hc, mul_smul, mul_smul, hgi]
          nth_rewrite 1 [← hw g hg]
          rw [hdist]
      have hjn : j.natAbs = n := by
        set q := 4 * D + 1 with hq
        have h1 := hnear (j * (q : ℤ))
        have h2 := hnear ((n : ℤ) * (q : ℤ))
        rw [hdj, Int.natAbs_mul, Int.natAbs_natCast] at h1
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · nlinarith [Nat.mul_le_mul_right (q * l) (Nat.succ_le_of_lt hlt)]
        · nlinarith [Nat.mul_le_mul_right (q * l) (Nat.succ_le_of_lt hlt)]
      refine ⟨n, hn, ?_⟩
      rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, ← zpow_natCast]
      have h1 := hc 1
      rw [mul_one, mul_one] at h1
      calc g * g * h ^ (n : ℤ) * (g * g)⁻¹ = g * (g * h ^ (n : ℤ) * g⁻¹) * g⁻¹ := by group
        _ = h ^ (n : ℤ) := by
          rw [h1]
          rcases Int.natAbs_eq j with e | e <;> rw [hjn] at e
          · rw [e] at h1 ⊢
            exact h1
          · rw [e, zpow_neg] at h1 ⊢
            rw [← conj_inv, h1, inv_inv]
    obtain ⟨n, hn, hna⟩ := hsq a haH
    obtain ⟨n', hn', hnb⟩ := hsq b hbH
    have hwx : w ≠ h ^ (n * n') • w := fun e =>
      hper w ((n * n' : ℕ) : ℤ) (by positivity) (by rw [zpow_natCast]; exact e.symm)
    refine hab (commute_of_fix_two hT hadj hcomm hwx (hw _ (mul_mem haH haH)) ?_
      (hw _ (mul_mem hbH hbH)) ?_)
    · rw [← mul_smul, pow_mul, (hna.pow_right n').eq, mul_smul, hw _ (mul_mem haH haH)]
    · rw [← mul_smul, pow_mul', (hnb.pow_right n).eq, mul_smul, hw _ (mul_mem hbH hbH)]

end Canon.TreeSplitting
