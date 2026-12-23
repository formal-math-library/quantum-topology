/-
Every oriented sphere of triangles spans a complete positive fan of space.
-/
import Canon.Bridge.Proofs.SimplicialComplex.SphereFan.Contraction
import Canon.Bridge.Proofs.SimplicialComplex.SphereFan.Coverage
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Positive fans over triangulated spheres

An oriented sphere has vectors at its vertices making it a positive fan that covers space once.
The boundary of a tetrahedron is one.  Otherwise some edge contracts; from the vectors of the
contraction, the vertex `u` is split by moving `v` a little away from it, towards a direction
that keeps the two triangles at the edge positive.  Such a direction exists as the two sides
through `u` next to the edge differ, and a point well inside an old cone stays covered once.

## Main results

* `Canon.TriangleSurface.IsOrientedSphere.exists_isPositiveFan`
-/

noncomputable section

open Finset Filter
open scoped Matrix Topology

namespace Canon.TriangleSurface

/-- The three cyclic listings of three elements are one set. -/
theorem triple_rotate {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, c, a} : Finset α) = {a, b, c} := by
  rw [Finset.pair_comm, Finset.insert_comm]

/-- The determinant passes to limits. -/
theorem tendsto_tripleProduct {X : Type*} {l : Filter X} {f g k : X → Fin 3 → ℝ}
    {x y z : Fin 3 → ℝ} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (hk : Tendsto k l (𝓝 z)) :
    Tendsto (fun e => tripleProduct (f e) (g e) (k e)) l (𝓝 (tripleProduct x y z)) := by
  have cf := tendsto_pi_nhds.1 hf
  have cg := tendsto_pi_nhds.1 hg
  have ck := tendsto_pi_nhds.1 hk
  simp only [tripleProduct_eq]
  exact (((cf 0).mul (((cg 1).mul (ck 2)).sub ((cg 2).mul (ck 1)))).add
    ((cf 1).mul (((cg 2).mul (ck 0)).sub ((cg 0).mul (ck 2))))).add
    ((cf 2).mul (((cg 0).mul (ck 1)).sub ((cg 1).mul (ck 0))))

/-- A third vector with positive products against two given ones that are not opposite. -/
theorem exists_pos_dotProduct {m n : Fin 3 → ℝ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hne : ∀ c < (0 : ℝ), n ≠ c • m) : ∃ d, 0 < m ⬝ᵥ d ∧ 0 < n ⬝ᵥ d := by
  have hsq : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx =>
    (sum_nonneg fun i _ => mul_self_nonneg (x i)).lt_of_ne fun h => hx (dotProduct_self_eq_zero.1 h.symm)
  set p := m ⬝ᵥ m with hp
  set q := m ⬝ᵥ n with hq
  set s := n ⬝ᵥ n with hs
  have hqc : n ⬝ᵥ m = q := dotProduct_comm n m
  by_cases hD : 0 < p * s - q * q
  · refine ⟨(s - q) • m + (p - q) • n, ?_, ?_⟩ <;>
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hqc, ← hp, ← hq, ← hs] <;> linarith
  have hw : p • n - q • m = 0 := by
    by_contra hw
    have h := hsq _ hw
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hqc, ← hp, ← hq, ← hs] at h
    nlinarith [hsq m hm]
  have hpn : n = (q / p) • m := by
    rw [sub_eq_zero] at hw
    rw [div_eq_inv_mul, mul_smul, ← hw, smul_smul, inv_mul_cancel₀ (hsq m hm).ne', one_smul]
  rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
  · exact absurd hpn (hne _ (div_neg_of_neg_of_pos hq0 (hsq m hm)))
  · exact absurd (by rw [hpn, hq0, zero_div, zero_smul]) hn
  · exact ⟨m, hsq m hm, by rw [hqc]; exact hq0⟩

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {pos : α → α → α → Prop}

/-- One positive listing of each triangle is enough for a positive fan. -/
theorem IsOrientedSphere.isPositiveFan_of_listing (h : IsOrientedSphere T pos)
    {P : α → Fin 3 → ℝ} (hl : ∀ t ∈ T, ∃ x y z, t = {x, y, z} ∧ pos x y z ∧
      0 < tripleProduct (P x) (P y) (P z)) : IsPositiveFan T pos P := by
  intro a b c ht hp
  obtain ⟨x, y, z, he, hxyz, hd⟩ := hl _ ht
  have ht' : ({x, y, z} : Finset α) ∈ T := he ▸ ht
  obtain ⟨hxy, hyz, hxz⟩ := h.ne ht'
  obtain ⟨hab, hbc, hac⟩ := h.ne ht
  have t1 : ({y, z, x} : Finset α) ∈ T := by rw [triple_rotate]; exact ht'
  have t2 : ({z, x, y} : Finset α) ∈ T := by rw [triple_rotate]; exact t1
  have p1 := h.coherent.rotate x y z ht' hxyz
  have p2 := h.coherent.rotate y z x t1 p1
  have n1 : ¬ pos y x z := fun hh => (h.coherent.swap x y z ht').1 hh hxyz
  have n2 : ¬ pos z y x := fun hh => (h.coherent.swap y z x t1).1 hh p1
  have n3 : ¬ pos x z y := fun hh => (h.coherent.swap z x y t2).1 hh p2
  have d1 : 0 < tripleProduct (P y) (P z) (P x) := by rwa [tripleProduct_rotate]
  have d2 : 0 < tripleProduct (P z) (P x) (P y) := by rwa [tripleProduct_rotate]
  have hm : ∀ w ∈ ({a, b, c} : Finset α), w = x ∨ w = y ∨ w = z := fun w hw => by
    rw [he] at hw; simpa using hw
  rcases hm a (by simp) with rfl | rfl | rfl <;> rcases hm b (by simp) with rfl | rfl | rfl <;>
    rcases hm c (by simp) with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hab
      | exact absurd rfl hbc
      | exact absurd rfl hac
      | assumption
      | exact absurd hp (by assumption)

namespace IsPositiveFan

variable {P : α → Fin 3 → ℝ} (hT : IsOrientedSphere T pos) (hP : IsPositiveFan T pos P)
include hT hP

/-- A point beyond the plane of one side is outside the cone. -/
theorem coverWeight_eq_zero {a b c : α} (ht : ({a, b, c} : Finset α) ∈ T) (hp : pos a b c)
    {y : Fin 3 → ℝ} (hy : tripleProduct y (P b) (P c) < 0) : coverWeight P {a, b, c} y = 0 := by
  by_contra hne
  have h := coverWeight_ne_zero.1 hne a (by simp)
  rw [coneCoord_eq hT hP ht hp] at h
  exact h.not_gt (div_neg_of_neg_of_pos hy (hP a b c ht hp))

/-- A point within the planes of all three sides is inside the cone. -/
theorem coverWeight_eq_two_of_pos {a b c : α} (ht : ({a, b, c} : Finset α) ∈ T)
    (hp : pos a b c) {y : Fin 3 → ℝ} (ha : 0 < tripleProduct y (P b) (P c))
    (hb : 0 < tripleProduct y (P c) (P a)) (hc : 0 < tripleProduct y (P a) (P b)) :
    coverWeight P {a, b, c} y = 2 := by
  have key : ∀ {x y' z : α}, ({x, y', z} : Finset α) ∈ T → pos x y' z →
      0 < tripleProduct y (P y') (P z) → 0 < coneCoord P {x, y', z} y x := fun ht hp h => by
    rw [coneCoord_eq hT hP ht hp]; exact div_pos h (hP _ _ _ ht hp)
  have tb : ({b, c, a} : Finset α) ∈ T := by rw [triple_rotate]; exact ht
  have tc : ({c, a, b} : Finset α) ∈ T := by rw [triple_rotate]; exact tb
  have pb := hT.coherent.rotate a b c ht hp
  have k1 := key ht hp ha
  have k2 := key tb pb hb
  have k3 := key tc (hT.coherent.rotate b c a tb pb) hc
  rw [triple_rotate] at k2
  rw [triple_rotate, triple_rotate] at k3
  rw [coverWeight_eq_two]
  simp [k1, k2, k3]

end IsPositiveFan

namespace IsOrientedSphere

variable (h : IsOrientedSphere T pos)
include h

/-- The boundary of a tetrahedron is a positive fan covering once. -/
theorem exists_isPositiveFan_tetrahedron {u v a b : α} (h1 : ({u, v, a} : Finset α) ∈ T)
    (h2 : ({u, v, b} : Finset α) ∈ T) (h3 : ({u, a, b} : Finset α) ∈ T)
    (h4 : ({v, a, b} : Finset α) ∈ T) (hab : a ≠ b) (hp : pos u v a) :
    ∃ P : α → Fin 3 → ℝ, IsPositiveFan T pos P ∧
      ∃ y, IsOffRays T P y ∧ ∑ t ∈ T, coverWeight P t y = 2 := by
  classical
  obtain ⟨huv, hva, hua⟩ := h.ne h1
  obtain ⟨-, hvb, hub⟩ := h.ne h2
  have hT := h.eq_tetrahedron h1 h2 h3 h4 hab
  have e2 : ({v, u, b} : Finset α) = {u, v, b} := Finset.insert_comm _ _ _
  have e3 : ({u, a, v} : Finset α) = {u, v, a} := by rw [Finset.pair_comm]
  have e4 : ({a, v, b} : Finset α) = {v, a, b} := Finset.insert_comm _ _ _
  have hva' : pos v a u := h.coherent.rotate u v a h1 hp
  have t2 : pos v u b :=
    (h.coherent.swap u v b h2).2 ((h.coherent.opposite u v a b h1 h2 hab).1 hp)
  have t3 : pos u a b := by
    by_contra hn
    have := (h.coherent.opposite u a v b (by rw [e3]; exact h1) h3 hvb).2 hn
    exact (h.coherent.swap v a u (by rw [triple_rotate]; exact h1)).1
      (h.coherent.rotate u a v (by rw [e3]; exact h1) this) hva'
  have t4 : pos a v b := (h.coherent.swap v a b h4).2
    ((h.coherent.opposite v a u b (by rw [triple_rotate]; exact h1) h4 hub).1 hva')
  let P : α → Fin 3 → ℝ := fun x =>
    if x = u then ![1, 0, 0] else if x = v then ![0, 1, 0] else if x = a then ![0, 0, 1]
    else ![-1, -1, -1]
  have hu : P u = ![1, 0, 0] := by simp [P]
  have hv : P v = ![0, 1, 0] := by simp [P, huv.symm]
  have ha : P a = ![0, 0, 1] := by simp [P, hua.symm, hva.symm]
  have hb : P b = ![-1, -1, -1] := by simp [P, hub.symm, hvb.symm, hab.symm]
  have hP : IsPositiveFan T pos P := h.isPositiveFan_of_listing fun t ht => by
    rw [hT] at ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨u, v, a, rfl, hp, by simp [hu, hv, ha, tripleProduct_eq]⟩
    · exact ⟨v, u, b, e2.symm, t2, by simp [hu, hv, hb, tripleProduct_eq]⟩
    · exact ⟨u, a, b, rfl, t3, by simp [hu, ha, hb, tripleProduct_eq]⟩
    · exact ⟨a, v, b, e4.symm, t4, by simp [hv, ha, hb, tripleProduct_eq]⟩
  refine ⟨P, hP, ![1, 1, 1], ⟨fun h0 => by simpa using congrFun h0 0, fun x _ r hr he => ?_⟩, ?_⟩
  · have h0 := congrFun he 0
    have h1' := congrFun he 1
    simp only [P] at h0 h1'
    split_ifs at h0 h1'
    all_goals simp at h0 h1'
    linarith
  · have z2 : coverWeight P {u, v, b} ![1, 1, 1] = 0 := by
      have hh := IsPositiveFan.coverWeight_eq_zero h hP (a := b) (b := v) (c := u)
        (by rw [← triple_rotate, e2]; exact h2)
        (h.coherent.rotate u b v (by rw [Finset.pair_comm]; exact h2)
          (h.coherent.rotate v u b (by rw [e2]; exact h2) t2))
        (y := ![1, 1, 1]) (by simp [hu, hv, tripleProduct_eq])
      rwa [← triple_rotate, e2] at hh
    have z3 : coverWeight P {u, a, b} ![1, 1, 1] = 0 := by
      have hh := IsPositiveFan.coverWeight_eq_zero h hP (a := b) (b := u) (c := a)
        (by rw [← triple_rotate]; exact h3)
        (h.coherent.rotate a b u (by rw [triple_rotate]; exact h3)
          (h.coherent.rotate u a b h3 t3))
        (y := ![1, 1, 1]) (by simp [hu, ha, tripleProduct_eq])
      rwa [← triple_rotate] at hh
    have z4 : coverWeight P {v, a, b} ![1, 1, 1] = 0 := by
      have hh := IsPositiveFan.coverWeight_eq_zero h hP (a := b) (b := a) (c := v)
        (by rw [← triple_rotate, e4]; exact h4)
        (h.coherent.rotate v b a (by rw [Finset.pair_comm]; exact h4)
          (h.coherent.rotate a v b (by rw [e4]; exact h4) t4))
        (y := ![1, 1, 1]) (by simp [hv, ha, tripleProduct_eq])
      rwa [← triple_rotate, e4] at hh
    refine (sum_eq_single_of_mem _ h1 fun t ht hne => ?_).trans
      (IsPositiveFan.coverWeight_eq_two_of_pos h hP h1 hp ?_ ?_ ?_)
    · rw [hT] at ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [absurd rfl hne, z2, z3, z4]
    all_goals simp [hu, hv, ha, tripleProduct_eq]

end IsOrientedSphere

namespace IsContractible

variable {u v a b : α} (h : IsContractible T pos u v a b) (hp : pos u v a)
include h

/-- Beyond `ua` and `ub` lie triangles that the contraction leaves as they are. -/
theorem exists_beyond {c : α} (hc : ({u, v, c} : Finset α) ∈ T) :
    ∃ x, x ≠ v ∧ ({u, c, x} : Finset α) ∈ T ∧ ¬({u, v} : Finset α) ⊆ {u, c, x} := by
  obtain ⟨huv, hvc, huc⟩ := h.ne hc
  obtain ⟨t, ht, hne, hsub⟩ := h.exists_other (card_pair huc) hc
    (show ({u, c} : Finset α) ⊆ {u, v, c} by simp [insert_subset_iff])
  obtain ⟨x, hx, rfl⟩ := exists_eq_insert hsub (by rw [h.card_eq _ ht, card_pair huc])
  have hins : insert x ({u, c} : Finset α) = {u, c, x} := by
    rw [Finset.insert_comm, Finset.pair_comm]
  rw [hins] at ht hne
  have hxv : x ≠ v := fun e => hne (by rw [e, Finset.pair_comm])
  exact ⟨x, hxv, ht, fun hs => by
    have := hs (show v ∈ ({u, v} : Finset α) by simp)
    simp [huv.symm, hvc, hxv.symm] at this⟩

/-- A triangle at `u` that avoids the edge stays. -/
theorem mem_contractEdge_self {c x : α} (hc : c ≠ v) (hx : x ≠ v)
    (ht : ({u, c, x} : Finset α) ∈ T) (ht0 : ¬({u, v} : Finset α) ⊆ {u, c, x}) :
    ({u, c, x} : Finset α) ∈ contractEdge T u v :=
  mem_contractEdge.2 ⟨_, ht, ht0, image_merge_of_notMem (by
    simp [h.ne_ends.symm, hc.symm, hx.symm])⟩

include hp

/-- The triangle beyond `ua` is positive in the order `u`, `a`, `x`. -/
theorem exists_positive_beyond : ∃ x, x ≠ v ∧ ({u, a, x} : Finset α) ∈ contractEdge T u v ∧
    ({u, a, x} : Finset α) ∈ T ∧ ¬({u, v} : Finset α) ⊆ {u, a, x} ∧ pos u a x ∧
    contractPos T pos u v u a x := by
  obtain ⟨huv, hva, hua⟩ := h.ne h.mem_left
  obtain ⟨x, hxv, htx, htx0⟩ := h.exists_beyond h.mem_left
  -- the orientation beyond `ua`
  have e3 : ({u, a, v} : Finset α) = {u, v, a} := by rw [Finset.pair_comm]
  have hpx : pos u a x := by
    by_contra hn
    have := (h.coherent.opposite u a v x (by rw [e3]; exact h.mem_left) htx hxv.symm).2 hn
    exact (h.coherent.swap v a u (by rw [triple_rotate]; exact h.mem_left)).1
      (h.coherent.rotate u a v (by rw [e3]; exact h.mem_left) this)
      (h.coherent.rotate u v a h.mem_left hp)
  exact ⟨x, hxv, h.mem_contractEdge_self hva.symm hxv htx htx0, htx, htx0, hpx,
    u, a, x, htx, htx0, merge_of_ne huv, merge_of_ne hva.symm, merge_of_ne hxv, hpx⟩

/-- A direction in which `v` may leave `u`, both triangles at the edge staying positive. -/
theorem exists_direction {P₀ : α → Fin 3 → ℝ}
    (hP₀ : IsPositiveFan (contractEdge T u v) (contractPos T pos u v) P₀)
    (hone : ∃ y, IsOffRays (contractEdge T u v) P₀ y ∧
      ∑ t ∈ contractEdge T u v, coverWeight P₀ t y = 2) :
    ∃ d, 0 < tripleProduct (P₀ u) d (P₀ a) ∧ 0 < tripleProduct (P₀ u) (P₀ b) d := by
  classical
  have hT' := h.isOrientedSphere
  obtain ⟨huv, hva, hua⟩ := h.ne h.mem_left
  obtain ⟨-, hvb, hub⟩ := h.ne h.mem_right
  obtain ⟨x, hxv, hx', htx, htx0, -, hpx'⟩ := h.exists_positive_beyond hp
  obtain ⟨q, hqv, htq, htq0⟩ := h.exists_beyond h.mem_right
  have hq' := h.mem_contractEdge_self hvb.symm hqv htq htq0
  have hdet := hP₀ u a x hx' hpx'
  set p := P₀ u with hp₀
  -- a direction for `v`
  have hdot : ∀ y z w : Fin 3 → ℝ, y ⨯₃ z ⬝ᵥ w = tripleProduct y z w := fun y z w => by
    simp [tripleProduct_eq, crossProduct, dotProduct, Fin.sum_univ_three]; ring
  have hm : P₀ a ⨯₃ p ≠ 0 := fun e => by
    have := hdot (P₀ a) p (P₀ x)
    rw [e, zero_dotProduct, tripleProduct_swap] at this
    linarith
  have hne_comb : ∀ k : ℝ, ∀ c : ℝ, 0 < c → P₀ b ≠ c • P₀ a + k • p := by
    intro k c hc he
    have hsum : ∀ {t : Finset α} (i j : α) (r s : ℝ), i ∈ t → j ∈ t →
        ∑ w ∈ t, (Pi.single i r + Pi.single j s : α → ℝ) w • P₀ w = r • P₀ i + s • P₀ j := by
      intro t i j r s hi hj
      simp only [Pi.add_apply, add_smul, sum_add_distrib]
      rw [sum_eq_single_of_mem i hi fun w _ hw => by rw [Pi.single_eq_of_ne hw, zero_smul],
        sum_eq_single_of_mem j hj fun w _ hw => by rw [Pi.single_eq_of_ne hw, zero_smul],
        Pi.single_eq_same, Pi.single_eq_same]
    have hoff : ∀ {t : Finset α} (i j : α) (r s : ℝ), i ∈ t → j ∈ t →
        ∀ w, w ∉ t → (Pi.single i r + Pi.single j s : α → ℝ) w = 0 := by
      intro t i j r s hi hj w hw
      simp [Pi.single_eq_of_ne (show w ≠ i from fun e => hw (by rw [e]; exact hi)),
        Pi.single_eq_of_ne (show w ≠ j from fun e => hw (by rw [e]; exact hj))]
    have hnn : ∀ {i j : α} {r s : ℝ}, 0 ≤ r → 0 ≤ s →
        ∀ w, 0 ≤ (Pi.single i r + Pi.single j s : α → ℝ) w := fun hr hs w =>
      add_nonneg (by rw [Pi.single_apply]; split_ifs <;> simp [hr])
        (by rw [Pi.single_apply]; split_ifs <;> simp [hs])
    rcases le_or_gt 0 k with hk | hk
    · have := IsPositiveFan.combination_unique hT' hP₀ hone hx' hq'
        (hoff a u c k (by simp) (by simp)) (hoff b u 1 0 (by simp) (by simp))
        (fun w _ => hnn hc.le hk w) (fun w _ => hnn zero_le_one le_rfl w)
        (by rw [hsum a u c k (by simp) (by simp), hsum b u 1 0 (by simp) (by simp), one_smul,
          zero_smul, add_zero, he])
      simpa [h.ne'.symm, hub.symm] using congrFun this b
    · have := IsPositiveFan.combination_unique hT' hP₀ hone hx' hq'
        (hoff a u c 0 (by simp) (by simp)) (hoff b u 1 (-k) (by simp) (by simp))
        (fun w _ => hnn hc.le le_rfl w) (fun w _ => hnn zero_le_one (neg_nonneg.2 hk.le) w)
        (by rw [hsum a u c 0 (by simp) (by simp), hsum b u 1 (-k) (by simp) (by simp), one_smul,
          zero_smul, add_zero, he, neg_smul]; abel)
      simpa [h.ne', hua.symm, hc.ne'] using congrFun this a
  obtain ⟨rb, hrb, hq0, hqd⟩ : ∃ rb : α, ({u, b, rb} : Finset α) ∈ contractEdge T u v ∧
      p ≠ 0 ∧ ∀ k : ℝ, k • p ≠ P₀ b := by
    refine ⟨q, hq', fun e => ?_, fun k e => ?_⟩
    · rw [e] at hdet; simp [tripleProduct_eq] at hdet
    · by_cases hpq : contractPos T pos u v u b q
      · have := hP₀ u b q hq' hpq
        rw [← hp₀, ← e] at this
        simp only [tripleProduct_eq, Pi.smul_apply, smul_eq_mul] at this
        ring_nf at this; exact lt_irrefl _ this
      · have hq'' : ({b, u, q} : Finset α) ∈ contractEdge T u v := by
          rw [Finset.insert_comm]; exact hq'
        have := hP₀ b u q hq'' ((hT'.coherent.swap u b q hq').2 hpq)
        rw [← hp₀, ← e] at this
        simp only [tripleProduct_eq, Pi.smul_apply, smul_eq_mul] at this
        ring_nf at this; exact lt_irrefl _ this
  have hn : p ⨯₃ P₀ b ≠ 0 :=
    crossProduct_ne_zero_iff_linearIndependent.2 ((LinearIndependent.pair_iff' hq0).2 hqd)
  obtain ⟨d, hd1, hd2⟩ := exists_pos_dotProduct hm hn fun c hc e => by
    have hz : p ⨯₃ (P₀ b + c • P₀ a) = 0 := by
      rw [map_add, e, map_smul, ← smul_add, ← cross_anticomm, neg_add_cancel, smul_zero]
    have hli : ¬ LinearIndependent ℝ ![p, P₀ b + c • P₀ a] := fun hli =>
      crossProduct_ne_zero_iff_linearIndependent.2 hli hz
    rw [LinearIndependent.pair_iff' hq0] at hli
    push Not at hli
    obtain ⟨k, hk⟩ := hli
    exact hne_comb k (-c) (neg_pos.2 hc) (by rw [hk, neg_smul]; abel)
  refine ⟨d, ?_, ?_⟩
  · rwa [hdot, ← tripleProduct_rotate (P₀ a) p d] at hd1
  · rwa [hdot] at hd2

/-- The vectors of the contraction split to vectors for the surface. -/
theorem exists_isPositiveFan {P₀ : α → Fin 3 → ℝ}
    (hP₀ : IsPositiveFan (contractEdge T u v) (contractPos T pos u v) P₀)
    (hone : ∃ y, IsOffRays (contractEdge T u v) P₀ y ∧
      ∑ t ∈ contractEdge T u v, coverWeight P₀ t y = 2) :
    ∃ P : α → Fin 3 → ℝ, IsPositiveFan T pos P ∧
      ∃ y, IsOffRays T P y ∧ ∑ t ∈ T, coverWeight P t y = 2 := by
  classical
  have hT' := h.isOrientedSphere
  obtain ⟨huv, hva, hua⟩ := h.ne h.mem_left
  obtain ⟨-, hvb, hub⟩ := h.ne h.mem_right
  obtain ⟨x, hxv, hx', htx, htx0, hpx, hpx'⟩ := h.exists_positive_beyond hp
  have hdet := hP₀ u a x hx' hpx'
  set p := P₀ u with hp₀
  obtain ⟨d, hdA, hdB⟩ := h.exists_direction hp hP₀ hone
  rw [← hp₀] at hdA hdB
  -- a point inside the cone beyond `ua`
  let U : Set (Fin 3 → ℝ) := {y | 0 < tripleProduct y (P₀ a) (P₀ x) ∧
    0 < tripleProduct y (P₀ x) p ∧ 0 < tripleProduct y p (P₀ a) ∧ 0 < tripleProduct p d y}
  have hUo : IsOpen U := by
    simp only [U, Set.ofPred_and]
    refine (isOpen_lt continuous_const ?_).inter ((isOpen_lt continuous_const ?_).inter
      ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)))
    all_goals exact continuous_tripleProduct (by fun_prop) (by fun_prop) (by fun_prop)
  have hUne : U.Nonempty := by
    have hlim : Continuous fun s : ℝ => tripleProduct p d (P₀ a + s • (p + P₀ x)) :=
      continuous_tripleProduct (by fun_prop) (by fun_prop) (by fun_prop)
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < tripleProduct p d (P₀ a + s • (p + P₀ x)) :=
      ((hlim.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds).eventually
        (eventually_gt_nhds hdA)
    obtain ⟨s, hs, hs0⟩ := (hev.and eventually_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    have key : ∀ z w, tripleProduct (P₀ a + s • (p + P₀ x)) z w =
        tripleProduct (P₀ a) z w + s * tripleProduct p z w + s * tripleProduct (P₀ x) z w :=
      fun z w => by simp only [tripleProduct_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hpos := mul_pos hs0 hdet
    refine ⟨_, ?_, ?_, ?_, hs⟩ <;> rw [key] <;>
      simp only [tripleProduct_eq] at hdet hpos ⊢ <;> linarith
  obtain ⟨y₁, ⟨hy1, hy2', hy3, hy4⟩, hoff⟩ :=
    exists_isOffRays_mem (T ∪ contractEdge T u v) P₀ hUo hUne
  have hmono : ∀ {S : Finset (Finset α)}, S ⊆ T ∪ contractEdge T u v →
      ∀ w ∈ vertices S, w ∈ vertices (T ∪ contractEdge T u v) := fun hS w hw => by
    obtain ⟨t, ht, hwt⟩ := mem_vertices.1 hw
    exact mem_vertices.2 ⟨t, hS ht, hwt⟩
  have hoff' : IsOffRays (contractEdge T u v) P₀ y₁ :=
    ⟨hoff.1, fun w hw => hoff.2 w (hmono subset_union_right w hw)⟩
  have hcover := IsPositiveFan.cover_eq_two hT' hP₀ hone hoff'
  have hw2 := IsPositiveFan.coverWeight_eq_two_of_pos hT' hP₀ hx' hpx' hy1 hy2' hy3
  -- the split
  let P : ℝ → α → Fin 3 → ℝ := fun ε => Function.update P₀ v (p + ε • d)
  have hPv : ∀ ε, P ε v = p + ε • d := fun ε => Function.update_self v _ P₀
  have hPne : ∀ ε {w : α}, w ≠ v → P ε w = P₀ w := fun ε _ hw =>
    Function.update_of_ne hw _ P₀
  have hlim : ∀ w, Tendsto (fun ε => P ε w) (𝓝[>] 0) (𝓝 (P₀ (merge u v w))) := by
    intro w
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    rcases eq_or_ne w v with rfl | hw
    · simp only [hPv, merge_self]
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp [hp₀])
    · simp only [hPne _ hw, merge_of_ne hw]
      exact tendsto_const_nhds
  have hlim3 : ∀ i j k : α, Tendsto (fun ε => tripleProduct (P ε i) (P ε j) (P ε k)) (𝓝[>] 0)
      (𝓝 (tripleProduct (P₀ (merge u v i)) (P₀ (merge u v j)) (P₀ (merge u v k)))) :=
    fun i j k => tendsto_tripleProduct (hlim i) (hlim j) (hlim k)
  have hlim2 : ∀ j k : α, Tendsto (fun ε => tripleProduct y₁ (P ε j) (P ε k)) (𝓝[>] 0)
      (𝓝 (tripleProduct y₁ (P₀ (merge u v j)) (P₀ (merge u v k)))) :=
    fun j k => tendsto_tripleProduct tendsto_const_nhds (hlim j) (hlim k)
  have himage : ∀ i j k : α, ({i, j, k} : Finset α).image (merge u v) =
      {merge u v i, merge u v j, merge u v k} := fun i j k => by simp
  -- every other triangle off the edge stays positive, and away from the point
  have hev : ∀ t ∈ T, ¬({u, v} : Finset α) ⊆ t → ∀ᶠ ε in 𝓝[>] 0, (∃ i j k, t = {i, j, k} ∧
      pos i j k ∧ 0 < tripleProduct (P ε i) (P ε j) (P ε k) ∧
        (t ≠ {u, a, x} → tripleProduct y₁ (P ε j) (P ε k) < 0)) := by
    intro t ht ht0
    by_cases htx' : t = {u, a, x}
    · subst htx'
      filter_upwards [(hlim3 u a x).eventually (eventually_gt_nhds (by
        rw [merge_of_ne huv, merge_of_ne hva.symm, merge_of_ne hxv]; exact hdet))] with ε hε
      exact ⟨u, a, x, rfl, hpx, hε, fun hne => absurd rfl hne⟩
    have ht' : t.image (merge u v) ∈ contractEdge T u v := mem_contractEdge.2 ⟨t, ht, ht0, rfl⟩
    have hne : t.image (merge u v) ≠ ({u, a, x} : Finset α) := fun e => htx' (by
      refine h.image_inj ht htx ht0 htx0 (e.trans ?_)
      rw [himage, merge_of_ne huv, merge_of_ne hva.symm, merge_of_ne hxv])
    have hzero : coverWeight P₀ (t.image (merge u v)) y₁ = 0 := by
      have hle : coverWeight P₀ (t.image (merge u v)) y₁ + coverWeight P₀ {u, a, x} y₁ ≤ 2 := by
        rw [← hcover, ← sum_pair hne (f := fun s => coverWeight P₀ s y₁)]
        exact sum_le_sum_of_subset (by simp [insert_subset_iff, ht', hx'])
      omega
    have hex : ¬ ∀ i ∈ t, 0 ≤ coneCoord P₀ (t.image (merge u v)) y₁ (merge u v i) := fun hh =>
      coverWeight_ne_zero.2 (forall_mem_image.2 hh) hzero
    push Not at hex
    obtain ⟨i, hi, hneg⟩ := hex
    obtain ⟨j, k, rfl, hpos⟩ := IsPositiveFan.exists_listing h.toIsOrientedSphere ht hi
    rw [himage] at ht' hneg
    have hpos' : contractPos T pos u v (merge u v i) (merge u v j) (merge u v k) :=
      (h.contractPos_iff ht ht0).2 hpos
    have hd0 := hP₀ _ _ _ ht' hpos'
    rw [IsPositiveFan.coneCoord_eq hT' hP₀ ht' hpos', div_lt_iff₀ hd0, zero_mul] at hneg
    filter_upwards [(hlim3 i j k).eventually (eventually_gt_nhds hd0),
      (hlim2 j k).eventually (eventually_lt_nhds hneg)] with ε h1 h2
    exact ⟨i, j, k, rfl, hpos, h1, fun _ => h2⟩
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < tripleProduct y₁ (P ε a) (P ε x) ∧
      0 < tripleProduct y₁ (P ε x) (P ε u) ∧ 0 < tripleProduct y₁ (P ε u) (P ε a) := by
    refine ((hlim2 a x).eventually (eventually_gt_nhds ?_)).and
      (((hlim2 x u).eventually (eventually_gt_nhds ?_)).and
        ((hlim2 u a).eventually (eventually_gt_nhds ?_))) <;>
      simpa [merge_of_ne huv, merge_of_ne hva.symm, merge_of_ne hxv, ← hp₀]
  obtain ⟨ε, hε, hεev, hx1, hx2, hx3⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_all_finset (T.filter fun t => ¬({u, v} : Finset α) ⊆ t)).2 fun t ht =>
      hev t (mem_filter.1 ht).1 (mem_filter.1 ht).2).and hev2)).exists
  have hε : 0 < ε := hε
  have hPu : P ε u = p := hPne ε huv
  have hPa : P ε a = P₀ a := hPne ε hva.symm
  have hPb : P ε b = P₀ b := hPne ε hvb.symm
  have evub : ({v, u, b} : Finset α) = {u, v, b} := Finset.insert_comm _ _ _
  have hpvub : pos v u b := (h.coherent.swap u v b h.mem_right).2
    ((h.coherent.opposite u v a b h.mem_left h.mem_right h.ne').1 hp)
  have hP : IsPositiveFan T pos (P ε) := h.isPositiveFan_of_listing fun t ht => by
    by_cases ht0 : ({u, v} : Finset α) ⊆ t
    · rcases h.eq_of_subset ht ht0 with rfl | rfl
      · refine ⟨u, v, a, rfl, hp, ?_⟩
        rw [hPu, hPv, hPa, show tripleProduct p (p + ε • d) (P₀ a) = ε * tripleProduct p d (P₀ a) by
          simp only [tripleProduct_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
        exact mul_pos hε hdA
      · refine ⟨v, u, b, evub.symm, hpvub, ?_⟩
        rw [hPu, hPv, hPb, show tripleProduct (p + ε • d) p (P₀ b) = ε * tripleProduct p (P₀ b) d by
          simp only [tripleProduct_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
        exact mul_pos hε hdB
    · obtain ⟨i, j, k, e, hp', hd', -⟩ := hεev t (mem_filter.2 ⟨ht, ht0⟩)
      exact ⟨i, j, k, e, hp', hd'⟩
  refine ⟨P ε, hP, y₁, ⟨hoff.1, fun w hw r hr e => ?_⟩, ?_⟩
  · rcases eq_or_ne w v with rfl | hwv
    · rw [e, hPv] at hy4
      simp only [tripleProduct_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy4
      ring_nf at hy4
      exact lt_irrefl _ hy4
    · exact hoff.2 w (hmono subset_union_left w hw) r hr (by rw [e, hPne ε hwv])
  refine (sum_eq_single_of_mem _ htx fun t ht hne => ?_).trans
    (IsPositiveFan.coverWeight_eq_two_of_pos h.toIsOrientedSphere hP htx hpx hx1 hx2 hx3)
  by_cases ht0 : ({u, v} : Finset α) ⊆ t
  · rcases h.eq_of_subset ht ht0 with rfl | rfl
    · have hz := IsPositiveFan.coverWeight_eq_zero h.toIsOrientedSphere hP
        (a := v) (b := a) (c := u) (by rw [triple_rotate]; exact h.mem_left)
        (h.coherent.rotate u v a h.mem_left hp) (y := y₁) (by
          rw [hPa, hPu]
          have : tripleProduct y₁ (P₀ a) p = -tripleProduct y₁ p (P₀ a) := by
            simp only [tripleProduct_eq]; ring
          linarith)
      rwa [triple_rotate] at hz
    · have hz := IsPositiveFan.coverWeight_eq_zero h.toIsOrientedSphere hP
        (a := b) (b := v) (c := u) (by rw [← triple_rotate, evub]; exact h.mem_right)
        (h.coherent.rotate u b v (by rw [Finset.pair_comm]; exact h.mem_right)
          (h.coherent.rotate v u b (by rw [evub]; exact h.mem_right) hpvub)) (y := y₁) (by
          rw [hPv, hPu, show tripleProduct y₁ (p + ε • d) p = -(ε * tripleProduct p d y₁) by
            simp only [tripleProduct_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
          exact neg_neg_iff_pos.2 (mul_pos hε hy4))
      rwa [← triple_rotate, evub] at hz
  · obtain ⟨i, j, k, rfl, hp', -, hz⟩ := hεev t (mem_filter.2 ⟨ht, ht0⟩)
    exact IsPositiveFan.coverWeight_eq_zero h.toIsOrientedSphere hP ht hp' (hz hne)

end IsContractible

/-- Every oriented sphere is a positive fan covering space once. -/
theorem IsOrientedSphere.exists_isPositiveFan (h : IsOrientedSphere T pos) :
    ∃ P : α → Fin 3 → ℝ, IsPositiveFan T pos P ∧
      ∃ y, IsOffRays T P y ∧ ∑ t ∈ T, coverWeight P t y = 2 := by
  induction hn : T.card using Nat.strong_induction_on generalizing T pos with
  | h n ih =>
    obtain ⟨t, ht⟩ := h.connected.1
    obtain ⟨u, hu⟩ := card_pos.1 (show 0 < t.card by rw [h.card_eq t ht]; norm_num)
    obtain ⟨v, a, b, h1, h2, hab, hp, hcommon⟩ :=
      h.exists_contractible_edge (mem_vertices.2 ⟨t, ht, hu⟩)
    by_cases h34 : ({u, a, b} : Finset α) ∈ T ∧ ({v, a, b} : Finset α) ∈ T
    · exact h.exists_isPositiveFan_tetrahedron h1 h2 h34.1 h34.2 hab hp
    · have hc : IsContractible T pos u v a b := ⟨h, h1, h2, hab, hcommon, h34⟩
      obtain ⟨P₀, hP₀, hone⟩ := ih _ (hn ▸ hc.card_lt) hc.isOrientedSphere rfl
      exact hc.exists_isPositiveFan hp hP₀ hone

end Canon.TriangleSurface
