/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.MonomialMap

/-!
# Elementary automorphisms and their products

The elementary map of a degree `v` and a number `c` is `z ^ m ↦ z ^ m * (1 + X^v) ^ (c * ν v m)`.
Elementary maps commute when their degrees pair to zero, and modulo a lower set of degrees when
the sum of their degrees lies outside it.  The coefficient of a product in the degree `v` is linear
in the numbers at `v`, so the numbers are determined by the product and are integers when it is.

## Main definitions

* `Cluster.Positivity.SkewForm.elem`, `Cluster.Positivity.SkewForm.prodMap`.

## Main statements

* `Cluster.Positivity.SkewForm.coeff_prodMap`;
* `Cluster.Positivity.SkewForm.eq_of_agree_prodMap`;
* `Cluster.Positivity.SkewForm.exists_int_of_prodMap_integral`.
-/

namespace Cluster.Positivity

open Finset

variable {σ τ V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- A series that has only a constant term in the degrees that can meet the multiples of `v` in
`D` does not change a series along `v`. -/
theorem MonomialMap.seriesAgree_act_rayHom {S : SkewForm σ V} (F : MonomialMap S) {v : σ →₀ ℕ}
    (hv : v ≠ 0) (g : PowerSeries ℚ) {D : Set (σ →₀ ℕ)}
    (H : ∀ j : ℕ, 0 < j → ∀ r : σ →₀ ℕ, r ≠ 0 → j • v + r ∈ D →
      MvPowerSeries.coeff r (F.toFun (S.expo (j • v))) = 0) :
    SeriesAgree D (F.act (rayHom hv g)) (rayHom hv g) := by
  classical
  intro ν hν
  rw [MonomialMap.coeff_act, Finset.sum_eq_single (ν, 0)]
  · rw [F.coeff_zero, mul_one]
  · intro p hp hne
    rw [mem_antidiagonal] at hp
    have h2 : p.2 ≠ 0 := fun h0 => hne (Prod.ext (by rwa [h0, add_zero] at hp) h0)
    by_cases hj : ∃ j : ℕ, p.1 = j • v
    · obtain ⟨j, hj⟩ := hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [zero_smul] at hj
        rw [hj, map_zero, F.map_zero', MvPowerSeries.coeff_one, if_neg h2, mul_zero]
      · rw [hj, H j hj0 p.2 h2 (by rw [← hj, hp]; exact hν), mul_zero]
    · push Not at hj
      rw [coeff_rayHom_of_forall_ne hv g hj, zero_mul]
  · exact fun h => absurd (mem_antidiagonal.2 (add_zero ν)) h

namespace SkewForm

variable (S : SkewForm σ V)

open Classical in
/-- The elementary map of a degree and a number: `z ^ m ↦ z ^ m * (1 + X^v) ^ (c * ν v m)`, and
the identity for `v = 0`. -/
noncomputable def elem (e : (σ →₀ ℕ) × ℚ) : MonomialMap S :=
  if hv : e.1 = 0 then 1
  else
    { toFun := fun m => rayHom hv (PowerSeries.binomialSeries ℚ (e.2 * S.normal e.1 m))
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add]
      constantCoeff' := fun m => by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_rayHom,
          PowerSeries.binomialSeries_constantCoeff] }

/-- The composite of the elementary maps of a list, the first applied first. -/
noncomputable def prodMap (l : List ((σ →₀ ℕ) × ℚ)) : MonomialMap S :=
  (l.map S.elem).prod

/-- The composite of the empty list. -/
theorem prodMap_nil : S.prodMap [] = 1 := rfl

/-- The composite of a list with a first member. -/
theorem prodMap_cons (e : (σ →₀ ℕ) × ℚ) (l : List ((σ →₀ ℕ) × ℚ)) :
    S.prodMap (e :: l) = S.elem e * S.prodMap l := by
  simp [prodMap]

/-- The composite of a concatenation. -/
theorem prodMap_append (l l' : List ((σ →₀ ℕ) × ℚ)) :
    S.prodMap (l ++ l') = S.prodMap l * S.prodMap l' := by
  simp [prodMap]

/-- The elementary map of the degree zero. -/
theorem elem_zero_left (c : ℚ) : S.elem (0, c) = 1 := by
  rw [elem, dif_pos rfl]

/-- The series of an elementary map. -/
theorem elem_toFun {v : σ →₀ ℕ} (hv : v ≠ 0) (c : ℚ) (m : V) :
    (S.elem (v, c)).toFun m =
      rayHom hv (PowerSeries.binomialSeries ℚ (c * S.normal v m)) := by
  rw [elem, dif_neg (show (v, c).1 ≠ 0 from hv)]

/-- The coefficient of an elementary map at a multiple of its degree. -/
theorem coeff_elem_nsmul {v : σ →₀ ℕ} (hv : v ≠ 0) (c : ℚ) (m : V) (j : ℕ) :
    MvPowerSeries.coeff (j • v) ((S.elem (v, c)).toFun m) = Ring.choose (c * S.normal v m) j := by
  rw [elem_toFun S hv, coeff_rayHom hv, PowerSeries.binomialSeries_coeff]
  simp

/-- The coefficient of an elementary map at its degree. -/
theorem coeff_elem_self {v : σ →₀ ℕ} (hv : v ≠ 0) (c : ℚ) (m : V) :
    MvPowerSeries.coeff v ((S.elem (v, c)).toFun m) = c * S.normal v m := by
  have h := S.coeff_elem_nsmul hv c m 1
  rwa [one_smul, Ring.choose_one_right] at h

/-- The number zero gives the identity. -/
theorem elem_zero (v : σ →₀ ℕ) : S.elem (v, 0) = 1 := by
  by_cases hv : v = 0
  · rw [hv, elem_zero_left]
  · refine MonomialMap.ext fun m => ?_
    rw [elem_toFun S hv, zero_mul, PowerSeries.binomialSeries_zero, map_one,
      MonomialMap.one_toFun]

/-- An elementary map fixes the series along its degree. -/
theorem act_elem_rayHom_of_pairing_eq_zero {v u : σ →₀ ℕ} (hv : v ≠ 0) (c : ℚ)
    (h : S.normal u (S.expo v) = 0) (g : PowerSeries ℚ) :
    (S.elem (u, c)).act (rayHom hv g) = rayHom hv g := by
  have hagree := (S.elem (u, c)).seriesAgree_act_rayHom hv g (D := Set.univ) fun j _ r hr _ => ?_
  · exact MvPowerSeries.ext fun ν => hagree ν (Set.mem_univ ν)
  · classical
    rw [show (S.elem (u, c)).toFun (S.expo (j • v)) = 1 from ?_, MvPowerSeries.coeff_one,
      if_neg hr]
    by_cases hu : u = 0
    · rw [hu, elem_zero_left, MonomialMap.one_toFun]
    · rw [elem_toFun S hu, map_nsmul, map_nsmul, h, smul_zero, mul_zero,
        PowerSeries.binomialSeries_zero, map_one]

/-- The series of an elementary map are not changed by one that pairs to zero with it. -/
theorem act_elem_elem_of_pairing_eq_zero {v u : σ →₀ ℕ} (a c : ℚ)
    (h : S.normal u (S.expo v) = 0) (m : V) :
    (S.elem (u, c)).act ((S.elem (v, a)).toFun m) = (S.elem (v, a)).toFun m := by
  by_cases hv : v = 0
  · rw [hv, elem_zero_left, MonomialMap.one_toFun, map_one]
  · rw [elem_toFun S hv]
    exact S.act_elem_rayHom_of_pairing_eq_zero hv c h _

/-- Elementary maps whose degrees pair to zero commute. -/
theorem elem_comm_of_pairing_eq_zero (e e' : (σ →₀ ℕ) × ℚ)
    (h : S.normal e.1 (S.expo e'.1) = 0) : S.elem e * S.elem e' = S.elem e' * S.elem e := by
  obtain ⟨u, a⟩ := e
  obtain ⟨v, c⟩ := e'
  refine MonomialMap.ext fun m => ?_
  rw [MonomialMap.mul_toFun, MonomialMap.mul_toFun,
    S.act_elem_elem_of_pairing_eq_zero a c (by rw [S.normal_expo, h, neg_zero]),
    S.act_elem_elem_of_pairing_eq_zero c a h, mul_comm]

/-- Elementary maps of one degree add their numbers. -/
theorem elem_mul_elem (v : σ →₀ ℕ) (a c : ℚ) :
    S.elem (v, a) * S.elem (v, c) = S.elem (v, a + c) := by
  refine MonomialMap.ext fun m => ?_
  rw [MonomialMap.mul_toFun,
    S.act_elem_elem_of_pairing_eq_zero a c (S.normal_expo_self v)]
  by_cases hv : v = 0
  · simp [hv, elem_zero_left, MonomialMap.one_toFun]
  · rw [elem_toFun S hv, elem_toFun S hv, elem_toFun S hv, add_mul,
      PowerSeries.binomialSeries_add, map_mul, mul_comm]

/-- Repeated single elementary maps. -/
theorem prodMap_replicate (v : σ →₀ ℕ) (c : ℚ) (n : ℕ) :
    S.prodMap (List.replicate n (v, c)) = S.elem (v, n * c) := by
  induction n with
  | zero => simp [prodMap_nil, elem_zero]
  | succ n ih =>
    rw [List.replicate_succ, prodMap_cons, ih, elem_mul_elem]
    push_cast
    ring_nf

/-- An elementary map of a degree outside a lower set is trivial on it. -/
theorem agree_elem_one {D : Set (σ →₀ ℕ)} (hD : IsLowerSet D) {e : (σ →₀ ℕ) × ℚ}
    (he : e.1 ∉ D) : MonomialMap.Agree D (S.elem e) 1 := by
  obtain ⟨v, c⟩ := e
  intro m
  by_cases hv : v = 0
  · rw [hv, elem_zero_left]
    exact SeriesAgree.refl _
  rw [MonomialMap.one_toFun, seriesAgree_one_iff]
  refine fun ν hν => ⟨fun h0 => by rw [h0, MonomialMap.coeff_zero], fun h0 => ?_⟩
  by_cases hj : ∃ j : ℕ, ν = j • v
  · obtain ⟨j, rfl⟩ := hj
    refine absurd (hD ?_ hν) he
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact absurd (zero_smul ℕ v) h0
    · exact Finsupp.le_def.2 fun i => by
        simpa using Nat.le_mul_of_pos_left (v i) hj0
  · push Not at hj
    rw [elem_toFun S hv, coeff_rayHom_of_forall_ne hv _ hj]

/-- The series of an elementary map are not changed on `D` by one whose degree leaves `D` when
added to its own. -/
theorem seriesAgree_act_elem_elem {D : Set (σ →₀ ℕ)} (hD : IsLowerSet D) {v u : σ →₀ ℕ}
    (a c : ℚ) (h : v + u ∉ D) (m : V) :
    SeriesAgree D ((S.elem (u, c)).act ((S.elem (v, a)).toFun m)) ((S.elem (v, a)).toFun m) := by
  by_cases hv : v = 0
  · rw [hv, elem_zero_left, MonomialMap.one_toFun, map_one]
    exact SeriesAgree.refl _
  rw [elem_toFun S hv]
  refine (S.elem (u, c)).seriesAgree_act_rayHom hv _ fun j hj r hr hjr => ?_
  classical
  by_cases hu : u = 0
  · rw [hu, elem_zero_left, MonomialMap.one_toFun, MvPowerSeries.coeff_one, if_neg hr]
  rw [elem_toFun S hu]
  refine coeff_rayHom_of_forall_ne hu _ fun i hi => h (hD ?_ hjr)
  subst hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact absurd (zero_smul ℕ u) hr
  · exact add_le_add (Finsupp.le_def.2 fun l => by simpa using Nat.le_mul_of_pos_left (v l) hj)
      (Finsupp.le_def.2 fun l => by simpa using Nat.le_mul_of_pos_left (u l) hi0)

/-- Elementary maps commute on a lower set without the sum of their degrees. -/
theorem agree_elem_comm {D : Set (σ →₀ ℕ)} (hD : IsLowerSet D) (e e' : (σ →₀ ℕ) × ℚ)
    (h : e.1 + e'.1 ∉ D) : MonomialMap.Agree D (S.elem e * S.elem e') (S.elem e' * S.elem e) := by
  obtain ⟨u, a⟩ := e
  obtain ⟨v, c⟩ := e'
  intro m
  rw [MonomialMap.mul_toFun, MonomialMap.mul_toFun]
  refine (SeriesAgree.mul hD (SeriesAgree.refl _) (S.seriesAgree_act_elem_elem hD a c h m)).trans
    ?_
  rw [mul_comm]
  exact (SeriesAgree.mul hD (SeriesAgree.refl _)
    (S.seriesAgree_act_elem_elem hD c a (by rwa [add_comm] at h) m)).symm

open Classical in
/-- Only the degrees in a lower set matter on it. -/
theorem agree_prodMap_filter {D : Set (σ →₀ ℕ)} (hD : IsLowerSet D) (l : List ((σ →₀ ℕ) × ℚ)) :
    MonomialMap.Agree D (S.prodMap l) (S.prodMap (l.filter fun e => e.1 ∈ D)) := by
  induction l with
  | nil => exact MonomialMap.Agree.refl _
  | cons e l ih =>
    by_cases he : e.1 ∈ D
    · rw [List.filter_cons_of_pos (by simpa using he), prodMap_cons, prodMap_cons]
      exact (MonomialMap.Agree.refl _).mul hD ih
    · rw [List.filter_cons_of_neg (by simpa using he), prodMap_cons]
      refine ((S.agree_elem_one hD he).mul hD ih).trans ?_
      rw [one_mul]
      exact MonomialMap.Agree.refl _

open Classical in
/-- On the degrees up to `v` the elementary maps of degree `v` can be gathered at the front. -/
theorem agree_prodMap_gather {v : σ →₀ ℕ} (hv : v ≠ 0) (l : List ((σ →₀ ℕ) × ℚ)) :
    MonomialMap.Agree (Set.Iic v) (S.prodMap l)
      (S.elem (v, ((l.filter fun e => e.1 = v).map Prod.snd).sum) *
        S.prodMap (l.filter fun e => e.1 ≠ v)) := by
  induction l with
  | nil => simp [prodMap_nil, elem_zero, MonomialMap.Agree.refl]
  | cons e l ih =>
    rw [prodMap_cons]
    refine ((MonomialMap.Agree.refl (S.elem e)).mul (isLowerSet_Iic v) ih).trans ?_
    rw [← mul_assoc]
    by_cases he : e.1 = v
    · obtain ⟨w, a⟩ := e
      subst he
      rw [elem_mul_elem, List.filter_cons_of_pos (by simp), List.map_cons, List.sum_cons,
        List.filter_cons_of_neg (by simp)]
      exact MonomialMap.Agree.refl _
    · rw [List.filter_cons_of_neg (by simpa using he), List.filter_cons_of_pos (by simpa using he),
        prodMap_cons, ← mul_assoc]
      refine MonomialMap.Agree.mul (isLowerSet_Iic v) ?_ (MonomialMap.Agree.refl _)
      rcases eq_or_ne e.1 0 with h0 | h0
      · obtain ⟨w, a⟩ := e
        simp only at h0
        rw [h0, elem_zero_left, one_mul, mul_one]
        exact MonomialMap.Agree.refl _
      · refine S.agree_elem_comm (isLowerSet_Iic v) _ _ fun hle => h0 ?_
        have hle' : e.1 + v ≤ 0 + v := by simpa using hle
        exact nonpos_iff_eq_zero.1 (le_of_add_le_add_right hle')

open Classical in
/-- The coefficient of a product in a degree: linear in the numbers there. -/
theorem coeff_prodMap {v : σ →₀ ℕ} (hv : v ≠ 0) (l : List ((σ →₀ ℕ) × ℚ)) (m : V) :
    MvPowerSeries.coeff v ((S.prodMap l).toFun m) =
      ((l.filter fun e => e.1 = v).map Prod.snd).sum * S.normal v m +
        MvPowerSeries.coeff v ((S.prodMap (l.filter fun e => e.1 ≠ v)).toFun m) := by
  set R := S.prodMap (l.filter fun e => e.1 ≠ v)
  set C := ((l.filter fun e => e.1 = v).map Prod.snd).sum
  rw [S.agree_prodMap_gather hv l m v Set.self_mem_Iic, MonomialMap.mul_toFun,
    SeriesAgree.mul (isLowerSet_Iic v) (SeriesAgree.refl (R.toFun m))
      (g' := (S.elem (v, C)).toFun m) ?_ v Set.self_mem_Iic]
  · rw [MvPowerSeries.coeff_mul, ← Finset.sum_subset (s₁ := {(v, 0), (0, v)}) ?_ ?_,
      Finset.sum_pair (by simp [hv]), MonomialMap.coeff_zero, MonomialMap.coeff_zero,
      coeff_elem_self S hv]
    · ring
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp
    · intro p hp hnot
      rw [mem_antidiagonal] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [elem_toFun S hv, coeff_rayHom_of_forall_ne hv _ fun j hj => ?_, mul_zero]
      rcases Nat.lt_trichotomy j 1 with h | h | h
      · obtain rfl : j = 0 := by omega
        rw [zero_smul] at hj
        rw [hj, add_zero] at hp
        exact hnot.1 (Prod.ext hp hj)
      · subst h
        rw [one_smul] at hj
        rw [hj, add_eq_right] at hp
        exact hnot.2 (Prod.ext hp hj)
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hv
        have h1 := congrArg (fun w : σ →₀ ℕ => w i) hp
        simp only [hj, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
        have : 2 * v i ≤ j * v i := Nat.mul_le_mul_right _ h
        omega
  · rw [elem_toFun S hv]
    refine R.seriesAgree_act_rayHom hv _ fun j hj r hr hjr => absurd ?_ hr
    have h1 : v ≤ j • v := Finsupp.le_def.2 fun l => by
      simpa using Nat.le_mul_of_pos_left (v l) hj
    have h2 : v + r ≤ v + 0 := by
      rw [add_zero]
      exact le_trans (add_le_add h1 le_rfl) hjr
    exact nonpos_iff_eq_zero.1 (le_of_add_le_add_left h2)

/-- With distinct degrees the numbers are determined by the product on a lower set. -/
theorem eq_of_agree_prodMap {D : Set (σ →₀ ℕ)} (hD : IsLowerSet D) {L : List (σ →₀ ℕ)}
    (hL : L.Nodup) (hne : ∀ v ∈ L, ∃ m, S.normal v m ≠ 0) {c c' : (σ →₀ ℕ) → ℚ}
    (h : MonomialMap.Agree D (S.prodMap (L.map fun v => (v, c v)))
      (S.prodMap (L.map fun v => (v, c' v))))
    {v : σ →₀ ℕ} (hvL : v ∈ L) (hvD : v ∈ D) : c v = c' v := by
  classical
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    obtain ⟨m, hm⟩ := hne v hvL
    have hv : v ≠ 0 := fun h0 => hm (by rw [h0, map_zero]; rfl)
    have hsum : ∀ f : (σ →₀ ℕ) → ℚ, (((L.map fun w => (w, f w)).filter fun e => e.1 = v).map
        Prod.snd).sum = f v := fun f => by
      rw [List.filter_map, List.map_map,
        show L.filter ((fun e : (σ →₀ ℕ) × ℚ => decide (e.1 = v)) ∘ fun w => (w, f w)) = [v] from
          ?_]
      · simp
      · rw [show ((fun e : (σ →₀ ℕ) × ℚ => decide (e.1 = v)) ∘ fun w => (w, f w)) =
          fun w => decide (w = v) from rfl, List.filter_eq, List.count_eq_one_of_mem hL hvL]
        rfl
    have hlow : MvPowerSeries.coeff v ((S.prodMap
          ((L.map fun w => (w, c w)).filter fun e => e.1 ≠ v)).toFun m) =
        MvPowerSeries.coeff v ((S.prodMap
          ((L.map fun w => (w, c' w)).filter fun e => e.1 ≠ v)).toFun m) := by
      rw [S.agree_prodMap_filter (isLowerSet_Iic v) _ m v Set.self_mem_Iic,
        S.agree_prodMap_filter (isLowerSet_Iic v)
          ((L.map fun w => (w, c' w)).filter fun e => e.1 ≠ v) m v Set.self_mem_Iic]
      simp only [List.filter_map, List.filter_filter]
      congr 3
      refine List.map_congr_left fun w hw => ?_
      simp only [List.mem_filter, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Set.mem_Iic] at hw
      obtain ⟨hwL, hwv, hne'⟩ := hw
      exact Prod.ext rfl (ih w (lt_of_le_of_ne hwv hne') hwL (hD hwv hvD))
    have := h m v hvD
    rw [S.coeff_prodMap hv (L.map fun w => (w, c w)), S.coeff_prodMap hv (L.map fun w => (w, c' w)),
      hsum, hsum, hlow] at this
    exact mul_right_cancel₀ hm (by linarith)

/-- The pullback of an elementary map is one. -/
theorem pull_elem {T : SkewForm τ W} {π : (τ →₀ ℕ) →+ (σ →₀ ℕ)} (hπ : Function.Injective π)
    (Λ : V →+ W) (u : τ →₀ ℕ) {c c' : ℚ}
    (hc : ∀ m, c * S.normal (π u) m = c' * T.normal u (Λ m)) :
    (T.elem (u, c')).pull (S := S) hπ Λ = S.elem (π u, c) := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [map_zero, elem_zero_left, elem_zero_left, MonomialMap.pull_one]
  have hπu : π u ≠ 0 := (map_ne_zero_iff π hπ).2 hu
  refine MonomialMap.ext fun m => ?_
  show pushDegree hπ ((T.elem (u, c')).toFun (Λ m)) = _
  rw [elem_toFun T hu, elem_toFun S hπu, hc]
  ext ν
  by_cases hν : ∃ j : ℕ, ν = j • π u
  · obtain ⟨j, rfl⟩ := hν
    rw [coeff_rayHom hπu, ← map_nsmul, coeff_pushDegree, coeff_rayHom hu]
  · push Not at hν
    rw [coeff_rayHom_of_forall_ne hπu _ hν]
    by_cases hu' : ∃ w, π w = ν
    · obtain ⟨w, rfl⟩ := hu'
      rw [coeff_pushDegree]
      exact coeff_rayHom_of_forall_ne hu _ fun j hj => hν j (by rw [hj, map_nsmul])
    · push Not at hu'
      exact coeff_pushDegree_of_notMem hπ _ hu'

/-- The series with integer coefficients. -/
noncomputable def intSeries (σ : Type*) : Subring (MvPowerSeries σ ℚ) :=
  (MvPowerSeries.map (Int.castRingHom ℚ)).range

/-- A series has integer coefficients when each coefficient is an integer. -/
theorem mem_intSeries {f : MvPowerSeries σ ℚ} :
    f ∈ intSeries σ ↔ ∀ ν, ∃ k : ℤ, MvPowerSeries.coeff ν f = k := by
  constructor
  · rintro ⟨g, rfl⟩ ν
    exact ⟨MvPowerSeries.coeff ν g, by simp⟩
  · intro h
    choose k hk using h
    refine ⟨k, MvPowerSeries.ext fun ν => ?_⟩
    rw [hk]
    rfl

/-- A product of elementary maps with integer exponents on a set of exponents containing those of
the degrees has integer coefficients there. -/
theorem prodMap_mem_intSeries {L : Set V} (hL : ∀ u, S.expo u ∈ L)
    {l : List ((σ →₀ ℕ) × ℚ)} (hl : ∀ e ∈ l, ∀ m ∈ L, ∃ k : ℤ, e.2 * S.normal e.1 m = k)
    {m : V} (hm : m ∈ L) : (S.prodMap l).toFun m ∈ intSeries σ := by
  classical
  induction l generalizing m with
  | nil => exact one_mem _
  | cons e l ih =>
    have ih' := fun {m'} hm' => ih (fun x hx => hl x (List.mem_cons_of_mem e hx)) (m := m') hm'
    rw [prodMap_cons, MonomialMap.mul_toFun]
    refine mul_mem (ih' hm) ?_
    have he : (S.elem e).toFun m ∈ intSeries σ := by
      obtain ⟨v, c⟩ := e
      by_cases hv : v = 0
      · rw [hv, elem_zero_left]
        exact one_mem _
      obtain ⟨k, hk⟩ := hl (v, c) List.mem_cons_self m hm
      rw [elem_toFun S hv, hk, ← map_binomialSeries_int, mem_intSeries]
      intro ν
      by_cases hj : ∃ j : ℕ, ν = j • v
      · obtain ⟨j, rfl⟩ := hj
        exact ⟨_, by rw [coeff_rayHom hv, PowerSeries.coeff_map]; rfl⟩
      · push Not at hj
        exact ⟨0, by simp [coeff_rayHom_of_forall_ne hv _ hj]⟩
    rw [mem_intSeries] at he ⊢
    intro ν
    rw [MonomialMap.coeff_act]
    choose a ha using he
    choose b hb using fun p : σ →₀ ℕ => mem_intSeries.1 (ih' (hL p))
    exact ⟨∑ p ∈ antidiagonal ν, a p.1 * b p.1 p.2, by
      push_cast
      exact Finset.sum_congr rfl fun p _ => by rw [ha, hb]⟩

/-- With distinct degrees, a product with integer coefficients on a lower set has integer
exponents there. -/
theorem exists_int_of_prodMap_integral {D : Set (σ →₀ ℕ)} (hD : IsLowerSet D) {L : Set V}
    (hL : ∀ u, S.expo u ∈ L) {l : List ((σ →₀ ℕ) × ℚ)} (hnd : (l.map Prod.fst).Nodup)
    (hint : ∀ m ∈ L, ∀ ν ∈ D, ∃ k : ℤ, MvPowerSeries.coeff ν ((S.prodMap l).toFun m) = k)
    {e : (σ →₀ ℕ) × ℚ} (he : e ∈ l) (heD : e.1 ∈ D) {m : V} (hm : m ∈ L) :
    ∃ k : ℤ, e.2 * S.normal e.1 m = k := by
  classical
  obtain ⟨v, c⟩ := e
  induction v using WellFoundedLT.induction generalizing c m with
  | _ v ih =>
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨0, by simp⟩
    obtain ⟨k, hk⟩ := hint m hm v heD
    have hsum : ((l.filter fun x => x.1 = v).map Prod.snd).sum = c := by
      have h1 : l.filter (fun x => x.1 = v) = [(v, c)] := by
        have hn := List.Nodup.of_map _ hnd
        refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (hn.filter _)
          (List.nodup_singleton _)).2 fun x => ?_)
        rw [List.mem_filter, List.mem_singleton, decide_eq_true_eq]
        exact ⟨fun ⟨hx, hx'⟩ => List.inj_on_of_nodup_map hnd hx he hx',
          fun hx => ⟨hx ▸ he, by rw [hx]⟩⟩
      rw [h1]
      simp
    rw [S.coeff_prodMap hv, hsum,
      S.agree_prodMap_filter (isLowerSet_Iic v) _ m v Set.self_mem_Iic] at hk
    obtain ⟨k', hk'⟩ := mem_intSeries.1 (S.prodMap_mem_intSeries (l :=
      (l.filter fun x => x.1 ≠ v).filter fun x => x.1 ∈ Set.Iic v) hL (fun x hx m' hm' => by
        simp only [List.mem_filter, decide_eq_true_eq, Set.mem_Iic] at hx
        obtain ⟨⟨hxl, hxv⟩, hle⟩ := hx
        exact ih x.1 (lt_of_le_of_ne hle hxv) hm' x.2 hxl (hD hle heD)) hm) v
    refine ⟨k - k', ?_⟩
    push_cast
    rw [← hk, ← hk', add_sub_assoc]
    convert (add_zero _).symm using 2
    rw [sub_eq_zero]
    congr
    funext x
    simp

end SkewForm

end Cluster.Positivity
