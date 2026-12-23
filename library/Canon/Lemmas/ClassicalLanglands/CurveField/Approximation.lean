/-
Weak and strong approximation for the places of a curve field.
-/
import Canon.Lemmas.AlgebraicSet.FunctionFieldPlaces
import Canon.Lemmas.ClassicalLanglands.CurveField.Place

/-!
# Approximation

Finitely many places admit simultaneous approximation.  So an element transcendental over the
constants has finitely many zeros and poles, it has a pole somewhere, an element regular
everywhere is constant, and finitely many principal parts at places where `t` is finite are those
of an element of `K` regular at every other place where `t` is finite.

## Main results

* `CurveField.exists_forall_sub_mem`, `CurveField.finite_setOf_notMem`,
  `CurveField.exists_eq_algebraMap_of_forall_mem`, `CurveField.exists_strong_approximation`.
-/

open Polynomial IntermediateField AlgebraicSet

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- An element of negative order is not in the ring. -/
theorem notMem_ring_of_ord_neg (x : Place k K) {f : K} (h : ord x f < 0) : f ∉ x.ring := by
  intro hf
  rcases eq_or_ne f 0 with rfl | hf0
  · simp at h
  · have := (mem_ring_iff x hf0).1 hf; omega

/-- An element of order at least zero is in the ring. -/
theorem mem_ring_of_ord_nonneg (x : Place k K) {f : K} (h : 0 ≤ ord x f) : f ∈ x.ring := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact zero_mem _
  · exact (mem_ring_iff x hf0).2 h

/-- An element outside the ring has negative order. -/
theorem ord_neg_of_notMem (x : Place k K) {f : K} (h : f ∉ x.ring) : ord x f < 0 := by
  by_contra hle
  exact h (mem_ring_of_ord_nonneg x (not_lt.1 hle))

/-- The order of a power. -/
theorem ord_pow (x : Place k K) (f : K) (n : ℕ) : ord x (f ^ n) = n * ord x f := by
  rw [← zpow_natCast, ord_zpow]

/-- The order of a negative. -/
theorem ord_neg (x : Place k K) (f : K) : ord x (-f) = ord x f := by
  rw [ord, Valuation.map_neg, ord]

/-- The order of a sum with one term of smaller order. -/
theorem ord_add_eq_of_lt (x : Place k K) {f g : K} (hf : f ≠ 0) (_hg : g ≠ 0)
    (h : ord x f < ord x g) : f + g ≠ 0 ∧ ord x (f + g) = ord x f := by
  have hne : f + g ≠ 0 := fun h0 => by
    rw [eq_neg_of_add_eq_zero_left h0, ord_neg] at h
    omega
  refine ⟨hne, le_antisymm ?_ (by have := le_ord_add x hne; omega)⟩
  have h2 := le_ord_add x (f := f + g) (g := -g) (by simpa using hf)
  rw [add_neg_cancel_right, ord_neg] at h2
  omega

/-- Two places: an element with a pole at one and a zero at the other. -/
theorem exists_ord_neg_ord_pos {x y : Place k K} (hxy : x ≠ y) :
    ∃ z : K, z ≠ 0 ∧ ord x z < 0 ∧ 0 < ord y z := by
  obtain ⟨a, hax, hay⟩ := SetLike.not_le_iff_exists.1 fun h => hxy (Place.eq_of_ring_le h)
  obtain ⟨b, hby, hbx⟩ := SetLike.not_le_iff_exists.1 fun h => hxy (Place.eq_of_ring_le h).symm
  have ha : a ≠ 0 := fun h => hay (h ▸ zero_mem _)
  have hb : b ≠ 0 := fun h => hbx (h ▸ zero_mem _)
  have h1 := (mem_ring_iff x ha).1 hax
  have h2 := ord_neg_of_notMem y hay
  have h3 := (mem_ring_iff y hb).1 hby
  have h4 := ord_neg_of_notMem x hbx
  refine ⟨b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), ?_, ?_⟩ <;>
    rw [ord_mul _ hb (inv_ne_zero ha), ord_inv] <;> omega

/-- An element with a pole at one place and zeros at finitely many others. -/
theorem exists_ord_neg_forall_ord_pos [DecidableEq (Place k K)] (x : Place k K)
    (s : Finset (Place k K)) (hx : x ∉ s) :
    ∃ z : K, z ≠ 0 ∧ ord x z < 0 ∧ ∀ y ∈ s, 0 < ord y z := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    exact ⟨π⁻¹, inv_ne_zero hπ0, by rw [ord_inv, hπ]; omega, by simp⟩
  | insert y s hy ih =>
    obtain ⟨hxy, hxs⟩ := not_or.1 (Finset.mem_insert.not.1 hx)
    obtain ⟨z, hz0, hzx, hzs⟩ := ih hxs
    rcases lt_or_ge 0 (ord y z) with hzy | hzy
    · exact ⟨z, hz0, hzx, fun w hw => (Finset.mem_insert.1 hw).elim (· ▸ hzy) (hzs w)⟩
    obtain ⟨u, hu0, hux, huy⟩ := exists_ord_neg_ord_pos hxy
    obtain ⟨M, hM0, hM⟩ : ∃ M : ℕ, (0 : ℤ) < M ∧ ∀ w ∈ s, -(ord w u) < M :=
      ⟨(∑ w ∈ s, (ord w u).natAbs) + 1, by omega, fun w hw => by
        have h := Finset.single_le_sum (f := fun w => (ord w u).natAbs) (fun _ _ => Nat.zero_le _) hw
        omega⟩
    rcases eq_or_lt_of_le hzy with hzy | hzy
    · refine ⟨z ^ M * u, mul_ne_zero (pow_ne_zero _ hz0) hu0, ?_, fun w hw => ?_⟩
      · rw [ord_mul _ (pow_ne_zero _ hz0) hu0, ord_pow]
        have : (M : ℤ) * ord x z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hzx.le
        omega
      · rw [ord_mul _ (pow_ne_zero _ hz0) hu0, ord_pow]
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [hzy, mul_zero, zero_add]; exact huy
        · have h1 := hM w hw
          have h2 : (M : ℤ) ≤ M * ord w z := le_mul_of_one_le_right (by positivity) (hzs w hw)
          omega
    · -- at a second pole the factor `z ^ M / (1 + z ^ M)` is a unit
      have hzM : z ^ M ≠ 0 := pow_ne_zero _ hz0
      have hone : ∀ w : Place k K, ord w (z ^ M) < 0 →
          1 + z ^ M ≠ 0 ∧ ord w (1 + z ^ M) = ord w (z ^ M) := fun w hw => by
        rw [add_comm (1 : K)]
        exact ord_add_eq_of_lt w hzM one_ne_zero (by rwa [ord_one])
      have hxM : ord x (z ^ M) < 0 := by rw [ord_pow]; exact mul_neg_of_pos_of_neg hM0 hzx
      have hyM : ord y (z ^ M) < 0 := by rw [ord_pow]; exact mul_neg_of_pos_of_neg hM0 hzy
      obtain ⟨hne, hx1⟩ := hone x hxM
      refine ⟨z ^ M / (1 + z ^ M) * u, mul_ne_zero (div_ne_zero hzM hne) hu0, ?_, fun w hw => ?_⟩
      · rw [div_eq_mul_inv, ord_mul _ (mul_ne_zero hzM (inv_ne_zero hne)) hu0,
          ord_mul _ hzM (inv_ne_zero hne), ord_inv, hx1]
        omega
      · rw [div_eq_mul_inv, ord_mul _ (mul_ne_zero hzM (inv_ne_zero hne)) hu0,
          ord_mul _ hzM (inv_ne_zero hne), ord_inv]
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [(hone w hyM).2]; omega
        · have h1 := hM w hw
          have h2 : (M : ℤ) ≤ ord w (z ^ M) := by
            rw [ord_pow]; exact le_mul_of_one_le_right (by positivity) (hzs w hw)
          have h3 : ord w (1 + z ^ M) = 0 := by
            rw [(ord_add_eq_of_lt w one_ne_zero hzM (by rw [ord_one]; omega)).2, ord_one]
          omega

/-- An element near one at one place and near zero at finitely many others. -/
theorem exists_near_one [DecidableEq (Place k K)] (x : Place k K) (s : Finset (Place k K))
    (hx : x ∉ s) (N : ℕ) :
    ∃ e : K, (e - 1 = 0 ∨ (N : ℤ) ≤ ord x (e - 1)) ∧ ∀ y ∈ s, e = 0 ∨ (N : ℤ) ≤ ord y e := by
  obtain ⟨z, hz0, hzx, hzs⟩ := exists_ord_neg_forall_ord_pos x s hx
  have hzM : z ^ (N + 1) ≠ 0 := pow_ne_zero _ hz0
  have hxM : ord x (z ^ (N + 1)) ≤ -(N : ℤ) - 1 := by rw [ord_pow]; push_cast; nlinarith
  have h1 := ord_add_eq_of_lt x (g := (1 : K)) hzM one_ne_zero (by rw [ord_one]; omega)
  refine ⟨z ^ (N + 1) / (z ^ (N + 1) + 1), Or.inr ?_, fun y hy => Or.inr ?_⟩
  · rw [div_sub_one h1.1, show z ^ (N + 1) - (z ^ (N + 1) + 1) = -1 by ring, div_eq_mul_inv,
      ord_mul _ (neg_ne_zero.2 one_ne_zero) (inv_ne_zero h1.1), ord_neg, ord_one, ord_inv, h1.2]
    omega
  · have hyM : (N : ℤ) + 1 ≤ ord y (z ^ (N + 1)) := by
      rw [ord_pow]; push_cast; nlinarith [hzs y hy]
    rw [div_eq_mul_inv, ord_mul _ hzM (inv_ne_zero h1.1), ord_inv, add_comm (z ^ (N + 1)) 1,
      (ord_add_eq_of_lt y one_ne_zero hzM (by rw [ord_one]; omega)).2, ord_one]
    omega

/-- A product with a factor of large order lies in the ring. -/
theorem mul_mem_ring_of_le (x : Place k K) {a b : K} {N : ℤ} (hN : -ord x a ≤ N)
    (hb : b = 0 ∨ N ≤ ord x b) : a * b ∈ x.ring := by
  rcases eq_or_ne (a * b) 0 with h | h
  · exact h ▸ zero_mem _
  · obtain ⟨ha, hb0⟩ := mul_ne_zero_iff.1 h
    refine mem_ring_of_ord_nonneg x ?_
    rw [ord_mul x ha hb0]
    have := hb.resolve_left hb0
    omega

/-- **Weak approximation.** -/
theorem exists_forall_sub_mem (s : Finset (Place k K)) (a : Place k K → K) :
    ∃ f : K, ∀ x ∈ s, f - a x ∈ x.ring := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ s, ∀ y ∈ s, -ord y (a x) ≤ (N : ℤ) :=
    ⟨∑ x ∈ s, ∑ y ∈ s, (ord y (a x)).natAbs, fun x hx y hy => by
      have h1 := Finset.single_le_sum (f := fun y => (ord y (a x)).natAbs)
        (fun _ _ => Nat.zero_le _) hy
      have h2 := Finset.single_le_sum (f := fun x => ∑ y ∈ s, (ord y (a x)).natAbs)
        (fun _ _ => Nat.zero_le _) hx
      omega⟩
  choose e he he' using fun x => exists_near_one x (s.erase x) (Finset.notMem_erase x s) N
  refine ⟨∑ x ∈ s, a x * e x, fun y hy => ?_⟩
  rw [← Finset.add_sum_erase s _ hy, add_sub_right_comm, ← mul_sub_one]
  refine add_mem (mul_mem_ring_of_le y (hN y hy y hy) (he y)) (sum_mem fun x hx => ?_)
  obtain ⟨hxy, hxs⟩ := Finset.mem_erase.1 hx
  exact mul_mem_ring_of_le y (hN x hxs y hy) (he' x y (Finset.mem_erase.2 ⟨hxy.symm, hy⟩))

/-- An element transcendental over `k` has a pole. -/
theorem exists_notMem_ring [IsCurveField k K] {t : K} (ht : Transcendental k t) :
    ∃ x : Place k K, t ∉ x.ring := by
  have := finiteDimensional_adjoin (k := k) ht
  let e : RatFunc k ≃ₐ[k] k⟮t⟯ := RatFunc.algEquivOfTranscendental t ht
  let _ : Algebra (RatFunc k) k⟮t⟯ := e.toRingHom.toAlgebra
  let _ : Algebra (RatFunc k) K := ((algebraMap k⟮t⟯ K).comp e.toRingHom).toAlgebra
  have : IsScalarTower (RatFunc k) k⟮t⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k K c = algebraMap k⟮t⟯ K (e (algebraMap k (RatFunc k) c))
    rw [e.commutes]
    rfl
  have : Module.Finite (RatFunc k) k⟮t⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) k⟮t⟯) e.surjective
  have : Module.Finite (RatFunc k) K := Module.Finite.trans k⟮t⟯ K
  obtain ⟨Q, hQ⟩ := (placeInfty k).exists_comap_eq (K := K)
  refine ⟨Q, fun h => X_notMem_ring_placeInfty (k := k) ?_⟩
  rw [← hQ, ValuationSubring.mem_comap]
  have : algebraMap (RatFunc k) K RatFunc.X = t := by
    change ((e RatFunc.X : k⟮t⟯) : K) = t
    simp [e]
  rwa [this]

/-- **An element regular at every place is constant.** -/
theorem exists_eq_algebraMap_of_forall_mem [IsAlgClosed k] [IsCurveField k K] {f : K}
    (h : ∀ x : Place k K, f ∈ x.ring) : ∃ c : k, f = algebraMap k K c := by
  by_contra! hne
  obtain ⟨x, hx⟩ := exists_notMem_ring (transcendental_of_forall_ne hne)
  exact hx (h x)
where
  transcendental_of_forall_ne {f : K} (hne : ∀ c : k, f ≠ algebraMap k K c) :
      Transcendental k f := fun halg => by
    have : Algebra.IsAlgebraic k k⟮f⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have hbot : k⟮f⟯ = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (hbot ▸ mem_adjoin_simple_self k f)
    exact hne c hc.symm

/-- A polynomial value lies in the ring where the element does. -/
theorem aeval_mem_ring (x : Place k K) {t : K} (ht : t ∈ x.ring) (p : k[X]) :
    aeval t p ∈ x.ring := by
  rw [show t = algebraMap x.ring K ⟨t, ht⟩ from rfl, aeval_algebraMap_apply]
  exact (aeval (⟨t, ht⟩ : x.ring) p).2

/-- A nonzero polynomial value of a transcendental element at a pole has order degree times it. -/
theorem ord_aeval_of_ord_neg (x : Place k K) {t : K} (ht : ord x t < 0) {p : k[X]} (hp : p ≠ 0) :
    aeval t p ≠ 0 ∧ ord x (aeval t p) = p.natDegree * ord x t := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  induction p using Polynomial.recOnHorner with
  | M0 => exact absurd rfl hp
  | MC p c hc0 hc ih =>
    by_cases hp' : p = 0
    · simp [hp', hc]
    obtain ⟨h0, h1⟩ := ih hp'
    have hdeg : 0 < p.natDegree := by
      by_contra h
      exact hp' (by rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0), hc0, C_0])
    have hneg : ord x (aeval t p) < 0 := by
      rw [h1]; exact mul_neg_of_pos_of_neg (by exact_mod_cast hdeg) ht
    obtain ⟨h2, h3⟩ := ord_add_eq_of_lt x (g := algebraMap k K c) h0
      ((_root_.map_ne_zero _).2 hc) (by rwa [ord_algebraMap])
    rw [map_add, aeval_C]
    refine ⟨h2, ?_⟩
    rw [h3, h1, natDegree_add_C]
  | MX p hp' ih =>
    obtain ⟨h0, h1⟩ := ih hp'
    rw [map_mul, aeval_X, natDegree_mul_X hp']
    refine ⟨mul_ne_zero h0 ht0, ?_⟩
    rw [ord_mul _ h0 ht0, h1]
    push_cast
    ring

/-- The polynomial values of a transcendental element with no value zero at a place are units. -/
theorem ord_aeval_eq_zero (x : Place k K) {t : K} {a : k} (ht : 0 < ord x (t - algebraMap k K a))
    {p : k[X]} (hp : p.eval a ≠ 0) : aeval t p ≠ 0 ∧ ord x (aeval t p) = 0 := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  have hu : t - algebraMap k K a ≠ 0 := fun h => by simp [h] at ht
  have htx : t ∈ x.ring := by
    rw [show t = (t - algebraMap k K a) + algebraMap k K a by ring]
    exact add_mem (mem_ring_of_ord_nonneg x ht.le) (x.algebraMap_mem a)
  have he : aeval t p = algebraMap k K (p.eval a) + (t - algebraMap k K a) * aeval t q := by
    have h := congrArg (aeval t) hq
    simp only [map_sub, map_mul, aeval_X, aeval_C] at h
    rw [← h]; ring
  have hc : algebraMap k K (p.eval a) ≠ 0 := (_root_.map_ne_zero _).2 hp
  rw [he]
  rcases eq_or_ne (aeval t q) 0 with hq0 | hq0
  · simp [hq0, hc]
  have hpos : 0 < ord x ((t - algebraMap k K a) * aeval t q) := by
    rw [ord_mul x hu hq0]
    have := (mem_ring_iff x hq0).1 (aeval_mem_ring x htx q)
    omega
  obtain ⟨h1, h2⟩ := ord_add_eq_of_lt x hc (mul_ne_zero hu hq0) (by rwa [ord_algebraMap])
  exact ⟨h1, by rw [h2, ord_algebraMap]⟩

/-- **A transcendental element has finitely many zeros**, at most the degree of `K` over it. -/
theorem finite_setOf_ord_pos [IsCurveField k K] {t : K} (ht : Transcendental k t) :
    {x : Place k K | 0 < ord x t}.Finite := by
  classical
  have := finiteDimensional_adjoin (k := k) ht
  by_contra hinf
  obtain ⟨s, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
    (Module.finrank k⟮t⟯ K + 1)
  have hs : ∀ x ∈ s, 0 < ord x t := fun x hx => hsub hx
  choose e he he' using fun x : Place k K =>
    exists_near_one x (s.erase x) (Finset.notMem_erase x s) 1
  have hli : LinearIndependent k⟮t⟯ fun x : s => e x := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    choose p q hpq using fun x : s => (IntermediateField.mem_adjoin_simple_iff k _).1 (c x).2
    -- clear the denominators
    let T : s → k[X] := fun x => if aeval t (q x) = 0 then 1 else q x
    have hT : ∀ x, aeval t (T x) ≠ 0 := fun x => by
      simp only [T]; split <;> simp_all
    let P : s → k[X] := fun x =>
      if aeval t (q x) = 0 then 0 else p x * ∏ y ∈ Finset.univ.erase x, T y
    have hP : ∀ x, aeval t (P x) = (c x : K) * aeval t (∏ y, T y) := fun x => by
      rw [hpq x, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
      by_cases h : aeval t (q x) = 0
      · simp [P, h]
      · simp only [P, T, if_neg h, map_mul]
        field_simp
    have hQ : aeval t (∏ y, T y) ≠ 0 := by
      rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun x _ => hT x
    have hsum : ∑ x : s, aeval t (P x) * e x = 0 := by
      have hc' : ∑ x : s, (c x : K) * e x = 0 := by simpa [Algebra.smul_def] using hc
      calc ∑ x : s, aeval t (P x) * e x = aeval t (∏ y, T y) * ∑ x : s, (c x : K) * e x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by rw [hP]; ring
        _ = 0 := by rw [hc', mul_zero]
    suffices hall : ∀ n, ∀ p : s → k[X], (∀ x, (p x).natDegree < n) →
        ∑ x : s, aeval t (p x) * e x = 0 → ∀ x, p x = 0 by
      intro x
      refine Subtype.ext ((mul_eq_zero.1 ((hP x).symm.trans ?_)).resolve_right hQ)
      rw [hall (∑ y, (P y).natDegree + 1) P (fun y => Nat.lt_succ_of_le
        (Finset.single_le_sum (f := fun y => (P y).natDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ y))) hsum x, map_zero]
    intro n
    induction n with
    | zero => intro p hlt _ x; exact absurd (hlt x) (by omega)
    | succ n ih =>
      intro p hlt hsum
      -- at the zeros of `t` the constant terms are the values
      have hp0 : ∀ y : s, (p y).eval 0 = 0 := fun y => by
        by_contra hy
        have hy' : 0 < ord (y : Place k K) (t - algebraMap k K 0) := by simpa using hs y y.2
        obtain ⟨hne, hord⟩ := ord_aeval_eq_zero _ hy' hy
        have htY : t ∈ (y : Place k K).ring := mem_ring_of_ord_nonneg _ (hs y y.2).le
        have hmem : ∀ x : s, x ≠ y → aeval t (p x) * e x = 0 ∨
            1 ≤ ord (y : Place k K) (aeval t (p x) * e x) := fun x hx => by
          rcases eq_or_ne (aeval t (p x)) 0 with h | h
          · simp [h]
          rcases eq_or_ne (e x) 0 with h' | h'
          · simp [h']
          refine Or.inr ?_
          rw [ord_mul _ h h']
          have h1 := (he' x y (Finset.mem_erase.2
            ⟨fun h => hx (Subtype.ext h.symm), y.2⟩)).resolve_left h'
          have h2 := (mem_ring_iff _ h).1 (aeval_mem_ring (y : Place k K) htY (p x))
          push_cast at h1
          omega
        have he1 : e y ≠ 0 ∧ ord (y : Place k K) (e y) = 0 := by
          rcases he y with h | h
          · rw [sub_eq_zero.1 h]; simp
          · push_cast at h
            rcases eq_or_ne (e y - 1) 0 with h' | h'
            · rw [sub_eq_zero.1 h']; simp
            have := ord_add_eq_of_lt (y : Place k K) one_ne_zero h' (by rw [ord_one]; omega)
            rw [add_sub_cancel, ord_one] at this
            exact this
        have hrest : ∀ T : Finset s, y ∉ T →
            (∑ x ∈ T, aeval t (p x) * e x) = 0 ∨
              1 ≤ ord (y : Place k K) (∑ x ∈ T, aeval t (p x) * e x) := fun T => by
          induction T using Finset.induction_on with
          | empty => simp
          | insert a T ha iT =>
            intro hyT
            obtain ⟨hya, hyT⟩ := not_or.1 (Finset.mem_insert.not.1 hyT)
            rw [Finset.sum_insert ha]
            rcases hmem a (Ne.symm hya) with h1 | h1
            · rw [h1, zero_add]; exact iT hyT
            rcases iT hyT with h2 | h2
            · rw [h2, add_zero]; exact Or.inr h1
            by_cases h3 : aeval t (p a) * e a + ∑ x ∈ T, aeval t (p x) * e x = 0
            · exact Or.inl h3
            · exact Or.inr (by have := le_ord_add (y : Place k K) h3; omega)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at hsum
        have hfirst : ord (y : Place k K) (aeval t (p y) * e y) = 0 := by
          rw [ord_mul _ hne he1.1, hord, he1.2, add_zero]
        rcases hrest _ (Finset.notMem_erase y _) with h | h
        · rw [h, add_zero] at hsum
          exact mul_ne_zero hne he1.1 hsum
        · rcases eq_or_ne (∑ x ∈ (Finset.univ : Finset s).erase y, aeval t (p x) * e x) 0 with
            h' | h'
          · rw [h', add_zero] at hsum
            exact mul_ne_zero hne he1.1 hsum
          · exact (ord_add_eq_of_lt (y : Place k K) (mul_ne_zero hne he1.1) h'
              (by rw [hfirst]; omega)).1 hsum
      choose q hq using fun y => X_dvd_iff.2 (coeff_zero_eq_eval_zero (p y) ▸ hp0 y)
      have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
      have hsum' : ∑ x : s, aeval t (q x) * e x = 0 := by
        refine (mul_eq_zero.1 (?_ : t * _ = 0)).resolve_left ht0
        rw [Finset.mul_sum, ← hsum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hq x, map_mul, aeval_X, mul_assoc]
      by_cases hn : n = 0
      · intro x
        have h := hlt x
        rw [eq_C_of_natDegree_eq_zero (by omega : (p x).natDegree = 0),
          coeff_zero_eq_eval_zero, hp0, C_0]
      intro x
      rw [hq x, ih q (fun y => ?_) hsum' x, mul_zero]
      rcases eq_or_ne (q y) 0 with h | h
      · rw [h, natDegree_zero]; omega
      · have := hlt y
        rw [hq y, natDegree_X_mul h] at this
        omega
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hcard] at this
  omega

/-- **An element has finitely many poles.** -/
theorem finite_setOf_notMem [IsAlgClosed k] [IsCurveField k K] (f : K) :
    {x : Place k K | f ∉ x.ring}.Finite := by
  by_cases h : ∃ c : k, f = algebraMap k K c
  · obtain ⟨c, rfl⟩ := h
    exact Set.finite_empty.subset fun x hx => hx (x.algebraMap_mem c)
  push Not at h
  have ht := exists_eq_algebraMap_of_forall_mem.transcendental_of_forall_ne h
  refine (finite_setOf_ord_pos (k := k) (t := f⁻¹) fun halg => ht ?_).subset fun x hx => ?_
  · simpa using halg.inv
  · simp only [Set.mem_ofPred_eq, ord_inv]
    have := ord_neg_of_notMem x hx
    omega

/-- Only finitely many places see a nonzero order of a given element. -/
theorem finite_setOf_ord_ne_zero [IsAlgClosed k] [IsCurveField k K] (f : K) :
    {x : Place k K | ord x f ≠ 0}.Finite := by
  refine ((finite_setOf_notMem f).union (finite_setOf_notMem f⁻¹)).subset fun x hx => ?_
  rcases lt_or_gt_of_ne hx with h | h
  · exact Or.inl (notMem_ring_of_ord_neg x h)
  · exact Or.inr (notMem_ring_of_ord_neg x (by rw [ord_inv]; omega))

/-- The value of a regular element. -/
theorem exists_sub_algebraMap_ord_pos [IsAlgClosed k] [IsCurveField k K] (x : Place k K) {f : K}
    (hf : f ∈ x.ring) : ∃ a : k, f = algebraMap k K a ∨ 0 < ord x (f - algebraMap k K a) := by
  obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem_maximalIdeal x ⟨f, hf⟩
  refine ⟨a, or_iff_not_imp_left.2 fun hne => ?_⟩
  have hne' : f - algebraMap k K a ≠ 0 := sub_ne_zero.2 hne
  have hmem : f - algebraMap k K a ∈ x.ring := sub_mem hf (x.algebraMap_mem a)
  by_contra hle
  have hinv : (f - algebraMap k K a)⁻¹ ∈ x.ring :=
    mem_ring_of_ord_nonneg x (by rw [ord_inv]; omega)
  exact ha (IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hne')))

/-- The polynomial that kills a finite number of poles at places where `t` is finite. -/
theorem exists_aeval_mul_mem [IsAlgClosed k] [IsCurveField k K] {t : K} (ht : Transcendental k t)
    (s : Finset (Place k K)) (hs : ∀ x ∈ s, t ∈ x.ring) (f : K) (N : ℕ) :
    ∃ p : k[X], p ≠ 0 ∧ (∀ a, p.eval a = 0 → ∃ x ∈ s, 0 < ord x (t - algebraMap k K a)) ∧
      ∀ x ∈ s, aeval t p * f ∈ x.ring ∧ (f ≠ 0 → (N : ℤ) ≤ ord x (aeval t p * f)) := by
  classical
  have hne : ∀ a : k, t - algebraMap k K a ≠ 0 := fun a h => by
    rw [sub_eq_zero] at h
    exact ht (h ▸ isAlgebraic_algebraMap a)
  choose a ha using fun x : s => exists_sub_algebraMap_ord_pos x.1 (hs x x.2)
  have ha' : ∀ x : s, 0 < ord (x : Place k K) (t - algebraMap k K (a x)) := fun x =>
    (ha x).resolve_left (sub_ne_zero.1 (hne (a x)))
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x : s, (ord (x : Place k K) f).natAbs + N ≤ M :=
    ⟨(∑ x : s, (ord (x : Place k K) f).natAbs) + N, fun x => Nat.add_le_add_right
      (Finset.single_le_sum (f := fun x : s => (ord (x : Place k K) f).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)) N⟩
  refine ⟨∏ x : s, (X - C (a x)) ^ M, Finset.prod_ne_zero_iff.2 fun x _ =>
    pow_ne_zero _ (X_sub_C_ne_zero _), fun b hb => ?_, fun y hy => ?_⟩
  · rw [eval_prod, Finset.prod_eq_zero_iff] at hb
    obtain ⟨x, -, hx⟩ := hb
    rw [eval_pow, eval_sub, eval_X, eval_C] at hx
    have hb' : b = a x := sub_eq_zero.1 (pow_eq_zero_iff'.1 hx).1
    exact ⟨x, x.2, hb' ▸ ha' x⟩
  have hprod : ∀ T : Finset s, (∏ x ∈ T, (t - algebraMap k K (a x)) ^ M) ≠ 0 ∧
      ((⟨y, hy⟩ : s) ∈ T → (M : ℤ) ≤ ord y (∏ x ∈ T, (t - algebraMap k K (a x)) ^ M)) ∧
      0 ≤ ord y (∏ x ∈ T, (t - algebraMap k K (a x)) ^ M) := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert c T hc ih =>
      rw [Finset.prod_insert hc]
      refine ⟨mul_ne_zero (pow_ne_zero _ (hne _)) ih.1, fun hmem => ?_, ?_⟩
      all_goals rw [ord_mul _ (pow_ne_zero _ (hne _)) ih.1, ord_pow]
      · have h0 : 0 ≤ ord y (t - algebraMap k K (a c)) :=
          (mem_ring_iff _ (hne _)).1 (sub_mem (hs y hy) (y.algebraMap_mem _))
        rcases Finset.mem_insert.1 hmem with h | h
        · have h1 : 0 < ord y (t - algebraMap k K (a c)) := by
            simpa [← h] using ha' c
          have h2 : (M : ℤ) ≤ M * ord y (t - algebraMap k K (a c)) :=
            le_mul_of_one_le_right (by positivity) h1
          have := ih.2.2
          omega
        · have h2 : 0 ≤ (M : ℤ) * ord y (t - algebraMap k K (a c)) := mul_nonneg (by positivity) h0
          have := ih.2.1 h
          omega
      · have h0 : 0 ≤ ord y (t - algebraMap k K (a c)) :=
          (mem_ring_iff _ (hne _)).1 (sub_mem (hs y hy) (y.algebraMap_mem _))
        have h2 : 0 ≤ (M : ℤ) * ord y (t - algebraMap k K (a c)) := mul_nonneg (by positivity) h0
        have := ih.2.2
        omega
  obtain ⟨hp0, hpM, -⟩ := hprod Finset.univ
  have hkey : f ≠ 0 → (N : ℤ) ≤ ord y ((∏ x : s, (t - algebraMap k K (a x)) ^ M) * f) := fun hf => by
    rw [ord_mul _ hp0 hf]
    have := hpM (Finset.mem_univ _)
    have : (ord y f).natAbs + N ≤ M := hM ⟨y, hy⟩
    omega
  simp only [map_prod, map_pow, map_sub, aeval_X, aeval_C]
  refine ⟨?_, hkey⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact mem_ring_of_ord_nonneg y (by have := hkey hf; omega)

/-- **Strong approximation away from the poles of `t`.** -/
theorem exists_strong_approximation [IsAlgClosed k] [IsCurveField k K] {t : K}
    (ht : Transcendental k t) (s : Finset (Place k K)) (hs : ∀ x ∈ s, t ∈ x.ring)
    (a : Place k K → K) :
    ∃ f : K, (∀ x ∈ s, f - a x ∈ x.ring) ∧
      ∀ x : Place k K, t ∈ x.ring → x ∉ s → f ∈ x.ring := by
  classical
  -- places over a value are finite in number
  choose v hv using fun x : s => exists_sub_algebraMap_ord_pos x.1 (hs x x.2)
  let T : Finset (Place k K) :=
    (s.attach.biUnion fun x => (finite_setOf_ord_pos (k := k) (t := t - algebraMap k K (v x))
      (fun h => ht (by simpa using h.add (isAlgebraic_algebraMap (v x))))).toFinset)
  obtain ⟨f₁, hf₁⟩ := exists_forall_sub_mem (s ∪ T) fun x => if x ∈ s then a x else 0
  let P : Finset (Place k K) :=
    (((finite_setOf_notMem f₁).inter_of_left {x | t ∈ x.ring ∧ x ∉ s}).toFinset)
  obtain ⟨p, hp0, hproot, hpmem⟩ := exists_aeval_mul_mem ht P
    (fun x hx => ((Set.Finite.mem_toFinset _).1 hx).2.1) f₁ 0
  -- a multiple of `p` which is one to high order at the values over `s`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ s, (ord x f₁).natAbs < M :=
    ⟨(∑ x ∈ s, (ord x f₁).natAbs) + 1, fun x hx => Nat.lt_succ_of_le
      (Finset.single_le_sum (f := fun x => (ord x f₁).natAbs) (fun _ _ => Nat.zero_le _) hx)⟩
  have hcop : IsCoprime p (∏ x : s, (X - C (v x)) ^ M) := by
    refine IsCoprime.prod_right fun x _ => IsCoprime.pow_right ?_
    refine IsCoprime.symm ((Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C _)).2
      fun hdvd => ?_)
    obtain ⟨y, hy, hy0⟩ := hproot _ (dvd_iff_isRoot.1 hdvd)
    obtain ⟨hy1, -, hys⟩ := (Set.Finite.mem_toFinset _).1 hy
    have hyT : y ∈ T := Finset.mem_biUnion.2
      ⟨x, Finset.mem_attach _ _, (Set.Finite.mem_toFinset _).2 hy0⟩
    have := hf₁ y (Finset.mem_union_right _ hyT)
    rw [if_neg hys, sub_zero] at this
    exact hy1 this
  obtain ⟨u, w, huw⟩ := hcop
  refine ⟨aeval t (u * p) * f₁, fun x hx => ?_, fun x htx hx => ?_⟩
  · have h1 : aeval t (u * p) * f₁ - a x =
        (f₁ - a x) - aeval t (w * ∏ x : s, (X - C (v x)) ^ M) * f₁ := by
      have h := congrArg (aeval t) huw
      rw [map_add, map_one] at h
      rw [eq_sub_of_add_eq h]
      ring
    rw [h1]
    refine sub_mem (by simpa [hx] using hf₁ x (Finset.mem_union_left _ hx)) ?_
    rw [map_mul, mul_assoc]
    refine mul_mem (aeval_mem_ring x (hs x hx) w) ?_
    rw [mul_comm]
    refine mul_mem_ring_of_le x (N := (M : ℤ)) ?_ ?_
    · have := hM x hx
      omega
    · rw [map_prod, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ (⟨x, hx⟩ : s))]
      have hne : t - algebraMap k K (v ⟨x, hx⟩) ≠ 0 := fun h =>
        ht (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap _)
      have hpos := (hv ⟨x, hx⟩).resolve_left (sub_ne_zero.1 hne)
      set R := ∏ i ∈ Finset.univ \ {(⟨x, hx⟩ : s)}, aeval t ((X - C (v i)) ^ M)
      have hR : R ∈ x.ring := prod_mem fun i _ => aeval_mem_ring x (hs x hx) _
      simp only [map_pow, map_sub, aeval_X, aeval_C]
      rcases eq_or_ne R 0 with h | h
      · simp [h]
      refine Or.inr ?_
      rw [ord_mul _ (pow_ne_zero _ hne) h, ord_pow]
      have := (mem_ring_iff x h).1 hR
      have h2 : (M : ℤ) ≤ M * ord x (t - algebraMap k K (v ⟨x, hx⟩)) :=
        le_mul_of_one_le_right (by positivity) hpos
      omega
  · rw [map_mul, mul_assoc]
    refine mul_mem (aeval_mem_ring x htx u) ?_
    by_cases hf : f₁ ∈ x.ring
    · exact mul_mem (aeval_mem_ring x htx p) hf
    · exact (hpmem x ((Set.Finite.mem_toFinset _).2 ⟨hf, htx, hx⟩)).1

end CurveField
