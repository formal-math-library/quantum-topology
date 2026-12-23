import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DrinfeldCurve
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The number of twisted points of the Drinfeld curve

Let `g` be a matrix of determinant one over the field with `q` elements and `c` an element of norm
one. The number of points `v` of the curve `x y ^ q - y x ^ q = 1` with `c g v ^ (q ^ (2 n)) = v` is
`q ^ (2 n) + 1` less the number of fixed points of `g` on the projective line over the field with
`q` elements, up to a multiple of `(-q) ^ n`. The multiple is given by the eigenspaces of `g` over
the field with `q ^ 2` elements.

## Main results

* `ComplementaryLemmas.DrinfeldCurve.card_twistedPoints`: the number of these points.
-/

noncomputable section

open ComplementaryLemmas.HermitianCount

namespace ComplementaryLemmas.DrinfeldCurve

/-- The sum of a function over a covering with `N` sheets. -/
theorem sum_comp_of_card_fiber {X Y : Type*} [Fintype X] [Fintype Y] (φ : X → Y) {N : ℕ}
    (h : ∀ y, Nat.card {x // φ x = y} = N) (f : Y → ℤ) : ∑ x, f (φ x) = N * ∑ y, f y := by
  classical
  rw [← Fintype.sum_equiv (Equiv.sigmaFiberEquiv φ) (fun x ↦ f (φ x.2.1)) _ fun x ↦ rfl,
    Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h1 : ∀ x : {x // φ x = y}, f (φ x.1) = f y := fun x ↦ congrArg f x.2
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, h, nsmul_eq_mul]

variable {k : Type*} [Field k] {σ : k →+* k}

variable (σ) in
/-- The elements that the `N`-th power of `σ` fixes. -/
abbrev fixedPow (N : ℕ) : Subfield k := (σ ^ N).eqLocusField (RingHom.id k)

theorem mem_fixedPow {N : ℕ} {x : k} : x ∈ fixedPow σ N ↔ σ^[N] x = x := by
  show (σ ^ N) x = x ↔ _
  rw [RingHom.coe_pow]

variable [IsAlgClosed k] {q : ℕ} (hσ : ∀ x, σ x = x ^ q) (hq : 1 < q) (hk : (q : k) = 0)

include hσ hq hk

theorem card_fixedPow {N : ℕ} (hN : N ≠ 0) : Nat.card (fixedPow σ N) = q ^ N := by
  rw [← card_mul_iterate_eq hσ hq hk hN one_ne_zero]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [one_mul]; exact mem_fixedPow)

/-- The number of zeros of a function with values in a finite field, by the traces of its
multiples. -/
theorem sum_balance {V : Type*} [Fintype V] {N : ℕ} (hN : N ≠ 0) [Fintype (fixedPow σ N)]
    {Φ : V → k} (hΦ : ∀ v, σ^[N] (Φ v) = Φ v) :
    ∑ m : fixedPow σ N, balance (fun v ↦ conjSum σ N (m * Φ v)) =
      q ^ N * Nat.card {v // Φ v = 0} := by
  classical
  have h1 : balance (fun p : fixedPow σ N × V ↦ conjSum σ N (p.1 * Φ p.2)) =
      balance (fun p : V × fixedPow σ N ↦ conjSum σ N (p.2 * Φ p.1)) :=
    balance_comp (Equiv.prodComm _ _) (fun p : V × fixedPow σ N ↦ conjSum σ N (p.2 * Φ p.1))
  rw [← balance_prod fun (m : fixedPow σ N) v ↦ conjSum σ N (m * Φ v), h1,
    balance_prod fun v (m : fixedPow σ N) ↦ conjSum σ N (m * Φ v)]
  have h2 : ∀ v, balance (fun m : fixedPow σ N ↦ conjSum σ N (m * Φ v)) =
      if Φ v = 0 then (q : ℤ) ^ N else 0 := fun v ↦ by
    split_ifs with h
    · have h0 : conjSum σ N 0 = 0 := by simp [conjSum]
      simp only [h, mul_zero, h0]
      rw [balance_zero, card_fixedPow hσ hq hk hN, Nat.cast_pow]
    · obtain ⟨e, he, heT⟩ := exists_conjSum_ne_zero hσ hq hk hN
      have ht : σ (conjSum σ N e)⁻¹ = (conjSum σ N e)⁻¹ := by rw [map_inv₀, map_conjSum he]
      have h3 := balance_add (X := fixedPow σ N) (fun m ↦ conjSum σ N (m * Φ v))
        (fun x y ↦ by rw [Subfield.coe_add, add_mul, conjSum_add])
        (x₀ := ⟨(conjSum σ N e)⁻¹ * e, mem_fixedPow.2 (by
          rw [iterate_map_mul, he, Function.iterate_fixed ht])⟩ / ⟨Φ v, mem_fixedPow.2 (hΦ v)⟩) ?_ 0
      · simpa only [zero_add] using h3
      · show conjSum σ N ((conjSum σ N e)⁻¹ * e / Φ v * Φ v) = 1
        rw [div_mul_cancel₀ _ h, conjSum_mul ht, inv_mul_cancel₀ heT]
  rw [Finset.sum_congr rfl fun v _ ↦ h2 v, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

omit [IsAlgClosed k] hσ hq hk in
/-- The multiplication by `b` changes the twist by `b / b ^ (q ^ (2 n))`. -/
theorem smul_mem_twistedSpace_iff {g : Matrix.SpecialLinearGroup (Fin 2) k} {n : ℕ} {b c d : k}
    (hb : b ≠ 0) {v : k × k × k} :
    b • v ∈ twistedSpace σ g n (c * (b / σ^[2 * n] b)) (d * (b / σ^[2 * n] b)) ↔
      v ∈ twistedSpace σ g n c d := by
  have hb' : σ^[2 * n] b ≠ 0 := by
    rw [← RingHom.coe_pow]
    exact (map_ne_zero _).2 hb
  have key : ∀ {a x y : k}, a * (b / σ^[2 * n] b) * (σ^[2 * n] b * x) = b * y ↔ a * x = y :=
    fun {a x y} ↦ by
      rw [← mul_right_inj' hb (b := a * x)]
      refine Eq.congr ?_ rfl
      field_simp
  have e : ∀ x y z w : k, x * σ^[2 * n] (b * z) + y * σ^[2 * n] (b * w) =
      σ^[2 * n] b * (x * σ^[2 * n] z + y * σ^[2 * n] w) := fun x y z w ↦ by
    rw [iterate_map_mul, iterate_map_mul]
    ring
  refine and_congr ?_ (and_congr ?_ ?_)
  · show c * (b / σ^[2 * n] b) * (g.1 0 0 * σ^[2 * n] (b * v.1) + g.1 0 1 * σ^[2 * n] (b * v.2.1)) =
      b * v.1 ↔ _
    rw [e, key]
  · show c * (b / σ^[2 * n] b) * (g.1 1 0 * σ^[2 * n] (b * v.1) + g.1 1 1 * σ^[2 * n] (b * v.2.1)) =
      b * v.2.1 ↔ _
    rw [e, key]
  · show d * (b / σ^[2 * n] b) * σ^[2 * n] (b * v.2.2) = b * v.2.2 ↔ _
    rw [iterate_map_mul, key]

omit hq in
/-- The number of elements with a given norm to the field with `q` elements. -/
theorem card_norm_eq {m : k} (hm : m ≠ 0) : Nat.card {b : k // b * σ b = m} = q + 1 := by
  have : NeZero ((q + 1 : ℕ) : k) :=
    ⟨by rw [Nat.cast_add, hk, zero_add, Nat.cast_one]; exact one_ne_zero⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq m (Nat.succ_pos q)
  have hb0 : b ≠ 0 := fun h ↦ hm (by rw [← hb, h, zero_pow (Nat.succ_ne_zero q)])
  have hN : ∀ x, x * σ x = x ^ (q + 1) := fun x ↦ by rw [hσ, pow_succ, mul_comm]
  rw [← HasEnoughRootsOfUnity.natCard_rootsOfUnity k (q + 1)]
  exact (Nat.card_congr
    { toFun s := ⟨b * (s.1 : k), by
        have h := congrArg Units.val ((mem_rootsOfUnity _ _).1 s.2)
        rw [Units.val_pow_eq_pow_val, Units.val_one] at h
        rw [hN, mul_pow, h, mul_one, hb]⟩
      invFun x := ⟨Units.mk0 (x.1 / b) (div_ne_zero (left_ne_zero_of_mul (x.2.trans_ne hm)) hb0), by
        refine (mem_rootsOfUnity _ _).2 (Units.ext ?_)
        have h := x.2
        rw [hN] at h
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, h, hb, div_self hm, Units.val_one]⟩
      left_inv s := Subtype.ext (Units.ext (mul_div_cancel_left₀ _ hb0))
      right_inv x := Subtype.ext (mul_div_cancel₀ _ hb0) }).symm

/-- The number of solutions other than zero of `c x ^ (q ^ N) = x`. -/
theorem card_mul_iterate_ne_zero {N : ℕ} (hN : N ≠ 0) {c : k} (hc : c ≠ 0) :
    Nat.card {x : k // c * σ^[N] x = x ∧ x ≠ 0} = q ^ N - 1 := by
  have h1 := card_mul_iterate_eq hσ hq hk hN hc
  have h2 : Finite {x : k | c * σ^[N] x = x} := (card_mul_iterate_le hσ hq hk hN c).1
  have h3 : Nat.card {x : k // c * σ^[N] x = x} = Nat.card {x : k // c * σ^[N] x = x ∧ x ≠ 0} + 1 :=
    (Set.ncard_sdiff_singleton_add_one (s := {x : k | c * σ^[N] x = x})
      (by rw [Set.mem_ofPred_eq, iterate_map_zero, mul_zero]) (Set.toFinite _)).symm
  omega

variable {g : Matrix.SpecialLinearGroup (Fin 2) k} {n : ℕ} (hn : n ≠ 0)
  (hg : ∀ i j, σ (g.1 i j) = g.1 i j) {c : k} (hc : c * σ c = 1)

include hn hg hc

open scoped Classical in
/-- The sum of the balances of the multiples of the Hermitian form. -/
theorem sum_balance_twistedSpace [Fintype (fixedPow σ (2 * n))]
    [Fintype {κ : k // κ * σ κ = 1}] :
    (q + 1) * ∑ m : {m : fixedPow σ (2 * n) // m ≠ 0},
      balance (fun v : twistedSpace σ g n c 1 ↦ conjSum σ (2 * n) (m.1 * pairing σ v.1 v.1)) =
    ((q ^ (2 * n) - 1 : ℕ) : ℤ) * ∑ κ : {κ : k // κ * σ κ = 1}, (-q : ℤ) ^ (3 * n +
      (Module.finrank (fixedTwo σ) (eigenvectors σ g (c * κ)) +
        if (κ : k) = (-1) ^ n then 1 else 0)) := by
  have hn2 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  have hne : ∀ {b : k}, b ≠ 0 → σ^[2 * n] b ≠ 0 := fun {b} hb ↦ by
    rw [← RingHom.coe_pow]
    exact (map_ne_zero _).2 hb
  have hcomm : ∀ x, σ^[2 * n] (σ x) = σ (σ^[2 * n] x) := fun x ↦
    (Function.Commute.self_iterate σ (2 * n) x).symm
  let X := {b : k // b ≠ 0 ∧ σ^[2 * n] (b * σ b) = b * σ b}
  let κ (b : X) : {κ : k // κ * σ κ = 1} := ⟨b / σ^[2 * n] b, by
    have h := b.2.2
    rw [iterate_map_mul, hcomm] at h
    rw [map_div₀, div_mul_div_comm, h, div_self (mul_ne_zero b.2.1 ((map_ne_zero σ).2 b.2.1))]⟩
  let m (b : X) : {m : fixedPow σ (2 * n) // m ≠ 0} := ⟨⟨b * σ b, mem_fixedPow.2 b.2.2⟩, fun h ↦
    mul_ne_zero b.2.1 ((map_ne_zero σ).2 b.2.1) (congrArg Subtype.val h)⟩
  have hX : Finite X := by
    have : ∀ s : {κ : k // κ * σ κ = 1}, Finite {b : k // s.1 * σ^[2 * n] b = b} := fun s ↦
      (card_mul_iterate_le hσ hq hk hn2 s.1).1
    exact Finite.of_injective (β := Σ s : {κ : k // κ * σ κ = 1}, {b : k // s.1 * σ^[2 * n] b = b})
      (fun b ↦ ⟨κ b, b.1, div_mul_cancel₀ _ (hne b.2.1)⟩) fun a b hab ↦
        Subtype.ext (congrArg (fun p ↦ p.2.1) hab)
  let _ := Fintype.ofFinite X
  have h1 := sum_comp_of_card_fiber m (N := q + 1) (fun s ↦ by
    have hs : s.1.1 ≠ 0 := fun h ↦ s.2 (Subtype.ext h)
    rw [← card_norm_eq hσ hk hs]
    exact Nat.card_congr
      { toFun b := ⟨b.1.1, congrArg (fun s ↦ s.1.1) b.2⟩
        invFun b := ⟨⟨b.1, left_ne_zero_of_mul (b.2.trans_ne hs), by
          rw [b.2]
          exact mem_fixedPow.1 s.1.2⟩, Subtype.ext (Subtype.ext b.2)⟩
        left_inv b := rfl
        right_inv b := rfl }) fun m ↦
    balance fun v : twistedSpace σ g n c 1 ↦ conjSum σ (2 * n) (m.1 * pairing σ v.1 v.1)
  have h2 := sum_comp_of_card_fiber κ (N := q ^ (2 * n) - 1) (fun s ↦ by
    rw [← card_mul_iterate_ne_zero hσ hq hk hn2 (left_ne_zero_of_mul_eq_one s.2)]
    exact Nat.card_congr
      { toFun b := ⟨b.1.1, by
          have h := congrArg Subtype.val b.2
          rw [← h]
          exact ⟨div_mul_cancel₀ _ (hne b.1.2.1), b.1.2.1⟩⟩
        invFun b := ⟨⟨b.1, b.2.2, by
          have h : b.1 * σ b.1 = s.1 * σ^[2 * n] b.1 * σ (s.1 * σ^[2 * n] b.1) := by rw [b.2.1]
          rw [map_mul] at h
          rw [iterate_map_mul, hcomm]
          linear_combination -h - σ^[2 * n] b.1 * σ (σ^[2 * n] b.1) * s.2⟩,
            Subtype.ext ((div_eq_iff (hne b.2.2)).2 b.2.1.symm)⟩
        left_inv b := rfl
        right_inv b := rfl }) fun κ ↦ (-q : ℤ) ^ (3 * n +
      (Module.finrank (fixedTwo σ) (eigenvectors σ g (c * κ)) +
        if (κ : k) = (-1) ^ n then 1 else 0))
  rw [← h2]
  refine Eq.trans ?_ (h1.symm.trans (Finset.sum_congr rfl fun b _ ↦ ?_))
  · push_cast
    rfl
  · have hκ := (κ b).2
    have hcκ : c * (κ b).1 * σ (c * (κ b).1) = 1 := by
      rw [map_mul]
      linear_combination (κ b).1 * σ (κ b).1 * hc + hκ
    rw [← balance_twistedSpace hσ hq hk hn hg hcκ hκ]
    have hmem : ∀ v : k × k × k, b.1 • v ∈ twistedSpace σ g n (c * (κ b).1) (κ b).1 ↔
        v ∈ twistedSpace σ g n c 1 := fun v ↦ by
      have h := smul_mem_twistedSpace_iff (σ := σ) (g := g) (n := n) (c := c) (d := 1) b.2.1
        (v := v)
      rwa [one_mul] at h
    let e : twistedSpace σ g n c 1 ≃ twistedSpace σ g n (c * (κ b).1) (κ b).1 :=
      { toFun v := ⟨b.1 • v.1, (hmem _).2 v.2⟩
        invFun v := ⟨b.1⁻¹ • v.1, (hmem _).1 (by rw [smul_inv_smul₀ b.2.1]; exact v.2)⟩
        left_inv v := Subtype.ext (inv_smul_smul₀ b.2.1 _)
        right_inv v := Subtype.ext (smul_inv_smul₀ b.2.1 _) }
    rw [← balance_comp e]
    congr 1
    funext v
    show conjSum σ (2 * n) (b.1 * σ b.1 * pairing σ v.1 v.1) =
      conjSum σ (2 * n) (pairing σ (b.1 • v.1) (b.1 • v.1))
    rw [pairing_smul_left, pairing_smul_right, mul_assoc]

omit hg in
/-- The zeros of the Hermitian form, by the last coordinate. -/
theorem card_pairing_eq_zero : Nat.card {v : twistedSpace σ g n c 1 // pairing σ v.1 v.1 = 0} =
    Nat.card {v : k × k // (v.1, v.2, 0) ∈ twistedSpace σ g n c 1 ∧ v.1 * σ v.2 = v.2 * σ v.1} +
      (q ^ (2 * n) - 1) * Nat.card {v : k × k //
        (v.1, v.2, 0) ∈ twistedSpace σ g n c 1 ∧ v.1 * σ v.2 - v.2 * σ v.1 = 1} := by
  classical
  have hn2 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  have hV := card_twistedSpace (g := g) hσ hq hk hn (left_ne_zero_of_mul_eq_one hc) one_ne_zero
  have : Finite (twistedSpace σ g n c 1) :=
    Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ (by omega))
  rw [← card_mul_iterate_ne_zero hσ hq hk hn2 one_ne_zero, ← Nat.card_prod,
    Nat.card_congr (Equiv.sumCompl fun v : {v : twistedSpace σ g n c 1 // pairing σ v.1 v.1 = 0} ↦
      v.1.1.2.2 = 0).symm, Nat.card_sum]
  have h0 : ∀ v : k × k × k, v.2.2 = 0 → v = (v.1, v.2.1, 0) := fun v hv ↦
    Prod.ext rfl (Prod.ext rfl hv)
  congr 1
  · exact Nat.card_congr
      { toFun v := ⟨(v.1.1.1.1, v.1.1.1.2.1), by
          have h := v.1.1.2
          rw [h0 _ v.2] at h
          exact h, by
          have h := v.1.2
          rw [h0 _ v.2] at h
          simp only [pairing, map_zero, mul_zero, sub_zero] at h
          linear_combination h⟩
        invFun v := ⟨⟨⟨(v.1.1, v.1.2, 0), v.2.1⟩, by
          simp only [pairing, map_zero, mul_zero, sub_zero]
          linear_combination v.2.2⟩, rfl⟩
        left_inv v := Subtype.ext (Subtype.ext (Subtype.ext (h0 _ v.2).symm))
        right_inv v := rfl }
  · have hz : ∀ v : {v : twistedSpace σ g n c 1 // pairing σ v.1 v.1 = 0},
        σ^[2 * n] v.1.1.2.2 = v.1.1.2.2 := fun v ↦ (one_mul _).symm.trans v.1.2.2.2
    have hinv : ∀ {z : k}, σ^[2 * n] z = z → σ^[2 * n] z⁻¹ = z⁻¹ := fun {z} h ↦ by
      rw [← RingHom.coe_pow, map_inv₀, RingHom.coe_pow, h]
    exact Nat.card_congr
      { toFun v := (⟨v.1.1.1.2.2, (one_mul _).trans (hz v.1), v.2⟩,
          ⟨(v.1.1.1.2.2⁻¹ * v.1.1.1.1, v.1.1.1.2.2⁻¹ * v.1.1.1.2.1), by
            have h := smul_mem_twistedSpace (hinv (hz v.1)) v.1.1.2
            exact ⟨h.1, h.2.1, by simp⟩, by
            have h := v.1.2
            simp only [pairing] at h
            have h2 : v.1.1.1.2.2 ≠ 0 := v.2
            have h3 := (map_ne_zero σ).2 h2
            simp only [map_mul, map_inv₀]
            field_simp
            linear_combination h⟩)
        invFun p := ⟨⟨⟨(p.1.1 * p.2.1.1, p.1.1 * p.2.1.2, p.1.1 * 1), by
          have h : (p.2.1.1, p.2.1.2, (1 : k)) ∈ twistedSpace σ g n c 1 :=
            ⟨p.2.2.1.1, p.2.2.1.2.1, by simp⟩
          exact smul_mem_twistedSpace ((one_mul _).symm.trans p.1.2.1) h⟩, by
          simp only [pairing, map_mul, mul_one]
          linear_combination p.1.1 * σ p.1.1 * p.2.2.2⟩, mul_ne_zero p.1.2.2 one_ne_zero⟩
        left_inv v := by
          refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (mul_one _)))))
          · exact mul_inv_cancel_left₀ v.2 _
          · exact mul_inv_cancel_left₀ v.2 _
        right_inv p := by
          refine Prod.ext (Subtype.ext (mul_one _)) (Subtype.ext (Prod.ext ?_ ?_))
          · show (p.1.1 * 1)⁻¹ * (p.1.1 * p.2.1.1) = _
            rw [mul_one, inv_mul_cancel_left₀ p.1.2.2]
          · show (p.1.1 * 1)⁻¹ * (p.1.1 * p.2.1.2) = _
            rw [mul_one, inv_mul_cancel_left₀ p.1.2.2] }

open scoped Classical in
/-- The line through a vector. -/
def lineThrough (v : k × k) : OnePoint k := if v.2 = 0 then .infty else ↑(v.1 / v.2)

omit [IsAlgClosed k] hσ hq hk hn hg in
open scoped Classical in
/-- The rational lines that meet the twisted plane are fixed by `g`. -/
theorem smul_lineThrough {v : k × k} (hv : (v.1, v.2, 0) ∈ twistedSpace σ g n c 1)
    (hσv : v.1 * σ v.2 = v.2 * σ v.1) (hv0 : v ≠ 0) : (lineThrough v).map σ = lineThrough v ∧
      Matrix.SpecialLinearGroup.toGL g • lineThrough v = lineThrough v := by
  have hne : ∀ {b : k}, b ≠ 0 → σ^[2 * n] b ≠ 0 := fun {b} hb ↦ by
    rw [← RingHom.coe_pow]
    exact (map_ne_zero _).2 hb
  have hc0 := left_ne_zero_of_mul_eq_one hc
  obtain ⟨x, y⟩ := v
  obtain ⟨h1, h2, -⟩ := hv
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun h ↦ hv0 (by rw [h]; rfl)
    rw [lineThrough, if_pos rfl]
    refine ⟨rfl, OnePoint.smul_infty_eq_self_iff.2 ?_⟩
    have h3 : c * (g.1 1 0 * σ^[2 * n] x + g.1 1 1 * σ^[2 * n] 0) = 0 := h2
    rw [iterate_map_zero, mul_zero, add_zero] at h3
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hc0)).resolve_right (hne hx)
  · rw [lineThrough, if_neg hy]
    have hxy : σ (x / y) = x / y := by
      rw [map_div₀, div_eq_div_iff ((map_ne_zero σ).2 hy) hy]
      have h3 : x * σ y = y * σ x := hσv
      linear_combination -h3
    refine ⟨congrArg _ hxy, OnePoint.smul_some_eq_ite.trans ?_⟩
    have hx : x = x / y * y := (div_mul_cancel₀ _ hy).symm
    generalize x / y = z at hxy hx
    subst hx
    have h3 : c * (g.1 0 0 * σ^[2 * n] (z * y) + g.1 0 1 * σ^[2 * n] y) = z * y := h1
    have h4 : c * (g.1 1 0 * σ^[2 * n] (z * y) + g.1 1 1 * σ^[2 * n] y) = y := h2
    rw [iterate_map_mul, Function.iterate_fixed hxy] at h3 h4
    have hD : g.1 1 0 * z + g.1 1 1 ≠ 0 := fun h ↦ hy (by
      rw [← h4]
      linear_combination c * σ^[2 * n] y * h)
    refine (if_neg hD).trans (congrArg _ ((div_eq_iff hD).2 ?_))
    refine mul_left_cancel₀ (mul_ne_zero hc0 (hne hy)) ?_
    show c * σ^[2 * n] y * (g.1 0 0 * z + g.1 0 1) =
      c * σ^[2 * n] y * (z * (g.1 1 0 * z + g.1 1 1))
    linear_combination h3 - z * h4

omit hg in
open scoped Classical in
/-- The vectors of the twisted plane on rational lines, by the rational lines that `g` fixes. -/
theorem card_rational :
    Nat.card {v : k × k // (v.1, v.2, 0) ∈ twistedSpace σ g n c 1 ∧ v.1 * σ v.2 = v.2 * σ v.1} =
      (q ^ (2 * n) - 1) * Nat.card {ℓ : OnePoint k //
        ℓ.map σ = ℓ ∧ Matrix.SpecialLinearGroup.toGL g • ℓ = ℓ} + 1 := by
  have hn2 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  have hc0 := left_ne_zero_of_mul_eq_one hc
  have hV := card_twistedSpace (g := g) hσ hq hk hn hc0 one_ne_zero
  have : Finite (twistedSpace σ g n c 1) :=
    Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ (by omega))
  let S : Set (k × k) := {v | (v.1, v.2, 0) ∈ twistedSpace σ g n c 1 ∧ v.1 * σ v.2 = v.2 * σ v.1}
  have hS : Finite S := Finite.of_injective (β := twistedSpace σ g n c 1)
    (fun v ↦ ⟨(v.1.1, v.1.2, 0), v.2.1⟩) fun v w hvw ↦ Subtype.ext (Prod.ext
      (congrArg (fun u : twistedSpace σ g n c 1 ↦ u.1.1) hvw)
        (congrArg (fun u : twistedSpace σ g n c 1 ↦ u.1.2.1) hvw))
  have h1 : Nat.card S = Nat.card {v : k × k // v ∈ S ∧ v ≠ 0} + 1 :=
    (Set.ncard_sdiff_singleton_add_one (s := S) ⟨zero_mem _, by simp⟩ (Set.toFinite _)).symm
  refine h1.trans ?_
  congr 1
  let T := {v : k × k // v ∈ S ∧ v ≠ 0}
  let L := {ℓ : OnePoint k // ℓ.map σ = ℓ ∧ Matrix.SpecialLinearGroup.toGL g • ℓ = ℓ}
  let π (v : T) : L := ⟨lineThrough v.1, smul_lineThrough hc v.2.1.1 v.2.1.2 v.2.2⟩
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  have hfib : ∀ ℓ : L, Nat.card {v : T // π v = ℓ} = q ^ (2 * n) - 1 := by
    have hline : ∀ {v : k × k} {z : k}, lineThrough v = z → v.2 ≠ 0 ∧ v.1 = z * v.2 :=
      fun {v z} h ↦ by
        rw [lineThrough] at h
        split_ifs at h with h0
        · exact (OnePoint.infty_ne_coe _ h).elim
        · exact ⟨h0, (div_eq_iff h0).1 (OnePoint.coe_injective h)⟩
    have hline' : ∀ {v : k × k}, lineThrough v = .infty → v.2 = 0 := fun {v} h ↦ by
      by_contra h0
      rw [lineThrough, if_neg h0] at h
      exact OnePoint.coe_ne_infty _ h
    rintro ⟨ℓ, hℓσ, hℓ⟩
    induction ℓ using OnePoint.rec with
    | infty =>
      have h10 : g.1 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 hℓ
      have h00 : g.1 0 0 ≠ 0 := fun h ↦ by simp [h, h10] at hdet
      rw [← card_mul_iterate_ne_zero hσ hq hk hn2 (mul_ne_zero hc0 h00)]
      exact Nat.card_congr
        { toFun v := ⟨v.1.1.1, by
            have h0 := hline' (congrArg Subtype.val v.2)
            have h2 := v.1.2.1.1.1
            rw [h0, iterate_map_zero, mul_zero, add_zero, ← mul_assoc] at h2
            exact ⟨h2, fun h ↦ v.1.2.2 (Prod.ext h h0)⟩⟩
          invFun y := ⟨⟨(y.1, 0), ⟨⟨by
            rw [iterate_map_zero, mul_zero, add_zero, ← mul_assoc]
            exact y.2.1, by simp [h10], by simp⟩, by simp⟩, fun h ↦ y.2.2 (congrArg Prod.fst h)⟩,
              Subtype.ext (if_pos rfl)⟩
          left_inv v := Subtype.ext (Subtype.ext (Prod.ext rfl
            (hline' (congrArg Subtype.val v.2)).symm))
          right_inv y := rfl }
    | coe z =>
      have hz : σ z = z := OnePoint.coe_injective hℓσ
      obtain ⟨hD, hz'⟩ : g.1 1 0 * z + g.1 1 1 ≠ 0 ∧
          g.1 0 0 * z + g.1 0 1 = z * (g.1 1 0 * z + g.1 1 1) := by
        have h2 := OnePoint.smul_some_eq_ite.symm.trans hℓ
        split_ifs at h2 with h0
        · exact (OnePoint.infty_ne_coe _ h2).elim
        · exact ⟨h0, (div_eq_iff h0).1 (OnePoint.coe_injective h2)⟩
      rw [← card_mul_iterate_ne_zero hσ hq hk hn2 (mul_ne_zero hc0 hD)]
      exact Nat.card_congr
        { toFun v := ⟨v.1.1.2, by
            obtain ⟨h0, h3⟩ := hline (congrArg Subtype.val v.2)
            have h2 := v.1.2.1.1.2.1
            rw [h3, iterate_map_mul, Function.iterate_fixed hz] at h2
            exact ⟨by linear_combination h2, h0⟩⟩
          invFun y := ⟨⟨(z * y.1, y.1), ⟨⟨by
            show c * (g.1 0 0 * σ^[2 * n] (z * y.1) + g.1 0 1 * σ^[2 * n] y.1) = z * y.1
            rw [iterate_map_mul, Function.iterate_fixed hz]
            linear_combination z * y.2.1 + c * σ^[2 * n] y.1 * hz', by
            show c * (g.1 1 0 * σ^[2 * n] (z * y.1) + g.1 1 1 * σ^[2 * n] y.1) = y.1
            rw [iterate_map_mul, Function.iterate_fixed hz]
            linear_combination y.2.1, by simp⟩, by
            show z * y.1 * σ y.1 = y.1 * σ (z * y.1)
            rw [map_mul, hz]
            ring⟩, fun h ↦ y.2.2 (congrArg Prod.snd h)⟩, Subtype.ext ((if_neg y.2.2).trans
              (congrArg _ (mul_div_cancel_right₀ _ y.2.2)))⟩
          left_inv v := Subtype.ext (Subtype.ext (Prod.ext
            (hline (congrArg Subtype.val v.2)).2.symm rfl))
          right_inv y := rfl }
  have hT : Finite T := Finite.of_injective (β := S) (fun v ↦ ⟨v.1, v.2.1⟩) fun v w hvw ↦
    Subtype.ext (congrArg (fun u : S ↦ u.1) hvw)
  have hsurj : Function.Surjective π := fun ℓ ↦ by
    have h2 : Nat.card {v : T // π v = ℓ} ≠ 0 := by
      rw [hfib]
      have := one_lt_pow₀ hq hn2
      omega
    obtain ⟨v⟩ := (Nat.card_ne_zero.1 h2).1
    exact ⟨v.1, v.2⟩
  have hL : Finite L := Finite.of_surjective π hsurj
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite L
  have h2 := sum_comp_of_card_fiber π hfib fun _ ↦ 1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  rw [Nat.card_eq_fintype_card (α := T), Nat.card_eq_fintype_card (α := L)]
  exact_mod_cast h2

open scoped Classical in
/-- The number of points `v` of the curve `x y ^ q - y x ^ q = 1` with `c g v ^ (q ^ (2 n)) = v`. -/
theorem card_twistedPoints [Fintype {κ : k // κ * σ κ = 1}] :
    (q + 1 : ℤ) * (Nat.card {v : k × k //
        (v.1, v.2, 0) ∈ twistedSpace σ g n c 1 ∧ v.1 * σ v.2 - v.2 * σ v.1 = 1} +
      Nat.card {ℓ : OnePoint k // ℓ.map σ = ℓ ∧ Matrix.SpecialLinearGroup.toGL g • ℓ = ℓ} -
        q ^ (2 * n) - 1) =
    (-q) ^ n * ∑ κ : {κ : k // κ * σ κ = 1}, (-q : ℤ) ^
      (Module.finrank (fixedTwo σ) (eigenvectors σ g (c * κ)) +
        if (κ : k) = (-1) ^ n then 1 else 0) := by
  have hn2 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  have hc0 := left_ne_zero_of_mul_eq_one hc
  have hV := card_twistedSpace (g := g) hσ hq hk hn hc0 one_ne_zero
  have : Finite (twistedSpace σ g n c 1) :=
    Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ (by omega))
  let _ := Fintype.ofFinite (twistedSpace σ g n c 1)
  have : Finite (fixedPow σ (2 * n)) := Nat.finite_of_card_ne_zero (by
    rw [card_fixedPow hσ hq hk hn2]
    exact pow_ne_zero _ (by omega))
  let _ := Fintype.ofFinite (fixedPow σ (2 * n))
  have h1 := sum_balance hσ hq hk hn2 (Φ := fun v : twistedSpace σ g n c 1 ↦ pairing σ v.1 v.1)
    fun v ↦ iterate_pairing hg hc (by rw [map_one, one_mul]) v.2 v.2
  have h2 := sum_balance_twistedSpace hσ hq hk hn hg hc
  have h0 : balance (fun v : twistedSpace σ g n c 1 ↦
      conjSum σ (2 * n) ((0 : fixedPow σ (2 * n)) * pairing σ v.1 v.1)) = (q : ℤ) ^ (6 * n) := by
    have h0 : conjSum σ (2 * n) 0 = 0 := by simp [conjSum]
    simp only [ZeroMemClass.coe_zero, zero_mul, h0]
    rw [balance_zero, hV, Nat.cast_pow]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, h0, card_pairing_eq_zero hσ hq hk hn hc,
    card_rational hσ hq hk hn hc] at h1
  simp only [pow_add _ (3 * n), ← Finset.mul_sum] at h2
  have hM : ((q ^ (2 * n) - 1 : ℕ) : ℤ) = q ^ (2 * n) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    rfl
  have hM0 : (q : ℤ) ^ (2 * n) - 1 ≠ 0 := by
    have h3 : (1 : ℤ) < q ^ (2 * n) := one_lt_pow₀ (by exact_mod_cast hq) hn2
    omega
  have hQ0 : (q : ℤ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by omega)
  have h6 : (q : ℤ) ^ (6 * n) = (q ^ (2 * n)) ^ 3 := by
    rw [← pow_mul]
    congr 1
    ring
  have h3 : (-q : ℤ) ^ (3 * n) = q ^ (2 * n) * (-q) ^ n := by
    rw [show 3 * n = 2 * n + n by ring, pow_add, pow_mul (-q : ℤ), neg_sq, ← pow_mul]
  push_cast [hM] at h1
  rw [hM, h3] at h2
  rw [h6] at h1
  generalize (q : ℤ) ^ (2 * n) = Q at h1 h2 hM0 hQ0 ⊢
  refine mul_left_cancel₀ (mul_ne_zero hM0 hQ0) ?_
  linear_combination h2 - (q + 1) * h1

end ComplementaryLemmas.DrinfeldCurve
