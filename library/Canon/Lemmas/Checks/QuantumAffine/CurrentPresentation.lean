import Canon.Lemmas.Checks.QuantumAffine.Presentation
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Hom

/-!
# The quantum loop algebra by the relations of Gautam and Toledano Laredo

Gautam and Toledano Laredo present the quantum loop algebra by the generators `Ψ^±_{i,±r}` and
`X^±_{i,k}`, without the elements `h_{i,r}`, of which the `Ψ^±_{i,±r}` are exponentials. Its
representations are the same as those of the library's quantum affine algebra with `c^{1/2} = 1`, in
which `φ^±_{i,±r}` and `x^±_{i,k}` act as `Ψ^±_{i,±r}` and `X^±_{i,k}`.

## Main definitions

* `Checks.QuantumAffine.IsCurrentFamily`: the relations of the source, for elements of any algebra.

## Main results

* `Checks.QuantumAffine.isCurrentFamily_iff`, `Checks.QuantumAffine.algHom_ext_currents`
-/

open Finset QuantumGroup QuantumGroup.QuantumAffine

namespace Checks.QuantumAffine

variable {I : Type} {A : Type*} [Ring A] [Algebra ℂ A]

/-- The relations (QL1) to (QL6) of Gautam and Toledano Laredo, for elements `Ψ s i n` and `X s i k`
of an algebra in the places of `Ψ^s_{i,n}` and `X^s_{i,k}`. -/
structure IsCurrentFamily (C : CartanDatum I) (q : ℂˣ) (Ψ X : ℤˣ → I → ℤ → A) : Prop where
  /-- There are only the `Ψ^±_{i,±r}` with `r ≥ 0`; the others stand for `0`. -/
  psi_eq_zero : ∀ (s : ℤˣ) i (n : ℤ), (s : ℤ) * n < 0 → Ψ s i n = 0
  /-- The first part of (QL1). -/
  psi_psi : ∀ s t i j m n, Commute (Ψ s i m) (Ψ t j n)
  /-- The second part of (QL1). -/
  psi_zero : ∀ i, Ψ 1 i 0 * Ψ (-1) i 0 = 1
  /-- (QL2). -/
  psi_zero_x : ∀ (s : ℤˣ) i j k, Ψ 1 i 0 * X s j k * Ψ (-1) i 0 =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • X s j k
  /-- (QL3). -/
  psi_x : ∀ (u s : ℤˣ) i j (k l : ℤ), (u = 1 ∧ 0 ≤ k ∨ u = -1 ∧ k < 0) → Ψ u i (k + 1) * X s j l -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (X s j l * Ψ u i (k + 1)) =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (Ψ u i k * X s j (l + 1)) -
      X s j (l + 1) * Ψ u i k
  /-- (QL4). -/
  x_x : ∀ (s : ℤˣ) i j (k l : ℤ), X s i (k + 1) * X s j l -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (X s j l * X s i (k + 1)) =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (X s i k * X s j (l + 1)) -
      X s j (l + 1) * X s i k
  /-- (QL5) for one node. -/
  x_comm : ∀ i (k l : ℤ), ⁅X 1 i k, X (-1) i l⁆ =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • (Ψ 1 i (k + l) - Ψ (-1) i (k + l))
  /-- (QL5) for two nodes. -/
  x_ne : ∀ i j, i ≠ j → ∀ k l, ⁅X 1 i k, X (-1) j l⁆ = 0
  /-- (QL6). -/
  serre : ∀ (s : ℤˣ) i j, i ≠ j → ∀ m : ℕ, (m : ℤ) = 1 - C.cartan i j → ∀ (k : Fin m → ℤ) (l : ℤ),
    ∑ π : Equiv.Perm (Fin m), ∑ t ∈ range (m + 1), ((-1 : ℂ) ^ t * qBinomial (qPow C q i) m t) •
      (((List.ofFn fun p => X s i (k (π p))).take t).prod * X s j l *
        ((List.ofFn fun p => X s i (k (π p))).drop t).prod) = 0

variable {C : CartanDatum I} {q : ℂˣ} {Ψ X : ℤˣ → I → ℤ → A}

namespace IsCurrentFamily

variable (h : IsCurrentFamily C q Ψ X)
include h

/-- The element `Ψ^+_{i,0}`, with the inverse `Ψ^-_{i,0}`. -/
def unit (i : I) : Aˣ where
  val := Ψ 1 i 0
  inv := Ψ (-1) i 0
  val_inv := h.psi_zero i
  inv_val := (h.psi_psi _ _ _ _ _ _).eq.trans (h.psi_zero i)

/-- The relations in the form that the library uses. -/
theorem loopRelations : LoopRelations C q h.unit X Ψ := by
  have hk (s : ℤˣ) (i j : I) (r : ℤ) : (h.unit i : A) * X s j r =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (X s j r * h.unit i) := by
    rw [← smul_mul_assoc, ← h.psi_zero_x]
    exact (Units.inv_mul_cancel_right _ (h.unit i)).symm
  have h0 (u : ℤˣ) (i : I) : Ψ u i 0 = ((h.unit i ^ (u : ℤ) : Aˣ) : A) := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [Units.val_one, zpow_one]
      rfl
    · rw [Units.val_neg, Units.val_one, zpow_neg_one]
      rfl
  refine ⟨fun i j => Units.ext (h.psi_psi _ _ _ _ _ _).eq, hk, h0, h.psi_eq_zero,
    fun u i j n => h.psi_psi _ _ _ _ _ _, h.psi_psi, fun u s i j n l => ?_, h.x_comm,
    fun i j hij r l => sub_eq_zero.1 (h.x_ne i j hij r l), h.x_x, fun s i j hij => ?_⟩
  · rcases Int.units_eq_one_or u with rfl | rfl
    · rcases lt_trichotomy n (-1) with hn | rfl | hn
      · rw [h.psi_eq_zero 1 i n (by simp; omega), h.psi_eq_zero 1 i (n + 1) (by simp; omega)]
        simp
      · rw [h.psi_eq_zero 1 i (-1) (by simp), neg_add_cancel, zero_mul, mul_zero, smul_zero,
          sub_zero, sub_zero]
        exact hk s i j l
      · linear_combination (norm := abel) h.psi_x 1 s i j n l (.inl ⟨rfl, by omega⟩)
    · rcases lt_trichotomy n 0 with hn | rfl | hn
      · linear_combination (norm := abel) h.psi_x (-1) s i j n l (.inr ⟨rfl, hn⟩)
      · have e := congrArg (fun y => Ψ (-1) i 0 * y) (h.psi_zero_x s i j (l + 1))
        beta_reduce at e
        rw [← mul_assoc, ← mul_assoc, show Ψ (-1) i 0 * Ψ 1 i 0 = 1 from (h.unit i).inv_mul,
          one_mul, mul_smul_comm] at e
        rw [h.psi_eq_zero (-1) i (0 + 1) (by simp), zero_mul, mul_zero, smul_zero, zero_sub,
          zero_sub, ← e]
      · rw [h.psi_eq_zero (-1) i n (by simp; omega), h.psi_eq_zero (-1) i (n + 1) (by simp; omega)]
        simp
  · have hs := h.serre s i j hij (C.serreExp i j)
      (by have := C.cartan_nonpos i j hij; rw [CartanDatum.serreExp]; omega) (fun _ => 0) 0
    simp only [List.ofFn_const, List.take_replicate, List.drop_replicate, List.prod_replicate,
      sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_eq_zero, Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or] at hs
    refine (quantizedEnveloping.sum_range_serre_eq_zero_iff _ _ _ _).1 ((sum_congr rfl
      fun t ht => ?_).trans hs)
    rw [min_eq_left (mem_range_succ_iff.1 ht)]

end IsCurrentFamily

/-- A series is determined by its exponential. -/
theorem eq_of_expSeries_eq {a b : ℕ → A} (h : ∀ n, expSeries a n = expSeries b n) (n : ℕ)
    (hn : n ≠ 0) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hp := Nat.pos_of_ne_zero hn
    have e := h n
    rw [expSeries, expSeries, ← add_sum_erase _ _ (mem_univ (Composition.single n hp)),
      ← add_sum_erase _ _ (mem_univ (Composition.single n hp)),
      sum_congr rfl fun c hc => by
        rw [List.map_congr_left fun m hm => by
          obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
          exact ih _ ((c.ne_single_iff hp).1 (ne_of_mem_erase hc) i) (c.blocks_pos hm).ne']] at e
    simpa using add_right_cancel e

/-- An algebra map on the quantum affine algebra is known from the currents and `c^{1/2}`. -/
theorem algHom_ext_currents (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    {ρ ρ' : QuantumAffine C q →ₐ[ℂ] A} (hc : ρ (cHalf C q 1) = ρ' (cHalf C q 1))
    (hΨ : ∀ s i n, ρ (phi C q s i n) = ρ' (phi C q s i n))
    (hX : ∀ s i k, ρ (x C q s i k) = ρ' (x C q s i k)) : ρ = ρ' := by
  have hk (s : ℤˣ) (i : I) : ρ (QuantumAffine.k C q s i) = ρ' (QuantumAffine.k C q s i) := by
    simpa [phi_zero] using hΨ s i 0
  have hh (i : I) (r : ℤ) (hr : r ≠ 0) :
      ρ ((generators C q).h i r) = ρ' ((generators C q).h i r) := by
    obtain ⟨u, n, hn, rfl⟩ : ∃ (u : ℤˣ) (n : ℕ), n ≠ 0 ∧ r = (u : ℤ) * n := by
      rcases lt_or_gt_of_ne hr with h | h
      · exact ⟨-1, r.natAbs, by omega, by rw [Units.val_neg, Units.val_one]; omega⟩
      · exact ⟨1, r.natAbs, by omega, by rw [Units.val_one]; omega⟩
    have e (n : ℕ) : expSeries (((generators C q).map ρ).exponent C q u i) n =
        expSeries (((generators C q).map ρ').exponent C q u i) n := by
      have h := hΨ u i ((u : ℤ) * n)
      rw [← phi_generators, ← Generators.phi_map, ← Generators.phi_map,
        Generators.IsDrinfeld.phi_natCast, Generators.IsDrinfeld.phi_natCast,
        show ((generators C q).map ρ).k i = ((generators C q).map ρ').k i from
          Units.ext (hk 1 i)] at h
      exact (Units.mul_right_inj _).1 h
    have h1 := Generators.IsDrinfeld.smul_exponent (G := (generators C q).map ρ) hq u i n
    have h2 := Generators.IsDrinfeld.smul_exponent (G := (generators C q).map ρ') hq u i n
    rw [eq_of_expSeries_eq e n hn] at h1
    exact h1.symm.trans h2
  exact (existsUnique_algHom hq ((isDrinfeld_generators C q).map ρ)).unique
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, rfl⟩
    ⟨fun s i r => (hX s i r).symm, fun i r hr => (hh i r hr).symm, fun i => (hk 1 i).symm, hc.symm⟩

/-- **The quantum loop algebra of Gautam and Toledano Laredo.** Elements of an algebra have the
relations of the source exactly when they are the images of the `φ^±_{i,±r}` and `x^±_{i,k}` under
an algebra map from the quantum affine algebra that takes `c^{1/2}` to `1`. For the algebra of
endomorphisms of a vector space: its module structures over the quantum loop algebra of the source
are the module structures over the library's quantum affine algebra on which `c^{1/2}` is `1`. -/
theorem isCurrentFamily_iff (hq : ¬IsOfFinOrder q) : IsCurrentFamily C q Ψ X ↔
    ∃ ρ : QuantumAffine C q →ₐ[ℂ] A, ρ (cHalf C q 1) = 1 ∧
      (∀ s i n, ρ (phi C q s i n) = Ψ s i n) ∧ ∀ s i k, ρ (x C q s i k) = X s i k := by
  have hq' (i : I) : ¬IsOfFinOrder (qPow C q i) := fun h => hq (h.of_pow (C.d_pos i).ne')
  have hv (i : I) : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq' i)
  constructor
  · intro h
    obtain ⟨H, hHH, hkH, hexp, hHx⟩ := h.loopRelations.exists_cartanMode hq'
    let G : Generators I A := ⟨X, H, h.unit, 1⟩
    have hc (n : ℤ) (y : A) : ((G.c ^ n : Aˣ) : A) * y = y := by
      rw [show G.c = 1 from rfl, one_zpow, Units.val_one, one_mul]
    have hphi (s : ℤˣ) (i : I) (n : ℤ) : G.phi C q s i n = Ψ s i n := by
      rcases lt_or_ge ((s : ℤ) * n) 0 with hn | hn
      · rw [Generators.phi, if_neg (not_le.2 hn), h.psi_eq_zero s i n hn]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (s : ℤ) * m := ⟨((s : ℤ) * n).toNat, by
          rw [Int.toNat_of_nonneg hn, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
            Units.val_one, one_mul]⟩
        rw [Generators.IsDrinfeld.phi_natCast, hexp, expCoeff_eq_expSeries]
        exact congrArg _ (expSeries_congr (fun m hm => (if_neg hm).symm) _)
    have hG : G.IsDrinfeld C q :=
      { c_x := fun s i r => Commute.one_left _
        c_h := fun i r _ => Commute.one_left _
        c_k := fun i => Commute.one_left _
        k_k := fun i j => h.psi_psi _ _ _ _ _ _
        k_h := fun i j r _ => hkH i j r
        k_x := h.psi_zero_x
        h_x := fun s i j r l hr => by rw [hc]; exact hHx s i j r hr l
        x_x := h.x_x
        x_comm := fun i r l => by rw [hc, hc, hphi, hphi]; exact h.x_comm i r l
        x_ne := h.x_ne
        serre := h.serre }
    obtain ⟨ρ, ⟨hx, hh, hk, hc⟩, -⟩ := existsUnique_algHom hv hG
    refine ⟨ρ, hc, fun s i n => ?_, hx⟩
    have h1 := StatementNotions.MeromorphicTensor.loopRelations_algHom hc
    have hk' : kImage ρ = h.unit := funext fun i => Units.ext (hk i)
    have hx' : (fun s i n => ρ (x C q s i n)) = X :=
      funext fun s => funext fun i => funext fun n => hx s i n
    rw [hk', hx'] at h1
    exact congrFun (congrFun (congrFun (StatementNotions.MeromorphicTensor.loopRelations_series_unique
      hq' h1 h.loopRelations) s) i) n
  · rintro ⟨ρ, hc, hΨ, hX⟩
    have h := StatementNotions.MeromorphicTensor.loopRelations_algHom hc
    simp only [hΨ, hX] at h
    have hG := (isDrinfeld_generators C q).map ρ
    have hx : ((generators C q).map ρ).x = X :=
      funext fun s => funext fun i => funext fun n => hX s i n
    have h0 (i : I) : Ψ 1 i 0 = kImage ρ i := by rw [h.φ_zero, Units.val_one, zpow_one]
    have h0' (i : I) : Ψ (-1) i 0 = ((kImage ρ i)⁻¹ : Aˣ) := by
      rw [h.φ_zero, Units.val_neg, Units.val_one, zpow_neg_one]
    exact {
      psi_eq_zero := h.φ_eq_zero
      psi_psi := h.φ_comm
      psi_zero := fun i => by rw [h0, h0', Units.mul_inv]
      psi_zero_x := fun s i j k => by
        rw [h0, h0', h.k_x, smul_mul_assoc, Units.mul_inv_cancel_right]
      psi_x := fun u s i j k l _ => by linear_combination (norm := abel) h.exchange u s i j k l
      x_x := h.x_exchange
      x_comm := h.x_comm
      x_ne := fun i j hij k l => sub_eq_zero.2 (h.x_ne i j hij k l).eq
      serre := hx ▸ hG.serre }

end Checks.QuantumAffine
