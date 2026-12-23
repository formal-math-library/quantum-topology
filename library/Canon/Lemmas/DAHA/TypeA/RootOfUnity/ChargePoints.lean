/-
The residues of the diagrams of SU(N) and their charges.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Clauses

/-!
# Diagrams with a charge

A diagram with less than `N` rows, with some full columns added or removed, has a charge, its number
of boxes.  At a level its coordinates are residues modulo `k + β N`, and a set of residues and a
charge determine the diagram.

## Main results

* `DAHA.TypeA.IsPointEigenvector.fullPower_mul`: the product with a power of `X_1 ⋯ X_N` moves the
  point of an eigenvector.
* `DAHA.TypeA.HasCharge.unique`, `DAHA.TypeA.exists_hasCharge`: the diagrams of a set of residues.
-/

noncomputable section

open MvPolynomial Finset

namespace DAHA.TypeA

section Translation

variable {K : Type*} [Field K] {n M β : ℕ} {q v : Kˣ}

/-- The power `(X_1 ⋯ X_N)^m`. -/
def fullPower (K : Type*) [Field K] (n : ℕ) (m : ℤ) : symmetricLaurent K n :=
  ⟨mon fun _ => m, mem_symmetricLaurent.2 fun i => by
    rw [simpleSwap_mon]
    congr 1⟩

/-- The power as a monomial. -/
theorem coe_fullPower (m : ℤ) : (fullPower K n m : Laurent K n) = mon fun _ => m := rfl

/-- The value of a power of the product of all variables. -/
theorem evalPoint_fullPower (x : Fin (n + 1) → Kˣ) (m : ℤ) :
    evalPoint x (fullPower K n m : Laurent K n) = (((∏ j, x j) ^ m : Kˣ) : K) := by
  rw [fullPower, evalPoint_mon, Finset.prod_zpow]

/-- The value at `t^(-ρ)` does not see the product of all variables. -/
theorem evalRho_fullPower (m : ℤ) : evalRho v (fullPower K n m : Laurent K n) = 1 := by
  have h : ∑ j : Fin (n + 1), (2 * ((j : ℕ) : ℤ) - n) = 0 := by
    have h1 := Fin.sum_univ_eq_sum_range (fun j : ℕ => (2 * (j : ℤ) - n)) (n + 1)
    have h2 : ∀ m : ℕ, ∑ j ∈ range m, (2 * (j : ℤ) - n) = m * (m - 1 - n) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [h1, h2]
    push_cast
    ring
  simp only [fullPower, mon, evalRho_single, one_mul, rhoScalar]
  rw [show (∑ i : Fin (n + 1), (2 * ((i : ℕ) : ℤ) - n) * m) = 0 by rw [← sum_mul, h, zero_mul]]
  simp

/-- A homogeneous polynomial at a multiple of a point. -/
theorem evalPoint_mul_of_degree {d : ℤ} {f : Laurent K n} (hf : ∀ a, f.coeff a ≠ 0 → ∑ j, a j = d)
    (x : Fin (n + 1) → Kˣ) (c : Kˣ) :
    evalPoint (fun j => c * x j) f = ((c ^ d : Kˣ) : K) * evalPoint x f := by
  have h : degreeScale c f = ((c ^ d : Kˣ) : K) • f := by
    ext a
    rw [coeff_degreeScale, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases ha : f.coeff a = 0
    · rw [ha, mul_zero, mul_zero]
    · rw [hf a ha]
  rw [← smul_eq_mul, ← map_smul, ← h]
  refine AlgHom.congr_fun (φ₁ := evalPoint fun j => c * x j)
    (φ₂ := (evalPoint x).comp (degreeScale c).toAlgHom) (laurent_algHom_ext fun j => ?_) f
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, degreeScale_mon_eps, map_smul, evalPoint_mon_eps,
    evalPoint_mon_eps, Units.val_mul, smul_eq_mul]

/-- The value at a translated point. -/
theorem evalPoint_sub_intCast [NeZero M] (hq : q ^ M = 1) (p : Fin (n + 1) → ZMod M) (m : ℤ)
    (f : Laurent K n) :
    evalPoint (pointCoord q v fun j => p j - (m : ZMod M)) f =
      evalPoint (fun j => q ^ (-m) * pointCoord q v p j) f := by
  congr 2
  funext j
  have h : q ^ ((-m : ℤ) : ZMod M).val = q ^ (-m) := pow_val_eq_zpow hq _
  rw [pointCoord, pointCoord, sub_eq_add_neg, pow_val_add hq, ← Int.cast_neg, h]
  exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)

/-- The twist by the degree moves the point by one. -/
theorem evalPoint_degreeTwist (e : Kˣ) (x : Fin (n + 1) → Kˣ) (f : Laurent K n) :
    evalPoint x (degreeTwist e f) = evalPoint (fun j => e⁻¹ * x j) f := by
  refine AlgHom.congr_fun (φ₁ := (evalPoint x).comp (degreeTwist e))
    (φ₂ := evalPoint fun j => e⁻¹ * x j) (laurent_algHom_ext fun j => ?_) f
  rw [AlgHom.comp_apply, degreeTwist_mon, map_smul, evalPoint_mon_eps, evalPoint_mon_eps,
    Units.val_mul, smul_eq_mul, show ∑ k, eps j k = (1 : ℤ) by simp [eps], zpow_neg_one]

/-- **The product with a power of `X_1 ⋯ X_N` moves an eigenvector.** -/
theorem IsPointEigenvector.fullPower_mul [NeZero M] (hq : q ^ M = 1) {p : Fin (n + 1) → ZMod M}
    {P : Laurent K n} (h : IsPointEigenvector q v p P) (m : ℤ) :
    IsPointEigenvector q v (fun j => p j - (m : ZMod M)) ((fullPower K n m : Laurent K n) * P) := by
  have hinv : ∀ m f, (fullPower K n m : Laurent K n) * (fullPower K n (-m) * f) = f := fun m f => by
    rw [← mul_assoc, coe_fullPower, coe_fullPower, mon_mul,
      show ((fun _ => m) + fun _ => -m : Exponent n) = 0 from funext fun _ => add_neg_cancel m,
      mon_zero, one_mul]
  have key : ∀ b g : Laurent K n, scaledRep n q 1 v (yLaurent b) (fullPower K n 1 * g) =
      fullPower K n 1 * scaledRep n q 1 v (yLaurent (degreeTwist q b)) g := fun b g => by
    have := polynomialRep_yLaurent_leadingProd_mul (q := q) (v := v) b g
    rwa [leadingProd_all_eq_mon] at this
  have hall : ∀ (m : ℤ) (b : Laurent K n), (∀ i, simpleSwap i b = b) →
      scaledRep n q 1 v (yLaurent b) (fullPower K n m * P) =
        evalPoint (fun j => q ^ (-m) * pointCoord q v p j) b • (fullPower K n m * P) := fun m => by
    have hadd : ∀ m, (fullPower K n (m + 1) : Laurent K n) = fullPower K n 1 * fullPower K n m :=
      fun m => by
        rw [coe_fullPower, coe_fullPower, coe_fullPower, mon_mul]
        exact congrArg mon (funext fun _ => add_comm m 1)
    induction m with
    | zero =>
      intro b hb
      simp only [neg_zero, zpow_zero, one_mul]
      rw [coe_fullPower, show (fun _ => (0 : ℤ)) = (0 : Exponent n) from rfl, mon_zero, one_mul,
        h.2.2 b hb]
    | succ m ih =>
      intro b hb
      rw [hadd, mul_assoc, key, ih _ fun i => by rw [simpleSwap_degreeTwist, hb],
        evalPoint_degreeTwist, mul_smul_comm]
      congr 3
      funext j
      rw [← mul_assoc, ← zpow_neg_one, ← zpow_add]
      congr 2
      ring
    | pred m ih =>
      intro b hb
      have hm := hadd (-m - 1)
      rw [sub_add_cancel] at hm
      have h1 := key (degreeTwist q⁻¹ b) (fullPower K n (-m - 1) * P)
      have hb' : ∀ i, simpleSwap i (degreeTwist q⁻¹ b) = degreeTwist q⁻¹ b := fun i => by
        rw [simpleSwap_degreeTwist, hb]
      have h2 : degreeTwist q (degreeTwist q⁻¹ b) = b := by
        refine AlgHom.congr_fun (φ₁ := (degreeTwist q).comp (degreeTwist q⁻¹))
          (φ₂ := AlgHom.id K (Laurent K n)) (laurent_algHom_ext fun j => ?_) b
        simp [degreeTwist_mon, smul_smul, eps]
      rw [← mul_assoc, ← hm, ih _ hb', h2, evalPoint_degreeTwist, inv_inv] at h1
      have h3 := congrArg ((fullPower K n (-1) : Laurent K n) * ·) h1
      have h4 := hinv (-1)
      rw [neg_neg] at h4
      simp only [h4] at h3
      rw [← h3, hm, mul_smul_comm, mul_assoc (fullPower K n 1 : Laurent K n), h4]
      congr 3
      funext j
      rw [← mul_assoc, ← zpow_one_add]
      congr 2
      ring
  refine ⟨fun i => by rw [map_mul, h.1, mem_symmetricLaurent.1 (fullPower K n m).2], ?_,
    fun b hb => ?_⟩
  · rw [map_mul, evalRho_fullPower, one_mul]
    exact h.2.1
  · rw [hall m b hb, evalPoint_sub_intCast hq]

end Translation

section Charge

variable {n M β k : ℕ}

/-- Two decreasing sequences of integers with less than a period between the first and the last,
with one set of residues and one sum, are equal. -/
theorem eq_of_image_intCast_eq {a b : Fin (n + 1) → ℤ} (ha : StrictAnti a) (hb : StrictAnti b)
    (ha' : a 0 < a (Fin.last n) + M) (hb' : b 0 < b (Fin.last n) + M) (hsum : ∑ j, a j = ∑ j, b j)
    (himage : univ.image (fun j => (a j : ZMod M)) = univ.image fun j => (b j : ZMod M)) :
    a = b := by
  wlog hab : a 0 ≤ b 0 generalizing a b
  · exact (this hb ha hb' ha' hsum.symm himage.symm (le_of_not_ge hab)).symm
  have hinj : Function.Injective fun j => (a j : ZMod M) := fun i j hij => by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hij
    have h1 := ha.antitone (Fin.zero_le i)
    have h2 := ha.antitone (Fin.zero_le j)
    have h3 := ha.antitone (Fin.le_last i)
    have h4 := ha.antitone (Fin.le_last j)
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
    exact ha.injective (by omega)
  obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq hinj himage
  have hle : ∀ j, a j ≤ b (σ j) := fun j => by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hσ j)
    have h1 := ha.antitone (Fin.zero_le j)
    have h2 := hb.antitone (Fin.le_last (σ j))
    obtain ⟨c, hc⟩ := hd
    have hc0 : -1 < c := by
      by_contra hlt
      have : (M : ℤ) * c ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg M)
      omega
    have : 0 ≤ (M : ℤ) * c := mul_nonneg (Int.natCast_nonneg M) (by omega)
    omega
  have heq := (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1
    (hsum.trans (Equiv.sum_comp σ b).symm)
  refine (ha.range_inj hb).1 ?_
  rw [show a = b ∘ σ from funext fun j => heq j (mem_univ j), σ.surjective.range_comp]

/-- The residues of the diagram `i` of `SU(N)` with `(s - |i|) / N` full columns. -/
def chargePoint (n M β : ℕ) (i : YoungDiagram) (s : ℤ) : Fin (n + 1) → ZMod M :=
  fun j => partitionPoint n M β i j - (((s - i.card) / (n + 1) : ℤ) : ZMod M)

/-- A diagram of charge `s` with a set of residues. -/
def HasCharge (n M β : ℕ) (S : Finset (ZMod M)) (i : YoungDiagram) (s : ℤ) : Prop :=
  (n + 1 : ℤ) ∣ s - i.card ∧ univ.image (chargePoint n M β i s) = S

/-- The residues as casts of integers. -/
theorem chargePoint_eq (i : YoungDiagram) (s : ℤ) (j : Fin (n + 1)) :
    chargePoint n M β i s j =
      ((β * n - (i.rowLen j + β * (n - j) + (s - i.card) / (n + 1)) : ℤ) : ZMod M) := by
  rw [chargePoint, partitionPoint, ← Int.cast_sub]
  congr 1
  ring

/-- The number of boxes of a diagram with at most `N` rows. -/
theorem card_eq_sum_fin {i : YoungDiagram} (hi : i.colLen 0 ≤ n + 1) :
    (i.card : ℤ) = ∑ j : Fin (n + 1), (i.rowLen j : ℤ) := by
  rw [YoungDiagram.card_eq_sum hi, Nat.cast_sum]
  exact (Fin.sum_univ_eq_sum_range (fun j => (i.rowLen j : ℤ)) (n + 1)).symm

/-- **A set of residues and a charge determine the diagram.** -/
theorem HasCharge.unique (hβ : 0 < β) (hM : M = k + β * (n + 1)) {S : Finset (ZMod M)}
    {i i' : YoungDiagram} {s : ℤ} (hi : i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hi' : i'.colLen 0 ≤ n ∧ i'.rowLen 0 ≤ k) (h : HasCharge n M β S i s)
    (h' : HasCharge n M β S i' s) : i = i' := by
  set a : YoungDiagram → Fin (n + 1) → ℤ := fun i j =>
    i.rowLen j + β * (n - j) + (s - i.card) / (n + 1) with ha
  have hzero : ∀ i : YoungDiagram, i.colLen 0 ≤ n → i.rowLen n = 0 := fun i hi =>
    YoungDiagram.rowLen_eq_zero_of_colLen_zero_le hi
  have hanti : ∀ i, StrictAnti (a i) := fun i x y hxy => by
    have h1 := i.rowLen_anti x y (Fin.le_def.1 hxy.le)
    have h2 : (β : ℤ) * (n - y) < β * (n - x) := mul_lt_mul_of_pos_left
      (by have := Fin.lt_def.1 hxy; omega) (by exact_mod_cast hβ)
    simp only [ha]
    omega
  have hlt : ∀ i : YoungDiagram, i.colLen 0 ≤ n → i.rowLen 0 ≤ k →
      a i 0 < a i (Fin.last n) + M := fun i h1 h2 => by
    simp only [ha, Fin.val_zero, Fin.val_last, hzero i h1, hM]
    push_cast
    have : (0 : ℤ) < β := by exact_mod_cast hβ
    linarith
  have hsum : ∀ i : YoungDiagram, i.colLen 0 ≤ n → (n + 1 : ℤ) ∣ s - i.card →
      ∑ j, a i j = s + ∑ j : Fin (n + 1), (β : ℤ) * (n - j) := fun i h1 hd => by
    simp only [ha, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← card_eq_sum_fin (h1.trans n.le_succ)]
    have := Int.mul_ediv_cancel' hd
    push_cast
    linarith
  have himage : ∀ i, HasCharge n M β S i s →
      univ.image (fun j => (a i j : ZMod M)) = S.image fun x => ((β * n : ℤ) : ZMod M) - x :=
    fun i h => by
      rw [← h.2, image_image]
      refine image_congr fun j _ => ?_
      simp only [Function.comp_apply, chargePoint_eq, ha]
      rw [← Int.cast_sub, sub_sub_cancel]
  have heq := eq_of_image_intCast_eq (hanti i) (hanti i') (hlt i hi.1 hi.2) (hlt i' hi'.1 hi'.2)
    ((hsum i hi.1 h.1).trans (hsum i' hi'.1 h'.1).symm) ((himage i h).trans (himage i' h').symm)
  have hn := congrFun heq (Fin.last n)
  simp only [ha, Fin.val_last, hzero i hi.1, hzero i' hi'.1] at hn
  refine YoungDiagram.ext_rowLen fun j => ?_
  by_cases hj : j < n + 1
  · have := congrFun heq ⟨j, hj⟩
    simp only [ha] at this
    omega
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (hi.1.trans (by omega)),
      YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (hi'.1.trans (by omega))]

end Charge

section Charge

variable {n M β k : ℕ}

/-- **The rotation of a diagram** has the same residues and a charge greater by `M`. -/
theorem HasCharge.exists_rotate (hn : 1 ≤ n) (hM : M = k + β * (n + 1)) {S : Finset (ZMod M)}
    {i : YoungDiagram} {s : ℤ} (hi : i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (h : HasCharge n M β S i s) :
    ∃ i' : YoungDiagram, (i'.colLen 0 ≤ n ∧ i'.rowLen 0 ≤ k) ∧ HasCharge n M β S i' (s + M) := by
  set c := i.rowLen (n - 1) with hc
  have hanti : ∀ a b, a ≤ b → i.rowLen b ≤ i.rowLen a := i.rowLen_anti
  set f : ℕ → ℕ := fun j => if j = 0 then k - c else i.rowLen (j - 1) - c with hf
  have hfa : Antitone f := fun a b hab => by
    simp only [hf]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · have := hanti 0 (b - 1) (Nat.zero_le _)
      have := hi.2
      omega
    · have := hanti (a - 1) (b - 1) (by omega)
      omega
  set i' := YoungDiagram.ofRows n f hfa
  have hrow : ∀ j ≤ n, i'.rowLen j = f j := fun j hj => by
    rw [YoungDiagram.rowLen_ofRows]
    split_ifs with h1
    · rfl
    · obtain rfl : j = n := by omega
      simp only [hf, hc, if_neg (show j ≠ 0 by omega), Nat.sub_self]
  have h0 : i'.rowLen 0 = k - c := hrow 0 (Nat.zero_le n)
  have hin : i.rowLen n = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_zero_le hi.1
  have hck : c ≤ k := (hanti 0 (n - 1) (Nat.zero_le _)).trans hi.2
  have hi'c : i'.colLen 0 ≤ n := colLen_le_of_rowLen_eq_zero (by
    rw [YoungDiagram.rowLen_ofRows, if_neg (lt_irrefl _)])
  have hsucc : ∀ j : Fin n, (i'.rowLen (j + 1) : ℤ) = i.rowLen j - c := fun j => by
    rw [hrow _ (by omega)]
    have := hanti j (n - 1) (by omega)
    simp only [hf, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    omega
  have hcard : (i'.card : ℤ) = i.card + k - (n + 1) * c := by
    rw [card_eq_sum_fin (hi'c.trans n.le_succ), card_eq_sum_fin (hi.1.trans n.le_succ),
      Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Fin.val_succ, hsucc, Fin.val_castSucc, Fin.val_last, hin, h0,
      sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast [hck]
    ring
  have hdiv : s + M - i'.card = (s - i.card) + (n + 1) * (β + c) := by
    rw [hcard, hM]
    push_cast
    ring
  have hN : (n + 1 : ℤ) ≠ 0 := by positivity
  refine ⟨i', ⟨hi'c, by omega⟩, ?_, ?_⟩
  · rw [hdiv]
    exact dvd_add h.1 (dvd_mul_right _ _)
  · rw [← h.2, ← image_univ_of_surjective (f := finRotate (n + 1)) (finRotate (n + 1)).surjective,
      image_image, image_univ_of_surjective (finRotate (n + 1)).surjective]
    refine image_congr fun j _ => ?_
    simp only [Function.comp_apply, chargePoint_eq, hdiv, Int.add_mul_ediv_left _ _ hN]
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · rw [finRotate_last, Fin.val_zero, h0, Fin.val_last, hin, ← sub_eq_zero, ← Int.cast_sub,
        ZMod.intCast_zmod_eq_zero_iff_dvd, hM]
      refine ⟨-1, ?_⟩
      push_cast [hck]
      ring
    · rw [coe_finRotate_of_ne_last hj]
      have hjn : (j : ℕ) < n := Fin.val_lt_last hj
      have := hsucc ⟨j, hjn⟩
      simp only at this
      rw [this]
      congr 1
      push_cast
      ring

/-- A further period of charges does not change the residues. -/
theorem HasCharge.add_mul {S : Finset (ZMod M)} {i : YoungDiagram} {s : ℤ} (t : ℤ) :
    HasCharge n M β S i (s + (n + 1) * M * t) ↔ HasCharge n M β S i s := by
  have hN : (n + 1 : ℤ) ≠ 0 := by positivity
  have h1 : s + (n + 1) * M * t - i.card = (s - i.card) + (n + 1) * (M * t) := by ring
  have h2 : chargePoint n M β i (s + (n + 1) * M * t) = chargePoint n M β i s := funext fun j => by
    rw [chargePoint, chargePoint, h1, Int.add_mul_ediv_left _ _ hN]
    simp
  rw [HasCharge, HasCharge, h1, h2, dvd_add_left (dvd_mul_right _ _)]

/-- **Every admissible set of residues has a diagram for each of its charges.** -/
theorem exists_hasCharge [NeZero M] (hn : 1 ≤ n) (hβ : 0 < β) (hk : 0 < k)
    (hM : M = k + β * (n + 1)) {S : Finset (ZMod M)} (hS : S ∈ admissibleSets n M β) :
    ∃ s₀ : ℤ, ∀ t : ℤ, ∃ i : YoungDiagram, (i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k) ∧
      HasCharge n M β S i (s₀ + M * t) := by
  obtain ⟨μ, hμ, hgap, -, himage⟩ := Window.exists_image_eq hβ (by omega) hS
  have hanti : ∀ a b, a ≤ b → μ.rowLen b ≤ μ.rowLen a := μ.rowLen_anti
  have hfa : Antitone fun j => μ.rowLen j - μ.rowLen n := fun a b hab => by
    have := hanti a b hab
    dsimp only
    omega
  set i := YoungDiagram.ofRows n _ hfa
  have hrow : ∀ j ≤ n, (i.rowLen j : ℤ) = μ.rowLen j - μ.rowLen n := fun j hj => by
    have := hanti j n hj
    rw [YoungDiagram.rowLen_ofRows]
    split_ifs with h1
    · omega
    · obtain rfl : j = n := by omega
      simp
  have hic : i.colLen 0 ≤ n := colLen_le_of_rowLen_eq_zero (by
    rw [YoungDiagram.rowLen_ofRows, if_neg (lt_irrefl _)])
  have hcard : (μ.card : ℤ) - i.card = (n + 1) * μ.rowLen n := by
    rw [card_eq_sum_fin (hic.trans n.le_succ), card_eq_sum_fin hμ,
      sum_congr rfl fun (j : Fin (n + 1)) _ => hrow j j.is_le, sum_sub_distrib, sum_const,
      card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hN : (n + 1 : ℤ) ≠ 0 := by positivity
  have h0 : HasCharge n M β S i μ.card := by
    refine ⟨hcard ▸ dvd_mul_right _ _, ?_⟩
    rw [← himage]
    refine image_congr fun j _ => ?_
    rw [chargePoint, partitionPoint, partitionPoint, hcard, Int.mul_ediv_cancel_left _ hN,
      ← Int.cast_sub, hrow j j.is_le]
    congr 1
    ring
  have hnat : ∀ t : ℕ, ∃ i : YoungDiagram, (i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k) ∧
      HasCharge n M β S i (μ.card + M * t) := fun t => by
    induction t with
    | zero =>
      refine ⟨i, ⟨hic, ?_⟩, by simpa using h0⟩
      have := hrow 0 (Nat.zero_le n)
      omega
    | succ t ih =>
      obtain ⟨i, hi, h⟩ := ih
      obtain ⟨i', hi', h'⟩ := h.exists_rotate hn hM hi
      refine ⟨i', hi', ?_⟩
      convert h' using 1
      push_cast
      ring
  refine ⟨μ.card, fun t => ?_⟩
  obtain ⟨i, hi, h⟩ := hnat (t + (n + 1) * |t|).toNat
  refine ⟨i, hi, (HasCharge.add_mul |t|).1 ?_⟩
  convert h using 1
  rw [Int.toNat_of_nonneg (by nlinarith [neg_abs_le t, abs_nonneg t])]
  ring

/-- The charge modulo `M` of a set of residues. -/
theorem HasCharge.dvd_sub {S : Finset (ZMod M)}
    {i i' : YoungDiagram} {s s' : ℤ} (hi : i.colLen 0 ≤ n) (hi' : i'.colLen 0 ≤ n)
    (hinj : S.card = n + 1) (h : HasCharge n M β S i s) (h' : HasCharge n M β S i' s') :
    (M : ℤ) ∣ s - s' := by
  have key : ∀ (i : YoungDiagram) (s : ℤ), i.colLen 0 ≤ n → HasCharge n M β S i s →
      ∑ x ∈ S, x = ((∑ j : Fin (n + 1), (β : ℤ) * (j : ℕ) - s : ℤ) : ZMod M) := fun i s hi h => by
    have hinj : Function.Injective (chargePoint n M β i s) := Set.injOn_univ.1 <| by
      rw [← coe_univ, ← card_image_iff, h.2, hinj, card_univ, Fintype.card_fin]
    rw [← h.2, sum_image fun _ _ _ _ e => hinj e]
    simp only [chargePoint, partitionPoint, ← Int.cast_sub]
    rw [← Int.cast_sum]
    congr 1
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← card_eq_sum_fin (hi.trans n.le_succ)]
    have := Int.mul_ediv_cancel' h.1
    push_cast
    linarith
  have := (key i s hi h).symm.trans (key i' s' hi' h')
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  convert this using 1
  ring

end Charge

end DAHA.TypeA

end
