/-
The Macdonald polynomials of SU(N) in the space of the torus.
-/
import Canon.DAHA.TypeA.RefinedChernSimons
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Charge
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.ChargePoints

/-!
# The vectors of a charge

For each charge `s` the Macdonald polynomial of a diagram of `SU(N)` times the power of `X_1 ⋯ X_N`
that has the degree `s` is a vector of the space of the torus.  The Fourier transform, the twist and
the symmetric functions of the `Y` act on these vectors by the matrices of `SU(N)`.

## Main results

* `DAHA.TypeA.fourier_chargeVector`: the Fourier transform of the vectors of a charge.
* `DAHA.TypeA.twist_chargeVector`: the twist on the vectors of a charge.
* `DAHA.TypeA.yLaurent_chargeVector`: a symmetric function of the `Y` on them.
-/

noncomputable section

open MvPolynomial Finset

namespace DAHA.TypeA

/-! ### Values at the points of a charge -/

section Values

variable {K : Type*} [Field K] {n M β : ℕ} {q v : Kˣ}

/-- The value of the inverted variables. -/
theorem evalPoint_invertVars_eq (x : Fin (n + 1) → Kˣ) (f : Laurent K n) :
    evalPoint x (invertVars f) = evalPoint (fun j => (x j)⁻¹) f := by
  refine AlgHom.congr_fun (φ₁ := (evalPoint x).comp (invertVars (K := K) (n := n)).toAlgHom)
    (φ₂ := evalPoint fun j => (x j)⁻¹) (laurent_algHom_ext fun j => ?_) f
  show evalPoint x (invertVars (mon (eps j))) = _
  rw [invertVars_mon, evalPoint_mon_eps, evalPoint_mon,
    Fintype.prod_eq_single j (fun i hi => by simp [eps, hi])]
  simp [eps]

/-- The sum of the powers of a root of unity over one residue class. -/
theorem sum_range_residue_zpow {N : ℕ} (hM : 0 < M) {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ (N * M))
    (s₀ d : ℤ) :
    ∑ s ∈ range (N * M), (if (M : ℤ) ∣ s - s₀ then ((ζ ^ (s * d) : Kˣ) : K) else 0) =
      if (N : ℤ) ∣ d then N * ((ζ ^ (s₀ * d) : Kˣ) : K) else 0 := by
  have hM0 : (M : ℤ) ≠ 0 := by omega
  have hone : ∀ x : ℤ, ζ ^ ((N * M : ℕ) * x : ℤ) = 1 := fun x => by
    rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  have hfold : ∀ (L : ℕ) (g : ℤ → K), ∑ s ∈ range (L * M), (if (M : ℤ) ∣ s then g s else 0) =
      ∑ t ∈ range L, g (M * t) := fun L g => by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
      congr 1
      rw [sum_eq_single_of_mem 0 (mem_range.2 hM) fun s hs hne => if_neg fun hd => ?_]
      · rw [if_pos (by push_cast; exact ⟨L, by ring⟩)]
        congr 1
        push_cast
        ring
      · push_cast at hd
        rw [dvd_add_right (dvd_mul_left _ _)] at hd
        have := Int.le_of_dvd (by omega) hd
        have := mem_range.1 hs
        omega
  have hshift := Charge.sum_range_shift (L := N * M)
    (f := fun s : ℤ => if (M : ℤ) ∣ s - s₀ then ((ζ ^ (s * d) : Kˣ) : K) else 0) (fun s => by
      have h1 : s + (N * M : ℕ) - s₀ = (s - s₀) + M * N := by push_cast; ring
      refine if_congr (by rw [h1, dvd_add_left (dvd_mul_right _ _)]) ?_ rfl
      rw [add_mul, zpow_add, hone, mul_one]) s₀
  rw [← hshift, sum_congr rfl fun s _ => by
    rw [add_sub_cancel_right], hfold N fun s => ((ζ ^ ((s + s₀) * d) : Kˣ) : K)]
  have hterm : ∀ t : ℕ, ((ζ ^ ((M * t + s₀) * d) : Kˣ) : K) =
      ((ζ ^ (s₀ * d) : Kˣ) : K) * ((ζ ^ (M * d) : Kˣ) : K) ^ t := fun t => by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
    congr 2
    ring
  simp only [hterm, ← mul_sum]
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [show (M : ℤ) * (N * c) = (N * M : ℕ) * c by push_cast; ring, hone]
    simp [mul_comm]
  · have hne : ((ζ ^ (M * d) : Kˣ) : K) ≠ 1 := fun h1 => h (by
      rw [Units.val_eq_one, hζ.zpow_eq_one_iff_dvd] at h1
      push_cast at h1
      rwa [mul_comm (N : ℤ), mul_dvd_mul_iff_left hM0] at h1)
    have hg := geom_sum_mul ((ζ ^ (M * d) : Kˣ) : K) N
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      show (M : ℤ) * d * N = (N * M : ℕ) * d by push_cast; ring, hone, Units.val_one, sub_self,
      mul_eq_zero, sub_eq_zero, or_iff_left hne] at hg
    rw [hg, mul_zero]

/-- A translation of the residues does not change the weight of their set. -/
theorem setWeight_image_sub [NeZero M] (p : Fin (n + 1) → ZMod M) (c : ZMod M) :
    setWeight (K := K) q β n (univ.image fun j => p j - c) = setWeight q β n (univ.image p) := by
  classical
  have h1 : ∀ p : Fin (n + 1) → ZMod M, IsAdmissiblePoint β (fun j => p j - c) ↔
      IsAdmissiblePoint β p := fun p => by
    simp only [IsAdmissiblePoint, sub_sub_sub_cancel_right]
  have h2 : ∀ p : Fin (n + 1) → ZMod M, univ.image (fun j => p j - c) =
      (univ.image p).image (· - c) := fun p => by rw [image_image]; rfl
  have hinj : Function.Injective fun S : Finset (ZMod M) => S.image (· - c) :=
    Finset.image_injective (sub_left_injective (b := c))
  rw [setWeight, setWeight, ← filter_filter, ← filter_filter, sum_filter, sum_filter, sum_filter,
    sum_filter]
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.subRight c) _ _ fun p' => ?_).symm
  have e : (Equiv.piCongrRight fun _ => Equiv.subRight c) p' =
      fun j : Fin (n + 1) => p' j - c := rfl
  rw [e, h1, h2 p', h2 p]
  have h3 : (univ.image p').image (· - c) = (univ.image p).image (· - c) ↔
      univ.image p' = univ.image p := hinj.eq_iff
  simp only [h3]
  congr 2
  simp only [pointWeight, sub_sub_sub_cancel_right]

end Values

/-! ### Macdonald polynomials at a level -/

section Level

variable {n k β : ℕ} {r v z : ℂˣ}

/-- A specialised Macdonald polynomial is homogeneous. -/
theorem IsMacdonaldSpecialization.sum_eq_card {μ : YoungDiagram} {Q : Laurent ℂ n}
    (h : IsMacdonaldSpecialization r v μ Q) (a : Exponent n) (ha : Q.coeff a ≠ 0) :
    ∑ j, a j = μ.card := by
  obtain ⟨R, V, G, -, -, hG, hQ⟩ := h
  have hne : G.coeff a ≠ 0 := fun h0 => ha ((h0 ▸ hQ a).unique (by
    simpa using isRationalValue_algebraMap (k := ℚ) ![(r : ℂ), (v : ℂ)] 0))
  rw [(hG.triangular a hne).2.2, partialSum, YoungDiagram.card_eq_sum hG.length_le, Nat.cast_sum]

/-- A diagram with a specialised Macdonald polynomial has at most `N` rows. -/
theorem IsMacdonaldSpecialization.length_le {μ : YoungDiagram} {Q : Laurent ℂ n}
    (h : IsMacdonaldSpecialization r v μ Q) : μ.colLen 0 ≤ n + 1 := by
  obtain ⟨_, _, _, _, _, hG, _⟩ := h
  exact hG.length_le

/-- The coordinates of the point `q^λ t^ρ`. -/
def weightCoord (n : ℕ) (r v z : ℂˣ) (μ : YoungDiagram) : Fin (n + 1) → ℂˣ :=
  fun j => r ^ (2 * μ.rowLen j) * v ^ ((n : ℤ) - 2 * j) / z ^ (2 * μ.card)

/-- The value at a weight as the value at a point. -/
theorem valueAtWeight_eq (μ : YoungDiagram) :
    (valueAtWeight r v z μ : Laurent ℂ n →ₐ[ℂ] ℂ) = evalPoint (weightCoord n r v z μ) :=
  rfl

/-- The product of the coordinates of `t^ρ`. -/
theorem prod_zpow_rho (v : ℂˣ) : ∏ j : Fin (n + 1), v ^ ((n : ℤ) - 2 * j) = 1 := by
  have h := evalRho_fullPower (K := ℂ) (n := n) (v := v) (-1)
  simp only [coe_fullPower, mon, evalRho_single, one_mul, Units.val_eq_one, rhoScalar] at h
  rw [← h]
  have hz : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℤ),
      ∏ j ∈ s, v ^ f j = v ^ ∑ j ∈ s, f j := fun s f => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]
  rw [hz]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- The value of a symmetric polynomial at the weight of the vacuum. -/
theorem valueAtWeight_bot {f : Laurent ℂ n} (hf : ∀ i : Fin n, simpleSwap i f = f) :
    valueAtWeight r v z ⊥ f = evalRho v f := by
  refine algHom_apply_eq_of_symmetric hf Fin.revPerm fun j => ?_
  rw [valueAtWeight_eq, evalPoint_mon_eps, mon, evalRho_single, one_mul, rhoScalar,
    Finset.sum_eq_single (Fin.revPerm j) (fun i _ h => by
      rw [eps, Pi.single_eq_of_ne h, mul_zero]) (by simp)]
  congr 1
  have hj := j.is_le
  have h0 : (⊥ : YoungDiagram).card = 0 := rfl
  simp [weightCoord, eps, Fin.val_rev, Nat.cast_sub hj, rowLen_bot, h0]
  ring_nf

variable (hz : z ^ (n + 1) = r)
include hz

/-- The product of all variables is `1` at the weights of `SU(N)`. -/
theorem valueAtWeight_fullPower {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1) (m : ℤ) :
    valueAtWeight r v z μ (fullPower ℂ n m : Laurent ℂ n) = 1 := by
  rw [valueAtWeight_eq, evalPoint_fullPower]
  have h : ∏ j, weightCoord n r v z μ j = 1 := by
    simp only [weightCoord, Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_zpow_rho,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one]
    rw [Finset.prod_pow_eq_pow_sum, ← mul_sum, Fin.sum_univ_eq_sum_range,
      ← YoungDiagram.card_eq_sum hμ, ← hz, ← pow_mul, ← pow_mul, mul_comm (n + 1), div_self']
  rw [h, one_zpow, Units.val_one]

/-- **The value at the point of a charge.** -/
theorem evalPoint_chargePoint (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
    {i : YoungDiagram} {s : ℤ} (h : (n + 1 : ℤ) ∣ s - i.card) (f : Laurent ℂ n) :
    evalPoint (pointCoord (r ^ 2) v (chargePoint n (k + β * (n + 1)) β i s)) (invertVars f) =
      evalPoint (fun j => z ^ (2 * s) * weightCoord n r v z i j) f := by
  rw [evalPoint_invertVars_eq]
  congr 2
  funext j
  have hq := hL.isPrimitiveRoot_sq
  have hs := Int.mul_ediv_cancel' h
  rw [pointCoord, chargePoint, partitionPoint, ← Int.cast_sub, pow_val_eq_zpow hq.pow_eq_one,
    weightCoord, hL.root_eq, ← hz]
  simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_neg]
  congr 1
  push_cast
  linear_combination 2 * hs

/-- A homogeneous polynomial at the point of a charge. -/
theorem evalPoint_chargePoint_of_degree (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
    {i : YoungDiagram} {s d : ℤ} (h : (n + 1 : ℤ) ∣ s - i.card) {f : Laurent ℂ n}
    (hf : ∀ a, f.coeff a ≠ 0 → ∑ j, a j = d) :
    evalPoint (pointCoord (r ^ 2) v (chargePoint n (k + β * (n + 1)) β i s)) (invertVars f) =
      ((z ^ (2 * s * d) : ℂˣ) : ℂ) * valueAtWeight r v z i f := by
  rw [evalPoint_chargePoint hz hL h, evalPoint_mul_of_degree hf, valueAtWeight_eq, ← zpow_mul]

end Level

/-! ### The vectors of a charge -/

section Vectors

variable {n k β : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ n}

/-- The class of the homogeneous polynomial of degree `s` that is the Macdonald polynomial of `i`
times a power of `X_1 ⋯ X_N`. -/
def chargeVector (r v : ℂˣ) (M : B → symmetricLaurent ℂ n) (i : B) (s : ℤ) : TorusSpace n r v :=
  if (n + 1 : ℤ) ∣ s - i.1.card then
    Submodule.Quotient.mk (fullPower ℂ n ((s - i.1.card) / (n + 1)) * M i) else 0

variable (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
  (hB : ∀ i : B, i.1.colLen 0 ≤ n ∧ i.1.rowLen 0 ≤ k)
  (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))

include hL hB hM in
/-- The vector of a charge is an eigenvector at the point of the charge. -/
theorem isPointEigenvector_chargePoint (i : B) (s : ℤ) :
    IsPointEigenvector (r ^ 2) v (chargePoint n (k + β * (n + 1)) β i.1 s)
      ((fullPower ℂ n ((s - i.1.card) / (n + 1)) * M i : symmetricLaurent ℂ n) : Laurent ℂ n) :=
  ((hM i).isPointEigenvector hL ((hB i).1.trans n.le_succ)
    ((hB i).2.trans (Nat.le_add_left _ _))).fullPower_mul hL.isPrimitiveRoot_sq.pow_eq_one _

include hL hB in
/-- An order of the point of a charge is admissible. -/
theorem exists_perm_isAdmissiblePoint_chargePoint (i : B) (s : ℤ) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      IsAdmissiblePoint β (chargePoint n (k + β * (n + 1)) β i.1 s ∘ σ) := by
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_partitionPoint (n := n) hL.lt_order (μ := i.1)
    (by have := (hB i).2; omega)
  refine ⟨σ, fun a b hab => ?_⟩
  have := hσ a b hab
  simpa only [Function.comp_apply, chargePoint, sub_sub_sub_cancel_right] using this

variable {e : TorusSpace n r v ≃ₗ[ℂ] ({S // S ∈ admissibleSets n (k + β * (n + 1)) β} → ℂ)}
  (he : ∀ g, e (Submodule.Quotient.mk g) = pointCoefficient r v β (k + β * (n + 1)) g)

include hL hB hM he in
open Classical in
/-- **The coordinates of the vector of a charge.** -/
theorem coordinate_chargeVector (i : B) (s : ℤ)
    (S : {S // S ∈ admissibleSets n (k + β * (n + 1)) β}) :
    e (chargeVector r v M i s) S = if HasCharge n (k + β * (n + 1)) β S.1 i.1 s then
      evalRho v (M i : Laurent ℂ n) else 0 := by
  rw [chargeVector]
  by_cases h : (n + 1 : ℤ) ∣ s - i.1.card
  · obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_chargePoint hL hB i s
    rw [if_pos h, he,
      ((isPointEigenvector_chargePoint hL hB hM i s).comp_perm σ).pointCoefficient_eq
      hL.beta_pos hL.isPrimitiveRoot_sq hσ, Pi.smul_apply, Pi.single_apply, Subalgebra.coe_mul,
      map_mul, evalRho_fullPower, one_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    have himage : univ.image (chargePoint n (k + β * (n + 1)) β i.1 s ∘ σ) =
        univ.image (chargePoint n (k + β * (n + 1)) β i.1 s) := by
      rw [← image_image, image_univ_of_surjective σ.surjective]
    rw [HasCharge, and_iff_right h, Subtype.ext_iff, ← himage, eq_comm]
  · rw [if_neg h, if_neg fun h' => h h'.1, map_zero, Pi.zero_apply]

variable (hz : z ^ (n + 1) = r) (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))))
  (hBall : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k) (hn : 1 ≤ n)
  {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
  (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p))

include hL hB hM in
/-- The weight of a set of residues through one of its diagrams. -/
theorem setWeight_eq_of_hasCharge {S : Finset (ZMod (k + β * (n + 1)))} {i : B} {s : ℤ}
    (h : HasCharge n (k + β * (n + 1)) β S i.1 s) :
    setWeight (r ^ 2) β n S = pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) *
      (evalRho v (M i : Laurent ℂ n) ^ 2 / macdonaldNormRatio n β (r ^ 2) i.1) := by
  obtain ⟨Q, hQ, hev, -, hw⟩ := exists_isMacdonaldSpecialization hL
    ((hB i).1.trans n.le_succ) ((hB i).2.trans (Nat.le_add_left _ _))
  rw [← (hM i).unique hQ] at hw hev
  rw [← h.2]
  have h1 : univ.image (chargePoint n (k + β * (n + 1)) β i.1 s) = univ.image fun j =>
    partitionPoint n (k + β * (n + 1)) β i.1 j - (((s - i.1.card) / (n + 1) : ℤ) : ZMod _) := rfl
  rw [h1, setWeight_image_sub, ← div_mul_cancel₀ (setWeight (r ^ 2) β n _) hev.2.1, hw]
  ring

include hL hB hM he hz hζ hBall hn hE in
/-- **The Fourier transform of the vectors of a charge.** -/
theorem fourier_chargeVector {F : Module.End ℂ (TorusSpace n r v)}
    (hF : InducesOnTorus (fourierMap (r ^ 2) v β E) F) (j : B) (s : ℤ) :
    ((n + 1 : ℕ) : ℂ) • F (chargeVector r v M j s) =
      ∑ s' ∈ range ((n + 1) * (k + β * (n + 1))), ((z ^ (2 * s' * s) : ℂˣ) : ℂ) •
        ∑ i : B, (pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) *
          (valueAtWeight r v z ⊥ (M i : Laurent ℂ n) * valueAtWeight r v z i (M j : Laurent ℂ n) /
            macdonaldNormRatio n β (r ^ 2) i.1)) • chargeVector r v M i s' := by
  classical
  have hq := hL.isPrimitiveRoot_sq
  refine e.injective (funext fun S => ?_)
  obtain ⟨p, hp, hpS⟩ := mem_image.1 S.2
  replace hp := (mem_filter.1 hp).2
  obtain ⟨s₀, hs₀⟩ := exists_hasCharge hn hL.beta_pos hL.level_pos rfl S.2
  have hcard : S.1.card = n + 1 := by
    rw [← hpS, card_image_of_injective _ (hp.injective hL.beta_pos), card_univ, Fintype.card_fin]
  set c := pointWeight (K := ℂ) (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β)
  set w := setWeight (K := ℂ) (r ^ 2) β n S.1 with hw
  -- the value at the set through any of its diagrams
  have hval : ∀ (i : B) (s' : ℤ) (f : Laurent ℂ n) (d : ℤ), (∀ i, simpleSwap i f = f) →
      (∀ a, f.coeff a ≠ 0 → ∑ j, a j = d) → HasCharge n (k + β * (n + 1)) β S.1 i.1 s' →
      evalPoint (pointCoord (r ^ 2) v p) (invertVars f) =
        ((z ^ (2 * s' * d) : ℂˣ) : ℂ) * valueAtWeight r v z i f := fun i s' f d hf hd h => by
    rw [← evalPoint_chargePoint_of_degree hz hL h.1 hd]
    exact evalPoint_eq_of_image_eq (hp.injective hL.beta_pos) (hpS.trans h.2.symm)
      (simpleSwap_invertVars hf)
  have hinner : ∀ s' : ℤ, ∑ i : B, (c * (valueAtWeight r v z ⊥ (M i : Laurent ℂ n) *
      valueAtWeight r v z i (M j : Laurent ℂ n) / macdonaldNormRatio n β (r ^ 2) i.1)) *
        e (chargeVector r v M i s') S =
      if ((k + β * (n + 1) : ℕ) : ℤ) ∣ s' - s₀ then ((z ^ (-(2 * s' * j.1.card)) : ℂˣ) : ℂ) *
        (w * evalPoint (pointCoord (r ^ 2) v p) (invertVars (M j : Laurent ℂ n))) else 0 :=
    fun s' => by
      simp only [coordinate_chargeVector hL hB hM he]
      split_ifs with hd
      · obtain ⟨t, ht⟩ := hd
        obtain ⟨i, hi, h⟩ := hs₀ t
        rw [← ht, add_sub_cancel] at h
        obtain ⟨i, rfl⟩ : ∃ i' : B, i'.1 = i := ⟨⟨i, (hBall i).2 hi⟩, rfl⟩
        rw [sum_eq_single i (fun i' _ hne => ?_) (by simp), if_pos h,
          hval i s' _ j.1.card (mem_symmetricLaurent.1 (M j).2) (hM j).sum_eq_card h, hw,
          setWeight_eq_of_hasCharge hL hB hM h, valueAtWeight_bot (mem_symmetricLaurent.1 (M i).2)]
        · have h1 : ((z ^ (-(2 * s' * j.1.card)) : ℂˣ) : ℂ) * ((z ^ (2 * s' * j.1.card) : ℂˣ) : ℂ) =
              1 := by
            rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
          linear_combination (-(c * evalRho v (M i : Laurent ℂ n) ^ 2 *
            valueAtWeight r v z i (M j : Laurent ℂ n) / macdonaldNormRatio n β (r ^ 2) i.1)) * h1
        · rw [if_neg fun h' => hne (Subtype.ext (h'.unique hL.beta_pos rfl (hB i') hi h)), mul_zero]
      · refine sum_eq_zero fun i _ => ?_
        rw [if_neg fun h => hd ?_, mul_zero]
        obtain ⟨i₀, hi₀, h₀⟩ := hs₀ 0
        rw [mul_zero, add_zero] at h₀
        exact h.dvd_sub (hB i).1 hi₀.1 hcard h₀
  set φ : ℂ := evalPoint (pointCoord (r ^ 2) v p) (invertVars (M j : Laurent ℂ n)) with hφ
  have hright : ∀ s' : ℤ, ((z ^ (2 * s' * s) : ℂˣ) : ℂ) *
      (if ((k + β * (n + 1) : ℕ) : ℤ) ∣ s' - s₀ then ((z ^ (-(2 * s' * j.1.card)) : ℂˣ) : ℂ) *
        (w * φ) else 0) = (w * φ) * if ((k + β * (n + 1) : ℕ) : ℤ) ∣ s' - s₀ then
          (((z ^ 2) ^ (s' * (s - j.1.card)) : ℂˣ) : ℂ) else 0 := fun s' => by
    split_ifs
    · rw [← mul_assoc, ← Units.val_mul, ← zpow_add, mul_comm, ← zpow_natCast z 2, ← zpow_mul]
      congr 3
      push_cast
      ring
    · simp
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_apply,
    sum_congr rfl fun s' _ => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_apply,
        sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul], hinner, hright],
    ← mul_sum, sum_range_residue_zpow (Nat.pos_of_ne_zero (NeZero.ne _)) hζ, chargeVector]
  simp only [Nat.cast_add n 1, Nat.cast_one]
  split_ifs with hd
  · obtain ⟨g, hg, hFg⟩ := hF (fullPower ℂ n ((s - j.1.card) / (n + 1)) * M j)
    obtain ⟨i₀, hi₀, h₀⟩ := hs₀ 0
    rw [mul_zero, add_zero] at h₀
    obtain ⟨i₀, rfl⟩ : ∃ i' : B, i'.1 = i₀ := ⟨⟨i₀, (hBall i₀).2 hi₀⟩, rfl⟩
    have hS : S = ⟨univ.image p, image_mem_admissibleSets hp⟩ := Subtype.ext hpS.symm
    rw [hFg, he, hS, pointCoefficient_fourierMap hE hL.beta_pos hq
      (mem_symmetricLaurent.1 (fullPower ℂ n _ * M j).2) hg hp, hpS, Subalgebra.coe_mul,
      map_mul, map_mul, ← hφ, hval i₀ s₀ (fullPower ℂ n ((s - j.1.card) / (n + 1)) : Laurent ℂ n)
        (s - j.1.card) (mem_symmetricLaurent.1 (fullPower ℂ n _).2) (fun a ha => ?_) h₀,
      valueAtWeight_fullPower hz ((hB i₀).1.trans n.le_succ), ← hw,
      show (z ^ 2) ^ (s₀ * (s - j.1.card)) = z ^ (2 * s₀ * (s - j.1.card)) by
        rw [← zpow_natCast z 2, ← zpow_mul, ← mul_assoc, Nat.cast_ofNat]]
    · ring
    · obtain rfl : a = fun _ => (s - j.1.card) / (n + 1) := by
        by_contra hne
        exact ha (by simp [coe_fullPower, mon, Ne.symm hne])
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact Int.mul_ediv_cancel' hd
  · simp

end Vectors

/-! ### The operators on the vectors of a charge -/

section Twist

variable {n k β : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ n}

/-- The Gaussian with the parameter `r^(1-m)` is well defined modulo `m`. -/
theorem gaussian_periodic_sub {K : Type*} [Field K] (m : ℕ) (r : Kˣ) :
    (r ^ (1 - (m : ℤ))) ^ m * (r ^ 2) ^ m.choose 2 = 1 := by
  have h : ((2 * m.choose 2 : ℕ) : ℤ) = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    cases m <;> simp
  rw [← zpow_natCast (r ^ (1 - (m : ℤ))), ← zpow_mul, ← pow_mul, ← zpow_natCast r, h, ← zpow_add,
    show (1 - (m : ℤ)) * m + m * (m - 1) = 0 by ring, zpow_zero]

/-- The factor of the Gaussian at an integer. -/
theorem gaussianFactor_intCast {K : Type*} [Field K] {m : ℕ} [NeZero m] {r : Kˣ}
    (hq : (r ^ 2) ^ m = 1) (a : ℤ) :
    gaussianFactor (r ^ 2) (r ^ (1 - (m : ℤ))) (a : ZMod m) = r ^ (a ^ 2 - m * a) := by
  have step : ∀ a : ℤ, gaussianFactor (r ^ 2) (r ^ (1 - (m : ℤ))) ((a + 1 : ℤ) : ZMod m) =
      gaussianFactor (r ^ 2) (r ^ (1 - (m : ℤ))) (a : ZMod m) *
        r ^ (2 * a + (1 - (m : ℤ))) := fun a => by
    rw [gaussianFactor_eq (gaussian_periodic_sub m r), Int.cast_add, Int.cast_one,
      add_sub_cancel_right, pow_val_eq_zpow hq, zpow_add r, zpow_mul r, ← zpow_natCast r 2,
      Nat.cast_ofNat]
  induction a with
  | zero => simp [gaussianFactor]
  | succ a ih =>
    rw [step, ih, ← zpow_add]
    congr 1
    ring
  | pred a ih =>
    have h := step (-a - 1)
    rw [sub_add_cancel, ih] at h
    refine mul_right_cancel (h.symm.trans ?_)
    rw [← zpow_add]
    congr 1
    ring

/-- The sum of the coordinates of `2 ρ`. -/
theorem sum_rho (n : ℕ) : ∑ j : Fin (n + 1), ((n : ℤ) - 2 * (j : ℕ)) = 0 := by
  have h : ∀ m : ℕ, ∑ j ∈ range m, ((n : ℤ) - 2 * (j : ℕ)) = m * (n + 1 - m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (n : ℤ) - 2 * (j : ℕ)) (n + 1), h]
  push_cast
  ring

/-- The eigenvalue `q^((λ, λ) / 2) t^((λ, ρ))` at the weight `λ` of a diagram. -/
def weightEigenvalue (n : ℕ) (r v z : ℂˣ) (μ : YoungDiagram) : ℂˣ :=
  r ^ (∑ j : Fin (n + 1), μ.rowLen j ^ 2) *
    v ^ (∑ j : Fin (n + 1), ((n : ℤ) - 2 * j) * μ.rowLen j) / z ^ μ.card ^ 2

variable (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
  (hB : ∀ i : B, i.1.colLen 0 ≤ n ∧ i.1.rowLen 0 ≤ k)
  (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))
  {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
  (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p))
  (hz : z ^ (n + 1) = r)

include hL hB hM hE hz in
/-- **The twist on the vectors of a charge.** -/
theorem twist_chargeVector {W : Module.End ℂ (TorusSpace n r v)}
    (hW : InducesOnTorus (twistMap (r ^ 2) v (r ^ (1 - ((k + β * (n + 1) : ℕ) : ℤ))) β E) W) (i : B)
    (s : ℤ) :
    W (chargeVector r v M i s) =
      ((r ^ (-∑ j : Fin (n + 1), (β : ℤ) * ((n : ℤ) - j) * (k + β + β * j)) *
        (z ^ s ^ 2 * (r ^ (k + β)) ^ (-s) * weightEigenvalue n r v z i) : ℂˣ) : ℂ) •
          chargeVector r v M i s := by
  rw [chargeVector]
  split_ifs with hd
  · have hq := hL.isPrimitiveRoot_sq
    obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_chargePoint hL hB i s
    rw [twist_apply_eigenvector hL.beta_pos hL.lt_order hq hL.sq_root hE hW hσ
      ((isPointEigenvector_chargePoint hL hB hM i s).comp_perm σ)]
    congr 1
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp σ fun j => ((gaussianFactor (r ^ 2) (r ^ (1 - ((k + β * (n + 1) : ℕ) : ℤ)))
      (((β * n : ℕ) : ZMod (k + β * (n + 1))) -
        chargePoint n (k + β * (n + 1)) β i.1 s j) : ℂˣ) : ℂ), ← Units.coe_prod]
    congr 1
    set m := (s - i.1.card : ℤ) / (n + 1) with hm
    have hs : s = i.1.card + (n + 1) * m := by
      rw [hm, Int.mul_ediv_cancel' hd, add_sub_cancel]
    have hj : ∀ j : Fin (n + 1), ((β * n : ℕ) : ZMod (k + β * (n + 1))) -
        chargePoint n (k + β * (n + 1)) β i.1 s j =
          ((i.1.rowLen j + β * (n - j) + m : ℤ) : ZMod _) := fun j => by
      rw [chargePoint_eq, ← hm]
      push_cast
      ring
    rw [prod_congr rfl fun j _ => by rw [hj, gaussianFactor_intCast hq.pow_eq_one]]
    have hprod : ∀ (t : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℤ),
        ∏ j ∈ t, r ^ f j = r ^ ∑ j ∈ t, f j := fun t f => by
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]
    have hcard := card_eq_sum_fin ((hB i).1.trans n.le_succ)
    have hsum : ∑ j : Fin (n + 1), (((i.1.rowLen j : ℤ) + β * (n - j) + m) ^ 2 -
        ((k + β * (n + 1) : ℕ) : ℤ) * (i.1.rowLen j + β * (n - j) + m)) =
        -(∑ j : Fin (n + 1), (β : ℤ) * ((n : ℤ) - j) * (k + β + β * j)) +
          ∑ j : Fin (n + 1), (i.1.rowLen j : ℤ) ^ 2 +
          β * ∑ j : Fin (n + 1), ((n : ℤ) - 2 * j) * i.1.rowLen j +
          (2 * m * i.1.card + (n + 1) * m ^ 2) - (k + β) * s := by
      rw [sum_congr rfl fun (j : Fin (n + 1)) _ =>
        show ((i.1.rowLen j : ℤ) + β * (n - j) + m) ^ 2 -
            ((k + β * (n + 1) : ℕ) : ℤ) * (i.1.rowLen j + β * (n - j) + m) =
          -((β : ℤ) * ((n : ℤ) - j) * (k + β + β * j)) + (i.1.rowLen j : ℤ) ^ 2 +
            β * (((n : ℤ) - 2 * j) * i.1.rowLen j) + (2 * m - (k + β)) * i.1.rowLen j +
              β * m * ((n : ℤ) - 2 * (j : ℕ)) + (m ^ 2 - (k + β) * m) by
          push_cast
          ring]
      simp only [sum_add_distrib, sum_neg_distrib, ← mul_sum, sum_rho, ← hcard, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hs]
      push_cast
      ring
    rw [hprod, hsum, weightEigenvalue, hL.root_eq, ← hz, hs]
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_neg]
    congr 1
    push_cast
    ring
  · rw [map_zero, smul_zero]

include hL hB hM hz in
/-- **A symmetric function of the `Y` on the vectors of a charge.** -/
theorem yLaurent_chargeVector {P : Laurent ℂ n} (hP : ∀ i, simpleSwap i P = P) {d : ℤ}
    (hd : ∀ a, P.coeff a ≠ 0 → ∑ j, a j = d) {D : Module.End ℂ (TorusSpace n r v)}
    (hD : ActsOnTorusSpace (yLaurent (invertVars P) : Algebra n (r ^ 2) v) D) (i : B) (s : ℤ) :
    D (chargeVector r v M i s) =
      (((z ^ (2 * s * d) : ℂˣ) : ℂ) * valueAtWeight r v z i P) • chargeVector r v M i s := by
  rw [chargeVector]
  split_ifs with h
  · obtain ⟨g, hg, hDg⟩ := hD (fullPower ℂ n ((s - i.1.card) / (n + 1)) * M i)
    have hev := (isPointEigenvector_chargePoint hL hB hM i s).2.2 _ (simpleSwap_invertVars hP)
    rw [evalPoint_chargePoint_of_degree hz hL h hd] at hev
    rw [hDg, ← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext (hg.trans hev))
  · rw [map_zero, smul_zero]

end Twist

end DAHA.TypeA

end
