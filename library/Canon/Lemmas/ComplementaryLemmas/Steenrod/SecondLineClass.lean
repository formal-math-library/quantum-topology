/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Steenrod.SecondLine
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The classes of degree two and internal degree `9 · 2 ^ i`

Over an augmented algebra with generating squares and defining Adem relations, all classes of
homological degree two and internal degree `9 · 2 ^ i` are multiples of the product of the classes
of the derivations that are one on the squares of degrees `2 ^ i` and `2 ^ (i + 3)`.

## Main results

* `ComplementaryLemmas.Resolution.exists_eq_smul`: the statement above.
-/

open Finsupp ComplementaryLemmas.MasseyProduct ComplementaryLemmas.Steenrod SteenrodAlgebra
  ComplementaryLemmas.FreeRelation

noncomputable section

namespace ComplementaryLemmas.Resolution

variable {R : Type*} [Ring R] [Algebra (ZMod 2) R] {ε : R →ₐ[ZMod 2] ZMod 2}
  {𝒜 : ℕ → Submodule (ZMod 2) R} {P : MinimalFreeResolution (ZMod 2) R ε 𝒜} {sq : ℕ → R}
  {π : FreeAlgebra (ZMod 2) Generator →ₐ[ZMod 2] R}

/-- The algebra `R` is presented by the squares and the Adem relations. -/
structure IsPresentation (ε : R →ₐ[ZMod 2] ZMod 2) (𝒜 : ℕ → Submodule (ZMod 2) R) (sq : ℕ → R)
    (π : FreeAlgebra (ZMod 2) Generator →ₐ[ZMod 2] R) : Prop extends IsSquares ε sq where
  ker : ∀ f, π f = 0 → ∀ Φ : FreeAlgebra (ZMod 2) Generator →ₗ[ZMod 2] ZMod 2,
    (∀ x y a b, AdemRel 2 a b → Φ (x * a * y) = Φ (x * b * y)) → Φ f = 0
  apply_ι : ∀ x, π (FreeAlgebra.ι _ x) = sq (x.degree 2)
  exists_lift : ∀ n, ∀ a ∈ 𝒜 n,
    ∃ f ∈ homogeneousPart (ZMod 2) (Generator.degree 2) n, π f = a

variable {u : ℕ → Chain P 1} {ω : Chain P 1 →ₗ[ZMod 2] ZMod 2}

/-- A class of internal degree `t` vanishes once its values on the Adem relations are a multiple of
the coefficient of the square of degree `t`. -/
theorem apply_d_eq_zero_of_sub {t : ℕ} (ht : t ≠ 0) (h : IsPresentation ε 𝒜 sq π) (hu₀ : u 0 = 0)
    (hu : ∀ n, n ≠ 0 → coefficient P (P.d 0 (u n)) = sq n)
    (hω : ∀ s, ∀ z : Chain P 1, P.d 0 z = 0 → ω (s • z) = ε s * ω z) {α : ZMod 2}
    (hA : IsAdem t fun b => ω (relationChain ε sq u (t - b) b) -
      α * ((if b = 0 then 1 else 0) + if b = t then 1 else 0))
    {i : {g : ℕ // (g : ℕ∞) < P.rank (1 + 1)}} (hi : P.deg (1 + 1) i = t) :
    ω (P.d 1 (single i 1)) = 0 := by
  by_contra hz
  have hz₁ : ω (P.d 1 (single i 1)) = 1 := Fin.eq_one_of_ne_zero _ hz
  refine hz (apply_d_eq_zero (u := fun n => u n - if n = t then α • P.d 1 (single i 1) else 0) ht
    h.ker h.apply_ι h.exists_lift h.toIsSquares ?_ (fun n hn => ?_) hω ?_ hi)
  · simp [hu₀, ht.symm]
  · have h₁ : P.d 0 (α • P.d 1 (single i 1)) = 0 := by
      rw [LinearMap.map_smul_of_tower, d_d, smul_zero]
    split_ifs
    · rw [map_sub, h₁, sub_zero, hu n hn]
    · rw [sub_zero, hu n hn]
  · have key (b : ℕ) (hb : b ≤ t) : ω (relationChain ε sq (fun n => u n -
        if n = t then α • P.d 1 (single i 1) else 0) (t - b) b) =
          ω (relationChain ε sq u (t - b) b) -
            α * ((if b = 0 then 1 else 0) + if b = t then 1 else 0) := by
      by_cases hb₀ : b = 0
      · subst hb₀
        simp [relationChain, h.zero, hu₀, ht.symm, hz₁]
      · by_cases hbt : b = t
        · subst hbt
          simp [relationChain, h.zero, h.augmentation b ht, hz₁, hb₀]
        · simp [relationChain, h.augmentation b hb₀, hb₀, hbt]
    intro b hb hb'
    simp only [key b hb]
    refine (hA b hb hb').trans (Finset.sum_congr rfl fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [key j (by omega)]

theorem weighted_smul {ψ : R →ₗ[ZMod 2] ZMod 2} (hψ : ∀ a b, ψ (a * b) = ψ a * ε b + ε a * ψ b)
    {s : ℕ} (y : {g : ℕ // (g : ℕ∞) < P.rank s} → ZMod 2) (a : R) (c : Chain P s) :
    weighted ψ y (a • c) = ψ a * weighted ε.toLinearMap y c + ε a * weighted ψ y c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, map_add]; ring
  | single g b => simp [weighted, hψ]; ring

theorem weighted_augmentation_smul {s : ℕ} (y : {g : ℕ // (g : ℕ∞) < P.rank s} → ZMod 2) (a : R)
    (c : Chain P s) :
    weighted ε.toLinearMap y (a • c) = ε a * weighted ε.toLinearMap y c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  | single g b => simp [weighted, mul_left_comm]

theorem weighted_augmentation_derivation {ψ : R →ₗ[ZMod 2] ZMod 2}
    (hψ : ∀ a b, ψ (a * b) = ψ a * ε b + ε a * ψ b) (c : Chain P 1) :
    weighted ε.toLinearMap (fun g => ψ (coefficient P (P.d 0 (single g 1)))) c =
      ψ (coefficient P (P.d 0 c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g b =>
    have h : single g b = b • single g (1 : R) := by simp
    conv_rhs => rw [h, map_smul, map_smul, smul_eq_mul, hψ, augmentation_coefficient_d, mul_zero,
      zero_add]
    simp [weighted, mul_comm]

/-- A class of degree two is given by a functional on `C₁`. -/
theorem exists_functional (w : Cochain P (1 + 1)) : ∃ ω : Chain P 1 →ₗ[ZMod 2] ZMod 2,
    (∀ s, ∀ z : Chain P 1, P.d 0 z = 0 → ω (s • z) = ε s * ω z) ∧
      ∀ v, w v = ω (P.d 1 v) • residue ε 1 := by
  have h₁ (i : {g : ℕ // (g : ℕ∞) < P.rank (1 + 1)}) : ∃ c : ZMod 2,
      w (single i 1) = c • residue ε 1 := by
    obtain ⟨a, ha⟩ : ∃ a, residue ε a = w (single i 1) := Submodule.Quotient.mk_surjective _ _
    exact ⟨ε a, by rw [← ha, ← residue_eq]⟩
  choose c hc using h₁
  have h₂ (v) : w v = weighted ε.toLinearMap c v • residue ε 1 := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
    | single i a =>
      have h : single i a = a • single i (1 : R) := by simp
      rw [h, map_smul, hc, smul_comm, smul_residue, mul_one, residue_eq, smul_smul]
      simp [weighted]
  obtain ⟨ω, hω⟩ : weighted ε.toLinearMap c ∈
      LinearMap.range ((P.d 1).restrictScalars (ZMod 2)).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    have hv' : v ∈ LinearMap.ker (P.d 1) := hv
    rw [P.exact 1] at hv'
    obtain ⟨e, rfl⟩ := hv'
    simp only [weighted, coe_lsum]
    exact Finset.sum_eq_zero fun g _ => by simp [augmentation_d]
  have h₃ (v) : ω (P.d 1 v) = weighted ε.toLinearMap c v := LinearMap.congr_fun hω v
  refine ⟨ω, fun s z hz => ?_, fun v => by rw [h₂, h₃]⟩
  have hz' : z ∈ LinearMap.ker (P.d 0) := hz
  rw [P.exact 0] at hz'
  obtain ⟨v, rfl⟩ := hz'
  rw [← map_smul, h₃, h₃, weighted_augmentation_smul]

/-- **The classes of degree two and internal degree `9 · 2 ^ i`.** -/
theorem exists_eq_smul (i : ℕ) (h : IsPresentation ε 𝒜 sq π) {ψ ψ' : R →ₗ[ZMod 2] ZMod 2}
    (hψ : ∀ a b, ψ (a * b) = ψ a * ε b + ε a * ψ b)
    (hψ' : ∀ a b, ψ' (a * b) = ψ' a * ε b + ε a * ψ' b)
    (hψsq : ∀ a, ψ (sq a) = if a = 2 ^ i then 1 else 0)
    (hψsq' : ∀ a, ψ' (sq a) = if a = 2 ^ (i + 3) then 1 else 0) (w : Cochain P (1 + 1)) :
    ∃ β : ZMod 2, ∀ g, P.deg (1 + 1) g = 9 * 2 ^ i → w (single g 1) =
      (β * weighted ψ (fun g => ψ' (coefficient P (P.d 0 (single g 1)))) (P.d 1 (single g 1))) •
        residue ε 1 := by
  obtain ⟨ω, hω, hw⟩ := exists_functional w
  have hi : 0 < 2 ^ i := by positivity
  have hi' : 2 ^ (i + 3) = 8 * 2 ^ i := by rw [pow_add]; ring
  have hu (n : ℕ) : ∃ c : Chain P 1, (n = 0 → c = 0) ∧
      (n ≠ 0 → coefficient P (P.d 0 c) = sq n) := by
    by_cases hn : n = 0
    · exact ⟨0, fun _ => rfl, fun h => absurd hn h⟩
    · obtain ⟨c, hc⟩ := (coefficient_bijective P).2 (sq n)
      have hc' : c ∈ LinearMap.ker P.aug := by
        rw [LinearMap.mem_ker, aug_eq, hc, residue_eq_zero, h.augmentation n hn]
      rw [P.ker_aug] at hc'
      obtain ⟨v, rfl⟩ := hc'
      exact ⟨v, fun h => absurd h hn, fun _ => hc⟩
  choose u hu₀ hu using hu
  obtain ⟨α, β, hA⟩ := exists_isAdem_sub_relationChain i h.toIsSquares (hu₀ 0 rfl) hu
    (fun s hs z hz => by rw [hω s z hz, hs, zero_mul])
  let ω' : Chain P 1 →ₗ[ZMod 2] ZMod 2 :=
    weighted ψ (fun g => ψ' (coefficient P (P.d 0 (single g 1))))
  have hω' (s : R) (c : Chain P 1) : ω' (s • c) = ψ s * ψ' (coefficient P (P.d 0 c)) +
      ε s * ω' c := by
    rw [weighted_smul hψ, weighted_augmentation_derivation hψ']
  refine ⟨β, fun g hg => ?_⟩
  have h₁ : (ω - β • ω') (P.d 1 (single g 1)) = 0 := by
    refine apply_d_eq_zero_of_sub (by omega) h (hu₀ 0 rfl) hu (fun s z hz => ?_)
      (α := α - β * ω' (u (9 * 2 ^ i))) ?_ hg
    · rw [LinearMap.sub_apply, LinearMap.smul_apply, hω s z hz, hω', hz]
      simp
      ring
    · have key (b : ℕ) (hb : b ≤ 9 * 2 ^ i) : ω' (relationChain ε sq u (9 * 2 ^ i - b) b) =
          (if b = 2 ^ (i + 3) then 1 else 0) +
            ω' (u (9 * 2 ^ i)) * ((if b = 0 then 1 else 0) + if b = 9 * 2 ^ i then 1 else 0) := by
        by_cases hb₀ : b = 0
        · subst hb₀
          rw [if_neg (by omega), if_pos rfl, if_neg (by omega), relationChain, hu₀ 0 rfl, h.zero,
            Nat.sub_zero]
          simp
        · by_cases hbt : b = 9 * 2 ^ i
          · rw [hbt, if_neg (by omega), if_neg (by omega), if_pos rfl, relationChain, Nat.sub_self,
              h.zero, h.augmentation _ (by omega)]
            simp
          · rw [if_neg hb₀, if_neg hbt, relationChain, h.augmentation b hb₀, zero_smul, add_zero,
              hω', hu b hb₀, hψsq, hψsq', h.augmentation _ (by omega)]
            by_cases hb' : b = 2 ^ (i + 3)
            · rw [if_pos hb', if_pos (by omega)]
              simp
            · simp [hb']
      have key' (b : ℕ) (hb : b ≤ 9 * 2 ^ i) :
          (ω - β • ω') (relationChain ε sq u (9 * 2 ^ i - b) b) - (α - β * ω' (u (9 * 2 ^ i))) *
            ((if b = 0 then 1 else 0) + if b = 9 * 2 ^ i then 1 else 0) =
          ω (relationChain ε sq u (9 * 2 ^ i - b) b) -
            α * ((if b = 0 then 1 else 0) + if b = 9 * 2 ^ i then 1 else 0) -
              β * if b = 2 ^ (i + 3) then 1 else 0 := by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, key b hb, smul_eq_mul]
        ring
      intro b hb hb'
      simp only [key' b hb]
      refine (hA b hb hb').trans (Finset.sum_congr rfl fun j hj => ?_)
      rw [Finset.mem_range] at hj
      rw [key' j (by omega)]
  rw [LinearMap.sub_apply, sub_eq_zero] at h₁
  rw [hw, h₁]
  rfl

end ComplementaryLemmas.Resolution
