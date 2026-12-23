/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Steenrod.AdamsElement
import Canon.Lemmas.ComplementaryLemmas.Steenrod.SecondLineClass

/-!
# The Massey product `⟨h_{i+1}, h_i, h_{i+2}²⟩` has no indeterminacy

In a minimal resolution of the Steenrod algebra at the prime two, the value of the Massey product
`⟨h_{i+1}, h_i, h_{i+2}²⟩` in internal degree `11 · 2 ^ i` does not depend on the defining system.

## Main results

* `ComplementaryLemmas.Steenrod.adamsC_eq`: the statement above.
-/

open Finsupp SteenrodAlgebra ComplementaryLemmas.MasseyProduct ComplementaryLemmas.Resolution

noncomputable section

namespace ComplementaryLemmas.Steenrod

section General

variable {k : Type*} [CommRing k] {R : Type*} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} {P : MinimalFreeResolution k R ε 𝒜}

/-- Two values of a triple Massey product agree on a chain on which the indeterminacy vanishes. -/
theorem value_eq {x : Cochain P (0 + 1)} {y : Cochain P 1} {z : Cochain P (1 + 1)}
    {yl yl' : P.CocycleLift 1 y} {zl zl' : P.CocycleLift (1 + 1) z} (M : P.MasseyTriple x yl zl)
    (M' : P.MasseyTriple x yl' zl') (hxy : x ∘ₗ yl'.f 1 = 0) {e : Chain P (1 + 1 + 1)}
    (h₁ : ∀ (w : Chain P (1 + 1) →ₗ[R] Chain P 0) (c : Chain P 1),
      P.d 0 c = w (P.d (1 + 1) e) → x c = 0)
    (h₂ : ∀ v : Cochain P 1, v (zl.f 1 e) = 0) (h₃ : ∀ v : Cochain P 1, v (zl'.f 1 e) = 0) :
    MinimalFreeResolution.MasseyTriple.value P M e =
      MinimalFreeResolution.MasseyTriple.value P M' e := by
  obtain ⟨K, hK⟩ := exists_homotopy_zero yl' yl
  obtain ⟨L, L', hL⟩ := exists_homotopy_succ zl' zl 0
  have e₁ : P.d 0 (M.V 0 e) + M.base (P.d (1 + 1) e) = yl.f 0 (zl.f 1 e) :=
    LinearMap.congr_fun M.zero e
  have e₂ : P.d 0 (M'.V 0 e) + M'.base (P.d (1 + 1) e) = yl'.f 0 (zl'.f 1 e) :=
    LinearMap.congr_fun M'.zero e
  have e₃ (c) : P.d 0 (K c) = yl.f 0 c - yl'.f 0 c := LinearMap.congr_fun hK c
  have e₄ : P.d 1 (L' e) + L (P.d (1 + 1) e) = zl.f 1 e - zl'.f 1 e := LinearMap.congr_fun hL e
  have e₅ : x (M.V 0 e) = x (M'.V 0 e) := by
    have h₄ := h₁ (yl'.f 0 ∘ₗ L - M.base + M'.base)
      (M.V 0 e - M'.V 0 e - K (zl.f 1 e) - yl'.f 1 (L' e)) <| by
        have e₆ : P.d 0 (yl'.f 1 (L' e)) = yl'.f 0 (P.d 1 (L' e)) := lift_d yl' 0 (L' e)
        rw [map_sub, map_sub, map_sub, e₃, e₆, eq_sub_of_add_eq e₁, eq_sub_of_add_eq e₂,
          eq_sub_of_add_eq e₄]
        simp only [map_sub, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
        abel
    have h₅ : x (K (zl.f 1 e)) = 0 := h₂ (x ∘ₗ K)
    have h₆ : x (yl'.f 1 (L' e)) = 0 := LinearMap.congr_fun hxy (L' e)
    rwa [map_sub, map_sub, map_sub, h₅, h₆, sub_zero, sub_zero, sub_eq_zero] at h₄
  have e₆ : M.u (zl.f 1 e) = 0 := h₂ M.u
  have e₇ : M'.u (zl'.f 1 e) = 0 := h₃ M'.u
  change x (M.V 0 e) - M.u (zl.f 1 e) = x (M'.V 0 e) - M'.u (zl'.f 1 e)
  rw [e₅, e₆, e₇]

end General

section Two

variable {R : Type*} [Ring R] [Algebra (ZMod 2) R] {ε : R →ₐ[ZMod 2] ZMod 2}
  {𝒜 : ℕ → Submodule (ZMod 2) R} {P : MinimalFreeResolution (ZMod 2) R ε 𝒜}

/-- Weighted values of a functional of one degree on the boundary of a generator. -/
theorem weighted_d_congr {ψ : R →ₗ[ZMod 2] ZMod 2} {m : ℕ}
    (hψ : ∀ n, n ≠ m → ∀ a ∈ 𝒜 n, ψ a = 0) {s q : ℕ}
    {y y' : {g : ℕ // (g : ℕ∞) < P.rank s} → ZMod 2} (hy : ∀ g, P.deg s g = q → y g = y' g)
    {i : {g : ℕ // (g : ℕ∞) < P.rank (s + 1)}} (hi : P.deg (s + 1) i = q + m) :
    weighted ψ y (P.d s (single i 1)) = weighted ψ y' (P.d s (single i 1)) := by
  simp only [weighted, coe_lsum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : P.deg s g = q
  · simp only [hy g hg]
  · have h : ψ (P.d s (single i 1) g) = 0 := by
      rcases P.homogeneous s i g with h | ⟨h, h'⟩
      · rw [h, map_zero]
      · exact hψ _ (by omega) _ h'
    simp [h]

theorem weighted_d_eq_zero {ψ : R →ₗ[ZMod 2] ZMod 2} {m : ℕ}
    (hψ : ∀ n, n ≠ m → ∀ a ∈ 𝒜 n, ψ a = 0) {s q : ℕ}
    {y : {g : ℕ // (g : ℕ∞) < P.rank s} → ZMod 2} (hy : ∀ g, P.deg s g ≠ q → y g = 0)
    {i : {g : ℕ // (g : ℕ∞) < P.rank (s + 1)}} (hi : P.deg (s + 1) i ≠ q + m) :
    weighted ψ y (P.d s (single i 1)) = 0 := by
  simp only [weighted, coe_lsum]
  refine Finset.sum_eq_zero fun g _ => ?_
  by_cases hg : P.deg s g = q
  · have h : ψ (P.d s (single i 1) g) = 0 := by
      rcases P.homogeneous s i g with h | ⟨h, h'⟩
      · rw [h, map_zero]
      · exact hψ _ (by omega) _ h'
    simp [h]
  · simp [hy g hg]

theorem mul_mem_decomposable {a : R}
    (ha : a ∈ LinearMap.ker ε.toLinearMap * LinearMap.ker ε.toLinearMap) (b : R) :
    a * b ∈ LinearMap.ker ε.toLinearMap * LinearMap.ker ε.toLinearMap := by
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => ?_
  · rw [mul_assoc]
    refine Submodule.mul_mem_mul hx ?_
    have hy' : ε y = 0 := hy
    exact (map_mul ε y b).trans (by rw [hy', zero_mul])
  · rw [add_mul]
    exact add_mem hx hy

theorem apply_eq_zero_of_augmentation {s : ℕ} (v : Cochain P s) {c : Chain P s}
    (hc : ∀ g, ε (c g) = 0) : v c = 0 := by
  rw [← c.sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  have h : single g (c g) = c g • single g (1 : R) := by simp
  obtain ⟨a, ha⟩ : ∃ a, residue ε a = v (single g 1) := Submodule.Quotient.mk_surjective _ _
  rw [h, map_smul, ← ha, smul_residue, residue_eq_zero, map_mul, hc, zero_mul]

/-- The product of a class of degree one with a class of internal degree `q` vanishes in internal
degree `q + m` if all elements of degree `m` are decomposable. -/
theorem apply_lift_one_eq_zero {m q : ℕ} (hm : ∀ a ∈ 𝒜 m, ε a = 0 →
      a ∈ LinearMap.ker ε.toLinearMap * LinearMap.ker ε.toLinearMap) {s : ℕ} {z : Cochain P s}
    (hz : ∀ g, P.deg s g ≠ q → z (single g 1) = 0) (zl : P.CocycleLift s z)
    {i : {g : ℕ // (g : ℕ∞) < P.rank (s + 1)}} (hi : P.deg (s + 1) i = q + m) (v : Cochain P 1) :
    v (zl.f 1 (single i 1)) = 0 := by
  have h₁ : coefficient P (P.d 0 (zl.f 1 (single i 1))) ∈
      LinearMap.ker ε.toLinearMap * LinearMap.ker ε.toLinearMap := by
    have e : P.d 0 (zl.f 1 (single i 1)) = zl.f 0 (P.d s (single i 1)) := lift_d zl 0 _
    have e' : P.d s (single i 1) = ∑ g ∈ (P.d s (single i 1)).support,
        P.d s (single i 1) g • single g (1 : R) := by
      conv_lhs => rw [← (P.d s (single i 1)).sum_single, Finsupp.sum]
      simp
    rw [e, e', map_sum, map_sum]
    refine Submodule.sum_mem _ fun g _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    by_cases hg : P.deg s g = q
    · refine mul_mem_decomposable ?_ _
      rcases P.homogeneous s i g with h | ⟨h, h'⟩
      · rw [h]
        exact zero_mem _
      · rw [hi, hg, Nat.add_sub_cancel_left] at h'
        exact hm _ h' (augmentation_d P s _ g)
    · refine Submodule.mul_mem_mul (augmentation_d P s _ g) ?_
      have h : residue ε (coefficient P (zl.f 0 (single g 1))) = 0 := by
        rw [← aug_eq, ← hz g hg]
        exact LinearMap.congr_fun zl.aug_comp _
      exact residue_eq_zero.1 h
  exact apply_eq_zero_of_augmentation v (augmentation_eq_zero_of_mem P h₁)

/-- The product of the classes of two derivations lives in one internal degree. -/
theorem comp_lift_single_eq_zero {ψ ψ' : R →ₗ[ZMod 2] ZMod 2} {m q : ℕ}
    (hψ : ∀ a b, ψ (a * b) = ψ a * ε b + ε a * ψ b) (hm : ∀ n, n ≠ m → ∀ a ∈ 𝒜 n, ψ a = 0)
    (hq : ∀ n, n ≠ q → ∀ a ∈ 𝒜 n, ψ' a = 0) {φ φ' : Cochain P 1}
    (hφ : ∀ u, φ u = ψ (coefficient P (P.d 0 u)) • residue ε 1)
    (hφ' : ∀ u, φ' u = ψ' (coefficient P (P.d 0 u)) • residue ε 1) (l : P.CocycleLift 1 φ')
    {g : {g : ℕ // (g : ℕ∞) < P.rank (1 + 1)}} (hg : P.deg (1 + 1) g ≠ q + m) :
    φ (l.f 1 (single g 1)) = 0 := by
  rw [comp_lift_one hψ hφ l (fun g => hφ' _), weighted_d_eq_zero hm
    (fun g hg => hq _ hg _ (coefficient_d_mem P g)) hg, zero_smul]

/-- A class of degree one annihilates all classes of internal degree `9 · 2 ^ i` if it annihilates
the product of the classes of degrees `2 ^ i` and `2 ^ (i + 3)`. -/
theorem apply_eq_zero_of_isPresentation (i : ℕ) {sq : ℕ → R}
    {π : FreeAlgebra (ZMod 2) Generator →ₐ[ZMod 2] R} (h : IsPresentation ε 𝒜 sq π)
    {ψ ψ' ψ'' : R →ₗ[ZMod 2] ZMod 2} {m : ℕ} (hψ : ∀ a b, ψ (a * b) = ψ a * ε b + ε a * ψ b)
    (hψ' : ∀ a b, ψ' (a * b) = ψ' a * ε b + ε a * ψ' b)
    (hψ'' : ∀ a b, ψ'' (a * b) = ψ'' a * ε b + ε a * ψ'' b)
    (hψsq' : ∀ a, ψ' (sq a) = if a = 2 ^ i then 1 else 0)
    (hψsq'' : ∀ a, ψ'' (sq a) = if a = 2 ^ (i + 3) then 1 else 0)
    (hm : ∀ n, n ≠ m → ∀ a ∈ 𝒜 n, ψ a = 0) {F G : R →ₗ[ZMod 2] R →ₗ[ZMod 2] ZMod 2}
    (hFG : ∀ a b c, ε a = 0 → ε b = 0 → ε c = 0 → ψ a * ψ' b * ψ'' c = F (a * b) c + G a (b * c))
    {φ : Cochain P 1} (hφ : ∀ u, φ u = ψ (coefficient P (P.d 0 u)) • residue ε 1)
    (w : Chain P (1 + 1) →ₗ[R] Chain P 0) {c : Chain P 1}
    {g : {g : ℕ // (g : ℕ∞) < P.rank (1 + 1 + 1)}} (hg : P.deg (1 + 1 + 1) g = 9 * 2 ^ i + m)
    (hc : P.d 0 c = w (P.d (1 + 1) (single g 1))) : φ c = 0 := by
  obtain ⟨β, hβ⟩ := exists_eq_smul i h hψ' hψ'' hψsq' hψsq'' (P.aug ∘ₗ w)
  have h₁ (e) (he : P.deg (1 + 1) e = 9 * 2 ^ i) : ε (coefficient P (w (single e 1))) =
      β * weighted ψ' (fun g => ψ'' (coefficient P (P.d 0 (single g 1)))) (P.d 1 (single e 1)) := by
    refine smul_left_injective (ZMod 2) (residue_one_ne_zero (ε := ε)) ?_
    simp only
    rw [← residue_eq, ← aug_eq]
    exact hβ e he
  have h₂ (y : {g : ℕ // (g : ℕ∞) < P.rank (1 + 1)} → ZMod 2) (e : Chain P (1 + 1)) :
      weighted ψ (fun g => β * y g) e = β * weighted ψ y e := by
    simp [weighted, mul_assoc, Finsupp.sum, Finset.mul_sum]
  rw [hφ, hc, derivation_coefficient hψ w (augmentation_d P (1 + 1) _), weighted_d_congr hm h₁ hg,
    h₂, weighted_weighted_eq_zero hFG, mul_zero, zero_smul]

end Two

theorem power_zero : power 2 0 = 1 := by
  rw [power, RingQuot.mkAlgHom_rel (ZMod 2) AdemRel.power_zero, map_one]

theorem mkAlgHom_ι (x : Generator) : RingQuot.mkAlgHom (ZMod 2) (AdemRel 2)
    (FreeAlgebra.ι (ZMod 2) x) = power 2 (x.degree 2) := by
  cases x with
  | bockstein => exact RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.bockstein_two rfl)
  | power i => rfl

theorem isPresentation : IsPresentation (augmentation 2) (homogeneous 2) (power 2)
    (RingQuot.mkAlgHom (ZMod 2) (AdemRel 2)) where
  zero := power_zero
  augmentation n hn := by rw [augmentation_power, if_neg hn]
  adem a b ha hab := by
    have h := RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.adem_two (p := 2) a b rfl ha hab)
    simp only [map_mul, map_sum, map_smul] at h
    exact h
  ker f hf Φ hΦ := by
    rw [← map_zero Φ]
    exact FreeRelation.apply_eq_of_mkAlgHom_eq hΦ (by rw [hf, map_zero])
  apply_ι := mkAlgHom_ι
  exists_lift n a ha := by
    refine Submodule.span_induction (fun x hx => ?_) ⟨0, zero_mem _, map_zero _⟩
      (fun x y _ _ ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩ => ⟨f + g, add_mem hf hg, by rw [map_add, hf', hg']⟩)
      (fun c x _ ⟨f, hf, hf'⟩ => ⟨c • f, Submodule.smul_mem _ c hf, by rw [map_smul, hf']⟩) ha
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨_, Submodule.subset_span ⟨l, hl, rfl⟩, rfl⟩

theorem derivation_power (j n : ℕ) : derivation j (power 2 n) = if n = 2 ^ j then 1 else 0 :=
  pairing_power_xi_one n _

theorem derivation_eq_zero {j n : ℕ} (hn : n ≠ 2 ^ j) {a : SteenrodAlgebra 2}
    (ha : a ∈ homogeneous 2 n) : derivation j a = 0 := by
  obtain ⟨r, hr⟩ := exists_sub_smul_power_mem ha
  have h : derivation j (a - r • power 2 n) = 0 := pairing_xi_one_eq_zero j hr
  rw [map_sub, map_smul, derivation_power, if_neg hn, smul_zero, sub_zero] at h
  exact h

theorem choose_two_pow_sub_one (n k : ℕ) (hk : k < 2 ^ n) :
    ((2 ^ n - 1).choose k : ZMod 2) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (2 ^ n).choose (k + 1) = (2 ^ n - 1).choose k + (2 ^ n - 1).choose (k + 1) := by
      rw [← Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel Nat.one_le_two_pow]
    have h₁ : ((2 ^ n).choose (k + 1) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.prime_two.dvd_choose_pow k.succ_ne_zero hk.ne)
    rw [h, Nat.cast_add, ih (by omega)] at h₁
    rw [eq_neg_of_add_eq_zero_right h₁]
    rfl

/-- The square of degree `3 · 2 ^ i` is decomposable. -/
theorem power_three_mem (i : ℕ) :
    power 2 (3 * 2 ^ i) ∈ augmentationIdeal * augmentationIdeal := by
  have hi : 0 < 2 ^ i := by positivity
  have h (n : ℕ) (hn : n ≠ 0) : power 2 n ∈ augmentationIdeal := by
    rw [mem_augmentationIdeal, augmentation_power, if_neg hn]
  have h₁ := isPresentation.adem (2 ^ i) (2 ^ (i + 1)) hi (by rw [pow_succ]; omega)
  have h₂ : 2 ^ i + 2 ^ (i + 1) = 3 * 2 ^ i := by rw [pow_succ]; ring
  rw [Finset.sum_range_succ', Nat.sub_zero, mul_zero, Nat.sub_zero, Nat.sub_zero,
    choose_two_pow_sub_one _ _ (by rw [pow_succ]; omega), one_smul, power_zero, mul_one, h₂] at h₁
  rw [← sub_eq_iff_eq_add'.2 h₁]
  refine sub_mem (Submodule.mul_mem_mul (h _ hi.ne') (h _ (by positivity)))
    (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.mul_mem_mul (h _ ?_)
      (h _ k.succ_ne_zero)))
  rw [Finset.mem_range] at hk
  omega

theorem mem_of_mem_homogeneous_three (i : ℕ) {a : SteenrodAlgebra 2}
    (ha : a ∈ homogeneous 2 (3 * 2 ^ i)) : a ∈ augmentationIdeal * augmentationIdeal := by
  obtain ⟨r, hr⟩ := exists_sub_smul_power_mem ha
  rw [← sub_add_cancel a (r • power 2 (3 * 2 ^ i))]
  exact add_mem hr (Submodule.smul_mem _ r (power_three_mem i))

variable (P : MinimalResolution)

/-- The square of an Adams element lives in one internal degree. -/
theorem adamsH_sq_eq_zero (j : ℕ) (l : P.CocycleLift 1 (P.adamsH j))
    {g : {g : ℕ // (g : ℕ∞) < P.rank (1 + 1)}} (hg : P.deg (1 + 1) g ≠ 2 ^ j + 2 ^ j) :
    P.yonedaProduct (P.adamsH j) l (single g 1) = 0 :=
  comp_lift_single_eq_zero (derivation_mul j) (fun _ hn _ => derivation_eq_zero hn)
    (fun _ hn _ => derivation_eq_zero hn) (adamsH_apply P j) (adamsH_apply P j) l hg

/-- The product of `h_{i+1}` with every class of degree two and internal degree `9 · 2 ^ i`
vanishes. -/
theorem adamsH_eq_zero (i : ℕ) (w : Chain P (1 + 1) →ₗ[SteenrodAlgebra 2] Chain P 0)
    {c : Chain P 1} {g : {g : ℕ // (g : ℕ∞) < P.rank (1 + 1 + 1)}}
    (hg : P.deg (1 + 1 + 1) g = 9 * 2 ^ i + 2 ^ (i + 1))
    (hc : P.d 0 c = w (P.d (1 + 1) (single g 1))) : P.adamsH (i + 1) c = 0 :=
  apply_eq_zero_of_isPresentation i isPresentation (derivation_mul (i + 1)) (derivation_mul i)
    (derivation_mul (i + 3)) (derivation_power i) (derivation_power (i + 3))
    (fun _ hn _ => derivation_eq_zero hn) (F := (LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂
      (pairing.flip (DualTwo.xi 2 ^ 2 ^ i)) (derivation (i + 3))) (G := 0)
    (fun a b c ha hb _ => by
      have h := pairing_mul_xi_two i ha hb
      simp only [LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply', h,
        LinearMap.zero_apply, add_zero]
      rfl)
    (adamsH_apply P (i + 1)) w hg hc

theorem value_single_eq (i : ℕ) {yl yl' : P.CocycleLift 1 (P.adamsH i)} {z z' : Cochain P (1 + 1)}
    {zl : P.CocycleLift (1 + 1) z} {zl' : P.CocycleLift (1 + 1) z'}
    (M : P.MasseyTriple (P.adamsH (i + 1)) yl zl) (M' : P.MasseyTriple (P.adamsH (i + 1)) yl' zl')
    (h : z = z') (hz : ∀ g, P.deg (1 + 1) g ≠ 8 * 2 ^ i → z (single g 1) = 0)
    {g : {g : ℕ // (g : ℕ∞) < P.rank (1 + 1 + 1)}} (hg : P.deg (1 + 1 + 1) g = 11 * 2 ^ i) :
    MinimalFreeResolution.MasseyTriple.value P M (single g 1) =
      MinimalFreeResolution.MasseyTriple.value P M' (single g 1) := by
  subst h
  have h (zl : P.CocycleLift (1 + 1) z) (v : Cochain P 1) : v (zl.f 1 (single g 1)) = 0 :=
    apply_lift_one_eq_zero (fun a ha _ => mem_of_mem_homogeneous_three i ha) hz zl
      (by rw [hg]; ring) v
  exact value_eq M M' (adamsH_succ_comp_lift P i yl')
    (fun w c => adamsH_eq_zero P i w (by rw [hg]; ring)) (h zl) (h zl')

/-- **The class `c_i` does not depend on the defining system.** -/
theorem adamsC_eq (i : ℕ) {yl yl' : P.CocycleLift 1 (P.adamsH i)}
    {l l' : P.CocycleLift 1 (P.adamsH (i + 2))}
    {zl : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)}
    {zl' : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l')}
    (M : P.MasseyTriple (P.adamsH (i + 1)) yl zl) (M' : P.MasseyTriple (P.adamsH (i + 1)) yl' zl') :
    P.adamsC i M = P.adamsC i M' := by
  refine congrArg (linearCombination (SteenrodAlgebra 2)) (funext fun g => ?_)
  split_ifs with hg
  · refine value_single_eq P i M M' (yonedaProduct_congr l l' _) (fun g hg => ?_) hg
    exact adamsH_sq_eq_zero P (i + 2) l (by rw [pow_add]; omega)
  · rfl

end ComplementaryLemmas.Steenrod
