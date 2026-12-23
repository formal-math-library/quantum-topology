/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.MasseyProduct
import Mathlib.Algebra.Field.ZMod

/-!
# Minimal resolutions over an augmented algebra with two scalars

In a minimal resolution `C` of the trivial module over an augmented `𝔽₂`-algebra, `C₀` is free of
rank one. A derivation into the trivial module gives a class of degree one, and the Yoneda product
with such a class is given by the values of the derivation on the coefficients of the boundary.

## Main results

* `ComplementaryLemmas.Resolution.coefficient_bijective`: `C₀` is free of rank one.
* `ComplementaryLemmas.Resolution.comp_lift_one`: Yoneda products with the class of a derivation.
-/

open Finsupp ComplementaryLemmas.MasseyProduct

noncomputable section

namespace ComplementaryLemmas.Resolution

variable {R : Type*} [Ring R] [Algebra (ZMod 2) R] {ε : R →ₐ[ZMod 2] ZMod 2}
  {𝒜 : ℕ → Submodule (ZMod 2) R}

variable (ε) in
/-- The class of an element of an augmented algebra in the trivial module. -/
abbrev residue (a : R) : (⊤ : Subalgebra (ZMod 2) R).HopfQuotient ε := Submodule.Quotient.mk a

theorem residue_eq_zero {a : R} : residue ε a = 0 ↔ ε a = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨trivial, h⟩⟩
  refine Submodule.span_induction (fun x hx => hx.2) (map_zero _) (fun x y _ _ hx hy => ?_)
    (fun r x _ hx => ?_) h
  · rw [map_add, hx, hy, add_zero]
  · rw [smul_eq_mul, map_mul, hx, mul_zero]

theorem residue_eq (a : R) : residue ε a = ε a • residue ε 1 := by
  have h : residue ε (a - ε a • 1) = 0 := by
    rw [residue_eq_zero]
    simp
  rwa [residue, Submodule.Quotient.mk_sub, sub_eq_zero] at h

theorem smul_residue (a b : R) : a • residue ε b = residue ε (a * b) := rfl

theorem residue_one_ne_zero : residue ε 1 ≠ 0 := by
  rw [Ne, residue_eq_zero, map_one]
  exact one_ne_zero

variable (P : MinimalFreeResolution (ZMod 2) R ε 𝒜)

theorem augmentation_d (s : ℕ) (c : Chain P (s + 1)) (g : {g : ℕ // (g : ℕ∞) < P.rank s}) :
    ε (P.d s c g) = 0 :=
  residue_eq_zero.1 (comp_d P s (Submodule.mkQ _ ∘ₗ Finsupp.lapply g) c)

/-- The coefficient of an element of `C₀`. -/
def coefficient : Chain P 0 →ₗ[R] R :=
  Finsupp.linearCombination R fun _ => 1

theorem aug_single (g : {g : ℕ // (g : ℕ∞) < P.rank 0}) :
    P.aug (single g 1) = residue ε 1 := by
  obtain ⟨a, ha⟩ : ∃ a, residue ε a = P.aug (single g 1) := Submodule.Quotient.mk_surjective _ _
  rw [← ha]
  have h : ε a ≠ 0 := fun h => by
    rw [residue_eq_zero.2 h, eq_comm, ← LinearMap.mem_ker, P.ker_aug] at ha
    obtain ⟨c, hc⟩ := ha
    have := augmentation_d P 0 c g
    rw [hc, single_eq_same, map_one] at this
    exact one_ne_zero this
  have h₁ : ε a = 1 := Fin.eq_one_of_ne_zero _ h
  rw [residue_eq a, h₁, one_smul]

theorem aug_eq (c : Chain P 0) : P.aug c = residue ε (coefficient P c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g a =>
    rw [← mul_one a, ← smul_eq_mul, ← smul_single, map_smul, aug_single, map_smul]
    simp [coefficient, smul_residue]

theorem subsingleton_index : Subsingleton {g : ℕ // (g : ℕ∞) < P.rank 0} := by
  refine ⟨fun g g' => by_contra fun h => ?_⟩
  have h₁ : (single g 1 - single g' 1 : Chain P 0) ∈ LinearMap.ker P.aug := by
    rw [LinearMap.mem_ker, map_sub, aug_single, aug_single, sub_self]
  rw [P.ker_aug] at h₁
  obtain ⟨c, hc⟩ := h₁
  have h₂ := augmentation_d P 0 c g
  rw [hc, Finsupp.sub_apply, single_eq_same, single_eq_of_ne h, sub_zero, map_one] at h₂
  exact one_ne_zero h₂

/-- **The module `C₀` is free of rank one.** -/
theorem coefficient_bijective : Function.Bijective (coefficient P) := by
  have := subsingleton_index P
  have h : Nonempty {g : ℕ // (g : ℕ∞) < P.rank 0} := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨c, hc⟩ := P.aug_surjective (residue ε 1)
    rw [Subsingleton.elim c 0, map_zero] at hc
    exact residue_one_ne_zero hc.symm
  obtain ⟨g⟩ := h
  have h (c : Chain P 0) : coefficient P c = c g := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single g' a => rw [Subsingleton.elim g' g]; simp [coefficient]
  refine ⟨fun c c' hc => Finsupp.ext fun g' => ?_, fun a => ⟨single g a, by simp [h]⟩⟩
  rw [h, h] at hc
  rwa [Subsingleton.elim g' g]

theorem coefficient_d_mem (g : {g : ℕ // (g : ℕ∞) < P.rank 1}) :
    coefficient P (P.d 0 (single g 1)) ∈ 𝒜 (P.deg 1 g) := by
  rw [coefficient, linearCombination_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  have h : P.deg 0 l = 0 := (P.aug_homogeneous l).resolve_left fun h =>
    residue_one_ne_zero ((aug_single P l).symm.trans h)
  simp only [smul_eq_mul, mul_one]
  rcases P.homogeneous 0 g l with h' | h'
  · rw [h']
    exact zero_mem _
  · simpa [h] using h'.2

/-- A chain with a decomposable boundary has its coefficients in the augmentation ideal. -/
theorem augmentation_eq_zero_of_mem {c : Chain P 1} (h : coefficient P (P.d 0 c) ∈
    LinearMap.ker ε.toLinearMap * LinearMap.ker ε.toLinearMap)
    (g : {g : ℕ // (g : ℕ∞) < P.rank 1}) : ε (c g) = 0 := by
  obtain ⟨v, hv, hv'⟩ : ∃ v : Chain P 1, coefficient P (P.d 0 v) =
      coefficient P (P.d 0 c) ∧ ∀ g, ε (v g) = 0 := by
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun x y hx hy => ?_
    · obtain ⟨c, rfl⟩ := (coefficient_bijective P).2 b
      have hc : c ∈ LinearMap.ker P.aug := by
        rw [LinearMap.mem_ker, aug_eq]
        exact residue_eq_zero.2 hb
      rw [P.ker_aug] at hc
      obtain ⟨u, rfl⟩ := hc
      have ha' : ε a = 0 := ha
      exact ⟨a • u, by simp, fun g => by simp [ha']⟩
    · obtain ⟨u, rfl, hu⟩ := hx
      obtain ⟨v, rfl, hv⟩ := hy
      exact ⟨u + v, by simp, fun g => by simp [hu, hv]⟩
  have h₁ : v - c ∈ LinearMap.ker (P.d 0) := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (coefficient_bijective P).1 hv
  rw [P.exact 0] at h₁
  obtain ⟨w, hw⟩ := h₁
  have h₂ := augmentation_d P 1 w g
  rw [hw, Finsupp.sub_apply, map_sub, hv', zero_sub, neg_eq_zero] at h₂
  exact h₂

/-- No generator of `C₁` has a decomposable boundary. -/
theorem coefficient_d_notMem (g : {g : ℕ // (g : ℕ∞) < P.rank 1}) :
    coefficient P (P.d 0 (single g 1)) ∉
      LinearMap.ker ε.toLinearMap * LinearMap.ker ε.toLinearMap := by
  intro h
  have h₁ := augmentation_eq_zero_of_mem P h g
  rw [single_eq_same, map_one] at h₁
  exact one_ne_zero h₁

section Derivation

variable {P} {ψ : R →ₗ[ZMod 2] ZMod 2}

/-- The values of a derivation on the coefficients of a chain, weighted by `w`. -/
def weighted (ψ : R →ₗ[ZMod 2] ZMod 2) {s : ℕ} (w : {g : ℕ // (g : ℕ∞) < P.rank s} → ZMod 2) :
    Chain P s →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lsum (ZMod 2) fun g => w g • ψ

/-- A derivation on the coefficient of the image of a chain in `C₀`. -/
theorem derivation_coefficient (hψ : ∀ a b, ψ (a * b) = ψ a * ε b + ε a * ψ b) {s : ℕ}
    (f : Chain P s →ₗ[R] Chain P 0) {c : Chain P s} (hc : ∀ g, ε (c g) = 0) :
    ψ (coefficient P (f c)) = weighted ψ (fun g => ε (coefficient P (f (single g 1)))) c := by
  have h (c : Chain P s) : ψ (coefficient P (f c)) =
      weighted ψ (fun g => ε (coefficient P (f (single g 1)))) c +
        weighted ε.toLinearMap (fun g => ψ (coefficient P (f (single g 1)))) c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | single g a =>
      have h : single g a = a • single g (1 : R) := by simp
      rw [h, map_smul, map_smul, smul_eq_mul, hψ]
      simp [weighted, mul_comm]
  rw [h, add_eq_left]
  simp only [weighted, coe_lsum]
  exact Finset.sum_eq_zero fun g _ => by simp [hc]

/-- **Yoneda products with the class of a derivation.** -/
theorem comp_lift_one (hψ : ∀ a b, ψ (a * b) = ψ a * ε b + ε a * ψ b) {φ : Cochain P 1}
    (hφ : ∀ u, φ u = ψ (coefficient P (P.d 0 u)) • residue ε 1) {s : ℕ} {y : Cochain P s}
    (l : P.CocycleLift s y) {w : {g : ℕ // (g : ℕ∞) < P.rank s} → ZMod 2}
    (hw : ∀ g, y (single g 1) = w g • residue ε 1) (e : Chain P (s + 1)) :
    φ (l.f 1 e) = weighted ψ w (P.d s e) • residue ε 1 := by
  have h₁ : (fun g => ε (coefficient P (l.f 0 (single g 1)))) = w := funext fun g => by
    refine smul_left_injective (ZMod 2) (residue_one_ne_zero (ε := ε)) ?_
    simp only
    rw [← hw, ← residue_eq, ← aug_eq]
    exact LinearMap.congr_fun l.aug_comp _
  have h₂ : P.d 0 (l.f 1 e) = l.f 0 (P.d s e) := lift_d l 0 e
  rw [hφ, h₂, derivation_coefficient hψ (l.f 0) (augmentation_d P s e), ← h₁]

theorem augmentation_coefficient_d (u : Chain P 1) : ε (coefficient P (P.d 0 u)) = 0 := by
  rw [← residue_eq_zero, ← aug_eq, aug_d]

/-- The class of a derivation that is one on the indecomposables of one degree. -/
theorem degreeClass_one_apply (hψ : ∀ a b, ψ (a * b) = ψ a * ε b + ε a * ψ b) {t : ℕ}
    (h : ∀ n, ∀ a ∈ 𝒜 n, a ∉ LinearMap.ker ε.toLinearMap * LinearMap.ker ε.toLinearMap →
      ψ a = if n = t then 1 else 0) (u : Chain P 1) :
    P.degreeClass 1 t u = ψ (coefficient P (P.d 0 u)) • residue ε 1 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]
  | single g a =>
    have h₁ : single g a = a • single g (1 : R) := by simp
    rw [h₁, map_smul, map_smul, map_smul, smul_eq_mul, hψ, augmentation_coefficient_d, mul_zero,
      zero_add, h _ _ (coefficient_d_mem P g) (coefficient_d_notMem P g)]
    by_cases hg : P.deg 1 g = t
    · simp [MinimalFreeResolution.degreeClass, hg, ← residue_eq, smul_residue]
    · simp [MinimalFreeResolution.degreeClass, hg]

/-- Two additive maps on chains agree once they agree on the terms of the chain. -/
theorem eq_of_forall_single {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] {s : ℕ}
    {f g : Chain P s →ₗ[ZMod 2] M} {c : Chain P s}
    (h : ∀ i, f (single i (c i)) = g (single i (c i))) : f c = g c := by
  rw [← c.sum_single, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i

variable {ψ' ψ'' : R →ₗ[ZMod 2] ZMod 2} {φ φ' φ'' : Cochain P 1}

/-- A relation `φ φ' = 0` between classes of derivations. -/
theorem comp_lift_eq_zero (hψ : ∀ a b, ψ (a * b) = ψ a * ε b + ε a * ψ b)
    (hφ : ∀ u, φ u = ψ (coefficient P (P.d 0 u)) • residue ε 1)
    (hφ' : ∀ u, φ' u = ψ' (coefficient P (P.d 0 u)) • residue ε 1) {Φ : R →ₗ[ZMod 2] ZMod 2}
    (hΦ : ∀ a b, ε a = 0 → ε b = 0 → ψ a * ψ' b = Φ (a * b)) (l : P.CocycleLift 1 φ') :
    φ ∘ₗ l.f 1 = 0 := by
  refine LinearMap.ext fun e => ?_
  rw [LinearMap.comp_apply, comp_lift_one hψ hφ l (fun g => hφ' _) e, LinearMap.zero_apply]
  have h : weighted ψ (fun g => ψ' (coefficient P (P.d 0 (single g 1)))) (P.d 1 e) =
      (Φ ∘ₗ (coefficient P ∘ₗ P.d 0).restrictScalars (ZMod 2)) (P.d 1 e) := by
    refine eq_of_forall_single fun g => ?_
    have h₁ : single g (P.d 1 e g) = P.d 1 e g • single g (1 : R) := by simp
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    conv_rhs => rw [h₁, map_smul, map_smul, smul_eq_mul,
      ← hΦ _ _ (augmentation_d P 1 e g) (augmentation_coefficient_d _)]
    simp [weighted, mul_comm]
  rw [h, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.comp_apply, d_d, map_zero,
    map_zero, zero_smul]

/-- A relation in the cobar complex, evaluated on a resolution. -/
theorem weighted_weighted_eq_zero {F G : R →ₗ[ZMod 2] R →ₗ[ZMod 2] ZMod 2}
    (h : ∀ a b c, ε a = 0 → ε b = 0 → ε c = 0 → ψ a * ψ' b * ψ'' c = F (a * b) c + G a (b * c))
    (e : Chain P (1 + 1 + 1)) : weighted ψ (fun i => weighted ψ'
      (fun g => ψ'' (coefficient P (P.d 0 (single g 1)))) (P.d 1 (single i 1)))
        (P.d (1 + 1) e) = 0 := by
  let x (g : {g : ℕ // (g : ℕ∞) < P.rank 1}) : R := coefficient P (P.d 0 (single g 1))
  let w (i : {g : ℕ // (g : ℕ∞) < P.rank (1 + 1)}) : ZMod 2 :=
    weighted ψ' (fun g => ψ'' (x g)) (P.d 1 (single i 1))
  let T : Chain P 1 →ₗ[ZMod 2] ZMod 2 := Finsupp.lsum (ZMod 2) fun g => F.flip (x g)
  have key (a : R) (ha : ε a = 0) (i : {g : ℕ // (g : ℕ∞) < P.rank (1 + 1)}) :
      ψ a * w i = T (a • P.d 1 (single i 1)) := by
    have h₁ : (ψ a • weighted ψ' (fun g => ψ'' (x g))) (P.d 1 (single i 1)) =
        (T ∘ₗ DistribSMul.toLinearMap (ZMod 2) (Chain P 1) a +
          G a ∘ₗ (coefficient P ∘ₗ P.d 0).restrictScalars (ZMod 2)) (P.d 1 (single i 1)) := by
      refine eq_of_forall_single fun g => ?_
      have h₂ : coefficient P (P.d 0 (single g (P.d 1 (single i 1) g))) =
          P.d 1 (single i 1) g * x g := by
        have h₃ : single g (P.d 1 (single i 1) g) = P.d 1 (single i 1) g • single g (1 : R) := by
          simp
        rw [h₃, map_smul, map_smul, smul_eq_mul]
      have h₃ := h a (P.d 1 (single i 1) g) (x g) ha (augmentation_d P 1 _ g)
        (augmentation_coefficient_d _)
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply, h₂, T, weighted]
      simp only [coe_lsum, LinearMap.smul_apply, smul_eq_mul, map_zero, sum_single_index,
        DistribSMul.toLinearMap_apply, smul_single, LinearMap.flip_apply]
      linear_combination h₃
    simpa [d_d] using h₁
  have h₂ : weighted ψ w (P.d (1 + 1) e) =
      (T ∘ₗ (P.d 1).restrictScalars (ZMod 2)) (P.d (1 + 1) e) := by
    refine eq_of_forall_single fun i => ?_
    have h₃ : single i (P.d (1 + 1) e i) = P.d (1 + 1) e i • single i (1 : R) := by simp
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    conv_rhs => rw [h₃, map_smul, ← key _ (augmentation_d P (1 + 1) e i)]
    simp [weighted, mul_comm]
  refine h₂.trans ?_
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, d_d, map_zero]

/-- A relation `φ (φ' φ'') = 0` between classes of derivations. -/
theorem comp_lift_comp_lift_eq_zero (hψ : ∀ a b, ψ (a * b) = ψ a * ε b + ε a * ψ b)
    (hψ' : ∀ a b, ψ' (a * b) = ψ' a * ε b + ε a * ψ' b)
    (hφ : ∀ u, φ u = ψ (coefficient P (P.d 0 u)) • residue ε 1)
    (hφ' : ∀ u, φ' u = ψ' (coefficient P (P.d 0 u)) • residue ε 1)
    (hφ'' : ∀ u, φ'' u = ψ'' (coefficient P (P.d 0 u)) • residue ε 1)
    {F G : R →ₗ[ZMod 2] R →ₗ[ZMod 2] ZMod 2} (h : ∀ a b c, ε a = 0 → ε b = 0 → ε c = 0 →
      ψ a * ψ' b * ψ'' c = F (a * b) c + G a (b * c)) (l : P.CocycleLift 1 φ'')
    (zl : P.CocycleLift (1 + 1) (P.yonedaProduct φ' l)) : φ ∘ₗ zl.f 1 = 0 := by
  refine LinearMap.ext fun e => ?_
  rw [LinearMap.comp_apply, comp_lift_one hψ hφ zl
    (fun i => comp_lift_one hψ' hφ' l (fun g => hφ'' _) _) e, LinearMap.zero_apply,
    weighted_weighted_eq_zero h, zero_smul]

end Derivation

/-- A Massey product has a defining system once both Yoneda products vanish. -/
theorem nonempty_masseyTriple_of_eq_zero {P : MinimalFreeResolution (ZMod 2) R ε 𝒜} {r s₁ s₂ : ℕ}
    {x : Cochain P (r + 1)} {y : Cochain P s₁} {z : Cochain P s₂} {yl : P.CocycleLift s₁ y}
    {zl : P.CocycleLift s₂ z} (hxy : x ∘ₗ yl.f (r + 1) = 0) (hyz : y ∘ₗ zl.f s₁ = 0) :
    Nonempty (P.MasseyTriple x yl zl) := by
  obtain ⟨V, hV⟩ := exists_comp_eq (P.d 0) (yl.f 0 ∘ₗ zl.f s₁) fun c => by
    rw [← P.ker_aug]
    exact (LinearMap.congr_fun yl.aug_comp _).trans (LinearMap.congr_fun hyz c)
  obtain ⟨H, -⟩ := exists_liftNullHomotopy_extending yl zl V 0
    (by rw [LinearMap.zero_comp]; exact (add_zero _).trans hV)
  exact ⟨{ H with u := 0, left := by rw [hxy, LinearMap.zero_comp] }⟩

end ComplementaryLemmas.Resolution
