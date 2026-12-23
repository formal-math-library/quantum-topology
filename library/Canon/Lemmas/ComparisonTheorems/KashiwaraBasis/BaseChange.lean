/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change of `O_q(SL(2))` and of its monomial basis

Let `R` be an algebra over a commutative ring `S`, and let the unit `r` of `R` be the image of the
unit `s` of `S`. The base change `R ⊗ O_s(SL(2))_S` is `O_r(SL(2))_R`, by the isomorphism that
sends the generators to the generators. It carries the monomials `c ^ l a ^ m b ^ n` and
`c ^ l d ^ m b ^ n`, `m ≥ 1`, to the same monomials.

## Main results

* `ComparisonTheorems.KashiwaraBasis.baseChangeEquiv`: the isomorphism `R ⊗ O_s(SL(2))_S ≃ O_r(SL(2))_R`.
* `ComparisonTheorems.KashiwaraBasis.baseChangeEquiv_monomial`: it carries the monomials over `S` to the
  same monomials over `R`.
* `ComparisonTheorems.KashiwaraBasis.existsUnique_baseChange_algEquiv`,
  `ComparisonTheorems.KashiwaraBasis.image_monomials_eq_kashiwaraBasis`: the same for an `S`-algebra that
  is isomorphic to `O_s(SL(2))`.
-/

open QuantumGroup TensorProduct

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] (s : Sˣ) (r : Rˣ)
  (h : algebraMap S R s = r)

include h in
/-- The inverses of `s` and `r` correspond when `s` and `r` do. -/
theorem algebraMap_inv_eq : algebraMap S R ((s⁻¹ : Sˣ) : S) = ((r⁻¹ : Rˣ) : R) := by
  have h1 : Units.map (algebraMap S R : S →* R) s = r := Units.ext h
  rw [← h1, ← map_inv]
  rfl

include h in
/-- In the base change to `R` of an `S`-algebra, the unit `r` acts on the second factors as the
unit `s` whose image it is. -/
theorem unit_smul_one_tmul {A : Type*} [Ring A] [Algebra S A] (x : A) :
    r • ((1 : R) ⊗ₜ[S] x) = (1 : R) ⊗ₜ[S] (s • x) := by
  rw [Units.smul_def, Units.smul_def, ← h, algebraMap_smul, TensorProduct.tmul_smul]

/-- The homomorphism from `O_r(SL(2))` over `R` to the base change of `O_s(SL(2))` over `S` that
sends each generator `x` to `1 ⊗ x`. -/
def toBaseChange : OqSL2 R r →ₐ[R] R ⊗[S] OqSL2 S s :=
  OqSL2.lift r (1 ⊗ₜ OqSL2.a) (1 ⊗ₜ OqSL2.b) (1 ⊗ₜ OqSL2.c) (1 ⊗ₜ OqSL2.d)
    (by simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, unit_smul_one_tmul s r h,
      OqSL2.c_mul_a])
    (by simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, unit_smul_one_tmul s r h,
      OqSL2.d_mul_b])
    (by simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, unit_smul_one_tmul s r h,
      OqSL2.b_mul_a])
    (by simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, unit_smul_one_tmul s r h,
      OqSL2.d_mul_c])
    (by simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, OqSL2.b_mul_c])
    (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        unit_smul_one_tmul s⁻¹ r⁻¹ (algebraMap_inv_eq s r h), ← TensorProduct.tmul_sub,
        OqSL2.a_mul_d_sub, Algebra.TensorProduct.one_def])
    (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        unit_smul_one_tmul s r h, ← TensorProduct.tmul_sub,
        OqSL2.d_mul_a_sub, Algebra.TensorProduct.one_def])

/-- The map to the base change sends each monomial of Kashiwara's basis over `R` to the same
monomial over `S`. -/
theorem toBaseChange_monomial (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    toBaseChange s r h (OqSL2.monomial R r i) = 1 ⊗ₜ OqSL2.monomial S s i := by
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · simp [OqSL2.monomial, OqSL2.monA, toBaseChange]
  · simp [OqSL2.monomial, OqSL2.monD, toBaseChange]

/-- The map to the base change is bijective: it carries a basis to a basis. -/
theorem toBaseChange_bijective : Function.Bijective (toBaseChange s r h) := by
  have h1 : ((OqSL2.monomialBasis R r).equiv
      (Algebra.TensorProduct.basis R (OqSL2.monomialBasis S s)) (Equiv.refl _) :
        OqSL2 R r →ₗ[R] R ⊗[S] OqSL2 S s) = (toBaseChange s r h).toLinearMap := by
    refine (OqSL2.monomialBasis R r).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Algebra.TensorProduct.basis_apply,
      OqSL2.coe_monomialBasis, OqSL2.coe_monomialBasis, AlgHom.toLinearMap_apply,
      toBaseChange_monomial, Equiv.refl_apply]
  have h2 := ((OqSL2.monomialBasis R r).equiv
      (Algebra.TensorProduct.basis R (OqSL2.monomialBasis S s)) (Equiv.refl _)).bijective
  have h3 : ⇑(toBaseChange s r h) = ⇑((OqSL2.monomialBasis R r).equiv
      (Algebra.TensorProduct.basis R (OqSL2.monomialBasis S s)) (Equiv.refl _)) :=
    funext fun x => (LinearMap.congr_fun h1 x).symm
  rwa [h3]

/-- **Base change of `O_q(SL(2))`**: the isomorphism of the base change to `R` of `O_s(SL(2))` over
`S` with `O_r(SL(2))` over `R`, for `r` the image of `s`, that sends `1 ⊗ x` to `x` for the four
generators `x`. -/
def baseChangeEquiv : R ⊗[S] OqSL2 S s ≃ₐ[R] OqSL2 R r :=
  (AlgEquiv.ofBijective (toBaseChange s r h) (toBaseChange_bijective s r h)).symm

/-- The isomorphism of the base change is inverse to the map to the base change. -/
theorem baseChangeEquiv_toBaseChange (x : OqSL2 R r) :
    baseChangeEquiv s r h (toBaseChange s r h x) = x :=
  (AlgEquiv.ofBijective (toBaseChange s r h) (toBaseChange_bijective s r h)).symm_apply_apply x

/-- The isomorphism of the base change sends `1 ⊗ a` to `a`. -/
@[simp]
theorem baseChangeEquiv_a : baseChangeEquiv s r h (1 ⊗ₜ OqSL2.a) = OqSL2.a := by
  rw [← baseChangeEquiv_toBaseChange s r h OqSL2.a, toBaseChange, OqSL2.lift_a]

/-- The isomorphism of the base change sends `1 ⊗ b` to `b`. -/
@[simp]
theorem baseChangeEquiv_b : baseChangeEquiv s r h (1 ⊗ₜ OqSL2.b) = OqSL2.b := by
  rw [← baseChangeEquiv_toBaseChange s r h OqSL2.b, toBaseChange, OqSL2.lift_b]

/-- The isomorphism of the base change sends `1 ⊗ c` to `c`. -/
@[simp]
theorem baseChangeEquiv_c : baseChangeEquiv s r h (1 ⊗ₜ OqSL2.c) = OqSL2.c := by
  rw [← baseChangeEquiv_toBaseChange s r h OqSL2.c, toBaseChange, OqSL2.lift_c]

/-- The isomorphism of the base change sends `1 ⊗ d` to `d`. -/
@[simp]
theorem baseChangeEquiv_d : baseChangeEquiv s r h (1 ⊗ₜ OqSL2.d) = OqSL2.d := by
  rw [← baseChangeEquiv_toBaseChange s r h OqSL2.d, toBaseChange, OqSL2.lift_d]

/-- The isomorphism of the base change sends each monomial of Kashiwara's basis over `S` to the
same monomial over `R`. -/
theorem baseChangeEquiv_monomial (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    baseChangeEquiv s r h (1 ⊗ₜ OqSL2.monomial S s i) = OqSL2.monomial R r i := by
  rw [← toBaseChange_monomial s r h, baseChangeEquiv_toBaseChange]

/-- A homomorphism from the base change of an algebra `A` to `O_r(SL(2))` that sends `1 ⊗ a'`,
`1 ⊗ b'`, `1 ⊗ c'`, `1 ⊗ d'` to the four generators carries the monomials `c' ^ l a' ^ m b' ^ n` and
`c' ^ l d' ^ m b' ^ n`, `m ≥ 1`, onto the monomials in the generators. -/
theorem image_monomials_eq_kashiwaraBasis {A : Type*} [Ring A] [Algebra S A] {a' b' c' d' : A}
    (φ : R ⊗[S] A →ₐ[R] OqSL2 R r) (ha : φ (1 ⊗ₜ a') = OqSL2.a) (hb : φ (1 ⊗ₜ b') = OqSL2.b)
    (hc : φ (1 ⊗ₜ c') = OqSL2.c) (hd : φ (1 ⊗ₜ d') = OqSL2.d) :
    (fun x => φ (1 ⊗ₜ x)) '' ({x | ∃ l m n : ℕ, x = c' ^ l * a' ^ m * b' ^ n} ∪
      {x | ∃ l m n : ℕ, 1 ≤ m ∧ x = c' ^ l * d' ^ m * b' ^ n}) = OqSL2.kashiwaraBasis R r := by
  have h1 : ∀ (x y z : A) (l m n : ℕ), φ (1 ⊗ₜ (x ^ l * y ^ m * z ^ n)) =
      φ (1 ⊗ₜ x) ^ l * φ (1 ⊗ₜ y) ^ m * φ (1 ⊗ₜ z) ^ n := fun x y z l m n => by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    simp
  ext y
  constructor
  · rintro ⟨_, ⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩, rfl⟩
    · exact Or.inl ⟨l, m, n, (h1 ..).trans (by rw [ha, hb, hc])⟩
    · exact Or.inr ⟨l, m, n, hm, (h1 ..).trans (by rw [hd, hb, hc])⟩
  · rintro (⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · exact ⟨_, Or.inl ⟨l, m, n, rfl⟩, (h1 ..).trans (by rw [ha, hb, hc])⟩
    · exact ⟨_, Or.inr ⟨l, m, n, hm, rfl⟩, (h1 ..).trans (by rw [hd, hb, hc])⟩

include h in
/-- **Base change of an algebra isomorphic to `O_s(SL(2))`**: if `e` is an isomorphism from
`O_s(SL(2))` over `S` to an `S`-algebra `A`, then there is exactly one isomorphism of `R`-algebras
from the base change of `A` to `O_r(SL(2))` over `R` that sends `1 ⊗ e x` to `x` for the four
generators `x`. -/
theorem existsUnique_baseChange_algEquiv {A : Type*} [Ring A] [Algebra S A]
    (e : OqSL2 S s ≃ₐ[S] A) :
    ∃! φ : R ⊗[S] A ≃ₐ[R] OqSL2 R r, φ (1 ⊗ₜ e OqSL2.a) = OqSL2.a ∧
      φ (1 ⊗ₜ e OqSL2.b) = OqSL2.b ∧ φ (1 ⊗ₜ e OqSL2.c) = OqSL2.c ∧
        φ (1 ⊗ₜ e OqSL2.d) = OqSL2.d := by
  let t : R ⊗[S] OqSL2 S s ≃ₐ[R] R ⊗[S] A := Algebra.TensorProduct.congr AlgEquiv.refl e
  have h1 : ∀ φ : R ⊗[S] A ≃ₐ[R] OqSL2 R r, φ (1 ⊗ₜ e OqSL2.a) = OqSL2.a ∧
      φ (1 ⊗ₜ e OqSL2.b) = OqSL2.b ∧ φ (1 ⊗ₜ e OqSL2.c) = OqSL2.c ∧
        φ (1 ⊗ₜ e OqSL2.d) = OqSL2.d → φ = t.symm.trans (baseChangeEquiv s r h) := by
    rintro φ ⟨ha, hb, hc, hd⟩
    have h2 : ((φ : R ⊗[S] A →ₐ[R] OqSL2 R r).comp (t : R ⊗[S] OqSL2 S s →ₐ[R] R ⊗[S] A)).comp
        (toBaseChange s r h) = AlgHom.id R (OqSL2 R r) :=
      OqSL2.algHom_ext (by simpa [toBaseChange, t] using ha) (by simpa [toBaseChange, t] using hb)
        (by simpa [toBaseChange, t] using hc) (by simpa [toBaseChange, t] using hd)
    refine AlgEquiv.ext fun x => ?_
    obtain ⟨y, hy⟩ := (toBaseChange_bijective s r h).2 (t.symm x)
    have h3 := AlgHom.congr_fun h2 y
    rw [AlgEquiv.trans_apply, ← hy, baseChangeEquiv_toBaseChange]
    simpa [hy] using h3
  exact ⟨t.symm.trans (baseChangeEquiv s r h), ⟨by simp [t], by simp [t], by simp [t], by simp [t]⟩,
    h1⟩

end ComparisonTheorems.KashiwaraBasis
