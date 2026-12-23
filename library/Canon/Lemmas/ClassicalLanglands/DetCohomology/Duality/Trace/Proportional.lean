/-
Functionals on the functions on the overlap of two charts of a curve that vanish on a line.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Trace.TwoChart

/-!
# Functionals on the first cohomology of lines on a curve

A functional on the functions on the overlap of two charts of a curve that vanishes on the sections
of a line on the charts is the residue of a differential. So such functionals, for finitely many
lines, are proportional over the functions on the overlap.

## Main result

* `ClassicalLanglands.DetCohomology.Trace.exists_sum_mul_eq_zero`
-/

noncomputable section

universe u

open ClassicalLanglands.DetCohomology.Lattice ClassicalLanglands.Picard
open KaehlerDifferential Polynomial

namespace ClassicalLanglands.DetCohomology.Trace

section Differentials

variable {k A₀ A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A₀] [Algebra k A₀]
  [IsDedekindDomain A₀] [CommRing A] [Algebra k A] {i : A₀ →ₐ[k] A} {t : A₀} {u : Aˣ}

/-- A multiple of the differential of the coordinate is zero only if its coefficient is. -/
private theorem eq_zero_of_smul_D_eq_zero (h : IsCoordinateChart i t u) {a : A}
    (ha : a • D k A (u : A) = 0) : a = 0 := by
  obtain ⟨-, -, -, -, -, hi⟩ := h.exists_forms
  obtain ⟨n, b, hb⟩ := h.exists_pow a
  have hb' : i b = (u : A) ^ n * a := hb
  have h1 : b • D k A₀ t = 0 := hi (by
    rw [kaehlerMap_smul, kaehlerMap_D, h.map_eq, hb', mul_smul, ha, smul_zero, map_zero])
  rw [h.eq_zero_of_smul_D_eq_zero b h1, map_zero] at hb'
  exact ((u ^ n).isUnit.mul_right_eq_zero (b := a)).1 (by simpa using hb'.symm)

/-- Every differential is proportional to that of the coordinate. -/
private theorem exists_smul_eq_smul_D (h : IsCoordinateChart i t u) {w : Ω[A⁄k]} (hw : w ≠ 0) :
    ∃ c f : A, c ≠ 0 ∧ f ≠ 0 ∧ c • w = f • D k A (u : A) := by
  let := (aeval t : k[X] →ₐ[k] A₀).toRingHom.toAlgebra
  obtain ⟨_, _, _, _⟩ := h.finite_free
  obtain ⟨Ψ, hΨ, hs, -, -, -⟩ := h.exists_forms
  obtain ⟨n, η, hη⟩ := h.exists_kaehlerMap w
  obtain ⟨p, hp, a, ha⟩ := exists_smul_eq_smul_dt (k := k) η
  have h1 : (i (aeval t p) * (u : A) ^ n) • w = i a • D k A (u : A) := by
    have h2 : algebraMap k[X] A₀ X = t := by simp [RingHom.algebraMap_toAlgebra]
    rw [mul_smul, ← hη, ← kaehlerMap_smul,
      show aeval t p • η = p • η from algebraMap_smul A₀ p η, ha, kaehlerMap_smul, kaehlerMap_D, h2,
      h.map_eq]
  have h2 {v : Ω[A⁄k]} (hv : i (aeval t p) • v = 0) : v = 0 := by
    refine hΨ.1 (Subtype.ext (LinearMap.ext fun b => ?_))
    refine mul_left_cancel₀ ((map_ne_zero_iff _ Polynomial.toLaurent_injective).2 hp) ?_
    rw [← laurentDual_eval₂_mul, ← h.map_aeval, ← hs, hv, map_zero]
    simp
  refine ⟨_, _, fun h0 => hp ?_, fun h0 => hw ?_, h1⟩
  · rw [← Units.val_pow_eq_pow_val, Units.mul_left_eq_zero] at h0
    exact transcendental_iff.1 h.transcendental p (h.injective (h0.trans (map_zero i).symm))
  · rw [h0, zero_smul, mul_smul] at h1
    have h3 := h2 h1
    rwa [← Units.val_pow_eq_pow_val, ← Units.smul_def, smul_eq_zero_iff_eq] at h3

end Differentials

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : TwoChartCurve k} {ι : Type*}
  [Fintype ι]

omit [IsAlgClosed k] [CharZero k] in
/-- A functional that vanishes on a line on both charts is bounded. -/
private theorem isBounded_of_forall {t : C.Aˣ} {l : C.A →ₗ[k] k} (h₀ : ∀ a, l (C.i₀ a) = 0)
    (h₁ : ∀ a, l (t * C.i₁ a) = 0) : IsBounded (mulUnit k (coordUnit C)) l := by
  intro m
  obtain ⟨n, b, hb⟩ := C.exists_pow₀ m
  obtain ⟨n', b', hb'⟩ := C.exists_pow₁ (↑t⁻¹ * m)
  have hb₀ : C.i₀ b = C.i₀ C.t ^ n * m := hb
  have hb₁ : C.i₁ b' = C.i₁ C.s ^ n' * (↑t⁻¹ * m) := hb'
  refine ⟨max n n', fun z hz => ?_⟩
  rw [mulUnit_zpow]
  rcases le_total 0 z with h | h
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = (j + n : ℕ) :=
      ⟨(z - n).toNat, by rw [abs_of_nonneg h] at hz; omega⟩
    refine Eq.trans (congrArg l ?_) (h₀ (C.t ^ j * b))
    rw [map_mul, hb₀, map_pow, zpow_natCast, Units.val_pow_eq_pow_val, pow_add, mul_assoc]
    rfl
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = -(j + n' : ℕ) :=
      ⟨(-z - n').toNat, by rw [abs_of_nonpos h] at hz; omega⟩
    refine Eq.trans (congrArg l ?_) (h₁ (C.s ^ j * b'))
    rw [map_mul, hb₁, map_pow, mul_left_comm (C.i₁ C.s ^ n'), mul_left_comm _ (↑t⁻¹ : C.A),
      Units.mul_inv_cancel_left, ← mul_assoc, ← pow_add, ← inv_zpow', zpow_natCast,
      Units.val_pow_eq_pow_val]
    rfl

/-- **Functionals on the first cohomology of lines** are proportional over the functions on the
overlap. -/
theorem exists_sum_mul_eq_zero {t : ι → C.Aˣ} {l : ι → C.A →ₗ[k] k} (hl : ∀ i, l i ≠ 0)
    (h₀ : ∀ i a, l i (C.i₀ a) = 0) (h₁ : ∀ i a, l i (t i * C.i₁ a) = 0) :
    ∃ f : ι → C.A, (∀ i, f i ≠ 0) ∧
      ∀ x : ι → C.A, (∀ a, ∑ i, l i (a * x i) = 0) → ∑ i, f i * x i = 0 := by
  classical
  obtain ⟨P, hP, -⟩ := exists_functionDuality C
  choose w hw using fun i => P.exists_rep (l i) (isBounded_of_forall (h₀ i) (h₁ i))
  have hw0 (i : ι) : w i ≠ 0 := fun h => hl i (LinearMap.ext fun a => by
    rw [hw, h, map_zero, LinearMap.zero_apply])
  choose c f hc hf hcf using fun i => exists_smul_eq_smul_D (isCoordinateChart₀ C) (hw0 i)
  refine ⟨fun i => (∏ j ∈ Finset.univ.erase i, c j) * f i, fun i =>
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hc j) (hf i), fun x hx => ?_⟩
  have h1 : ∑ i, x i • w i = 0 := P.nondegenerate _ fun a => by
    rw [← hx a, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, hP, hP (a * x i), mul_smul]
  refine eq_zero_of_smul_D_eq_zero (isCoordinateChart₀ C) ?_
  rw [Finset.sum_smul, ← smul_zero (∏ j, c j), ← h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_right_comm, mul_smul, ← hcf, smul_smul,
    smul_smul]
  congr 1
  ring

end ClassicalLanglands.DetCohomology.Trace

end
