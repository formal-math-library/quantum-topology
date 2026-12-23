import Canon.Lemmas.AlgebraicSet.PlaceDegree
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.FunctionField

/-!
# Derivations of function fields and places

The functions regular at a point of an affine curve are fractions of functions on the curve. So a
derivation of the function field of a curve on two charts that keeps the functions on both charts
keeps the functions regular at every point.

## Main results

* `AlgebraicSet.Place.exists_eq_div`: fractions.
* `AlgebraicSet.Place.derivation_mem_ring`,
  `ClassicalLanglands.Picard.TwoChartCurve.derivation_mem_ring`: derivations.
-/

open AlgebraicSet IsDedekindDomain IsLocalRing

universe u

namespace AlgebraicSet.Place

variable {k K B : Type*} [Field k] [Field K] [Algebra k K] [CommRing B] [IsDedekindDomain B]
  [Algebra k B] [Algebra B K] [IsScalarTower k B K] [IsFractionRing B K] {x : Place k K}

/-- The functions regular at a point of an affine curve are fractions. -/
theorem exists_eq_div (hB : ∀ b : B, algebraMap B K b ∈ x.ring) {f : K} (hf : f ∈ x.ring) :
    ∃ a s : B, (algebraMap B K s)⁻¹ ∈ x.ring ∧ f = algebraMap B K a / algebraMap B K s := by
  let ι : B →+* x.ring := (algebraMap B K).codRestrict x.ring.toSubring hB
  have hι (b : B) (hb : b ∉ (maximalIdeal x.ring).comap ι) : (algebraMap B K b)⁻¹ ∈ x.ring := by
    have hu : IsUnit (ι b) := by
      by_contra h
      exact hb ((mem_maximalIdeal _).2 h)
    obtain ⟨u, hu⟩ := hu.exists_right_inv
    exact eq_inv_of_mul_eq_one_right (congrArg Subtype.val hu) ▸ u.2
  have h0 : (maximalIdeal x.ring).comap ι ≠ ⊥ := fun h ↦ by
    refine IsDiscreteValuationRing.not_isField x.ring
      ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {u} hu ↦ ?_⟩
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := B) (u : K)⁻¹
    refine ⟨⟨(u : K)⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ fun h ↦ hu (Subtype.ext h))⟩
    rw [← hab, div_eq_mul_inv]
    exact mul_mem (hB a) (hι b (h ▸ nonZeroDivisors.ne_zero hb))
  let v : HeightOneSpectrum B := ⟨_, Ideal.IsPrime.comap ι, h0⟩
  have h1 {z : K} (hz : z ∈ (ofPrime (k := k) (K := K) v).ring) : ∃ a s : B,
      (algebraMap B K s)⁻¹ ∈ x.ring ∧ z = algebraMap B K a / algebraMap B K s := by
    obtain ⟨a, ⟨s, hs⟩, has⟩ := v.exists_primeCompl_mul_eq_of_integer z hz
    exact ⟨a, s, hι s hs, eq_div_of_mul_eq (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (v.asIdeal.primeCompl_le_nonZeroDivisors hs)) has⟩
  have h2 : ofPrime v = x := eq_of_ring_le fun z hz ↦ by
    obtain ⟨a, s, hs, rfl⟩ := h1 hz
    exact div_eq_mul_inv _ (algebraMap B K s) ▸ mul_mem (hB a) hs
  exact h1 (h2 ▸ hf)

/-- A derivation that keeps the functions on an affine curve keeps those regular at a point. -/
theorem derivation_mem_ring {D : Derivation ℤ K K} (hB : ∀ b : B, algebraMap B K b ∈ x.ring)
    (hD : ∀ b : B, D (algebraMap B K b) ∈ x.ring) {f : K} (hf : f ∈ x.ring) : D f ∈ x.ring := by
  obtain ⟨a, s, hs, rfl⟩ := exists_eq_div hB hf
  rw [Derivation.leibniz_div]
  exact mul_mem (pow_mem hs 2) (sub_mem (mul_mem (hB s) (hD a)) (mul_mem (hB a) (hD s)))

end AlgebraicSet.Place

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k]

/-- A derivation that keeps the functions on a chart keeps those regular at a point of it. -/
theorem derivation_mem_ring_of_chart {B A K : Type u} [CommRing B] [IsDedekindDomain B] [CommRing A]
    [Algebra k B] [Algebra k A] [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
    [IsFractionRing A K] {i : B →ₐ[k] A} {u : B} (hi : Function.Injective i) (hu : IsUnit (i u))
    (hpow : ∀ a, ∃ n : ℕ, i u ^ n * a ∈ i.range) {δ : Derivation ℤ K K} {d : B → B}
    (hδ : ∀ b, δ (algebraMap A K (i b)) = algebraMap A K (i (d b))) {x : Place k K}
    (hx : ∀ b, algebraMap A K (i b) ∈ x.ring) {f : K} (hf : f ∈ x.ring) : δ f ∈ x.ring := by
  let g : B →ₐ[k] K := (IsScalarTower.toAlgHom k A K).comp i
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower k B K := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2
    ((IsFractionRing.injective A K).comp hi)
  have : IsFractionRing B K := .of_field B K fun z ↦ by
    obtain ⟨a, b, h⟩ := exists_eq_div_range hu hpow z
    exact ⟨a, b, h⟩
  exact Place.derivation_mem_ring hx (fun b ↦ (hδ b).symm ▸ hx (d b)) hf

/-- **A derivation that keeps the functions on both charts of a curve keeps its places.** -/
theorem TwoChartCurve.derivation_mem_ring [IsAlgClosed k] (C : TwoChartCurve k) {K : Type u}
    [Field K] [Algebra k K] [Algebra C.A K] [IsScalarTower k C.A K] [IsFractionRing C.A K]
    {δ : Derivation ℤ K K} {d₀ : C.A₀ → C.A₀} {d₁ : C.A₁ → C.A₁}
    (h₀ : ∀ b, δ (algebraMap C.A K (C.i₀ b)) = algebraMap C.A K (C.i₀ (d₀ b)))
    (h₁ : ∀ b, δ (algebraMap C.A K (C.i₁ b)) = algebraMap C.A K (C.i₁ (d₁ b))) {x : Place k K}
    {f : K} (hf : f ∈ x.ring) : δ f ∈ x.ring := by
  have := C.isCurveField K
  rcases x.ring.mem_or_inv_mem (C.coordField K) with hx | hx
  · exact derivation_mem_ring_of_chart C.injective₀ C.isUnit_coord₀ C.exists_pow₀ h₀
      (fun b ↦ (C.mem_range_iff₀ K _).1 ⟨b, rfl⟩ x hx) hf
  · exact derivation_mem_ring_of_chart C.injective₁ C.isUnit_coord₁ C.exists_pow₁ h₁
      (fun b ↦ (C.mem_range_iff₁ K _).1 ⟨b, rfl⟩ x hx) hf

end ClassicalLanglands.Picard
