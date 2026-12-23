/-
Coordinates adapted to a smooth closed subset.
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Adapted

/-!
# Adapted coordinates along a smooth quotient

A smooth quotient `A/I` of a smooth algebra `A` with coordinates is, near each of its primes, a
coordinate subspace: the conormal module injects as a direct summand into the differentials, so
functions of `I` with independent gradients generate it.

## Main results

* `DerivedGeometry.CoordinateSystem.map_le_span_of_gradient_mem`
* `DerivedGeometry.CoordinateSystem.exists_adapted_of_smooth`
-/

noncomputable section

universe u

open KaehlerDifferential

namespace DerivedGeometry.CoordinateSystem

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  {n : ℕ} (c : CoordinateSystem k A (Fin n)) {I : Ideal A} [Algebra.Smooth k (A ⧸ I)]

include c in
/-- A function of `I` all whose coordinate derivatives lie in an ideal `J` over `I` lies in
`J I`. -/
theorem mem_mul_of_deriv_mem {J : Ideal A} (hIJ : I ≤ J) {x : A} (hx : x ∈ I)
    (h : ∀ i, c.deriv i x ∈ J) : x ∈ J * I := by
  classical
  obtain ⟨σ, hσ⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) (P := A) (A := A ⧸ I)
    Ideal.Quotient.mk_surjective).1 inferInstance
  let K := RingHom.ker (algebraMap A (A ⧸ I))
  have hxK : x ∈ K := Ideal.Quotient.eq_zero_iff_mem.2 hx
  have hker : K = I := Ideal.mk_ker
  have h0 : K.toCotangent ⟨x, hxK⟩ ∈ (J • ⊤ : Submodule A K.Cotangent) := by
    have := LinearMap.congr_fun hσ (K.toCotangent ⟨x, hxK⟩)
    rw [LinearMap.comp_apply, LinearMap.id_apply, kerCotangentToTensor_toCotangent,
      ← c.basis.sum_repr (D k A x), TensorProduct.tmul_sum, map_sum] at this
    rw [← this]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← deriv_apply, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem_smul (h i) trivial
  rw [← K.toCotangent_range, ← Submodule.map_top, ← Submodule.map_smul''] at h0
  obtain ⟨⟨y, hyK⟩, hy, e⟩ := h0
  have e' : y - x ∈ I ^ 2 := by
    rw [← hker]
    exact (Ideal.toCotangent_eq K).1 e
  have hy' : y ∈ J * I := by
    rw [← hker, ← smul_eq_mul]
    exact (Submodule.mem_smul_top_iff J K ⟨y, hyK⟩).1 hy
  rw [← sub_sub_cancel y x]
  exact sub_mem hy' (Ideal.mul_mono_left hIJ (pow_two I ▸ e'))

include c in
/-- At a prime over `I`, functions of `I` whose gradients span those of all its functions generate
`I`. -/
theorem map_le_span_of_gradient_mem (q : Ideal A) [q.IsPrime] (hq : I ≤ q) {d : ℕ} (f : Fin d → A)
    (hf : ∀ l, f l ∈ I)
    (hspan : ∀ x ∈ I, c.gradient q x ∈
      Submodule.span q.ResidueField (Set.range fun l => c.gradient q (f l))) :
    I.map (algebraMap A (Localization.AtPrime q)) ≤
      Ideal.span (Set.range fun l => algebraMap A (Localization.AtPrime q) (f l)) := by
  classical
  let L := Localization.AtPrime q
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing q.primeCompl L inferInstance
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := q.map (algebraMap A L))
    (IsNoetherian.noetherian _) (by
      rw [Localization.AtPrime.map_eq_maximalIdeal]
      exact IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan x hx)
  have hres : Function.Surjective (algebraMap L q.ResidueField) := Ideal.Quotient.mk_surjective
  choose l hl using fun i => hres (α i)
  obtain ⟨⟨s, hs⟩, hsα⟩ := IsLocalization.exist_integer_multiples_of_finite q.primeCompl l
  choose a ha using hsα
  have ha' : ∀ i, algebraMap A q.ResidueField s * α i = algebraMap A q.ResidueField (a i) :=
    fun i => by
      rw [← hl, IsScalarTower.algebraMap_apply A L q.ResidueField,
        IsScalarTower.algebraMap_apply A L q.ResidueField, ← map_mul, ← Algebra.smul_def, ha]
  have hzero : ∀ {y}, y ∈ I → algebraMap A q.ResidueField y = 0 := fun hy =>
    Ideal.algebraMap_residueField_eq_zero.2 (hq hy)
  have hmem : s * x - ∑ j, a j * f j ∈ I :=
    sub_mem (I.mul_mem_left _ hx) (sum_mem fun j _ => I.mul_mem_left _ (hf j))
  have hx' := c.mem_mul_of_deriv_mem hq hmem fun i => by
    refine Ideal.algebraMap_residueField_eq_zero.1 ?_
    have hi := congrFun hα i
    simp only [Finset.sum_apply, Pi.smul_apply, gradient, smul_eq_mul] at hi
    simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hzero hx,
      hzero (hf _), ← ha', zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, hi, sub_self]
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _
    (IsLocalization.map_units L (⟨s, hs⟩ : q.primeCompl)), ← map_mul,
    show s * x = ∑ j, a j * f j + (s * x - ∑ j, a j * f j) by ring, map_add, map_sum]
  refine Submodule.add_mem_sup (Submodule.sum_mem _ fun j _ => ?_) ?_
  · rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rw [smul_eq_mul, ← Ideal.map_mul]
    exact Ideal.mem_map_of_mem _ hx'

include c in
/-- **Coordinates adapted to a smooth closed subset.** -/
theorem exists_adapted_of_smooth (q : Ideal A) [q.IsPrime] (hq : I ≤ q) :
    ∃ (g : A) (r d : ℕ) (h : Fin r ⊕ Fin d → A),
      g ∉ q ∧ r + d = n ∧ (∀ j, h (.inr j) ∈ I) ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
        [IsLocalization.Away g B], ∃ c' : CoordinateSystem k B (Fin r ⊕ Fin d),
          (∀ i, c'.coord i = algebraMap A B (h i)) ∧
            c'.subspaceIdeal = I.map (algebraMap A B) := by
  exact c.exists_adapted_of_span_eq q I fun f hf hspan =>
    c.map_le_span_of_gradient_mem q hq f hf hspan

end DerivedGeometry.CoordinateSystem
