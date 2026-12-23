/-
Normalised Alexander polynomials of knot complements in the two parts of the library.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.Module
import Canon.Bridge.Proofs.Alexander.ModuleOrder
import Canon.Other.Proofs.Manifold.Casson.AlexanderPolynomial
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Lemmas.Alexander.SpacePolynomial

/-!
# Normalised Alexander polynomials in the two parts of the library

`Alexander.IsAlexanderPolynomial` takes a surjection of the fundamental group onto `ℤ` with the
commutator subgroup as kernel, `Canon.IsAlexanderPolynomialIn` a loop whose class generates the
abelianised group. They agree when that class has infinite order.

## Main results

* `Alexander.isOrderB_module_iff_isGroupAlexanderPolynomial`
* `Alexander.IsNormalizedAlexanderPolynomial.toOther`
* `Canon.IsNormalizedAlexanderPolynomialIn.ofOther`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Alexander

variable {G : Type*} [Group G]

/-- The Alexander module of a surjection whose kernel is the commutator subgroup is the module of
an element sent to the generator. -/
def Module.otherEquiv (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (hker : φ.ker = commutator G) (t : G) (ht : φ t = Multiplicative.ofAdd 1) :
    Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Canon.AlexanderModule t where
  toAddEquiv := show Additive (Abelianization φ.ker) ≃+ Additive (Abelianization (commutator G))
    from MulEquiv.toAdditive (MulEquiv.subgroupCongr hker).abelianizationCongr
  map_smul' p x := by
    refine Module.map_smul_of_T φ hφ (RingHom.id _)
      (show Additive (Abelianization φ.ker) →+ Canon.AlexanderModule t from
        (MulEquiv.toAdditive (MulEquiv.subgroupCongr hker).abelianizationCongr).toAddMonoidHom)
      (fun n k => ?_) p x
    have h := T_smul_mk φ hφ (t ^ n) k
    have hn : (φ (t ^ n)).toAdd = n := by simp [map_zpow, ht]
    rw [hn] at h
    rw [h, RingHom.id_apply]
    let c : commutator G := MulEquiv.subgroupCongr hker k
    change _ = (AddMonoidAlgebra.lift ℤ (AddMonoid.End (Canon.AlexanderModule.Carrier G)) ℤ
      (Canon.AlexanderModule.conjAction.comp (zpowersHom G t))) (AddMonoidAlgebra.single n 1)
      (Additive.ofMul (Abelianization.of c))
    rw [AddMonoidAlgebra.lift_single, one_smul]
    exact congrArg (fun a => Additive.ofMul (Abelianization.of a)) (Subtype.ext rfl)

/-- The orders of the two Alexander modules are the same. -/
theorem isOrderB_module_iff_isGroupAlexanderPolynomial (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (hker : φ.ker = commutator G) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ ↔
      Canon.IsGroupAlexanderPolynomial t Δ := by
  have := LaurentPolynomial.isNoetherianRing ℤ
  rw [Canon.IsGroupAlexanderPolynomial, Canon.isModuleOrder_iff_isOrderB]
  exact ⟨fun h => h.map_linearEquiv (Module.otherEquiv φ hφ hker t ht),
    fun h => h.map_linearEquiv (Module.otherEquiv φ hφ hker t ht).symm⟩

/-- An element sent to the generator by such a surjection generates the abelianised group. -/
theorem zpowers_of_eq_top (φ : G →* Multiplicative ℤ) (hker : φ.ker = commutator G) {t : G}
    (ht : φ t = Multiplicative.ofAdd 1) : Subgroup.zpowers (Abelianization.of t) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun a => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
  refine ⟨(φ g).toAdd, ?_⟩
  change Abelianization.of t ^ (φ g).toAdd = Abelianization.of g
  rw [← map_zpow]
  refine QuotientGroup.eq.2 ?_
  show _ ∈ commutator G
  rw [← hker, MonoidHom.mem_ker]
  simp [map_zpow, ht, ← ofAdd_zsmul]

/-- An element whose class generates the abelianised group and has infinite order gives a
surjection onto `ℤ` with the commutator subgroup as kernel. -/
theorem exists_ker_eq_commutator {t : G} (ht : Subgroup.zpowers (Abelianization.of t) = ⊤)
    (hinf : ∀ n : ℤ, Abelianization.of t ^ n = 1 → n = 0) :
    ∃ φ : G →* Multiplicative ℤ, Function.Surjective φ ∧ φ.ker = commutator G ∧
      φ t = Multiplicative.ofAdd 1 := by
  let p := zpowersHom (Abelianization G) (Abelianization.of t)
  have hb : Function.Bijective p := by
    refine ⟨(injective_iff_map_eq_one p).2 fun a ha => ?_, fun a => ?_⟩
    · exact Multiplicative.toAdd.injective (hinf a.toAdd (by simpa [p] using ha))
    · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (ht ▸ Subgroup.mem_top a)
      exact ⟨Multiplicative.ofAdd i, by simpa [p] using hi⟩
  let e := MulEquiv.ofBijective p hb
  refine ⟨e.symm.toMonoidHom.comp Abelianization.of,
    e.symm.surjective.comp (QuotientGroup.mk'_surjective _), ?_, ?_⟩
  · ext g
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      EmbeddingLike.map_eq_one_iff]
    exact QuotientGroup.eq_one_iff g
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq]
    simp [e, p]

universe u
variable {C Y : Type u} [TopologicalSpace C] [TopologicalSpace Y]

/-- An Alexander polynomial of a knot complement is one of the knot in the other part of the library. -/
theorem IsAlexanderPolynomial.toOther {K : Set Y} (h : C ≃ₜ {y : Y // y ∉ K}) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsAlexanderPolynomial C Δ) : Canon.IsAlexanderPolynomialIn Y K Δ := by
  obtain ⟨-, x, φ, hφ, hker, hord⟩ := hΔ.of_homeomorph h
  obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
  exact ⟨x, t, zpowers_of_eq_top φ hker ht,
    (isOrderB_module_iff_isGroupAlexanderPolynomial φ hφ hker t ht Δ).1 hord⟩

/-- The normalised Alexander polynomial of a knot complement is that of the knot in the other
part of the library. -/
theorem IsNormalizedAlexanderPolynomial.toOther {K : Set Y} (h : C ≃ₜ {y : Y // y ∉ K})
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsNormalizedAlexanderPolynomial C Δ) :
    Canon.IsNormalizedAlexanderPolynomialIn Y K Δ :=
  ⟨hΔ.1.toOther h, hΔ.2.1, hΔ.2.2⟩

/-- A generator of an infinite abelianised group has infinite order. -/
theorem eq_zero_of_zpow_eq_one [Infinite (Abelianization G)] {t : G}
    (ht : Subgroup.zpowers (Abelianization.of t) = ⊤) {n : ℤ}
    (hn : Abelianization.of t ^ n = 1) : n = 0 := by
  by_contra h0
  have hf : IsOfFinOrder (Abelianization.of t) :=
    isOfFinOrder_iff_zpow_eq_one.2 ⟨n, h0, hn⟩
  have : Finite (Subgroup.zpowers (Abelianization.of t)) := hf.finite_zpowers
  have : Finite (Abelianization G) :=
    Finite.of_surjective (fun a : Subgroup.zpowers (Abelianization.of t) => (a : Abelianization G))
      fun b => ⟨⟨b, ht ▸ Subgroup.mem_top b⟩, rfl⟩
  exact not_finite (Abelianization G)

/-- A normalised Alexander polynomial of the knot in the other part of the library is one of the complement,
when that is path connected with infinite first homology. -/
theorem IsNormalizedAlexanderPolynomial.ofOther {K : Set Y} [PathConnectedSpace C]
    (h : C ≃ₜ {y : Y // y ∉ K})
    (hinf : ∀ x : {y : Y // y ∉ K}, Infinite (Abelianization (FundamentalGroup _ x)))
    {Δ : ℤ[T;T⁻¹]} (hΔ : Canon.IsNormalizedAlexanderPolynomialIn Y K Δ) :
    IsNormalizedAlexanderPolynomial C Δ := by
  obtain ⟨⟨x, t, ht, hord⟩, hsymm, hone⟩ := hΔ
  have := hinf x
  obtain ⟨φ, hφ, hker, hφt⟩ := exists_ker_eq_commutator ht fun n => eq_zero_of_zpow_eq_one ht
  have hD : IsAlexanderPolynomial {y : Y // y ∉ K} Δ :=
    ⟨h.surjective.pathConnectedSpace h.continuous, x, φ, hφ, hker,
      (isOrderB_module_iff_isGroupAlexanderPolynomial φ hφ hker t hφt Δ).2 hord⟩
  exact ⟨hD.of_homeomorph h.symm, hsymm, hone⟩

end Alexander

end
