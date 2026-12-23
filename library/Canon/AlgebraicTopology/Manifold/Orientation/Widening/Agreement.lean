import Canon.AlgebraicTopology.Manifold.Orientation

universe u v

namespace ManifoldOrientationAgreement

open TopCat

variable {R : Type u} [CommRing R] {H : Type v} [AddCommGroup H] [Module R H]

/-- Over a module `H ≅ R`, an element `g` is a free generator (`r ↦ r • g` bijective) iff its
image in `R` is a unit.
Catalogue: ht-def-local-orientation-of-a-manifold. -/
theorem bijective_toSpanSingleton_iff_isUnit (e : H ≃ₗ[R] R) (g : H) :
    Function.Bijective (LinearMap.toSpanSingleton R H g) ↔ IsUnit (e g) := by
  constructor
  · intro hb
    obtain ⟨r, hr⟩ := hb.2 (e.symm 1)
    have h1 : r * e g = 1 := by
      have := congrArg e hr
      rwa [LinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul,
        LinearEquiv.apply_symm_apply] at this
    exact IsUnit.of_mul_eq_one_right r h1
  · intro hu
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    refine ⟨fun a b hab => ?_, fun h => ⟨e h * w, ?_⟩⟩
    · have := congrArg e hab
      rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul] at this
      exact hu.mul_left_inj.1 this
    · apply e.injective
      rw [LinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul, mul_assoc, hw, mul_one]

/-- Over a module `H ≅ R` (free of rank one), `g` generates `H` (`span {g} = ⊤`) iff
`LinearMap.toSpanSingleton R H g` is bijective: its range is the span of `g`, and a surjective
`R`-linear endomorphism of `R` is injective.
Catalogue: ht-def-local-orientation-of-a-manifold. -/
theorem span_singleton_eq_top_iff_bijective_toSpanSingleton (e : H ≃ₗ[R] R) (g : H) :
    Submodule.span R {g} = ⊤ ↔ Function.Bijective (LinearMap.toSpanSingleton R H g) := by
  rw [LinearMap.span_singleton_eq_range]
  refine ⟨fun hs => (bijective_toSpanSingleton_iff_isUnit e g).2 ?_,
    fun hb => LinearMap.range_eq_top.2 hb.2⟩
  obtain ⟨r, hr⟩ := LinearMap.range_eq_top.1 hs (e.symm 1)
  have h1 : r * e g = 1 := by
    have := congrArg e hr
    rwa [LinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul,
      LinearEquiv.apply_symm_apply] at this
  exact IsUnit.of_mul_eq_one_right r h1

/-- Over a `ℤ`-module `H ≅ ℤ` there are exactly two free generators (`±` a basis element).
Catalogue: ht-def-local-orientation-of-a-manifold. -/
theorem nat_card_generators_int {A : Type v} [AddCommGroup A] [Module ℤ A] (e : A ≃ₗ[ℤ] ℤ) :
    Nat.card {g : A // Function.Bijective (LinearMap.toSpanSingleton ℤ A g)} = 2 := by
  have eq : {g : A // Function.Bijective (LinearMap.toSpanSingleton ℤ A g)} ≃ ℤˣ :=
    (Equiv.subtypeEquiv e.toEquiv (fun g => bijective_toSpanSingleton_iff_isUnit e g)).trans
      { toFun := fun r => r.2.unit
        invFun := fun v => ⟨v, v.isUnit⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => Units.ext rfl }
  rw [Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- For a space `M` with `H_n(M | x; R) ≅ R` (as on an `n`-manifold, a hypothesis the user
carries), a class `g` is a local orientation (a free generator) iff it generates
`H_n(M | x; R)`, i.e. `span {g} = ⊤`.
Catalogue: ht-def-local-orientation-of-a-manifold. -/
theorem bijective_iff_span_eq_top_of_localHomology (M : TopCat.{u}) (n : ℕ) (x : M)
    (e : (relativeSingularHomologyFunctor R n).obj (pair M {x}ᶜ) ≃ₗ[R] R)
    (g : (relativeSingularHomologyFunctor R n).obj (pair M {x}ᶜ)) :
    Function.Bijective (LinearMap.toSpanSingleton R _ g) ↔ Submodule.span R {g} = ⊤ :=
  (span_singleton_eq_top_iff_bijective_toSpanSingleton e g).symm

/-- With integer coefficients, the case of Hatcher and of Milnor–Stasheff: for a space `M` with
`H_n(M | x; ℤ) ≅ ℤ` (as on an `n`-manifold, a hypothesis the user carries), there are exactly two
local orientations of `M` at `x`.
Catalogue: ht-def-local-orientation-of-a-manifold. -/
theorem nat_card_localOrientation_int (M : TopCat.{0}) (n : ℕ) (x : M)
    (e : (relativeSingularHomologyFunctor ℤ n).obj (pair M {x}ᶜ) ≃ₗ[ℤ] ℤ) :
    Nat.card (LocalOrientation ℤ M n x) = 2 :=
  nat_card_generators_int (A := (relativeSingularHomologyFunctor ℤ n).obj (pair M {x}ᶜ)) e

end ManifoldOrientationAgreement
