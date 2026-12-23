import Canon.Lemmas.DerivedGeometry.SingularSupport.HilbertSyzygy
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The global dimension of polynomial rings

Every module over a principal ideal domain has projective dimension at most one, since a quotient of
an injective module is divisible, hence injective. One more variable adds at most one to the global
dimension, so polynomial rings in finitely many variables over a principal ideal domain have finite
global dimension.

## Main results

* `ComplementaryLemmas.PolynomialDimension.hasProjectiveDimensionLE_one`: principal ideal domains.
* `ComplementaryLemmas.PolynomialDimension.hasProjectiveDimensionLE_mvPolynomial`: polynomial rings.
-/

universe u

open CategoryTheory Limits Abelian

namespace ComplementaryLemmas.PolynomialDimension

section

variable {R : Type u} [CommRing R] [IsPrincipalIdealRing R]

/-- A divisible module over a principal ideal ring is injective. -/
theorem baer_of_divisible {Q : Type u} [AddCommGroup Q] [Module R Q]
    (h : ∀ r : R, r ≠ 0 → ∀ q : Q, ∃ x : Q, r • x = q) : Module.Baer R Q := fun I g => by
  obtain ⟨m, rfl⟩ := IsPrincipalIdealRing.principal I
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨0, fun n hn => ?_⟩
    rw [Submodule.span_zero_singleton] at hn
    subst hn
    exact (map_zero g).symm
  · obtain ⟨x, hx⟩ := h m hm (g ⟨m, Submodule.subset_span (Set.mem_singleton _)⟩)
    refine ⟨LinearMap.toSpanSingleton R Q x, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hn
    rw [LinearMap.toSpanSingleton_apply, smul_assoc, hx, ← map_smul]
    rfl

variable [IsDomain R]

/-- A quotient of an injective module over a principal ideal domain is injective. -/
theorem injective_of_epi {I Q : ModuleCat.{u} R} [Injective I] (p : I ⟶ Q) [Epi p] :
    Injective Q := by
  refine Module.injective_object_of_injective_module
    (inj := (baer_of_divisible fun r hr q => ?_).injective)
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective p).1 inferInstance q
  have : Module.Injective R I := Module.injective_module_of_injective_object R I
  obtain ⟨h, hh⟩ := Module.Injective.extension_property R I R R (LinearMap.lsmul R R r)
    (mul_right_injective₀ hr) (LinearMap.toSpanSingleton R I x)
  refine ⟨p.hom (h 1), ?_⟩
  rw [← map_smul, ← map_smul]
  exact congrArg p.hom ((LinearMap.congr_fun hh 1).trans (one_smul R x))

/-- Every module over a principal ideal domain has projective dimension at most one. -/
theorem hasProjectiveDimensionLE_one (M : ModuleCat.{u} R) : HasProjectiveDimensionLE M 1 := by
  refine HasProjectiveDimensionLT.mk fun i hi N e => ?_
  have h : (ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have := injective_of_epi (cokernel.π (Injective.ι N))
  have : HasInjectiveDimensionLT N 2 := h.hasInjectiveDimensionLT_X₁ 1 inferInstance inferInstance
  exact e.eq_zero_of_hasInjectiveDimensionLT 2 hi

end

/-- The polynomial ring in `n` variables over a ring of global dimension at most `d` has global
dimension at most `d + n`. -/
theorem hasProjectiveDimensionLE_mvPolynomial_fin (R : Type u) [CommRing R] {d : ℕ}
    (hR : ∀ M : ModuleCat.{u} R, HasProjectiveDimensionLE M d) (n : ℕ)
    (M : ModuleCat.{u} (MvPolynomial (Fin n) R)) : HasProjectiveDimensionLE M (d + n) := by
  induction n with
  | zero =>
    exact ModuleCat.forall_hasProjectiveDimensionLE_of_ringEquiv.{u, u}
      (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv hR M
  | succ n ih =>
    exact ModuleCat.forall_hasProjectiveDimensionLE_of_ringEquiv.{u, u}
      (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv
      (Polynomial.hasProjectiveDimensionLE_succ.{u, u} ih) M

/-- A polynomial ring in finitely many variables over a ring of finite global dimension has finite
global dimension. -/
theorem hasProjectiveDimensionLE_mvPolynomial (R : Type u) [CommRing R] {d : ℕ}
    (hR : ∀ M : ModuleCat.{u} R, HasProjectiveDimensionLE M d) (σ : Type u) [Fintype σ]
    (M : ModuleCat.{u} (MvPolynomial σ R)) : HasProjectiveDimensionLE M (d + Fintype.card σ) :=
  ModuleCat.forall_hasProjectiveDimensionLE_of_ringEquiv.{u, u}
    (MvPolynomial.renameEquiv R (Fintype.equivFin σ).symm).toRingEquiv
    (hasProjectiveDimensionLE_mvPolynomial_fin R hR _) M

end ComplementaryLemmas.PolynomialDimension
