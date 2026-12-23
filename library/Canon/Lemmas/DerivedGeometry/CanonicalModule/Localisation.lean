import Canon.DerivedGeometry.CanonicalModule
import Canon.Lemmas.RingTheory.BaseChangeMapExterior
import Canon.Lemmas.RingTheory.BaseChangeMapLocalization
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Localisation of the top forms

When the differentials are finite projective, the forms of a localisation are the localisations of
the forms.  A linear map into a module is bijective when it is so after localising at generators of
the unit ideal, the source being localised exactly and the target up to torsion.

## Main results

* `DerivedGeometry.canonicalModuleMap_away`: the forms on a principal localisation.
* `LinearMap.bijective_of_away`: bijectivity is local.
-/

universe u

noncomputable section

namespace DerivedGeometry

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- Forms on the localisation at `a` are forms over a power of `a`, and forms vanishing there are
killed by a power of `a`. -/
theorem canonicalModuleMap_away [Module.Finite R Ω[R⁄k]] [Module.Projective R Ω[R⁄k]]
    (f : R →ₐ[k] S) (a : R) (hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away a S)
    (d : ℕ) :
    (∀ ν, ∃ (n : ℕ) (ω : canonicalModule k R d), canonicalModuleMap f d ω = f a ^ n • ν) ∧
      ∀ ω, canonicalModuleMap f d ω = 0 → ∃ n : ℕ, a ^ n • ω = 0 := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have : IsLocalization.Away a S := hloc
  have hΩ : f.toRingHom.IsBaseChangeMap (differentialMap f).toAddMonoidHom := by
    refine (RingHom.isBaseChangeMap_iff_of_away a hloc fun r x =>
      (differentialMap f).map_smulₛₗ r x).2 ⟨fun y => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers a)
        (KaehlerDifferential.map k k R S) y
      refine ⟨n, x, hx.symm.trans ((algebra_compatible_smul S (a ^ n) y).trans ?_)⟩
      rw [map_pow]
      rfl
    · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers a)
        (KaehlerDifferential.map k k R S) (m := x)).1 hx
      exact ⟨n, hn⟩
  have hU := hΩ.exteriorPower (U := (canonicalModuleMap f d).toAddMonoidHom)
    (fun r x => (canonicalModuleMap f d).map_smulₛₗ r x) fun m => by
      let := Module.compHom (canonicalModule k S d) f.toRingHom
      change exteriorPower.alternatingMapLinearEquiv (canonicalAlternating f d) _ = _
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      rfl
  exact (RingHom.isBaseChangeMap_iff_of_away a hloc
    fun r x => (canonicalModuleMap f d).map_smulₛₗ r x).1 hU

end DerivedGeometry

namespace LinearMap

variable {R M M' : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- A linear map that becomes bijective on localisations at generators of the unit ideal is
bijective, when the source maps to its localisations with fractions and torsion as kernels, and
the target with torsion as kernels. -/
theorem bijective_of_away {ι : Type*} {a : ι → R} (ha : Ideal.span (Set.range a) = ⊤)
    (L : M →ₗ[R] M') {S N N' : ι → Type u} [∀ i, CommRing (S i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module (S i) (N i)] [∀ i, AddCommGroup (N' i)] [∀ i, Module (S i) (N' i)]
    {φ : ∀ i, R →+* S i} (p : ∀ i, M →ₛₗ[φ i] N i) (g : ∀ i, M' →ₛₗ[φ i] N' i)
    (L' : ∀ i, N i →ₗ[S i] N' i) (hL : ∀ i x, L' i (p i x) = g i (L x))
    (hL' : ∀ i, Function.Bijective (L' i))
    (hp : ∀ i, (∀ y, ∃ (n : ℕ) (x : M), p i x = φ i (a i) ^ n • y) ∧
      ∀ x, p i x = 0 → ∃ n : ℕ, a i ^ n • x = 0)
    (hg : ∀ i x, g i x = 0 → ∃ n : ℕ, a i ^ n • x = 0) : Function.Bijective L := by
  refine ⟨(injective_iff_map_eq_zero L).2 fun x hx => (Submodule.mem_bot R).1 ?_,
    LinearMap.range_eq_top.1 (Submodule.eq_top_iff'.2 fun c => ?_)⟩
  · refine Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ _ ha x ?_
    rintro ⟨_, i, rfl⟩
    obtain ⟨n, hn⟩ := (hp i).2 x ((hL' i).1 (by rw [hL, hx, map_zero, map_zero]))
    exact ⟨n, (Submodule.mem_bot R).2 hn⟩
  · refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ ha c ?_
    rintro ⟨_, i, rfl⟩
    obtain ⟨ν, hν⟩ := (hL' i).2 (g i c)
    obtain ⟨n, ω, hω⟩ := (hp i).1 ν
    obtain ⟨m, hm⟩ := hg i (L ω - a i ^ n • c) (by
      rw [map_sub, ← hL, hω, map_smul, hν, (g i).map_smulₛₗ, map_pow, sub_self])
    refine ⟨m + n, a i ^ m • ω, ?_⟩
    rw [pow_add, mul_smul, map_smul, ← sub_eq_zero, ← smul_sub, hm]

end LinearMap

end
