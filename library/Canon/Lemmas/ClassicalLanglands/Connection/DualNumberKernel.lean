import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.UnitNonzero
import Mathlib.RingTheory.DualNumber

/-!
# A module killed by the dual number

The dual numbers `K[ε]` over a field have one prime ideal, and the functions on the reduced point
are a module killed by `ε`.

## Main results

* `ClassicalLanglands.subsingleton_primeSpectrum_dualNumber`
* `ClassicalLanglands.eps_dvd_of_eps_mul_eq_zero`
* `ClassicalLanglands.exists_module_dualNumber`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DualNumber Limits

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable (K : Type u) [Field K]

/-- The dual numbers have one prime ideal. -/
theorem subsingleton_primeSpectrum_dualNumber : Subsingleton (PrimeSpectrum K[ε]) := by
  have h (x : PrimeSpectrum K[ε]) : x.asIdeal = Ideal.span {ε} := by
    rcases ideal_trichotomy x.asIdeal with e | e | e
    · have : (ε : K[ε]) ∈ x.asIdeal :=
        x.isPrime.mem_of_pow_mem 2 (by rw [sq, eps_mul_eps]; exact zero_mem _)
      rw [e, Ideal.mem_bot] at this
      exact absurd (congrArg TrivSqZeroExt.snd this) (by simp)
    · exact e
    · exact absurd e x.isPrime.ne_top
  exact ⟨fun x y => PrimeSpectrum.ext ((h x).trans (h y).symm)⟩

variable {K} in
/-- The dual number `ε` kills only its own multiples. -/
theorem eps_dvd_of_eps_mul_eq_zero {a : K[ε]} (h : ε * a = 0) : ε ∣ a := by
  rw [← fst_eq_zero_iff_eps_dvd]
  simpa using congrArg TrivSqZeroExt.snd h

/-- The functions on the reduced point are killed by `ε`. -/
theorem exists_module_dualNumber : ∃ (S : Over (Spec (CommRingCat.of K[ε]))) (P : S.left.Modules),
    (∀ V (t : Γ(P, V)), algebraMap K[ε] Γ(S.left, V) ε • t = 0) ∧ ¬ IsZero P := by
  let φ := CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom
  let S : Over (Spec (CommRingCat.of K[ε])) := Over.mk (Spec.map φ)
  have : Nonempty S.left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  refine ⟨S, SheafOfModules.unit S.left.ringCatSheaf, fun V t => ?_,
    Scheme.Modules.not_isZero_structureSheaf⟩
  have h : (Scheme.ΓSpecIso (CommRingCat.of K[ε])).inv ≫ (Spec.map φ).appLE ⊤ V le_top =
      φ ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (Spec (CommRingCat.of K)).presheaf.map (homOfLE le_top).op := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  have hε : algebraMap K[ε] Γ(S.left, V) ε = 0 := by
    refine (ConcreteCategory.congr_hom h ε).trans ?_
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (Spec (CommRingCat.of K)).presheaf.map (homOfLE le_top).op).hom (φ.hom ε) = 0
    rw [show φ.hom ε = 0 from TrivSqZeroExt.fst_inr K (1 : K), map_zero]
  rw [hε]
  exact zero_mul (M₀ := Γ(S.left, V)) t

end ClassicalLanglands

end
