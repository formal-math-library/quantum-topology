/-
The curvature and the characteristic class of a differential character.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.Checks.DifferentialCharacter.Curvature

/-!
# The characteristic class of a differential character

Every differential character has exactly one pair of a curvature form and a class in the integral
cohomology, in the sense of `Manifold.HasCharacteristicPair`.

## Main results

* `Checks.DifferentialCharacter.existsUnique_hasCharacteristicPair`: the pair exists and is unique.
* `Checks.DifferentialCharacter.apply_toCycles_of_hasCharacteristicPair`: its form is the curvature.
-/

open CategoryTheory MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace Checks.DifferentialCharacter

open Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

/-- A real functional with integral values is an integral one. -/
theorem exists_intCast_eq {A : Type*} [AddCommGroup A] (f : A →ₗ[ℤ] ℝ)
    (hf : ∀ a, ∃ m : ℤ, f a = m) : ∃ n : A →ₗ[ℤ] ℤ, ∀ a, f a = n a := by
  choose m hm using hf
  refine ⟨(AddMonoidHom.mk' m fun a b => ?_).toIntLinearMap, hm⟩
  have h : ((m (a + b) : ℤ) : ℝ) = ((m a + m b : ℤ) : ℝ) := by
    rw [← hm, Int.cast_add, ← hm, ← hm, map_add]
  exact_mod_cast h

/-- A real cochain with integral values on cycles agrees with an integral cochain on cycles. -/
theorem exists_integral_of_cycles {T : (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] ℝ}
    (hT : ∀ z, chainBoundary k z = 0 → ∃ m : ℤ, T z = m) :
    ∃ n : (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] ℤ, ∀ z, chainBoundary k z = 0 → T z = n z := by
  obtain ⟨l, hl⟩ := exists_intCast_eq
    (T ∘ₗ (LinearMap.ker (chainBoundary (I := I) (M := M) k)).subtype) fun z => hT z z.2
  obtain ⟨n, hn⟩ := (chainBoundary (I := I) (M := M) k).exists_comp_subtype_eq_of_free l
  exact ⟨n, fun z hz => (hl ⟨z, hz⟩).trans
    (congrArg Int.cast (LinearMap.congr_fun hn ⟨z, hz⟩).symm)⟩

/-- A character is a real cochain modulo one. -/
theorem exists_cochain
    (α : ((smoothSingularChainComplex I M).cycles (k + 1) : ModuleCat.{u} ℤ) →+
      AddCircle (1 : ℝ)) :
    ∃ T : (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] ℝ, ∀ z,
      α z = (T (((smoothSingularChainComplex I M).iCycles (k + 1)).hom z) : AddCircle (1 : ℝ)) := by
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℝ))).extension_property_addMonoidHom
    ((smoothSingularChainComplex I M).iCycles (k + 1)).hom.toAddMonoidHom
    (smoothSingularChainComplex.iCycles_injective I M (k + 1)) α
  choose t ht using fun σ : SmoothSimplex I M (k + 1) =>
    QuotientAddGroup.mk_surjective (χ (Finsupp.single σ 1))
  let T : (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] ℝ := Finsupp.linearCombination ℤ t
  have h : χ = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp T.toAddMonoidHom :=
    Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ((ht σ).symm.trans
      (congrArg _ ((Finsupp.linearCombination_single ℤ 1 σ).trans (one_smul ℤ _)).symm))
  exact ⟨T, fun z => (DFunLike.congr_fun hχ z).symm.trans (DFunLike.congr_fun h _)⟩

/-- The boundary of a chain as a cycle. -/
theorem cycleOfChain_chainBoundary (B : SmoothSimplex I M (k + 2) →₀ ℤ) :
    cycleOfChain (chainBoundary (k + 1) B) (chainBoundary_chainBoundary k B) =
      ((smoothSingularChainComplex I M).toCycles (k + 2) (k + 1)).hom B :=
  smoothSingularChainComplex.iCycles_injective I M (k + 1) (by
    rw [iCycles_cycleOfChain, smoothSingularChainComplex.iCycles_toCycles]
    rfl)

/-- The form of a pair of a character is its curvature. -/
theorem apply_toCycles_of_hasCharacteristicPair {α : differentialCharacters I M (k + 1)}
    {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 2)]→L[ℝ] ℝ} {φ : smoothCohomology I M (k + 1)}
    (h : HasCharacteristicPair α Ω φ) (B : SmoothSimplex I M (k + 2) →₀ ℤ) :
    α.1 (((smoothSingularChainComplex I M).toCycles (k + 2) (k + 1)).hom B) =
      (chainIntegral I Ω B : AddCircle (1 : ℝ)) := by
  obtain ⟨T, c, -, hT, hB⟩ := h
  have h0 : ((c.1 B : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨c.1 B, by simp⟩
  rw [← cycleOfChain_chainBoundary, hT, hB, AddCircle.coe_add, h0, zero_add]

/-- The class of a pair of a character is determined by the character. -/
theorem eq_of_hasCharacteristicPair {α : differentialCharacters I M (k + 1)}
    {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 2)]→L[ℝ] ℝ} {φ φ' : smoothCohomology I M (k + 1)}
    (h : HasCharacteristicPair α Ω φ) (h' : HasCharacteristicPair α Ω φ') : φ = φ' := by
  obtain ⟨T, c, rfl, hT, hB⟩ := h
  obtain ⟨T', c', rfl, hT', hB'⟩ := h'
  obtain ⟨n, hn⟩ := exists_integral_of_cycles (T := T' - T) fun z hz => by
    have h1 := (hT' z hz).symm.trans (hT z hz)
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨m, hm⟩ := h1
    exact ⟨m, by simpa using hm.symm⟩
  refine (Submodule.Quotient.eq _).2 ⟨n, LinearMap.ext fun B => ?_⟩
  have h1 := hn _ (chainBoundary_chainBoundary k B)
  have h2 := (hB B).symm.trans (hB' B)
  rw [LinearMap.sub_apply] at h1
  have h3 : ((n (chainBoundary (k + 1) B) : ℤ) : ℝ) = ((c.1 B - c'.1 B : ℤ) : ℝ) := by
    rw [← h1, Int.cast_sub]
    linarith
  exact_mod_cast h3

/-- **Every character has exactly one pair of a curvature and a characteristic class.** -/
theorem existsUnique_hasCharacteristicPair (α : differentialCharacters I M (k + 1)) :
    ∃! p : ((x : M) → TangentSpace I x [⋀^Fin (k + 2)]→L[ℝ] ℝ) × smoothCohomology I M (k + 1),
      IsSmoothForm I p.1 ∧ HasCharacteristicPair α p.1 p.2 := by
  obtain ⟨Ω, ⟨hΩ, hα⟩, huniq⟩ := (mem_iff_existsUnique_curvature α.1).1 α.2
  obtain ⟨φ, hφ⟩ : ∃ φ, HasCharacteristicPair α Ω φ := by
    obtain ⟨T, hT⟩ := exists_cochain α.1
    obtain ⟨c, hc⟩ := exists_intCast_eq (chainIntegral I Ω - T ∘ₗ chainBoundary (k + 1)) fun B => by
      have h1 := (hα B).symm.trans (hT _)
      rw [smoothSingularChainComplex.iCycles_toCycles, ← sub_eq_zero, ← AddCircle.coe_sub,
        AddCircle.coe_eq_zero_iff] at h1
      obtain ⟨m, hm⟩ := h1
      exact ⟨m, hm.symm.trans (by simp)⟩
    have hc0 : c ∈ smoothCocycles I M (k + 1) := LinearMap.mem_ker.2 (LinearMap.ext fun P => by
      have h1 := hc (chainBoundary (k + 2) P)
      rw [LinearMap.sub_apply, LinearMap.comp_apply, chainBoundary_chainBoundary, map_zero,
        sub_zero, chainIntegral_chainBoundary_eq_zero_of_closed hΩ (extDeriv_curvature hΩ hα)] at h1
      exact_mod_cast h1.symm)
    refine ⟨smoothCohomology.mk ⟨c, hc0⟩, T, ⟨c, hc0⟩, rfl, fun z hz => ?_, fun B => ?_⟩
    · rw [hT, iCycles_cycleOfChain]
    · exact sub_eq_iff_eq_add.1 (hc B)
  refine ⟨(Ω, φ), ⟨hΩ, hφ⟩, fun p hp => ?_⟩
  have h1 : p.1 = Ω := huniq _ ⟨hp.1, apply_toCycles_of_hasCharacteristicPair hp.2⟩
  exact Prod.ext h1 (eq_of_hasCharacteristicPair (h1 ▸ hp.2) hφ)

end Checks.DifferentialCharacter
