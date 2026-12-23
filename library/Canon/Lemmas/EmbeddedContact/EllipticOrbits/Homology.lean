/-
The embedded contact homology of a contact form without hyperbolic orbits.
-/
import Canon.EmbeddedContact.Homology
import Canon.Lemmas.EmbeddedContact.Adjunction.Inequality
import Canon.Lemmas.EmbeddedContact.EllipticOrbits.FieldParity
import Canon.Lemmas.EmbeddedContact.EllipticOrbits.OrbitParity
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Generic
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Canon.Lemmas.GaugeAnalysis.EchUnique

/-!
# Contact forms without hyperbolic orbits

If no closed orbit of the Reeb field is hyperbolic, then all holomorphic curves in the
symplectisation have an even index.  For a generic structure a current of index one would have a
component of index one, so there are none and the differential of embedded contact homology is
zero.  The homology is then free on the orbit sets.

## Main results

* `EmbeddedContact.HasCurveIndex.even`
* `EmbeddedContact.exists_isGδ_unparametrisedModuli_eq_empty`
* `EmbeddedContact.isEmbeddedContactHomologyModTwo_iff`
-/

universe u

open FarFloer.Taubes Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **Without hyperbolic orbits** all holomorphic curves have an even index. -/
theorem HasCurveIndex.even [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hh : ∀ C, ¬ IsHyperbolicOrbit α C) {v : Parametrisation M}
    (hv : v.IsCurve α J) {n : ℤ} (h : HasCurveIndex α J v n) : Even n := by
  obtain ⟨ψ, σ, C, a, l, i, X, c, hψ, hψα, he, hX, -, rfl⟩ := h
  obtain ⟨_, _, _, _, -⟩ := hv
  have h1 : ∑ p ∈ v.punctures, (σ p : ℤ) * (l p + i p) =
      ∑ p ∈ v.punctures, (σ p : ℤ) * (1 + i p) - ∑ p ∈ v.punctures, (σ p : ℤ) * (1 - l p) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h1]
  refine (even_two_mul c).add (.sub ?_ hX.even_sum)
  exact Finset.sum_induction _ _ (fun _ _ => Even.add) .zero fun p hp =>
    (odd_one.add_odd ((he p hp).2.odd hα hn hJ hψ hψα (hh _))).mul_left _

variable [CompactSpace M] [T2Space M]

/-- For generic structures **no current has index one**, if no orbit is hyperbolic. -/
theorem exists_isGδ_unparametrisedModuli_eq_empty (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hh : ∀ C, ¬ IsHyperbolicOrbit α C)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ G : Set {J : HeegaardFloer.EndomorphismField (𝓡 3) M // IsCompatibleStructure α J},
      IsGδ G ∧ Dense G ∧ ∀ J ∈ G, ∀ p m, unparametrisedModuli α J.1 p m = ∅ := by
  obtain ⟨G, hG, hd, h⟩ := exists_isGδ_regular hα hn
  refine ⟨G, hG, hd, fun J hJ p m => image_eq_empty.2 <| eq_empty_of_forall_notMem fun 𝒞 h𝒞 => ?_⟩
  obtain ⟨v, hv, -, -, h1, -⟩ := (((h𝒞.2 1).2 rfl).nonneg_and_eq_one hα hn he
    fun v hv hc => (h J hJ v hv hc).1).2.2 rfl
  exact Int.not_even_one (h1.even hα hn J.2 hh hv)

variable {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- **Embedded contact homology without hyperbolic orbits** is free on the orbit sets. -/
theorem isEmbeddedContactHomologyModTwo_iff (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hh : ∀ C, ¬ IsHyperbolicOrbit α C)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {V : ModuleCat.{u} (ZMod 2)} :
    IsEmbeddedContactHomologyModTwo α Γ o V ↔
      Nonempty (V ≃ₗ[ZMod 2] (Generator α Γ →₀ ZMod 2)) := by
  have h0 {V : ModuleCat.{u} (ZMod 2)} (e : V ≃ₗ[ZMod 2] (Generator α Γ →₀ ZMod 2)) :
      IsEmbeddedContactHomologyModTwo α Γ o V := by
    obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
    obtain ⟨G, hG, hd, h⟩ := exists_isGδ_unparametrisedModuli_eq_empty hα hn hh he
    refine ⟨‹_›, ‹_›, hα, hn, ⟨⟨J, hJ⟩⟩, G, hG, hd, fun J hJ => ?_⟩
    have h1 : countModTwo α J.1 Γ = 0 := by
      ext p m
      simp [countModTwo, h J hJ]
    have h2 : differential α J.1 Γ = 0 := by
      refine Finsupp.lhom_ext fun p r => ?_
      simp [differential, MonopoleFloer.matrixEndomorphism, h1]
    have h3 : LinearMap.ker (differential α J.1 Γ) = ⊤ := by rw [h2, LinearMap.ker_zero]
    have h4 : (LinearMap.range (differential α J.1 Γ)).submoduleOf
        (LinearMap.ker (differential α J.1 Γ)) = ⊥ := by
      rw [h2]
      simp [Submodule.submoduleOf]
    let i : homology α J.1 Γ ≃ₗ[ZMod 2] (Generator α Γ →₀ ZMod 2) :=
      (Submodule.quotEquivOfEqBot _ h4).trans ((LinearEquiv.ofEq _ _ h3).trans Submodule.topEquiv)
    exact ⟨fun p => ⟨by simp [h J hJ], fun m => by simp [h J hJ]⟩, by rw [h2, LinearMap.comp_zero],
      ⟨(i.trans e.symm).toModuleIso⟩⟩
  refine ⟨fun h => ?_, fun ⟨e⟩ => h0 e⟩
  exact GaugeAnalysis.EchUnique.nonempty_iso_modTwo h
    (h0 (V := ModuleCat.of (ZMod 2) (Generator α Γ →₀ ZMod 2)) (LinearEquiv.refl _ _))

end EmbeddedContact
