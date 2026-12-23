/-
The linearised equation of a curve of index one of a regular structure.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ChartPairing
import Canon.Lemmas.EmbeddedContact.Nearby.RegularCurve
import Canon.Lemmas.EmbeddedContact.Regular.Basic
import Canon.Lemmas.FloerApplications.Taubes.Regularity.CurveIndex
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedFunctions
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Translation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Curves of index one of regular structures

An immersed curve of index one of a regular structure that is no cylinder has a linearised equation
whose solutions are the multiples of one function, which is given by translation.  So it has exactly
one solution once the integral of its product with a suitable density is given.

## Main result

* `EmbeddedContact.IsRegularStructure.exists_isRegularTerm`
-/

universe u

open FarFloer.Taubes Function Manifold3 Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- An operator that is onto and has a solution that is not zero has positive index. -/
theorem HasIndexOn.one_le {U : Type*} [AddCommGroup U] [Module ℝ U] {W : Submodule ℝ U}
    {D : U → U} {n : ℤ} (h : HasIndexOn W D n) (hon : SurjOn D W W) {u : U} (hu : u ∈ W)
    (hu0 : u ≠ 0) (hDu : D u = 0) : 1 ≤ n := by
  obtain ⟨hD, h1, h2, h3⟩ := h
  let F := (hD.mk' _).submoduleComap W
  have : FiniteDimensional ℝ F.ker := h1
  have h4 : Module.finrank ℝ (W ⧸ F.range) = 0 := by
    have : Subsingleton (W ⧸ F.range) := Submodule.Quotient.subsingleton_iff.2 <|
      LinearMap.range_eq_top.2 fun g => by
        obtain ⟨u, hu, hug⟩ := hon g.2
        exact ⟨⟨⟨u, hu⟩, (congrArg (· ∈ W) hug).mpr g.2⟩, Subtype.ext hug⟩
    exact Module.finrank_zero_of_subsingleton
  let x : F.ker := ⟨⟨⟨u, hu⟩, (congrArg (· ∈ W) hDu).mpr W.zero_mem⟩, Subtype.ext hDu⟩
  have h5 : 0 < Module.finrank ℝ F.ker := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨x, fun h => hu0 (congrArg (fun x : F.ker => x.1.1.1) h)⟩
  have h6 := (LinearMap.index_eq_finrank_sub (f := F)).symm.trans h3
  omega

end FarFloer.Taubes

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M} {σ : u.Domain → ℤˣ}
  {l : u.Domain → ℤ} {e : u.Domain → ℝ × Space} {X : u.Domain → ℂ} {T : u.Domain → ℂ →L[ℝ] ℂ}
  {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- The operator on functions of a regular curve of index one is onto. -/
theorem IsRegularStructure.exists_surfaceOperator_eq (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (h : IsRegularStructure α J) (h0 : ¬ IsOrbitCylinder α u)
    (hI : HasCurveIndex α J u 1) (hu : IsFramedCurve α J u σ l e X T A) {g : u.Domain → ℂ}
    (hg : g ∈ surfaceFields u σ) : ∃ f ∈ surfaceFields u σ, surfaceOperator u X T f = g := by
  have hJ := h.isCompatibleStructure
  obtain ⟨h1, h2, -⟩ := hu.bijOn hα hn hJ
  obtain ⟨ξ, hξ, hξg⟩ := h.exists_normalOperator_eq u hu.isCurve h0 hu.injective_curveDeriv hI _
    (h2.mapsTo hg)
  obtain ⟨f, hf, rfl⟩ := h1.surjOn hξ
  exact ⟨f, hf, eq_of_frameForm_eq (e := e) (X := X) hα hJ hu.ne_zero hu.isSurfaceField.ne_zero
    (fun p hp => (surfaceOperator_of_mem_punctures hp).trans (hg.1 p hp).symm)
    ((hu.normalOperator_eq f hf.2.1).symm.trans hξg)⟩

/-- **The linearised equation of a curve of index one** of a regular structure is regular, if the
integral against a suitable density in a chart is given. -/
theorem IsRegularStructure.exists_isRegularTerm [T1Space u.Domain] [IsManifold 𝓘(ℂ) ω u.Domain]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (h : IsRegularStructure α J)
    (hu : u.IsCurve α J) (h0 : ¬ IsOrbitCylinder α u)
    (hi : ∀ z ∈ u.interior, Injective (curveDeriv u z)) (hI : HasCurveIndex α J u 1) :
    ∃ (σ : u.Domain → ℤˣ) (l : u.Domain → ℤ) (e : u.Domain → ℝ × Space) (X : u.Domain → ℂ)
      (T : u.Domain → ℂ →L[ℝ] ℂ) (A : u.Domain → ℝ → ℂ →L[ℝ] ℂ)
      (hf : IsFramedCurve α J u σ l e X T A) (z₀ : u.Domain) (θ : ℂ → ℂ) (θ' : u.Domain → ℂ),
      (ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
        tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' u.interior ∧
        chartPairing z₀ θ (fun z => normalQuotient α J u e z (1, 0)) ≠ 0) ∧
      Continuous θ' ∧ tsupport θ' ⊆ u.interior ∧
      (∀ f : u.Domain → ℂ, ContinuousOn f u.interior → ∫ z : surface u, (θ' z * f z).re
        ∂(surfaceMetric hf.isSurfaceField).volume = chartPairing z₀ θ f) ∧
      IsRegularTerm hf.isSurfaceField θ' fun z =>
        -(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)) := by
  have hJ := h.isCompatibleStructure
  by_contra hG
  obtain ⟨σ, l, e, X, T, A, hf⟩ := exists_isFramedCurve hα hn hJ hu hi
  have : CompactSpace u.Domain := hu.1
  have : T2Space u.Domain := hu.2.1
  have hT := hf.isTransverseFrame hα hJ
  obtain ⟨t, ht, ht0, htq⟩ := hT.exists_translationFunction (J := ⟨J, hJ⟩) hα hn
  have htq' (z) (hz : z ∈ u.interior) : t z = normalQuotient α J u e z (1, 0) := htq z ⟨hz, hi z hz⟩
  obtain ⟨z₀, θ, hθ, hθc, hθs, -, hθq⟩ := hT.exists_chartPairing_ne_zero (J := ⟨J, hJ⟩) hα hn
    hf.isCriticalFamily h0
  replace hθs := hθs.trans (inter_subset_inter_right _ (preimage_mono fun z hz => hz.1))
  have hθt : chartPairing z₀ θ t ≠ 0 := (chartPairing_congr hθs htq').trans_ne hθq
  obtain ⟨θ', hθ', hθ's, hθ't⟩ := exists_integral_eq_chartPairing hf.isSurfaceField hθ hθc hθs
  have hon (g) (hg : g ∈ surfaceFields u σ) := h.exists_surfaceOperator_eq hα hn h0 hI hf hg
  obtain ⟨n, hn'⟩ := exists_hasSurfaceIndex (hX := hf.isSurfaceField) hf.isSurfacePotential
  have h1 := IsTransverseFrame.add_two_mul_le (J := ⟨J, hJ⟩) hα hn hT hn' hI
  have h2 := (hasSurfaceIndex_iff.1 hn').one_le hon ht (fun h => hθt <| by simp [h, chartPairing])
    ht0
  obtain rfl : n = 1 := by omega
  exact hG ⟨σ, l, e, X, T, A, hf, z₀, θ, θ', ⟨hθ, hθc, hθs, hθq⟩, hθ', hθ's, hθ't,
    isRegularTerm_of_hasSurfaceIndex hf.isSurfaceField hf.isSurfacePotential
      hf.isNondegeneratePotential hn' hon ht ht0 hθ' hθ's
      ((hθ't t ht.2.1.continuousOn).trans_ne hθt)⟩

end EmbeddedContact
