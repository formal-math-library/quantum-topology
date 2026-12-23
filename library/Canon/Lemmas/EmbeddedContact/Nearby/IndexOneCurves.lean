/-
Regular holomorphic curves of index one, their ends and the surfaces near them.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.DistinctCurves
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBoxes
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.EmbeddedContact.Regular.RegularTerm
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndWindings
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ActionInequality
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Regular curves of index one

For a regular structure every immersed holomorphic curve of index one has a frame of its normal
bundle and a weight for which its linearised equation is regular. The surfaces near a curve lie in
finitely many boxes, and the surfaces near two curves are translates of each other only if the
curves are.

## Main results

* `EmbeddedContact.IsRegularStructure.exists_regularCurve`
* `EmbeddedContact.RegularCurve.exists_forall_isEnd`: the ends of a curve between orbit sets.
* `EmbeddedContact.RegularCurve.exists_forall_image_eq_shift`: graphs over different curves.
-/

universe u

open Complex Filter Function Manifold3 Set
open FarFloer.Taubes MeasureTheory Topology
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {L : ℝ}

/-- **Regular curves**: immersed curves of index one, for a regular structure. -/
theorem IsRegularStructure.exists_regularCurve (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (h : IsRegularStructure α J) {u : Parametrisation M} (hu : u.IsCurve α J)
    (h0 : ¬ IsOrbitCylinder α u) (hi : ∀ z ∈ u.interior, Injective (curveDeriv u z))
    (hI : HasCurveIndex α J u 1) :
    ∃ C : RegularCurve α J, C.curve = u ∧ ∃ (z₀ : C.curve.Domain) (θ : ℂ → ℂ),
      (ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
        tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' C.curve.interior ∧
        chartPairing z₀ θ (fun z => normalQuotient α J C.curve C.frame z (1, 0)) ≠ 0) ∧
      ∀ f : C.curve.Domain → ℂ, ContinuousOn f C.curve.interior →
        ∫ z : surface C.curve, (C.weight z * f z).re
          ∂(surfaceMetric C.isFramedCurve.isSurfaceField).volume = chartPairing z₀ θ f := by
  by_contra hG
  obtain ⟨h1, h2, h3, h4, -⟩ := id hu
  obtain ⟨σ, l, e, X, T, A, hf, z₀, θ, θ', hθ, hθ', hθs, hθi, hR⟩ :=
    h.exists_isRegularTerm hα hn hu h0 hi hI
  exact hG ⟨⟨u, σ, l, e, X, T, A, θ', hf, hθ', hθs, hR⟩, rfl, z₀, θ, hθ, hθi⟩

namespace RegularCurve

/-- **The ends** of a curve with ends of small action. -/
theorem exists_forall_isEnd (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {ι : Type*} {Ψ : ι → ℝ × ℂ → M}
    (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0))
    (C : RegularCurve α J) (h0 : ¬ IsOrbitCylinder α C.curve) {P N : Set M →₀ ℕ}
    (hPN : C.curve.HasEnds α P N) (hP : action α P < L) (hN : action α N < L) :
    ∃ (i : C.curve.Domain → ι) (m : C.curve.Domain → ℕ), ∀ z ∈ C.curve.punctures,
      C.curve.IsEnd α z (C.side z) (range fun t => Ψ (i z) (t, 0)) (m z) := by
  classical
  have h1 (D : Set M) (hD : D ∈ (P + N).support) :
      sInf {T | ∃ γ, IsReebOrbit α γ T ∧ range γ = D} < L :=
    (Finset.mem_union.1 (Finsupp.support_add hD)).elim
      (fun h => (sInf_period_le_action h).trans_lt hP)
      fun h => (sInf_period_le_action h).trans_lt hN
  have h2 (D : Set M) (hD : D ∈ (P + N).support) : ∃ i, D = range fun t => Ψ i (t, 0) := by
    obtain ⟨γ, T, hγ, rfl⟩ := (Finset.mem_union.1 (Finsupp.support_add hD)).elim
      (hPN.isOrbitSet.1 D) (hPN.isOrbitSet.2 D)
    exact hL γ T hγ (sInf_period_eq hα hγ ▸ h1 _ hD)
  have h3 : Nonempty ι := by
    have h3 := (C.isFramedCurve.isCurve.isTamedCurve hα hJ).action_le_of_hasEnds hα
      (isTamedStructure_complexStructure hα hJ) hPN
    have h4 : P ≠ 0 := by
      rintro rfl
      rw [action_zero] at h3
      exact h0 (h3.2 (h3.1.antisymm action_nonneg))
    obtain ⟨D, hD⟩ := Finsupp.support_nonempty_iff.2 h4
    exact ⟨(h2 D (by simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at hD ⊢; omega)).choose⟩
  obtain ⟨ψ, k, hψ, -⟩ := C.isFramedCurve.exists_isLineFrame
  have h4 (z) (hz : z ∈ C.curve.punctures) :
      ∃ i m, C.curve.IsEnd α z (C.side z) (range fun t => Ψ i (t, 0)) m := by
    obtain ⟨D, m, hD, -⟩ := hψ.exists_isEnd z hz
    obtain ⟨i, rfl⟩ := h2 D (hPN.mem_support hz hD)
    exact ⟨i, m, hD⟩
  choose! i m h4 using h4
  exact ⟨i, m, h4⟩

/-- **Boxes** of the discs normal to a curve. -/
theorem eventually_exists_isNormalBox (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (C : RegularCurve α J) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ (n : ℕ) (x₀ : Fin n → M) (κ : Fin n → ℂ → C.curve.Domain) (Ω : Fin n → Set ℂ),
        (∀ j, IsNormalBox α J E C.curve C.frame C.field r (x₀ j) (κ j) (Ω j)) ∧
          C.curve.interior ⊆ ⋃ j, κ j '' Ω j := by
  obtain ⟨r, n, x₀, κ, Ω, hr, h1, h2⟩ := exists_isNormalBox hα hn hJ hE C.isFramedCurve
  filter_upwards [Ioo_mem_nhdsGT hr] with r' hr'
  exact ⟨n, x₀, κ, Ω, fun j => (h1 j).mono hr'.2.le, h2⟩

/-- **Graphs over different curves** are different. -/
theorem exists_forall_image_eq_shift (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (C C' : RegularCurve α J)
    (h0 : ¬ IsOrbitCylinder α C.curve) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ (f : C.curve.Domain → ℂ) (f' : C'.curve.Domain → ℂ) (c : ℝ),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.curve.interior →
      (∀ z ∈ C.curve.interior, ‖fieldJet C.field f z‖ ≤ r) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f' C'.curve.interior →
      (∀ z ∈ C'.curve.interior, ‖fieldJet C'.field f' z‖ ≤ r) →
      (C.graph E f).image = ((C'.graph E f').shift c).image →
        ∃ s, C.curve.image = (C'.curve.shift s).image := by
  obtain ⟨r₀, hr₀, h⟩ := EmbeddedContact.exists_forall_image_eq_shift hα hn hJ hE C.isFramedCurve
    C'.isFramedCurve h0
  have hjet {v : Parametrisation M} {Y f : v.Domain → ℂ} {z : v.Domain} {r : ℝ}
      (hr : r ∈ Ioo 0 (r₀ / 3)) (h : ‖fieldJet Y f z‖ ≤ r) : jetSize Y f z ≤ r₀ := by
    have h1 := (norm_fst_le (fieldJet Y f z)).trans h
    have h2 := (norm_snd_le (fieldJet Y f z)).trans h
    have h3 := (norm_fst_le (fieldJet Y f z).2).trans h2
    have h4 := (norm_snd_le (fieldJet Y f z).2).trans h2
    simp only [fieldJet] at h1 h3 h4
    rw [jetSize]
    linarith [hr.2]
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr₀ three_pos)] with r hr f f' c hf hfr hf' hfr' hc
  exact h f f' c hf (fun z hz => hjet hr (hfr z hz)) hf' (fun z hz => hjet hr (hfr' z hz)) hc.subset

end RegularCurve

end EmbeddedContact
