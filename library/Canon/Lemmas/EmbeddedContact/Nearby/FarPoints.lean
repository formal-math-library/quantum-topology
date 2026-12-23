/-
The points of a punctured surface at large heights.
-/
import Canon.Lemmas.EmbeddedContact.Local.Image

/-!
# Points at large heights

## Main results

* `EmbeddedContact.Parametrisation.exists_forall_of_eventually`: the points at large heights are
  near the punctures.
-/

open FarFloer.Taubes Filter Set Topology
open scoped ContDiff Manifold

namespace EmbeddedContact.Parametrisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {u : Parametrisation M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- **The points at large heights** are near the punctures. -/
theorem exists_forall_of_eventually [CompactSpace u.Domain] [T1Space u.Domain]
    (hu : ContinuousOn u.map u.interior) {A : u.Domain → Prop}
    (hA : ∀ p ∈ u.punctures, ∀ᶠ z in 𝓝[≠] p, A z) :
    ∃ S : ℝ, ∀ z ∈ u.interior, S < |(u.map z).1| → A z := by
  by_contra! h
  choose z hz hzS hzA using h
  obtain ⟨F, hF⟩ := exists_ultrafilter_le (atTop : Filter ℝ)
  obtain ⟨p, -, hp⟩ := isCompact_univ.ultrafilter_le_nhds (F.map z) (by simp)
  have h1 : p ∈ u.punctures := by_contra fun h1 => not_tendsto_atTop_of_tendsto_nhds
    ((continuous_fst.abs.tendsto _).comp ((hu.continuousAt
      (u.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds h1)).tendsto.comp hp))
        (tendsto_atTop_mono (fun S => (hzS S).le) hF)
  have h2 : Tendsto z F (𝓝[≠] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hp, .of_forall fun S h => hz S (h ▸ h1)⟩
  obtain ⟨S, hS⟩ := (h2.eventually (hA p h1)).exists
  exact hzA S hS

/-- The points of a holomorphic curve at large heights are near the punctures. -/
theorem IsTamedCurve.exists_forall_of_eventually (hu : u.IsTamedCurve α X) {A : u.Domain → Prop}
    (hA : ∀ p ∈ u.punctures, ∀ᶠ z in 𝓝[≠] p, A z) :
    ∃ S : ℝ, ∀ z ∈ u.interior, S < |(u.map z).1| → A z := by
  have := hu.1
  have := hu.2.1
  exact Parametrisation.exists_forall_of_eventually hu.2.2.2.2.1.continuousOn hA

end EmbeddedContact.Parametrisation
