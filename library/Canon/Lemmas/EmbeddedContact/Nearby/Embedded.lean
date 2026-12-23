/-
Holomorphic curves of nearby structures that tend to a curve of index one are embedded.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscCount
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscCover
import Canon.Lemmas.EmbeddedContact.Nearby.VerticalEnds
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedCurves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.LocalAddition
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TangentPlanes

/-!
# Curves near an embedded curve

Holomorphic curves for almost complex structures that tend to that of a symplectisation may tend to
a single curve `u` of index one, also at its ends.  Then they are embedded, like `u`.

## Main results

* `EmbeddedContact.TendstoCurrent.eventually_injOn`
-/

open FarFloer.Taubes Filter Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N q : Set M →₀ ℕ} {v : ℕ → Parametrisation M}
  {u : Parametrisation M}

/-- **The curves** are embedded. -/
theorem TendstoCurrent.eventually_injOn (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (hs : IsNearSequence o α J L α' X') (hu : u.IsCurve α J)
    (hc : ¬ IsOrbitCylinder α u)
    (hI : HasECHIndex α J (P + q) (N + q) (.single u.image 1 + cylinderCurrent q) 1)
    (h : TendstoCurrent α J α' X' v P N (.single u.image 1))
    (hC : ∀ C ∈ (P + N).support, HasCharts α J α' X' C) :
    ∀ᶠ n in atTop, InjOn (v n).map (v n).interior := by
  have hJ : IsCompatibleStructure α J := hI.1
  obtain ⟨S, hS⟩ := h.exists_forall_isNearlyVertical_and hα hn he hreg hs hu hc hI hC one_pos
  obtain ⟨w, hw, -, -, -, hwi, hwd, h1⟩ := (hI.nonneg_and_eq_one hα hn he hreg).2.2 rfl
  obtain ⟨τ, l, f, Y, T, A, hF⟩ := exists_isFramedCurve hα hn hJ hw fun z hz =>
    injective_curveDeriv (J := ⟨J, hJ⟩) hα (hw.2.2.2.2.2.1 z hz) (hwd z hz)
  obtain ⟨E, hE⟩ := exists_isLocalAddition (M := M)
  rw [(h1 u.image (by simp)).resolve_right fun ⟨C, hC, h2, _⟩ => hc ⟨C, hC, h2⟩] at h
  obtain ⟨r, hr, h2⟩ := h.exists_forall_eventually_exists hα he hn hJ hE hF hwi hs (S + 1)
  filter_upwards [hS, h2 r ⟨hr, le_rfl⟩ 1 one_pos,
    h.eventually_exists_map_eq hα hn hJ hE hF S hr] with n h3 h4 h5 ζ hζ ζ' hζ' h6
  by_cases h7 : S < |((v n).map ζ).1|
  · exact ((h3 ζ hζ h7).2 ζ' hζ' h6.symm).symm
  · obtain ⟨z, hz, hzS, w, hw, h8⟩ := h5 ζ hζ (not_lt.1 h7)
    obtain ⟨ζ₀, -, -, -, -, -, h9⟩ := h4 z hz hzS
    exact (h9 ζ hζ w hw h8).trans (h9 ζ' hζ' w hw (h6.symm.trans h8)).symm

end EmbeddedContact
