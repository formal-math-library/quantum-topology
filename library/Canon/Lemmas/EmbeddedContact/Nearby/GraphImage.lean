/-
A curve that contains a graph over an immersed curve is its image.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalCoordinates
import Canon.Lemmas.Topology.ProperBijOn

/-!
# Curves that contain a graph over an immersed curve

A small normal field along a holomorphic curve moves it to an immersed surface. If the surface is
part of a holomorphic curve, then the correspondence of the punctured surfaces is a proper local
diffeomorphism, so the surface is all of the curve.

## Main results

* `EmbeddedContact.exists_forall_surjOn`: the correspondence is onto.
-/

universe u

open Complex FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- The correspondence of a graph with a curve that contains it is a local diffeomorphism, and
proper. -/
theorem exists_forall_isProper (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hu : IsFramedCurve α J u τ l f Y T A) : ∃ r > 0, ∀ g : u.Domain → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior → (∀ z ∈ u.interior, ‖g z‖ ≤ r) →
      ∀ (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X' : M → ℝ × Space →L[ℝ] ℝ × Space)
        (v : Parametrisation M) (φ : u.Domain → v.Domain), v.IsTamedCurve α' X' →
        IsCarried (moved E u (frameSection α J u f g ())) v φ →
        (∀ z ∈ u.interior, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z) ∧
        ∀ F : Ultrafilter u.Domain, u.interior ∈ F → ∀ ζ ∈ v.interior, Tendsto φ F (𝓝 ζ) →
          ∃ z ∈ u.interior, ↑F ≤ 𝓝 z := by
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_injective_curveDeriv hα hn hJ hE hu
  obtain ⟨r₂, K, hr₂, hK⟩ := exists_forall_abs_height_sub_le hα hn hJ hE hu
  have hu' := hu.isCurve.isTamedCurve hα hJ
  have hT2 := hu'.2.1
  have hman := hu'.2.2.2.1
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine ⟨r / 2, half_pos hr, fun g hg hgr α' X' v φ hv hφ => ?_⟩
  have hg' (z) (hz : z ∈ u.interior) : ‖g z‖ < r := (hgr z hz).trans_lt (half_lt_self hr)
  set w := moved E u (frameSection α J u f g ())
  -- the graph is immersed, so the correspondence is smooth and a local diffeomorphism
  have hw : ∀ z ∈ u.interior, Injective (curveDeriv w z) :=
    h1 g hg fun z hz => (hg' z hz).trans_le (min_le_left _ _)
  have hφs (z) (hz : z ∈ u.interior) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z :=
    hφ.contMDiffAt z ⟨hz, hw z hz⟩
  have := hv.2.2.2.1
  refine ⟨fun z hz => ?_, fun F hF ζ hζ hφF => ?_⟩
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [isOpen_punctured.mem_nhds hz] using hφs
    · have h4 := ((hv.2.2.2.2.1.contMDiffAt (hv.isOpen_interior.mem_nhds
        (hφ.mapsTo hz))).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
          ((hφs z hz).mdifferentiableAt (by simp)).hasMFDerivAt
      have h5 : w.map =ᶠ[𝓝 z] v.map ∘ φ := by
        filter_upwards [isOpen_punctured.mem_nhds hz] with y hy
        exact (hφ.map_apply y hy).symm
      have h6 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w.map z :=
        h4.mdifferentiableAt.congr_of_eventuallyEq h5
      have h7 (a : ℂ) := (mfderiv_map h6 a).symm.trans
        (DFunLike.congr_fun (h5.mfderiv_eq.trans h4.mfderiv) a)
      have h8 : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) := fun a b hab =>
        hw z hz ((h7 a).trans ((congrArg _ hab).trans (h7 b).symm))
      exact ⟨h8, LinearMap.surjective_of_injective
        (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z).toLinearMap) h8⟩
  · have := hu'.1
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds F (by simp)
    refine ⟨y, fun hyp => ?_, hy⟩
    have h4 : Tendsto (fun z => |(u.map z).1|) F atTop :=
      (hu'.tendsto_abs_atTop hyp).mono_left (le_inf hy (le_principal_iff.2 hF))
    have h5 : ∀ᶠ z in (F : Filter u.Domain), |(v.map (φ z)).1| < |(v.map ζ).1| + 1 :=
      ((hv.continuousAt hζ).fst.abs.tendsto.comp hφF).eventually_lt_const (lt_add_one _)
    obtain ⟨z, h6, h7, hz⟩ := ((h4.eventually_ge_atTop (|(v.map ζ).1| + 1 + K)).and
      (h5.and hF)).exists
    have h8 : |(w.map z).1 - (u.map z).1| ≤ K :=
      hK z hz (g z) ((hg' z hz).trans_le (min_le_right _ _))
    rw [hφ.map_apply z hz] at h7
    rw [abs_sub_comm] at h8
    linarith [abs_sub_abs_le_abs_sub (u.map z).1 (w.map z).1]

/-- **A curve that contains a graph** over an immersed curve is its image. -/
theorem exists_forall_surjOn (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hu : IsFramedCurve α J u τ l f Y T A) : ∃ r > 0, ∀ g : u.Domain → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior → (∀ z ∈ u.interior, ‖g z‖ ≤ r) →
      ∀ (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X' : M → ℝ × Space →L[ℝ] ℝ × Space)
        (v : Parametrisation M) (φ : u.Domain → v.Domain), v.IsTamedCurve α' X' →
        IsCarried (moved E u (frameSection α J u f g ())) v φ → SurjOn φ u.interior v.interior := by
  obtain ⟨r, hr, h⟩ := exists_forall_isProper hα hn hJ hE hu
  refine ⟨r, hr, fun g hg hgr α' X' v φ hv hφ => ?_⟩
  obtain ⟨h1, h2⟩ := h g hg hgr α' X' v φ hv hφ
  have hu' := hu.isCurve.isTamedCurve hα hJ
  obtain ⟨-, -, -, -, -, -, -, z₀, hz₀, -⟩ := id hu'
  have := hv.2.1
  exact Topology.surjOn_of_tendsto_ultrafilter hu'.isOpen_interior hv.isPreconnected_interior
    hφ.mapsTo (fun z hz => (h1 z hz).map_nhds_eq') h2 hz₀

end EmbeddedContact
