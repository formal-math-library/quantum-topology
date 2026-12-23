import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscOpen
import Canon.Lemmas.BordismPresentation.StringNet.Local.Selection
import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map

/-!
# Plane charts from positive piecewise-linear maps

An injective piecewise-linear map of an open convex set of the plane that is positive at every
point is a plane chart.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- An injective piecewise-linear map of an open convex set, positive at each of its points, is a
plane chart. -/
theorem isPlaneChart_of_positive {Ψ : ℂ → S} {O : Set ℂ} (hO : IsOpen O) (hOc : Convex ℝ O)
    (hinj : InjOn Ψ O) (hPL : PL.IsPLMap 𝓘(ℝ, ℂ) (O.domRestrict Ψ))
    (hpos : ∀ z ∈ O, σ.IsPositiveAt Ψ z) : IsPlaneChart σ Ψ O := by
  have hdisc : ∀ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear → A '' unitSquare ⊆ O →
      IsEmbeddedDisc σ (Ψ '' O) (Ψ ∘ A) := by
    intro A hA hAO
    have hm : MapsTo A unitSquare O := mapsTo_iff_image_subset.2 hAO
    have hAinj : Function.Injective A :=
      (AffineMap.linear_injective_iff A).1 (LinearMap.equivOfDetNeZero A.linear hA.ne').injective
    let τ : unitSquare → O := fun q => ⟨A q, hm q.2⟩
    have hτ : Continuous τ :=
      (A.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
    refine ⟨⟨hPL.1.comp hτ, fun e he q hq => ?_⟩, hinj.comp hAinj.injOn hm,
      fun z hz => mem_image_of_mem Ψ (hm hz), fun z hz e he hze => ?_⟩
    · refine PL.IsAffineSelectionAt.comp (κ := (Subtype.val : O → ℂ)) (hPL.2 e he (τ q) hq) ?_
        hτ.continuousAt
      exact PL.isAffineSelectionAt_of_eventually_eq_affine A (Eventually.of_forall fun y => rfl)
    · have h : PL.IsSignedAffineSelectionAt (1 * 1) (id : ℂ → ℂ) ((e ∘ Ψ) ∘ A) z :=
        PL.signedSelection_comp (𝓘(ℝ, ℂ)) (hpos (A z) (hm (openUnitSquare_subset hz)) e he hze)
          ⟨univ, univ_mem, {A}, fun a ha => by
            rw [Finset.mem_singleton] at ha
            subst ha
            simpa using hA,
            fun y _ => ⟨A, Finset.mem_singleton_self A, rfl⟩⟩
          A.continuous_of_finiteDimensional.continuousAt
      rwa [one_mul] at h
  refine ⟨hO, hOc, hinj, isOpen_iff_mem_nhds.2 ?_, hdisc⟩
  rintro _ ⟨z, hz, rfl⟩
  -- a small square round the point
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO z hz
  set c : ℂ := ⟨1 / 2, 1 / 2⟩ with hc
  set A : ℂ →ᵃ[ℝ] ℂ := ((r / 2) • LinearMap.id (R := ℝ) (M := ℂ)).toAffineMap +
    AffineMap.const ℝ ℂ (z - (r / 2) • c) with hA
  have hdet : 0 < LinearMap.det A.linear := by
    have : A.linear = (r / 2) • LinearMap.id (R := ℝ) (M := ℂ) := by simp [hA]
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos (half_pos hr) _
  have hAc : A c = z := by simp [hA]
  have hAO : A '' unitSquare ⊆ O := by
    rintro _ ⟨w, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm,
      show A w - z = (r / 2) • (w - c) by simp [hA, smul_sub]; ring,
      norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    have h5 : ‖w - c‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have : |(w - c).re| ≤ 1 / 2 := abs_le.2 ⟨by simp [hc]; linarith, by simp [hc]; linarith⟩
      have : |(w - c).im| ≤ 1 / 2 := abs_le.2 ⟨by simp [hc]; linarith, by simp [hc]; linarith⟩
      linarith
    nlinarith
  have hd := hdisc A hdet hAO
  refine mem_of_superset ((isOpen_image_disc hd isOpen_openUnitSquare Subset.rfl).mem_nhds
    (show Ψ z ∈ (Ψ ∘ A) '' openUnitSquare from
      ⟨c, ⟨⟨by norm_num [hc], by norm_num [hc]⟩, by norm_num [hc], by norm_num [hc]⟩,
        congrArg Ψ hAc⟩)) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hd.mapsTo (openUnitSquare_subset hw)

end BordismPresentation.StringNets
