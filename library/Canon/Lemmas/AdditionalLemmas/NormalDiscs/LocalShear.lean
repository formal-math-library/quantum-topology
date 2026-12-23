import Canon.Lemmas.AdditionalLemmas.NormalDiscs.Direction
import Canon.Lemmas.AdditionalLemmas.NormalDiscs.Shear

/-!
# Discs normal to a surface, in a chart

Near a point of a surface in a four-manifold, two families of directions normal to the surface give
a family of discs, one over each point of the surface.  They are the planes of the last two
coordinates in a new chart.

## Main results

* `AdditionalLemmas.NormalDiscs.exists_shear`: the discs give a local diffeomorphism.
* `AdditionalLemmas.NormalDiscs.exists_chart_of_shear`: it is the inverse of a chart of the manifold.
-/

open Set Topology Filter InstantonFloer
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace AdditionalLemmas.NormalDiscs

variable {W P : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  {F : W × P → W} {Φ : PartialDiffeomorph (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) W E₄ ∞}

/-- The unit vector at the point with coordinates `q`. -/
def chartNormal (F : W × P → W) (Φ : PartialDiffeomorph (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) W E₄ ∞) (e : P)
    (q : E₄) : P :=
  unitNormal (fderiv ℝ (fun c => Φ (F (Φ.symm q, c))) 0) e

/-- The coordinates `q` describe the point of the disc over `(q 0, q 1, 0, 0)`. -/
def shear (F : W × P → W) (Φ : PartialDiffeomorph (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) W E₄ ∞) (e : P)
    (q : E₄) : W :=
  F (Φ.symm (planeProj q), q 2 • e + q 3 • chartNormal F Φ e (planeProj q))

/-- **The discs over the points near `q₀` give a local diffeomorphism** of `ℝ⁴`. -/
theorem exists_shear (hF : ContMDiff ((𝓡∂ (3 + 1)).prod 𝓘(ℝ, P)) (𝓡∂ (3 + 1)) ∞ F)
    (hF0 : ∀ x, F (x, 0) = x) {e : P} {q₀ : E₄} (hq₀ : q₀ ∈ Φ.target) (h2 : q₀ 2 = 0)
    (h3 : q₀ 3 = 0) (hs : slope (fderiv ℝ (fun c => Φ (F (Φ.symm q₀, c))) 0) e ≠ 0) :
    ∃ (Γ : OpenPartialHomeomorph E₄ E₄) (U : Set E₄), IsOpen U ∧ U ⊆ Φ.target ∧ q₀ ∈ U ∧
      (∀ q ∈ U, slope (fderiv ℝ (fun c => Φ (F (Φ.symm q, c))) 0) e ≠ 0) ∧
      q₀ ∈ Γ.source ∧ (∀ q ∈ Γ.source, planeProj q ∈ U ∧ shear F Φ e q ∈ Φ.source ∧
        Γ q = Φ (shear F Φ e q)) ∧
      ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target := by
  let f : E₄ × P → E₄ := fun p => Φ (F (Φ.symm p.1, p.2))
  have hΨ : ContMDiffOn 𝓘(ℝ, E₄ × P) (𝓡∂ (3 + 1)) ∞ (fun p : E₄ × P => F (Φ.symm p.1, p.2))
      (Φ.target ×ˢ univ) :=
    hF.comp_contMDiffOn ((Φ.symm.contMDiffOn.comp contDiff_fst.contMDiff.contMDiffOn
      fun p hp => hp.1).prodMk contDiff_snd.contMDiff.contMDiffOn)
  let O : Set (E₄ × P) := Φ.target ×ˢ univ ∩ (fun p : E₄ × P => F (Φ.symm p.1, p.2)) ⁻¹' Φ.source
  have hO : IsOpen O := hΨ.continuousOn.isOpen_inter_preimage (Φ.open_target.prod isOpen_univ)
    Φ.open_source
  have hf : ContDiffOn ℝ ∞ f O := contMDiffOn_iff_contDiffOn.1
    (Φ.contMDiffOn.comp (hΨ.mono inter_subset_left) fun p hp => hp.2)
  have hO0 : ∀ q ∈ Φ.target, (q, (0 : P)) ∈ O := fun q hq => ⟨⟨hq, mem_univ _⟩, by
    show F (Φ.symm q, 0) ∈ Φ.source
    rw [hF0]
    exact Φ.map_target' hq⟩
  have hf0 : ∀ q ∈ Φ.target, f (q, 0) = q := fun q hq => by
    show Φ (F (Φ.symm q, 0)) = q
    rw [hF0]
    exact Φ.right_inv' hq
  let D : E₄ → P →L[ℝ] E₄ := fun q => fderiv ℝ (fun c => f (q, c)) 0
  have hD : ∀ q ∈ Φ.target, ContDiffAt ℝ ∞ D q := fun q hq =>
    ContDiffAt.fderiv (f := fun q c => f (q, c)) (g := fun _ => 0)
      (hf.contDiffAt (hO.mem_nhds (hO0 q hq))) contDiffAt_const (by simp)
  -- the points at which the unit vector is defined
  let U : Set E₄ := Φ.target ∩ (fun q => slope (D q) e) ⁻¹' {0}ᶜ
  have hslope : ContinuousOn (fun q => slope (D q) e) Φ.target := by
    have hc : ContinuousOn D Φ.target := fun q hq => (hD q hq).continuousAt.continuousWithinAt
    have he : ∀ i : Fin (3 + 1), ContinuousOn (fun q => D q e i) Φ.target := fun i =>
      (EuclideanSpace.proj i : E₄ →L[ℝ] ℝ).continuous.comp_continuousOn
        (hc.clm_apply continuousOn_const)
    exact ((he 2).smul (continuousOn_const.clm_comp hc)).sub
      ((he 3).smul (continuousOn_const.clm_comp hc))
  have hU : IsOpen U := hslope.isOpen_inter_preimage Φ.open_target isOpen_compl_singleton
  have hq₀U : q₀ ∈ U := ⟨hq₀, hs⟩
  have hm : ContDiffOn ℝ ∞ (chartNormal F Φ e) U := fun q hq =>
    (contDiffAt_unitNormal (hD q hq.1) hq.2).contDiffWithinAt
  have hp₀ : planeProj q₀ = q₀ := planeProj_eq_self h2 h3
  -- the map of the discs, in the chart
  let h : E₄ → E₄ × P := fun q => (planeProj q, q 2 • e + q 3 • chartNormal F Φ e (planeProj q))
  have hh : ContDiffOn ℝ ∞ h (planeProj ⁻¹' U) := by
    have hπ : ContDiffOn ℝ ∞ planeProj (planeProj ⁻¹' U) := planeProj.contDiff.contDiffOn
    have hi : ∀ i : Fin (3 + 1), ContDiffOn ℝ ∞ (fun q : E₄ => q i) (planeProj ⁻¹' U) := fun i =>
      (EuclideanSpace.proj i : E₄ →L[ℝ] ℝ).contDiff.contDiffOn
    exact hπ.prodMk (((hi 2).smul contDiffOn_const).add
      ((hi 3).smul (hm.comp hπ fun q hq => hq)))
  have hV : IsOpen (planeProj ⁻¹' U ∩ h ⁻¹' O) :=
    hh.continuousOn.isOpen_inter_preimage (hU.preimage planeProj.continuous) hO
  have hq₀V : q₀ ∈ planeProj ⁻¹' U ∩ h ⁻¹' O := by
    refine ⟨by rwa [mem_preimage, hp₀], ?_⟩
    simpa [h, h2, h3, hp₀] using hO0 q₀ hq₀
  obtain ⟨A, hA⟩ := exists_equiv_hasFDerivAt h2 h3
    ((hf.contDiffAt (hO.mem_nhds (hO0 q₀ hq₀))).differentiableAt (by simp))
    (Filter.eventually_of_mem (Φ.open_target.mem_nhds hq₀) hf0) (e := e)
    ((hm.contDiffAt (hU.mem_nhds hq₀U)).differentiableAt (by simp))
    fun s t => eq_zero_of_unitNormal hs
  obtain ⟨Γ, hΓ₀, hΓV, hΓ, hΓs, hΓs'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hV hq₀V
    (hf.comp (hh.mono inter_subset_left) fun q hq => hq.2) hA
  exact ⟨Γ, U, hU, inter_subset_left, hq₀U, fun q hq => hq.2, hΓ₀,
    fun q hq => ⟨(hΓV hq).1, (hΓV hq).2.2, hΓ q⟩, hΓs, hΓs'⟩

variable [IsManifold (𝓡∂ (3 + 1)) ∞ W]

/-- **A chart in which the discs are planes.** -/
theorem exists_chart_of_shear {Γ : OpenPartialHomeomorph E₄ E₄} {e : P} {B : Set E₄} (hB : IsOpen B)
    (hBΓ : B ⊆ Γ.source) (hB0 : ∀ q ∈ B, 0 < q 0)
    (hΓ : ∀ q ∈ Γ.source, shear F Φ e q ∈ Φ.source ∧ Γ q = Φ (shear F Φ e q))
    (hΓs : ContDiffOn ℝ ∞ Γ Γ.source) (hΓs' : ContDiffOn ℝ ∞ Γ.symm Γ.target) :
    ∃ κ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W,
      (∀ y ∈ κ.source, (κ y).1 ∈ B ∧ shear F Φ e (κ y).1 = y) ∧
        ∀ q ∈ B, shear F Φ e q ∈ κ.source ∧ (κ (shear F Φ e q)).1 = q := by
  let Θ : PartialDiffeomorph (𝓡 (3 + 1)) (𝓡 (3 + 1)) E₄ E₄ ∞ :=
    { toPartialEquiv := (Γ.restrOpen B hB).symm.toPartialEquiv
      open_source := (Γ.restrOpen B hB).open_target
      open_target := (Γ.restrOpen B hB).open_source
      contMDiffOn_toFun := (contMDiffOn_iff_contDiffOn.2 hΓs').mono fun q hq => hq.1
      contMDiffOn_invFun := (contMDiffOn_iff_contDiffOn.2 hΓs).mono fun q hq => hq.1 }
  have ht : ∀ q ∈ (Φ.trans Θ).target, q ∈ B := fun q hq => hq.1.2
  have hΓB : ∀ q ∈ B, Γ q ∈ (Γ.restrOpen B hB).target := fun q hq =>
    (Γ.restrOpen B hB).map_source ⟨hBΓ hq, hq⟩
  obtain ⟨κ, hκ, hsrc, hap, htgt, hsymm⟩ :=
    Manifold.exists_mem_maximalAtlas_of_flat (Φ.trans Θ) fun q hq => hB0 q (ht q hq)
  refine ⟨κ, hκ, fun y hy => ?_, fun q hq => ?_⟩
  · obtain ⟨hyΦ, hyΓ⟩ : y ∈ Φ.source ∧ Φ y ∈ (Γ.restrOpen B hB).target := hsrc.subset hy
    have h1 : (κ y).1 = (Γ.restrOpen B hB).symm (Φ y) := hap y hy
    have h2 := (Γ.restrOpen B hB).map_target hyΓ
    rw [← h1] at h2
    refine ⟨h2.2, Φ.injOn (hΓ _ h2.1).1 hyΦ ?_⟩
    rw [← (hΓ _ h2.1).2, h1]
    exact (Γ.restrOpen B hB).right_inv hyΓ
  · obtain ⟨h1, h2⟩ := hΓ q (hBΓ hq)
    have h3 : shear F Φ e q ∈ κ.source := hsrc.symm.subset ⟨h1, by
      show Φ (shear F Φ e q) ∈ (Γ.restrOpen B hB).target
      rw [← h2]
      exact hΓB q hq⟩
    refine ⟨h3, (hap _ h3).trans ?_⟩
    show (Γ.restrOpen B hB).symm (Φ (shear F Φ e q)) = q
    rw [← h2]
    exact (Γ.restrOpen B hB).left_inv ⟨hBΓ hq, hq⟩

end AdditionalLemmas.NormalDiscs
