/-
An arc that crosses the core of a band is a graph over the height.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Arcs across a band

A smoothly embedded circle that crosses the core of a band transversally at `G (x, 0)` is, near
this point, the graph `s = σ t` of a smooth function of the height.

## Main result

* `FloerAnalysis.Isotopy.IsBand.exists_radiusGraph`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Arcs across a band.**  A smoothly embedded circle through `G (x, 0)` that is transverse
there to the core is, near this point, the graph of a smooth function of the height. -/
theorem _root_.FloerAnalysis.Isotopy.IsBand.exists_radiusGraph {G : ℝ × ℝ → S} (hG : IsBand G) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {x : ℝ} {u : Circle}
    (hx : c u = G (x, 0))
    (ht : ((starRingEnd ℂ) (velocity c u) * bandDeriv G (x, 0) (1, 0)).im ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∃ σ : ℝ → ℝ, ContDiffOn ℝ ∞ σ (Ioo (-η) η) ∧ σ 0 = x ∧
      (∀ t ∈ Ioo (-η) η, G (σ t, t) ∈ range c) ∧
      ∀ᶠ p in 𝓝 (x, (0 : ℝ)), G p ∈ range c → p.1 = σ p.2 := by
  obtain ⟨ψ, rfl⟩ := Circle.exp_surjective u
  have h0 : |(x, (0 : ℝ)).2| < 1 := by norm_num
  have hloc := hG.isLocalDiffeomorphAt _ h0
  set r : ℝ → ℝ × ℝ := fun φ => hloc.localInverse (c (Circle.exp φ)) with hr
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun φ : ℝ => c (Circle.exp φ) :=
    hc.contMDiff.comp contMDiff_circleExp
  set D : Set ℝ := (fun φ => c (Circle.exp φ)) ⁻¹' hloc.localInverse.source with hD
  have hDo : IsOpen D := hloc.localInverse_open_source.preimage hsm.continuous
  have hψD : ψ ∈ D := show c (Circle.exp ψ) ∈ _ from hx ▸ hloc.localInverse_mem_source
  have hr0 : r ψ = (x, 0) := by
    rw [hr]
    simp only [hx]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hrs : ∀ φ ∈ D, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ r φ := fun φ hφ =>
    (hloc.contmdiffOn_localInverse.contMDiffAt (hloc.localInverse_open_source.mem_nhds hφ)).comp φ
      (hsm φ)
  have hrd : HasDerivAt r (deriv r ψ) ψ :=
    ((contMDiffAt_iff_contDiffAt.1 (hrs ψ hψD)).differentiableAt (by simp)).hasDerivAt
  have hv : velocity c (Circle.exp ψ) = bandDeriv G (x, 0) (deriv r ψ) := by
    rw [← hr0]
    refine hG.velocity_eq (hsm.of_le (by simp)) hrd ?_
    filter_upwards [hDo.mem_nhds hψD] with φ hφ
    exact (hloc.localInverse_right_inv hφ).symm
  have hsnd : (deriv r ψ).2 ≠ 0 := fun h => ht (by
    rw [hv, show deriv r ψ = (deriv r ψ).1 • ((1 : ℝ), (0 : ℝ)) from Prod.ext (by simp) (by simp [h]),
      map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul,
      mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_im, mul_zero])
  -- the height along the curve is a local diffeomorphism
  have hh : ∀ φ ∈ D, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun φ => (r φ).2) φ := fun φ hφ =>
    contDiff_snd.contMDiff.contMDiffAt.comp φ (hrs φ hφ)
  have hhd : HasDerivAt (fun φ => (r φ).2) (deriv r ψ).2 ψ :=
    (hasFDerivAt_snd (p := r ψ)).comp_hasDerivAt ψ hrd
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun φ => (r φ).2) ψ) := by
    rw [hhd.hasFDerivAt.hasMFDerivAt.mfderiv]
    have : Bijective fun y : ℝ => y • (deriv r ψ).2 :=
      bijective_iff_has_inverse.2 ⟨fun y => y / (deriv r ψ).2, fun y => by simp [hsnd],
        fun y => by simp [hsnd]⟩
    exact this
  obtain ⟨Φ, hψΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    ((hDo.eventually_mem hψD).mono hh) hbij
  have hΦ0 : Φ.symm (0 : ℝ) = ψ := by
    have e : Φ ψ = 0 := (hΦ hψΦ).symm.trans (by simp [hr0])
    rw [← e]
    exact Φ.left_inv hψΦ
  have h0t : (0 : ℝ) ∈ Φ.target := by
    have e : Φ ψ = 0 := (hΦ hψΦ).symm.trans (by simp [hr0])
    exact e ▸ Φ.map_source hψΦ
  have hcs : ContinuousAt Φ.symm (0 : ℝ) :=
    (Φ.symm.contMDiffOn.continuousOn).continuousAt (Φ.open_target.mem_nhds h0t)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φ.open_target.mem_nhds h0t)
    (hcs.preimage_mem_nhds (hDo.mem_nhds (hΦ0.symm ▸ hψD))))
  have hmem : ∀ t ∈ Ioo (-η) η, t ∈ Φ.target ∧ Φ.symm t ∈ D := fun t ht =>
    hball (by simpa [Real.dist_eq] using abs_lt.2 ht)
  refine ⟨η, hη, fun t => (r (Φ.symm t)).1, ?_, by simp only [hΦ0, hr0], fun t ht => ?_, ?_⟩
  · intro t ht
    refine (contMDiffAt_iff_contDiffAt.1 ?_).contDiffWithinAt
    exact contDiff_fst.contMDiff.contMDiffAt.comp t ((hrs _ (hmem t ht).2).comp t
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (hmem t ht).1)))
  · have e : (r (Φ.symm t)).2 = t :=
      (hΦ (Φ.map_target (hmem t ht).1)).trans (Φ.right_inv (hmem t ht).1)
    refine ⟨Circle.exp (Φ.symm t), ?_⟩
    conv_rhs => rw [show ((r (Φ.symm t)).1, t) = r (Φ.symm t) from Prod.ext rfl e.symm]
    exact (hloc.localInverse_right_inv (hmem t ht).2).symm
  -- near the point the curve has no other arc
  · have hN : Circle.exp '' (Φ.source ∩ D) ∈ 𝓝 (Circle.exp ψ) :=
      (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).image_mem_nhds
        ((Φ.open_source.inter hDo).mem_nhds ⟨hψΦ, hψD⟩)
    rw [hc.isEmbedding.nhds_eq_comap, mem_comap] at hN
    obtain ⟨W, hW, hWN⟩ := hN
    have hWG : G ⁻¹' W ∈ 𝓝 (x, (0 : ℝ)) :=
      hG.contMDiff.continuous.continuousAt.preimage_mem_nhds (hx ▸ hW)
    have htgt : hloc.localInverse.target ∈ 𝓝 (x, (0 : ℝ)) :=
      hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target
    filter_upwards [hWG, htgt] with p hpW hpt
    rintro ⟨v, hv'⟩
    obtain ⟨φ, ⟨hφs, -⟩, rfl⟩ := hWN (show c v ∈ W from hv'.symm ▸ hpW)
    have ep : r φ = p := by
      rw [hr]
      simp only [hv']
      exact hloc.localInverse_eqOn_left hpt
    have e : Φ.symm p.2 = φ := by
      rw [← ep, show (r φ).2 = Φ φ from hΦ hφs]
      exact Φ.left_inv hφs
    rw [e, ep]

end FloerAnalysis.Surgery
