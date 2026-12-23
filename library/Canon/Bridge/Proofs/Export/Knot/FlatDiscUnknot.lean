import Canon.Bridge.Proofs.Knot.EssentialTorus
import Canon.Bridge.Proofs.Knot.SatelliteUnknot
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.DiscUnknot
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RegularOnCompact
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OrientedSphereHomeomorph

/-!
# Flat discs and unknots

The rim of a topological thick disc in the sphere is an unknot: straightening of handles moves the
thick disc by a homeomorphism of the sphere to one which is smooth near a point of its middle
plane.  So a circle bounding a flat disc is no satellite, its exteriors hold no essential torus and
its complement is an open solid torus.

## Main results

* `Export.isUnknotInSphere_flatRim`
* `Export.not_isSatellite_flatRim`, `Export.not_isEssentialTorus_flatRim`
* `Export.nonempty_homeomorph_compl_flatRim`
-/

open Set Metric Function Topology
open scoped ContDiff Manifold

noncomputable section

namespace Export

variable {d : ℂ × ℝ → Canon.SphereThree}

/-- The rim of a thick disc of the sphere is an unknot, no smoothness being asked. -/
theorem isUnknotInSphere_flatRim (hd : IsOpenEmbedding d) :
    Canon.IsUnknotInSphere ((fun z => d (z, 0)) '' sphere 0 1) := by
  let ι : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  let j : EuclideanSpace ℝ (Fin 3) → Canon.SphereThree := d ∘ ι
  have hj : IsOpenEmbedding j := hd.comp ι.toHomeomorph.isOpenEmbedding
  -- make the thick disc regular at two points of the middle plane
  obtain ⟨τ, ⟨D, hD, -, hτD⟩, -, hreg⟩ := Canon.Smoothing.exists_regular_near
    Canon.Smoothing.handleStraightens (hj.toOpenPartialHomeomorph j)
    (C := {ι.symm (0, 0), ι.symm (1 / 2, 0)}) ((finite_singleton _).insert _).isCompact
    (subset_univ _) one_pos
  obtain ⟨Φ, hΦ, -⟩ := Canon.exists_homeomorph_extend hj τ hD fun x hx => hτD hx
  obtain ⟨w, hwreg, hwN⟩ : ∃ w : ℂ,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => j (τ x)) (ι.symm (w, 0)) ∧
        j (τ (ι.symm (w, 0))) ≠ Canon.SphereThree.northPole := by
    by_cases h : j (τ (ι.symm (0, 0))) = Canon.SphereThree.northPole
    · refine ⟨1 / 2, hreg (.inr rfl), fun h' => ?_⟩
      have := congrArg Prod.fst (ι.symm.injective (τ.injective (hj.injective (h.trans h'.symm))))
      norm_num at this
    · exact ⟨0, hreg (.inl rfl), h⟩
  obtain ⟨P, hwP, hPe⟩ := hwreg
  -- a small flat disc about that point
  let L := Complex.orthonormalBasisOneI.repr
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ι.symm : ℂ × ℝ →L[ℝ] _).comp ((L.symm.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).prod 0)
  let x₀ := ι.symm (w, 0)
  let W := {x | x ∈ P.source ∧ P x ≠ Canon.SphereThree.northPole}
  have hW : IsOpen W :=
    P.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage P.open_source
      isOpen_compl_singleton
  have hx₀ : x₀ ∈ W := ⟨hwP, (hPe hwP) ▸ hwN⟩
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > (0 : ℝ), ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      x₀ + ρ • A v ∈ W := by
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW x₀ hx₀
    refine ⟨ε / (‖A‖ + 1), by positivity, fun v hv => hεW ?_⟩
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hv' : ‖A v‖ ≤ ‖A‖ := (A.le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 hv))
    calc ε / (‖A‖ + 1) * ‖A v‖ ≤ ε / (‖A‖ + 1) * ‖A‖ := by gcongr
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  set ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun v => Canon.ofSphereThree (P (x₀ + ρ • A v)) with hψdef
  have hψ : ContDiffOn ℝ ∞ ψ (closedBall 0 1) := by
    have hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => Canon.ofSphereThree (P x)) W :=
      Canon.contMDiffOn_ofSphereThree.comp (P.contMDiffOn.mono fun x hx => hx.1)
        fun x hx => hx.2
    exact (contMDiffOn_iff_contDiffOn.1 hg).comp
      ((contDiff_const.add (A.contDiff.const_smul ρ)).contDiffOn) hball
  -- its left inverse
  set h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => P.symm (Canon.toSphereThree p) with hdef
  have hleft : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      h (ψ v) = x₀ + ρ • A v := fun v hv => by
    simp only [hdef, hψdef, Canon.toSphereThree_ofSphereThree (hball v hv).2]
    exact P.left_inv (hball v hv).1
  have hAi : Injective A := fun v v' e => by
    have := congrArg Prod.fst (ι.symm.injective e)
    exact L.symm.injective this
  have hψi : InjOn ψ (closedBall 0 1) := fun v hv v' hv' e => by
    have := congrArg h e
    rw [hleft v hv, hleft v' hv'] at this
    exact hAi (smul_right_injective _ hρ.ne' (add_left_cancel this))
  have himm : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Injective (fderivWithin ℝ ψ (closedBall 0 1) v) := fun v hv => by
    have hu : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) v :=
      uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall _ one_ne_zero]) v hv
    have hhd : DifferentiableAt ℝ h (ψ v) := by
      have ht : Canon.toSphereThree (ψ v) ∈ P.target := by
        simp only [hψdef, Canon.toSphereThree_ofSphereThree (hball v hv).2]
        exact P.map_source (hball v hv).1
      exact ((contMDiffAt_iff_contDiffAt.1
        ((P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds ht)).comp (ψ v)
          Canon.contMDiff_toSphereThree.contMDiffAt))).differentiableAt (by simp)
    have hlin : fderivWithin ℝ (fun v => x₀ + ρ • A v) (closedBall 0 1) v = ρ • A :=
      (((A.hasFDerivAt (x := v)).const_smul ρ).const_add x₀).hasFDerivWithinAt.fderivWithin hu
    have hc := (hhd.hasFDerivAt.comp_hasFDerivWithinAt v
      (hψ.differentiableOn (by simp) v hv).hasFDerivWithinAt).fderivWithin hu
    have heq : fderivWithin ℝ (h ∘ ψ) (closedBall 0 1) v = ρ • A :=
      (fderivWithin_congr (fun y hy => hleft y hy) (hleft v hv)).trans hlin
    rw [heq] at hc
    intro a b e
    refine hAi (smul_right_injective _ hρ.ne' ?_)
    have := congrArg (fderiv ℝ h (ψ v)) e
    calc ρ • A a = (ρ • A) a := rfl
      _ = fderiv ℝ h (ψ v) (fderivWithin ℝ ψ (closedBall 0 1) v a) := by rw [hc]; rfl
      _ = fderiv ℝ h (ψ v) (fderivWithin ℝ ψ (closedBall 0 1) v b) := this
      _ = (ρ • A) b := by rw [hc]; rfl
      _ = ρ • A b := rfl
  -- the moved thick disc has an unknot as rim
  have key : Canon.IsUnknotInSphere ((fun z => Φ (d (z, 0))) '' sphere 0 1) :=
    Canon.isUnknotInSphere_thickDisc_rim (Φ.isOpenEmbedding.comp hd) hψ hψi himm fun v hv => by
      refine ⟨w + ρ • L.symm v, ?_⟩
      have hι : ι.symm (w + ρ • L.symm v, 0) = x₀ + ρ • A v := by
        rw [show ((w + ρ • L.symm v, 0) : ℂ × ℝ) = (w, 0) + ρ • (L.symm v, 0) by simp,
          map_add, map_smul]
        rfl
      show Φ (d (w + ρ • L.symm v, 0)) = _
      rw [← ι.apply_symm_apply (w + ρ • L.symm v, 0), hι]
      show Φ (j (x₀ + ρ • A v)) = Canon.toSphereThree (ψ v)
      rw [hΦ, hψdef, Canon.toSphereThree_ofSphereThree (hball v hv).2]
      exact hPe (hball v hv).1
  obtain ⟨H, hH⟩ := (Knot.isUnknotInSphere_iff.1 key).symm.exists_homeomorph
  refine Canon.AreHomeoEquivalent.isUnknotInSphere ⟨Φ.trans H, ?_⟩
  rw [← image_image Φ (fun z => d (z, 0))] at hH
  exact (image_comp H Φ _).trans hH

/-- The middle rim of a thick disc is the image of the unit circle at height zero. -/
theorem flatRim_eq (d : ℂ × ℝ → Canon.SphereThree) :
    d '' (sphere 0 1 ×ˢ {0}) = (fun z => d (z, 0)) '' sphere 0 1 := by
  rw [prod_singleton, image_image]

/-- A circle bounding a flat disc is no satellite knot. -/
theorem not_isSatellite_flatRim (hd : IsOpenEmbedding d) :
    ¬ Knot.IsSatellite ((fun z => d (z, 0)) '' sphere 0 1) := fun h =>
  (isUnknotInSphere_flatRim hd).not_isSatelliteKnot Canon.Smoothing.handleStraightens
    (Knot.isSatellite_iff_isSatelliteKnot.1 h)

/-- No exterior of a circle bounding a flat disc holds an essential torus. -/
theorem not_isEssentialTorus_flatRim (hd : IsOpenEmbedding d) {E : Set Canon.SphereThree}
    (hE : Knot.IsExterior ((fun z => d (z, 0)) '' sphere 0 1) E) (T : Set E) :
    ¬ Manifold3.IsEssentialTorus T := fun h =>
  (isUnknotInSphere_flatRim hd).not_isSatelliteKnot Canon.Smoothing.handleStraightens
    (hE.exists_isEssentialTorus_iff_other.1 ⟨T, h⟩)

/-- The complement of a circle bounding a flat disc is an open solid torus. -/
theorem nonempty_homeomorph_compl_flatRim (hd : IsOpenEmbedding d) :
    Nonempty (↥((fun z => d (z, 0)) '' sphere 0 1)ᶜ ≃ₜ Circle × ℂ) := by
  obtain ⟨h, -, e⟩ := isUnknotInSphere_flatRim hd
  rw [← e]
  exact ⟨(Canon.standardCircleComplHomeomorph.trans (h.subtype fun q => by
    simp only [mem_compl_iff, h.injective.mem_set_image])).symm⟩

end Export

end
