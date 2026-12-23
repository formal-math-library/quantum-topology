/-
The orientation of a surgered sphere seen on a manifold with Seifert blocks.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Virtual.StableMoves
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ExteriorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed

/-!
# The orientation of a surgered sphere seen on Seifert blocks

A homeomorphism of a surgered sphere with a manifold with Seifert blocks which near one point
carries the chart of the exterior of the circle to the pants, with the angle as real coordinate
and the disc coordinate moved and scaled by a positive number, preserves orientations.

## Main results

* `Manifold3.SeifertBlocks.isTopologicallyOrientationPreserving_of_exteriorChart`.
-/

open Set Filter Topology Metric
open Canon (chartCoordDomain exteriorChart solidTorusCoord toSphereThree)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The angle, and the disc coordinate scaled by `κ`, of a point of space. -/
def scaledCoord (κ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod
    (κ • Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))))

/-- The scaled coordinates of a point. -/
theorem scaledCoord_apply (κ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    scaledCoord κ w = (w 0, (κ : ℂ) * (solidTorusCoord w).2) := by
  simp [scaledCoord, solidTorusCoord, Complex.ext_iff]

/-- Moved scaled coordinates are positive. -/
theorem preservesAt_scaledCoord {κ : ℝ} (hκ : 0 < κ) (A : ℂ) (w : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (fun w => scaledCoord κ w + (0, A)) w := by
  have h : (0 : ℝ) < realComplexBasis.det
      (fun i => scaledCoord κ ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, realComplexBasis_repr_zero, realComplexBasis_repr_one,
      realComplexBasis_repr_two, scaledCoord_apply, solidTorusCoord, hκ]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
    finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    realComplexBasis (Module.Basis.orientation_reindex _ _).symm
    stdOrientationRealComplex_eq (lt_of_lt_of_eq h (congrArg _ (funext fun i => ?_)))
  rw [mfderiv_eq_fderiv, fderiv_add_const, ContinuousLinearMap.fderiv]
  rfl

variable {M N : Canon.ClosedOrientedManifold 3} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks (Manifold.Orientation.ofOther M.orientation) α β a b) {L : Canon.Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : Canon.SphereThree → N.carrier} {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}

/-- A homeomorphism which near a point of the exterior carries the chart of the exterior of the
circle to the pants in moved and scaled coordinates preserves orientations. -/
theorem isTopologicallyOrientationPreserving_of_exteriorChart
    (g : L.IsSurgeryGluing N.orientation τ ψ σ) (Φ : N.carrier ≃ₜ M.carrier)
    {κ : ℝ} (hκ : 0 < κ) {A : ℂ} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ chartCoordDomain) (hdom : (scaledCoord κ v + (0, A)).2 ∈ domain)
    (hoff : exteriorChart (solidTorusCoord v) ∉ L.image)
    (hΦ : ∀ᶠ w in 𝓝 v, Φ (ψ (toSphereThree (exteriorChart (solidTorusCoord w)))) =
      B.pants (scaledCoord κ w + (0, A))) :
    Canon.IsTopologicallyOrientationPreserving N.orientation M.orientation Φ := by
  have := g.connectedSpace
  set x := exteriorChart (solidTorusCoord v)
  have hoff' : toSphereThree x ∉ L.sphereImage := fun ⟨y, hy, e⟩ =>
    hoff (Canon.toSphereThree_injective e ▸ hy)
  set f : EuclideanSpace ℝ (Fin 3) → N.carrier :=
    (ψ ∘ toSphereThree) ∘ (exteriorChart ∘ solidTorusCoord)
  set C : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun w => scaledCoord κ w + (0, A)
  set p : EuclideanSpace ℝ (Fin 3) → M.carrier := B.pants ∘ C
  have hCc : Continuous C := (scaledCoord κ).continuous.add continuous_const
  have hCd : ∀ w, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) C w := fun w =>
    ((scaledCoord κ).differentiableAt.add_const _).mdifferentiableAt
  have hDo : IsOpen ((univ : Set ℝ) ×ˢ domain) := isOpen_univ.prod isOpen_domain
  have hpd : ∀ {w}, C w ∈ (univ : Set ℝ) ×ˢ domain → MDifferentiableAt (𝓡 3) (𝓡 3) p w :=
    fun hw => ((B.contMDiffOn_pants.contMDiffAt (hDo.mem_nhds hw)).mdifferentiableAt
      (by simp)).comp _ (hCd _)
  have hdv : C v ∈ (univ : Set ℝ) ×ˢ domain := ⟨mem_univ _, hdom⟩
  have hpo : Canon.PreservesOrientationAt (Canon.standardOrientation 3) M.orientation p v := by
    rw [← Manifold.Orientation.preservesAt_ofOther_iff, ← Manifold.Orientation.toOther_euclidean,
      Manifold.Orientation.ofOther_toOther]
    exact (B.preservesAt_pants _ hdv).comp (preservesAt_scaledCoord hκ A v)
      ((B.contMDiffOn_pants.contMDiffAt (hDo.mem_nhds hdv)).mdifferentiableAt (by simp)) (hCd v)
  have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) f v :=
    (((g.exterior_localDiffeomorph _ hoff').mdifferentiableAt (by simp)).comp x
      ((Canon.contMDiff_toSphereThree x).mdifferentiableAt (by simp))).comp v
      ((Canon.isLocalDiffeomorphAt_exteriorChart_coord hv).mdifferentiableAt (by simp))
  have hfo : Canon.PreservesOrientationAt (Canon.standardOrientation 3) N.orientation f v :=
    (Canon.preservesOrientationAt_of_isPositiveFrame_single (g.exterior_oriented x hoff)).comp
      (f := exteriorChart ∘ solidTorusCoord) (Canon.preservesOrientationAt_exteriorChart_coord hv)
      (((g.exterior_localDiffeomorph _ hoff').mdifferentiableAt (by simp)).comp x
        ((Canon.contMDiff_toSphereThree x).mdifferentiableAt (by simp)))
      ((Canon.isLocalDiffeomorphAt_exteriorChart_coord hv).mdifferentiableAt (by simp))
  -- a neighbourhood on which both maps are continuous and injective
  obtain ⟨U, hU, hvU, hfc, hfi, hpc, hpi, hfp⟩ : ∃ U, IsOpen U ∧ v ∈ U ∧ ContinuousOn f U ∧
      InjOn f U ∧ ContinuousOn p U ∧ InjOn p U ∧ ∀ w ∈ U, Φ (f w) = p w := by
    have hKo : IsOpen (toSphereThree ⁻¹' L.sphereImageᶜ) :=
      L.isClosed_sphereImage.isOpen_compl.preimage Canon.continuous_toSphereThree
    have hcd : ContinuousOn (exteriorChart ∘ solidTorusCoord) chartCoordDomain := fun w hw =>
      (Canon.isLocalDiffeomorphAt_exteriorChart_coord
        hw).contMDiffAt.continuousAt.continuousWithinAt
    obtain ⟨V, hVfp, hV, hvV⟩ := _root_.eventually_nhds_iff.1 hΦ
    set W := Metric.ball v 1 ∩ V ∩ C ⁻¹' ((univ : Set ℝ) ×ˢ domain) ∩
      (chartCoordDomain ∩ (exteriorChart ∘ solidTorusCoord) ⁻¹' (toSphereThree ⁻¹' L.sphereImageᶜ))
    have hWinj : ∀ w ∈ W, ∀ w' ∈ W, (∃ k : ℤ, w 0 - w' 0 = k * (2 * Real.pi)) →
        (solidTorusCoord w).2 = (solidTorusCoord w').2 → w = w' := by
      rintro w hw w' hw' ⟨k, hk⟩ e
      simp only [solidTorusCoord, Complex.ext_iff] at e
      have h0 := (PiLp.norm_apply_le (w - v) (0 : Fin 3)).trans_lt (mem_ball_iff_norm.1 hw.1.1.1)
      have h0' := (PiLp.norm_apply_le (w' - v) (0 : Fin 3)).trans_lt
        (mem_ball_iff_norm.1 hw'.1.1.1)
      simp only [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at h0 h0'
      obtain rfl : k = 0 := by
        by_contra hk0
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have h2 : |(k : ℝ)| * (2 * Real.pi) < 2 := by
          rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_lt]
          constructor <;> linarith
        nlinarith [Real.two_le_pi]
      ext i
      fin_cases i
      exacts [by simpa [sub_eq_zero] using hk, e.1, e.2]
    refine ⟨W, (((isOpen_ball.inter hV).inter (hDo.preimage hCc)).inter
        (hcd.isOpen_inter_preimage Canon.isOpen_chartCoordDomain hKo)),
      ⟨⟨⟨mem_ball_self one_pos, hvV⟩, hdv⟩, hv, hoff'⟩,
      fun w hw => ?_, fun w hw w' hw' e => ?_,
      fun w hw => (hpd hw.1.2).continuousAt.continuousWithinAt,
      fun w hw w' hw' e => ?_, fun w hw => hVfp w hw.1.1.2⟩
    · exact (((g.exterior_localDiffeomorph _ hw.2.2).contMDiffAt.continuousAt.comp
        Canon.continuous_toSphereThree.continuousAt).comp
        (hcd.continuousAt (Canon.isOpen_chartCoordDomain.mem_nhds hw.2.1))).continuousWithinAt
    · have e' := Canon.injOn_exteriorChart hw.2.1 hw'.2.1
        (Canon.toSphereThree_injective (g.exterior_injective hw.2.2 hw'.2.2 e))
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e')
      exact hWinj w hw w' hw' ⟨k, by linarith⟩ (congrArg Prod.snd e' :)
    · obtain ⟨e2, k, hk⟩ := (B.pants_eq_iff _ _ _ _ hw.1.2.2 hw'.1.2.2).1 e
      simp only [C, scaledCoord_apply, Prod.snd_add, add_zero] at hk e2
      exact hWinj w hw w' hw' ⟨k, hk⟩
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hκ.ne') (add_right_cancel e2))
  have hF : Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3)
      N.orientation f v :=
    Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation hU hvU hfc hfi hfd hfo
  have hP : Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3)
      M.orientation (Φ ∘ f) v :=
    (Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation hU hvU hpc hpi
      (hpd hdv) hpo).congr ((hU.eventually_mem hvU).mono fun w hw => (hfp w hw).symm)
  exact Canon.isTopologicallyOrientationPreserving_of_at Φ.continuous Φ.injective
    ((Canon.isTopologicallyOrientationPreservingAt_comp_iff hU hvU hfc hfi isOpen_univ (mem_univ _)
      Φ.continuous.continuousOn Φ.injective.injOn hF).1 hP)

end Manifold3.SeifertBlocks
