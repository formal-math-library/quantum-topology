/-
A homeomorphism of hyperbolic space over a manifold, between two positive projections.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.JacobianDegree
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PositiveOriented

/-!
# Lifts of the identity between positive structures

The projections of two positive structures on one oriented manifold have invertible differentials
of one sign, so a lift of one along the other is differentiable with positive Jacobian determinant
and preserves the standard orientation.

## Main results

* `Hyperbolic.CompleteStructure.preservesStandardOrientation_of_isPositive`
-/

noncomputable section

open Set Topology Filter FiniteTypeFoundations.LocalDegree
open scoped Manifold

namespace Hyperbolic

open CoordinateModels

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S S' : CompleteStructure M}

/-- The projection read in the coordinates `(x, y, log t)` has an invertible differential in the
chart at the image. -/
theorem exists_hasFDerivAt_chart {f : E3 → M} {x : E3}
    (h : (Manifold.Orientation.euclidean 3).PreservesAt o f x) :
    ∃ A : E3 ≃L[ℝ] E3,
      HasFDerivAt (fun v => extChartAt (𝓡 3) (f x) (f v)) (A : E3 →L[ℝ] E3) x := by
  have hd := mdifferentiableAt_of_euclidean_preservesAt h
  obtain ⟨A, hA, -⟩ := h
  let A' : E3 ≃ₗ[ℝ] E3 := A
  refine ⟨A'.toContinuousLinearEquiv, ?_⟩
  have h1 := hd.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, ModelWithCorners.range_eq_univ, Function.comp_def, id_eq] at h1
  refine (hasFDerivWithinAt_univ.1 h1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  exact (hA v).symm

namespace CompleteStructure

/-- **A lift of the identity between positive structures preserves orientation.** -/
theorem preservesStandardOrientation_of_isPositive (hS : S.IsPositive o) (hS' : S'.IsPositive o)
    (F : UpperHalfSpace ≃ₜ UpperHalfSpace) (hF : ∀ p, S'.proj (F p) = S.proj p) :
    PreservesStandardOrientation (coordMap F) (range UpperHalfSpace.coordinates) := by
  obtain ⟨hc, hi⟩ := continuousOn_injOn_coordMap F.continuous F.injective
  refine (preservesStandardOrientation_iff isOpenEmbedding_coordinates.isOpen_range hc hi).2 ?_
  rintro _ ⟨p, rfl⟩
  set G : E3 → E3 := fun v => logChartHomeomorph.symm (F (logChartHomeomorph v)) with hG
  set P : E3 → M := fun v => S.proj (logChart v) with hP
  set P' : E3 → M := fun v => S'.proj (logChart v) with hP'
  have hGP : ∀ v, P' (G v) = P v := fun v => by
    show S'.proj (logChartHomeomorph (logChartHomeomorph.symm _)) = _
    rw [Homeomorph.apply_symm_apply]
    exact hF _
  set x := logChartHomeomorph.symm p with hx
  have hPx : (Manifold.Orientation.euclidean 3).PreservesAt o P x := hS x
  have hP'x : (Manifold.Orientation.euclidean 3).PreservesAt o P' (G x) := hS' (G x)
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_chart hPx
  obtain ⟨B, hB⟩ := exists_hasFDerivAt_chart hP'x
  rw [hGP] at hB
  have hGd : HasFDerivAt G ((B.symm : E3 →L[ℝ] E3).comp (A : E3 →L[ℝ] E3)) x :=
    hB.of_comp_of_leftInverse
      (logChartHomeomorph.symm.continuous.comp
        (F.continuous.comp logChartHomeomorph.continuous)).continuousAt hA
      (Eventually.of_forall fun v => congrArg _ (hGP v)) B.symm_apply_apply
  have hdiff : MDifferentiableAt (𝓡 3) (𝓡 3) G x := hGd.differentiableAt.mdifferentiableAt
  have hpos : 0 < ((B.symm : E3 →L[ℝ] E3).comp (A : E3 →L[ℝ] E3)).det := by
    have hGp : (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.Orientation.euclidean 3) G x := by
      refine (Manifold.Orientation.preservesAt_or_neg _ _ ?_).resolve_right fun hneg => ?_
      · rw [mfderiv_eq_fderiv, hGd.fderiv]
        exact (A.trans B.symm).bijective
      · have h1 := (Manifold.Orientation.preservesAt_neg_neg_iff.2 hP'x).comp hneg
          (mdifferentiableAt_of_euclidean_preservesAt hP'x) hdiff
        have h2 : (Manifold.Orientation.euclidean 3).PreservesAt (-o) P x :=
          h1.congr_of_eventuallyEq (Eventually.of_forall hGP)
        exact hPx.not_neg h2
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hGd.fderiv] at hGp
    set L := (B.symm : E3 →L[ℝ] E3).comp (A : E3 →L[ℝ] E3)
    have e : (fun j => L (EuclideanSpace.single j (1 : ℝ))) =
        L.toLinearMap ∘ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      funext j; simp
    rw [e, Module.Basis.det_comp, Module.Basis.det_self, mul_one] at hGp
    exact hGp
  have hGinj : Function.Injective G :=
    logChartHomeomorph.symm.injective.comp (F.injective.comp logChartHomeomorph.injective)
  have hGcarr : Carries stdClass ((1 : ℤ) • stdClass) G x := by
    have := carries_of_hasFDerivAt isOpen_univ
      ((logChartHomeomorph.symm.continuous.comp
        (F.continuous.comp logChartHomeomorph.continuous)).continuousOn) hGinj.injOn (mem_univ x)
      hGd hpos.ne'
    rwa [sign_pos hpos, SignType.coe_one] at this
  -- the change between `log t` and `t` has one degree in both directions
  let up : E3 → E3 := fun v => (logChart v).coordinates
  let down : E3 → E3 := fun w => WithLp.toLp 2 ![w 0, w 1, Real.log (w 2)]
  have hdu : ∀ v, down (up v) = v := fun v => by
    ext i
    fin_cases i <;> simp [up, down, logChart, UpperHalfSpace.coordinates]
  have hdown : ∀ q : UpperHalfSpace, down q.coordinates = logChartHomeomorph.symm q := fun q => by
    refine (congrArg down ?_).trans (hdu _)
    exact congrArg UpperHalfSpace.coordinates (logChartHomeomorph.apply_symm_apply q).symm
  obtain ⟨d, hd, hupd⟩ := exists_mapDegree isOpen_univ isPreconnected_univ
    (g := up) (isOpenEmbedding_coordinates.continuous.comp
      logChartHomeomorph.continuous).continuousOn
    (isOpenEmbedding_coordinates.injective.comp logChartHomeomorph.injective).injOn
  have : SimplyConnectedSpace UpperHalfSpace := inferInstance
  obtain ⟨d', hd', hdownd⟩ := exists_mapDegree isOpenEmbedding_coordinates.isOpen_range
    (isPreconnected_range isOpenEmbedding_coordinates.continuous) (g := down)
    (by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      fin_cases i
      · show ContinuousOn (fun w : E3 => w 0) _
        exact Continuous.continuousOn (by fun_prop)
      · show ContinuousOn (fun w : E3 => w 1) _
        exact Continuous.continuousOn (by fun_prop)
      · show ContinuousOn (fun w : E3 => Real.log (w 2)) _
        refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) ?_
        rintro _ ⟨q, rfl⟩
        exact q.t_pos.ne')
    (by
      rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ e
      rw [hdown, hdown] at e
      rw [logChartHomeomorph.symm.injective e])
  have hupx : up x = p.coordinates :=
    congrArg UpperHalfSpace.coordinates (logChartHomeomorph.apply_symm_apply p)
  have hdd : d * d' = 1 := by
    have h1 : Carries stdClass ((d * d') • stdClass) (down ∘ up) x :=
      carries_comp_degree (hupd x trivial) (by rw [hupx]; exact hdownd _ ⟨p, rfl⟩)
    refine degree_unique ?_ (.inl rfl) h1 ?_
    · rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> simp
    · rw [one_smul]
      exact (Carries.self stdClass x).congr (Eventually.of_forall fun v => (hdu v).symm)
  have hdG : Carries stdClass ((d' * 1 * d) • stdClass) (up ∘ (G ∘ down)) p.coordinates :=
    carries_comp_degree (carries_comp_degree (hdownd _ ⟨p, rfl⟩) (by rw [hdown]; exact hGcarr))
      (hupd _ trivial)
  rw [mul_one, mul_comm, hdd, one_smul] at hdG
  refine hdG.congr ?_
  filter_upwards [isOpenEmbedding_coordinates.isOpen_range.mem_nhds ⟨p, rfl⟩]
  rintro _ ⟨q, rfl⟩
  rw [coordMap_apply, Function.comp_apply, Function.comp_apply, hdown]
  show (logChartHomeomorph (logChartHomeomorph.symm
    (F (logChartHomeomorph (logChartHomeomorph.symm q))))).coordinates = _
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

end CompleteStructure

end Hyperbolic

end
