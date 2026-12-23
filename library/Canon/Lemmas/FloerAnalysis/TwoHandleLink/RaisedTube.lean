/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceSphere
import Canon.Lemmas.Kirby.SectionLink

/-!
# Raised tubes

A tube of a knot contains, above its real axis, a tube of a parallel knot.  Its discs are those of
radius one about the height two, turned so that the lowest points form the longitude.

## Main results

* `FloerAnalysis.TwoHandleLink.raisedTube`: the tube.
* `FloerAnalysis.TwoHandleLink.exists_framedSphere`: its framed circle.
-/

open Set Metric Filter Topology Function Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TwoHandleLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1}

/-- The disc coordinate of the raised tube: turn by a quarter and raise by two. -/
def raise (w : ℂ) : ℂ := Complex.I * (2 - w)

/-- The differential of the change of coordinates. -/
theorem hasFDerivAt_raise (w : ℂ) :
    HasFDerivAt raise (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)) w := by
  refine ((ContinuousLinearMap.mul ℝ ℂ (-Complex.I)).hasFDerivAt.add_const
    (2 * Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  simp only [raise, ContinuousLinearMap.mul_apply']
  ring

/-- The tube above a tube: the discs are turned by a quarter and raised by two. -/
def raisedTube (U : Knot.Tube K) : Knot.Tube (U.sectionLink fun _ => 2 * Complex.I) where
  toFun i p := U i (p.1, raise p.2)
  contMDiff' i := by
    refine (U.contMDiff i).comp (contMDiff_fst.prodMk ?_)
    have h : ContDiff ℝ ∞ raise := by
      unfold raise
      fun_prop
    exact h.contMDiff.comp contMDiff_snd
  periodic' i t w := U.periodic i t _
  mfderiv_injective' i p := by
    have hJ : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun q : ℝ × ℂ => (q.1, raise q.2)) p ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((ContinuousLinearMap.mul ℝ ℂ (-Complex.I)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :=
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (x := p)).prodMk
        ((hasFDerivAt_raise p.2).hasMFDerivAt.comp p
          (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (x := p)))
    have hT := ((U.contMDiff i) (p.1, raise p.2)).mdifferentiableAt (by simp)
    rw [show (fun q : ℝ × ℂ => U i (q.1, raise q.2)) =
        U i ∘ (fun q : ℝ × ℂ => (q.1, raise q.2)) from rfl,
      (hT.hasMFDerivAt.comp p hJ).mfderiv]
    refine (U.mfderiv_injective i _).comp ?_
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h2)
  injective' i j s t w w' h := by
    obtain ⟨h1, h2, h3⟩ := U.injective h
    refine ⟨h1, ?_, h3⟩
    have := mul_left_cancel₀ Complex.I_ne_zero h2
    linear_combination -this
  core' i t := by
    rw [Knot.Tube.sectionLink_apply]
    simp only [raise, sub_zero]
    rw [mul_comm]

/-- The raised tube keeps the orientation. -/
theorem preservesOrientation_raisedTube [IsManifold (𝓡 3) ∞ M] {U : Knot.Tube K}
    {o : Manifold.Orientation (𝓡 3) M} (hU : U.PreservesOrientation o) :
    (raisedTube U).PreservesOrientation o := by
  intro i x
  have hx : HasFDerivAt (fun q : ℝ × ℂ => (q.1, raise q.2)) ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((ContinuousLinearMap.mul ℝ ℂ (-Complex.I)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) x :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_raise x.2).comp x hasFDerivAt_snd)
  have hd : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (fun q : ℝ × ℂ => (q.1, raise q.2)) x := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hx.fderiv]
    change 0 < LinearMap.det
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (Algebra.lmul ℝ ℂ (-Complex.I)))
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← Algebra.norm_apply,
      Algebra.norm_complex_apply]
    simp
  exact Manifold.Orientation.PreservesAt.comp (g := U i)
    (f := fun q : ℝ × ℂ => (q.1, raise q.2)) (hU i _) hd
    ((U.contMDiff_self i).mdifferentiableAt (by simp))
    hx.differentiableAt.mdifferentiableAt

/-- The framed circle above a tube. -/
theorem exists_framedSphere {N : BordismB.ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    {K : Knot.Link (𝓡 3) N.carrier 1} {U : Knot.Tube K}
    (hU : U.PreservesOrientation N.orientation) :
    ∃ T : Manifold.FramedSphere.Embedding N.orientation 1 2,
      (∀ p, ∃ t : ℝ, T.toFun p = U 0 (t, Complex.I * (2 - ⟨p.2.1 0, -p.2.1 1⟩))) ∧
      ∀ (t : ℝ) (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ∃ u, T.toFun (u, v) = U 0 (t, Complex.I * (2 - ⟨v.1 0, -v.1 1⟩)) := by
  let X : BasedThreeManifold := { N with basepoint := Classical.arbitrary N.carrier }
  have hX : (raisedTube U).PreservesOrientation X.orientation := preservesOrientation_raisedTube hU
  have h := fun t v => traceSphere_apply_of_cos_sin (X := X) _ hX (Manifold.anglePoint t) v
    (t := t 0) (by simp [Manifold.anglePoint]) (by simp [Manifold.anglePoint])
  refine ⟨traceSphere (X := X) _ hX, fun p => ?_, fun t v => ⟨_, h (.single 0 t) v⟩⟩
  obtain ⟨t, ht⟩ := Manifold.exists_anglePoint_eq p.1
  refine ⟨t 0, ?_⟩
  have h1 := h t p.2
  rw [ht] at h1
  exact h1

end FloerAnalysis.TwoHandleLink
