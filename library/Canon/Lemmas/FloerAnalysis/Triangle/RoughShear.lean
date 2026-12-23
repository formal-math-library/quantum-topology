/-
A family of sheared structures on the torus over the triangle that is continuously differentiable
and not smooth.
-/
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.FloerAnalysis.Triangle.ShearFamily

/-!
# A rough family of sheared structures

A family of sheared structures of the torus is as smooth as its parameter: at the crossing of the
first two circles the parameter is read off linearly.  The parameter `x |x|`, cut off near the
centre of the triangle, is continuously differentiable and not smooth.

## Main results

* `FloerAnalysis.ShearFamily.contDiffOn_of_contMDiffOn_shearField`: a family that is smooth to some
  order has a parameter that is smooth to this order.
* `FloerAnalysis.ShearFamily.contDiff_roughParameter`,
  `FloerAnalysis.ShearFamily.not_contDiffAt_roughParameter`: the rough parameter.
-/

noncomputable section

namespace FloerAnalysis

namespace ShearFamily

open Complex Set HeegaardFloer HeegaardFloer.TorusShear HeegaardFloer.ModuliTransport
open scoped Manifold ContDiff Topology

/-- A family of sheared structures that is smooth to some order has a parameter that is smooth to
this order. -/
theorem contDiffOn_of_contMDiffOn_shearField {τ : ℂ → ℝ} {s : Set ℂ} {n : WithTop ℕ∞}
    (h : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent n
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        (⟨p.2.1, shearField (τ p.1) p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)))
      (s ×ˢ univ)) :
    ContDiffOn ℝ n τ s := by
  set p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk 1 1 with hp
  set v : Fin 1 → ℂ := fun _ => 1 with hv
  set X := SymmetricProductSpace AngleTorus 1
  set e := trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) (crossing : X)
  have hb := mem_baseSet_trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) (crossing : X)
  let L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := e.continuousLinearMapAt ℝ crossing
  have hval : ∀ t, (e (⟨crossing, shearField t crossing (dMk p v)⟩ :
      TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)).2 =
      L (dMk p (I • v)) + t • L (dMk p (torusNil p (I • v))) := fun t => by
    rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb, shearField_crossing_apply]
    show L (dMk p (I • v + t • torusNil p (I • v))) = _
    rw [map_add, map_add, (dMk p).map_smul t, L.map_smul t]
  have hne : L (dMk p (torusNil p (I • v))) ≠ 0 := fun h0 => by
    have h1 : dMk p (torusNil p (I • v)) = 0 :=
      (e.symmL_continuousLinearMapAt (R := ℝ) hb _).symm.trans
        ((congrArg (e.symmL ℝ crossing) h0).trans (map_zero _))
    have h2 := congrFun (mfderiv_injective realMk p (h1.trans (map_zero (dMk p)).symm)) 0
    simp [torusNil, nilMap_apply, hv, hp, weight, AngleTorus.mk] at h2
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hne
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ).tangent n (fun z : ℂ =>
      (⟨crossing, shearField (τ z) crossing (dMk p v)⟩ :
        TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)) s :=
    h.comp (contMDiffOn_id.prodMk (contMDiffOn_const (c := (⟨crossing, dMk p v⟩ :
        TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)))) fun z hz => ⟨hz, mem_univ _⟩
  intro z hz
  have h2 := (Bundle.contMDiffWithinAt_totalSpace.1 (h1 z hz)).2
  have h3 : ContDiffWithinAt ℝ n (fun z => L (dMk p (I • v)) +
      τ z • L (dMk p (torusNil p (I • v)))) s z :=
    (contMDiffWithinAt_iff_contDiffWithinAt.1 h2).congr (fun w _ => (hval (τ w)).symm)
      (hval (τ z)).symm
  refine ((f.contDiff.comp_contDiffWithinAt h3).sub
    (contDiffWithinAt_const (c := f (L (dMk p (I • v)))))).congr (fun w _ => ?_) ?_ <;>
  simp [hf]

/-- The parameter `x |x|` near the centre of the triangle, cut off towards the vertices. -/
def roughParameter (z : ℂ) : ℝ := z.re * |z.re| * bump (2 * z)

/-- The rough parameter is continuously differentiable. -/
theorem contDiff_roughParameter : ContDiff ℝ 1 roughParameter :=
  (Real.contDiff_one_mul_abs.comp Complex.reCLM.contDiff).mul
    ((contDiff_bump.of_le (mod_cast le_top)).comp (contDiff_const.mul contDiff_id))

/-- The rough parameter is not twice continuously differentiable at the centre. -/
theorem not_contDiffAt_roughParameter : ¬ ContDiffAt ℝ 2 roughParameter 0 := by
  intro h
  refine Real.not_contDiff_two_mul_abs (contDiff_iff_contDiffAt.2 fun x => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : ContDiffAt ℝ 2 (fun x : ℝ => roughParameter x) 0 :=
      ContDiffAt.comp (0 : ℝ) (by simpa using h) Complex.ofRealCLM.contDiff.contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)] with x hx
    have hb : ‖2 * (x : ℂ)‖ ≤ 1 / 5 := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real]
      linarith [mem_ball_zero_iff.1 hx]
    simp [roughParameter, bump_eq_one hb]
  · exact contDiffAt_id.mul (contDiffAt_abs hx)

/-- The rough parameter vanishes at distance at least `1 / 5` from the centre. -/
theorem roughParameter_eq_zero {z : ℂ} (h : 1 / 5 ≤ ‖z‖) : roughParameter z = 0 := by
  rw [roughParameter, bump_eq_zero (by rw [norm_mul, Complex.norm_ofNat]; linarith), mul_zero]

end ShearFamily

end FloerAnalysis
