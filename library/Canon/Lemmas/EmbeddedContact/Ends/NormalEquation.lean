/-
The equation of the distance of a holomorphic half-cylinder from a holomorphic graph.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.EmbeddedContact.Ends.Composition

/-!
# The normal equation

Let `h` be a function of height and angle whose graph is holomorphic for a translation invariant
almost complex structure `K` near a closed orbit, and let `u` be a holomorphic half-cylinder.  Its
distance `d` from the graph, in the direction of the plane, satisfies a linear equation
`∂d/∂s + c ∂d/∂t + A d = 0`.  Here `c` is the complex structure on the quotient by the tangent
planes of the graph and `A` is a mean of derivatives of `K`.  If `u` and `h` converge to the
cylinder over the orbit, then `c` converges to `i` and `A` to the term of order zero of the orbit.

## Main results

* `EmbeddedContact.Ends.IsSheet.eventually_graphPart`: graphs of half-cylinders are holomorphic.
* `EmbeddedContact.Ends.normal_equation`: the equation.
* `EmbeddedContact.Ends.hasDecay_quotientStructure`, `EmbeddedContact.Ends.hasDecay_meanStructure`:
  the limits of its coefficients.
-/

open Complex Filter Topology Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

/-- The projection to height and angle. -/
def planePart : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
    (ContinuousLinearMap.fst ℝ ℝ ℂ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))

/-- The projection to the plane along the graph of the linear map `L`. -/
def graphPart (L : ℝ × ℝ →L[ℝ] ℂ) : ℝ × ℝ × ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.snd ℝ ℝ ℂ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ) - L ∘L planePart

/-- The map induced by `J` on the quotient by the graph of `L`. -/
def quotientStructure (L : ℝ × ℝ →L[ℝ] ℂ) (J : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) : ℂ →L[ℝ] ℂ :=
  graphPart L ∘L J ∘L .inr ℝ ℝ (ℝ × ℂ) ∘L .inr ℝ ℝ ℂ

theorem planePart_apply (X : ℝ × ℝ × ℂ) : planePart X = (X.1, X.2.1) := rfl

theorem graphPart_apply (L : ℝ × ℝ →L[ℝ] ℂ) (X : ℝ × ℝ × ℂ) :
    graphPart L X = X.2.2 - L (X.1, X.2.1) := rfl

theorem contDiff_graphPart : ContDiff ℝ ∞ graphPart :=
  contDiff_const.sub (contDiff_id.clm_comp contDiff_const)

section Quotient

variable {L : ℝ × ℝ →L[ℝ] ℂ} {J : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
  (h : ∀ X, graphPart L X = 0 → graphPart L (J X) = 0)
include h

theorem graphPart_apply_structure (X : ℝ × ℝ × ℂ) :
    graphPart L (J X) = quotientStructure L J (graphPart L X) := by
  have h1 := h (X - (0, 0, graphPart L X)) (by simp [graphPart_apply])
  rw [map_sub, map_sub, sub_eq_zero] at h1
  exact h1

theorem quotientStructure_apply_apply (hJ : ∀ X, J (J X) = -X) (v : ℂ) :
    quotientStructure L J (quotientStructure L J v) = -v := by
  have h1 := graphPart_apply_structure h (J (0, 0, v))
  rw [hJ, map_neg] at h1
  have h2 : graphPart L (0, 0, v) = v := by simp [graphPart_apply, ← Prod.zero_eq_mk]
  rw [h2] at h1
  exact h1.symm

end Quotient

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {u : ℝ × ℝ → ℝ × ℝ × ℂ} {h : ℝ × ℝ → ℂ}
  {s₀ δ a₀ : ℝ}

theorem IsHalfCylinder.hasFDerivAt (hu : IsHalfCylinder K s₀ u) {z : ℝ × ℝ} (hz : s₀ < z.1) :
    HasFDerivAt u (fderiv ℝ u z) z :=
  ((hu.contDiffOn.contDiffAt ((isOpen_lt_fst s₀).mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt

/-- The height and angle of a half-cylinder that converges to the cylinder over the orbit. -/
theorem hasDecay_planePart (hd : HasDecay δ fun z => u z - (z.1 + a₀, z.2, 0)) :
    HasDecay δ fun z => planePart (u z) - (z + (a₀, 0)) :=
  (hd.clm planePart).congr (.of_forall fun z => by simp [planePart_apply, Prod.add_def])

/-- The tangent planes of a graph that is the image of a half-cylinder are holomorphic. -/
theorem IsSheet.eventually_graphPart (hh : IsSheet u h) (hK : IsTubeStructure K)
    (hu : IsHalfCylinder K s₀ u) (hδ : 0 < δ)
    (hd : HasDecay δ fun z => u z - (z.1 + a₀, z.2, 0)) {δ' : ℝ} (hs : HasDecay δ' h) :
    ∀ᶠ y in comap Prod.fst atTop, ∀ X, graphPart (fderiv ℝ h y) X = 0 →
      graphPart (fderiv ℝ h y) (K (y.2, h y) X) = 0 := by
  obtain ⟨s₁, hs₁⟩ := eventually_comap_fst.1 (((hasDecay_planePart hd).eventually_isUnit_fderiv
    hδ).and ((eventually_lt_fst s₀).and hh.eventually_eq))
  filter_upwards [hh.eventually_exists s₁, hs.eventually_contDiffAt] with y ⟨z, hz, hzy⟩ hy X hX
  obtain ⟨⟨-, h2⟩, h3, -⟩ := hs₁ z hz
  have hp : planePart (u z) = y := by rw [hzy, planePart_apply]
  have hD : HasFDerivAt (fun z => planePart (u z)) (planePart ∘L fderiv ℝ u z) z :=
    planePart.hasFDerivAt.comp z (hu.hasFDerivAt h3)
  rw [hD.fderiv] at h2
  -- the tangent plane of the half-cylinder is the graph
  have hg (v : ℝ × ℝ) : graphPart (fderiv ℝ h y) (fderiv ℝ u z v) = 0 := by
    have h4 : HasFDerivAt h (fderiv ℝ h y) (planePart (u z)) := by
      rw [hp]
      exact (hy.differentiableAt (by simp)).hasFDerivAt
    have h5 : HasFDerivAt (fun z => (u z).2.2) (fderiv ℝ h y ∘L planePart ∘L fderiv ℝ u z) z :=
      (h4.comp z hD).congr_of_eventuallyEq
        (mem_of_superset ((isOpen_lt_fst s₁).mem_nhds hz) fun x hx => (hs₁ x hx).2.2)
    have h6 := DFunLike.congr_fun (h5.unique ((hasFDerivAt_snd.comp (u z) hasFDerivAt_snd).comp z
      (hu.hasFDerivAt h3))) v
    exact sub_eq_zero.2 h6.symm
  obtain ⟨v, rfl⟩ : ∃ v, fderiv ℝ u z v = X := by
    set v := Ring.inverse (planePart ∘L fderiv ℝ u z) (planePart X)
    have h4 : planePart (fderiv ℝ u z v) = planePart X :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ h2) (planePart X)
    have h5 := (hg v).trans hX.symm
    rw [graphPart_apply, graphPart_apply, ← planePart_apply, ← planePart_apply, h4,
      sub_left_inj] at h5
    exact ⟨v, Prod.ext (Prod.ext_iff.1 h4).1 (Prod.ext (Prod.ext_iff.1 h4).2 h5)⟩
  have h4 := hu.holomorphic z h3
  rw [hzy] at h4
  have h5 (v : ℝ × ℝ) : fderiv ℝ u z v = v.1 • fderiv ℝ u z (1, 0) + v.2 • fderiv ℝ u z (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h6 : K (y.2, h y) (fderiv ℝ u z v) = fderiv ℝ u z (-v.2, v.1) := by
    rw [h5 v, h5 (-v.2, v.1), eq_neg_of_add_eq_zero_left h4, map_add, map_smul, map_smul, map_neg,
      hK.apply_apply]
    module
  rw [h6]
  exact hg _

/-- The mean differential in one variable depends smoothly on the other one. -/
private theorem contDiff_meanFDeriv_prod {P X V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {F : P × X → V} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun q : P × X => Hadamard.meanFDeriv (fun y => F (q.1, y)) q.2 := by
  refine contDiff_intervalIntegral_of_contDiff
    (ψ := fun (q : P × X) s => fderiv ℝ (fun y => F (q.1, y)) (s • q.2)) ?_
  have h1 (p : P) (y : X) : fderiv ℝ (fun y => F (p, y)) y = fderiv ℝ F (p, y) ∘L .inr ℝ P X :=
    ((hF.differentiable (by simp) (p, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right p y)).fderiv
  simp only [h1]
  exact ((hF.fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.fst.prodMk
    (contDiff_snd.smul contDiff_fst.snd))).clm_comp contDiff_const

/-- For `q = ((θ, w, X), x)`, the mean of the derivatives of `K (θ, ·) X` on the segment from `w` to
`w + x`. -/
def meanStructure (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (q : (ℝ × ℂ × ℝ × ℝ × ℂ) × ℂ) :
    ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  Hadamard.meanFDeriv (fun w => K (q.1.1, q.1.2.1 + w) q.1.2.2) q.2

section Mean

variable (hK : ContDiff ℝ ∞ K)
include hK

private theorem contDiff_meanStructure : ContDiff ℝ ∞ (meanStructure K) := by
  refine contDiff_meanFDeriv_prod (P := ℝ × ℂ × ℝ × ℝ × ℂ) (X := ℂ)
    (F := fun q => K (q.1.1, q.1.2.1 + q.2) q.1.2.2) ?_
  exact (hK.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.add contDiff_snd))).clm_apply
    contDiff_fst.snd.snd

theorem meanStructure_apply (θ : ℝ) (w x : ℂ) (X : ℝ × ℝ × ℂ) :
    meanStructure K ((θ, w, X), x) x = K (θ, w + x) X - K (θ, w) X := by
  refine (Hadamard.meanFDeriv_apply ((hK.comp (contDiff_const.prodMk
    (contDiff_const.add contDiff_id))).clm_apply contDiff_const) x).trans ?_
  simp

private theorem meanStructure_zero_apply (θ : ℝ) (X : ℝ × ℝ × ℂ) (v : ℂ) :
    meanStructure K ((θ, 0, X), 0) v = fderiv ℝ K (θ, 0) (0, v) X := by
  have h1 : HasFDerivAt (fun w : ℂ => (θ, 0 + w)) (ContinuousLinearMap.inr ℝ ℝ ℂ) 0 :=
    (hasFDerivAt_const θ 0).prodMk ((hasFDerivAt_id 0).const_add 0)
  have h2 := ((hK.differentiable (by simp) (θ, 0 + 0)).hasFDerivAt.comp 0 h1).clm_apply
    (hasFDerivAt_const X (0 : ℂ))
  refine (DFunLike.congr_fun ((Hadamard.meanFDeriv_zero _).trans h2.fderiv) v).trans ?_
  simp

end Mean

/-- **The normal equation** of the distance of a half-cylinder from a holomorphic graph. -/
theorem normal_equation (hK : IsTubeStructure K) (hu : IsHalfCylinder K s₀ u) {z : ℝ × ℝ}
    (hz : s₀ < z.1) (hh : DifferentiableAt ℝ h (planePart (u z)))
    (hg : ∀ X, graphPart (fderiv ℝ h (planePart (u z))) X = 0 →
      graphPart (fderiv ℝ h (planePart (u z))) (K ((u z).2.1, h (planePart (u z))) X) = 0) :
    let d := fun z => (u z).2.2 - h (planePart (u z))
    fderiv ℝ d z (1, 0) + quotientStructure (fderiv ℝ h (planePart (u z)))
        (K ((u z).2.1, h (planePart (u z)))) (fderiv ℝ d z (0, 1)) +
      (graphPart (fderiv ℝ h (planePart (u z))) ∘L
        meanStructure K (((u z).2.1, h (planePart (u z)), fderiv ℝ u z (0, 1)), d z)) (d z) =
      0 := by
  intro d
  have h1 : HasFDerivAt d (graphPart (fderiv ℝ h (planePart (u z))) ∘L fderiv ℝ u z) z :=
    ((hasFDerivAt_snd.comp (u z) hasFDerivAt_snd).comp z (hu.hasFDerivAt hz)).sub
      (hh.hasFDerivAt.comp z (planePart.hasFDerivAt.comp z (hu.hasFDerivAt hz)))
  have h2 := meanStructure_apply hK.contDiff (u z).2.1 (h (planePart (u z))) (d z)
    (fderiv ℝ u z (0, 1))
  rw [add_sub_cancel] at h2
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h2, ← graphPart_apply_structure hg, ← map_add, ← map_add,
    add_assoc, add_sub_cancel, hu.holomorphic z hz, map_zero]

section Coefficients

variable (hK : IsTubeStructure K) (hδ : 0 ≤ δ) {x : ℝ × ℝ → ℝ} {w d : ℝ × ℝ → ℂ}
  {L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ} {Y : ℝ × ℝ → ℝ × ℝ × ℂ} (hx : HasDecay δ x) (hw : HasDecay δ w)
  (hL : HasDecay δ L)
include hK hδ hx hw hL

/-- The first coefficient converges to the multiplication with `i`. -/
theorem hasDecay_quotientStructure :
    HasDecay δ fun z => quotientStructure (L z) (K (z.2 + x z, w z)) - I • .id ℝ ℂ := by
  refine (hx.prodMk (hw.prodMk hL)).comp_periodic hδ
    (Φ := fun p => quotientStructure p.2.2.2 (K (p.1 + p.2.1, p.2.2.1)) - I • .id ℝ ℂ)
    ?_ (fun t p => ?_) fun t => ?_
  · exact ((contDiff_graphPart.comp contDiff_snd.snd.snd).clm_comp ((hK.contDiff.comp
      ((contDiff_fst.add contDiff_snd.fst).prodMk contDiff_snd.snd.fst)).clm_comp
        contDiff_const)).sub contDiff_const
  · simp only [add_right_comm t, hK.periodic]
  · ext
    simp [quotientStructure, graphPart_apply, hK.apply_normal]

/-- The second coefficient converges to the term of order zero of the orbit. -/
theorem hasDecay_meanStructure (hd : HasDecay δ d) (hY : HasDecay δ fun z => Y z - (0, 1, 0)) :
    HasDecay δ fun z => graphPart (L z) ∘L meanStructure K ((z.2 + x z, w z, Y z), d z) -
      normalTerm K z.2 := by
  let P := ℝ × ℝ × ℂ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ × ℝ × ℂ
  have hM : ContDiff ℝ ∞ fun p : P =>
      meanStructure K ((p.1 + p.2.1, p.2.2.1, (0, 1, 0) + p.2.2.2.2.2), p.2.2.2.1) :=
    (contDiff_meanStructure hK.contDiff).comp (by fun_prop)
  have hG : ContDiff ℝ ∞ fun p : P => graphPart p.2.2.2.2.1 := contDiff_graphPart.comp (by fun_prop)
  have hN : ContDiff ℝ ∞ fun p : P => normalTerm K p.1 :=
    hK.isSymmetricLoop.contDiff.comp (by fun_prop)
  have h1 := (hx.prodMk (hw.prodMk (hd.prodMk (hL.prodMk hY)))).comp_periodic hδ
    ((hG.clm_comp hM).sub hN) (fun t p => ?_) fun t => ?_
  · simpa only [add_sub_cancel] using h1
  · have h2 (θ : ℝ) (y : ℂ × ℝ × ℝ × ℂ) (v : ℂ) :
        meanStructure K ((θ + 1, y), v) = meanStructure K ((θ, y), v) := by
      simp only [meanStructure, hK.periodic]
    simp only [add_right_comm t, h2, hK.isSymmetricLoop.periodic t]
  · refine ContinuousLinearMap.ext fun v => ?_
    simp [graphPart_apply, meanStructure_zero_apply hK.contDiff, normalTerm]

end Coefficients

end EmbeddedContact.Ends
