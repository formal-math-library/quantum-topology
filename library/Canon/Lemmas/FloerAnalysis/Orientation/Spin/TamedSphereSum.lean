/-
Signs for tamed paths are kept by sums with spheres.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereFamily
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.TamedSign

/-!
# Signs for tamed paths and sums with spheres

Scaled to the complex structure, with the two frames tilted inside the strip, a sum with spheres for
a tamed path becomes one at the complex structure.  So the signs that a coherent orientation for the
complex structure gives for the path are kept by sums with spheres.

## Main results

* `FloerAnalysis.Orientation.isSphereSum_tiltedRep`: the sum at the complex structure.
* `FloerAnalysis.Orientation.tamedSign_sphereSum`: the law.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton SeidelSmith

set_option maxSynthPendingDepth 3

noncomputable section

namespace FloerAnalysis.Orientation

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {χ : ℝ × ℝ → ℝ} {r r' : StripRep d X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- Tilting two frames at a common point keeps the change between them. -/
theorem coframe_mul_frame_tiltedRep {x y : X} {φ φ' : WhitneyClass Tα Tβ x y}
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hχ : IsCutoff χ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (hm : r'.map q = r.map q) :
    (tiltedRep χ r' J τ).coframe q * (tiltedRep χ r J τ).frame q = r'.coframe q * r.frame q := by
  have h : r.frame q * r.coframe q = 1 := (hr.2.1 q hq).1
  have h' : r'.frame q * r'.coframe q = 1 := (hr'.2.1 q hq).1
  let a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ := ⟨r'.coframe q * r.frame q,
    r.coframe q * r'.frame q, by
      rw [mul_assoc, ← mul_assoc (r.frame q), h, one_mul]
      exact (hr'.2.1 q hq).2, by
      rw [mul_assoc, ← mul_assoc (r'.frame q), h', one_mul]
      exact (hr.2.1 q hq).2⟩
  have hu := isUnit_frameDeviation hJ hr hq (cutLevel_mem hτ (hχ.mem q))
  have hu₀ := isUnit_frameDeviation hJ hr hq hτ
  have hD : frameDeviation r' J q = a * frameDeviation r J q *
      (↑a⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
    show r'.coframe q * _ * r'.frame q = r'.coframe q * r.frame q *
      (r.coframe q * _ * r.frame q) * (r.coframe q * r'.frame q)
    rw [hm]
    simp only [mul_assoc]
    rw [← mul_assoc (r.frame q) (r.coframe q), h, one_mul, ← mul_assoc (r.frame q) (r.coframe q), h,
      one_mul]
  have ht : IsUnit (frameTilt χ r J τ q) := isUnit_shrink hu₀ hu
  show Ring.inverse (frameTilt χ r' J τ q) * r'.coframe q * (r.frame q * frameTilt χ r J τ q) = a
  rw [show frameTilt χ r' J τ q = a * frameTilt χ r J τ q *
      (↑a⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) by
        rw [frameTilt, frameTilt, hD, shrink_units_conj a hu],
    Scaling.inverse_conj a ht, mul_assoc, ← mul_assoc (r'.coframe q),
    show r'.coframe q * r.frame q = a from rfl, mul_assoc, a.inv_mul_cancel_left, mul_assoc,
    Ring.inverse_mul_cancel _ ht, mul_one]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **Tilted to the complex structure, a sum with spheres** for a tamed path is one there. -/
theorem isSphereSum_tiltedRep {x y : X} {φ φ' : WhitneyClass Tα Tβ x y}
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hS : r.IsSphereSum J r' M p v) (hχ : IsSpliceCutoff χ r r' M p) :
    (tiltedRep χ r J 0).IsSphereSum (complexPath d X) (sumTiltedRep χ M r' J 0) M p v := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho := isOver_tiltedRep hJ hr hχ.cutoff h0
  have ho' := hχ.isOver_sumTiltedRep hJ hS hr hr' h0
  have hz := hχ.isZeroMap hJ hS hr hr' h0
  rw [scaledPath_zero] at hz
  refine ⟨fun s hs z w => hJ.complex.1.1 s hs z w, ⟨⟨ho.2.1, ho.2.2.1⟩, ho'.2.1, ho'.2.2.1⟩, ?_,
    hS.injective, hS.contDiffOn, fun q hq w => ?_, hS.bijective, hS.surjective, hS.eq_zero_iff,
    hS.simpleZero, fun k w => ?_, hz.operator_comp⟩
  · obtain ⟨S, c, ρ, h1, h2, h3⟩ := hS.exists_sphere
    refine ⟨S, c, ρ, h1, h2, fun q hq hqc => ⟨(h3 q hq hqc).1, (h3 q hq hqc).2.trans ?_⟩⟩
    exact (coframe_mul_frame_tiltedRep hJ hr hr' hχ.cutoff h0 hq (h3 q hq hqc).1).symm
  · have h := hχ.lead_mul hJ hS hr hr' h0 hq
    rw [scaledPath_zero] at h
    exact (DFunLike.congr_fun h w).symm
  · have hq : p k ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self (hχ.interior k).1, mem_univ _⟩
    have h := hχ.lead_eq_of_one hJ hr' h0 hq (hχ.eventually_one k).self_of_nhds
    rw [scaledPath_zero, lead_scaledPath_one hJ r' hq] at h
    show v k (lead (tiltedRep χ r' J 0) (complexPath d X) (p k) w) = _
    rw [h]
    exact hS.apply_complexStructure k w

/-- **The sign for a tamed path is kept by sums with spheres.** -/
theorem tamedSign_sphereSum {x y : ↥(Tα ∩ Tβ)} {φ φ' : WhitneyClass Tα Tβ (x : X) y}
    {o : CoherentOrientation {complexPath d X} Tα Tβ} {b : StripBorder d}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ} (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hS : r.IsSphereSum J r' M p v) (hQ : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = b.Q ξ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (StripRep.sphereSumBorder b M Q p v).IsFraming (r'.operator J) (stripSections d)
      (stripTargets d) (stripForms d)) :
    tamedSign o φ' J r' (StripRep.sphereSumBorder b M Q p v) = tamedSign o φ J r b := by
  obtain ⟨χ, hχ⟩ := exists_spliceCutoff hS
  set θ : ℝ → ℝ := Real.smoothTransition
  have hθ : Continuous θ := Real.smoothTransition.continuous
  have hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hθ0 : θ 0 = 0 := Real.smoothTransition.zero
  have hθ1 : θ 1 = 1 := Real.smoothTransition.one
  have hγ : ContinuousOn (fun t : ℝ => (t, θ t)) (Icc 0 1) := (continuous_id.prodMk hθ).continuousOn
  have hγm : MapsTo (fun t : ℝ => (t, θ t)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun t ht =>
    ⟨ht, hθm t⟩
  set R : ℝ → StripRep d X := fun τ => tiltedRep χ r J (θ τ)
  set R' : ℝ → StripRep d X := fun τ => sumTiltedRep χ M r' J (θ τ)
  have hR : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ J ∧ (R τ).IsOver φ := fun τ _ =>
    ⟨hJ, isOver_tiltedRep hJ hr hχ.cutoff (hθm τ)⟩
  have hR' : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ J ∧ (R' τ).IsOver φ' := fun τ _ =>
    ⟨hJ, hχ.isOver_sumTiltedRep hJ hS hr hr' (hθm τ)⟩
  have hc : StripRep.IsContinuousFamily R (x : X) y :=
    isContinuousFamily_tiltedRep hJ hr hχ.cutoff hθ hθm
  have hc' : StripRep.IsContinuousFamily R' (x : X) y :=
    hχ.isContinuousFamily_sumTiltedRep hJ hS hr hr' hθ hθm
  obtain ⟨hD, hDc⟩ := realises_scalingFamily hT (J := fun _ => J) hR continuousOn_const hc
    isCompact_Icc hγ hγm
  obtain ⟨hD', hDc'⟩ := realises_scalingFamily hT (J := fun _ => J) hR' continuousOn_const hc'
    isCompact_Icc hγ hγm
  have hR0 : R 0 = tiltedRep χ r J 0 := congrArg (tiltedRep χ r J) hθ0
  have hR0' : R' 0 = sumTiltedRep χ M r' J 0 := congrArg (sumTiltedRep χ M r' J) hθ0
  have hR1 : R 1 = r := (congrArg (tiltedRep χ r J) hθ1).trans tiltedRep_one
  have hR1' : R' 1 = r' := (congrArg (sumTiltedRep χ M r' J) hθ1).trans sumTiltedRep_one
  obtain ⟨f, Qf, σ, hf, hlift, hf', ht, ht'⟩ := IsZeroMap.exists_transportSign
    (D := fun t => scalingOperator (R t) J (θ t)) (D' := fun t => scalingOperator (R' t) J (θ t))
    (fun t _ => hχ.isZeroMap hJ hS hr hr' (hθm t)) (fun t ht => (hD t ht).1)
    (fun t ht => (hD t ht).2) hDc (fun t ht => (hD' t ht).1) (fun t ht => (hD' t ht).2) hDc' hQ
    (by rw [hR1, hθ1, hJ.scalingOperator_one]; exact hb)
    (by rw [hR1', hθ1, hJ.scalingOperator_one]; exact hb')
  simp only [hθ0, scalingOperator_zero] at hf hf'
  have g0 : ((0 : ℝ), θ 0) = (0, 0) := by rw [hθ0]
  have g1 : ((1 : ℝ), θ 1) = (1, 1) := by rw [hθ1]
  have e := tamedSign_eq_of_path (o := o) hT (J := fun _ => J) hR continuousOn_const hc hγ hγm g0 g1
    hf (by rw [hR1]; exact hb) ht
  have e' := tamedSign_eq_of_path (o := o) hT (J := fun _ => J) hR' continuousOn_const hc' hγ hγm g0
    g1 hf' (by rw [hR1']; exact hb') ht'
  rw [hR1] at e
  rw [hR1'] at e'
  rw [e, e']
  rw [hR0] at hf ⊢
  rw [hR0'] at hf' ⊢
  exact congrArg (σ * ·) (o.sign_sphereSum φ φ' (complexPath d X) _ _ f n M p v Qf rfl
    (hR0 ▸ (hR 0 (left_mem_Icc.2 zero_le_one)).2) (hR0' ▸ (hR' 0 (left_mem_Icc.2 zero_le_one)).2)
    (isSphereSum_tiltedRep hJ hr hr' hS hχ) hlift.eq hf hf')

end FloerAnalysis.Orientation
