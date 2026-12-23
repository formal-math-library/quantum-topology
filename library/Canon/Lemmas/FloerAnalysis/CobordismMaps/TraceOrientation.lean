/-
The orientation of the trace of a tube that extends the orientation of the cylinder.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceMaps
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The orientation of the trace of a tube

The coordinates of the handle on `1 < ‖a‖ < 5/4` are connected, so they preserve one of the two
constant orientations of `ℂ × ℂ` in the oriented cylinder.  With that orientation on the handle
the gluing map preserves orientation, on the face `‖a‖ = 1` by continuity.

## Main results

* `FloerAnalysis.exists_orientation_traceSpace`: the trace has an orientation extending that of
  the cylinder.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

open Kirby Kirby.HandleRounding

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-- The handle coordinates with first radius strictly between `1` and `5/4`. -/
def openSlab : Set (ℂ × ℂ) := {q | ‖q.1‖ ∈ Ioo (1 : ℝ) (5 / 4)}

/-- The open slab is connected. -/
theorem isPreconnected_openSlab : IsPreconnected openSlab := by
  have h : openSlab = (fun t : ℝ × ℝ × ℂ => ((t.1 : ℂ) * Complex.exp (t.2.1 * Complex.I), t.2.2)) ''
      (Ioo (1 : ℝ) (5 / 4) ×ˢ univ) := by
    ext ⟨a, b⟩
    constructor
    · intro hq
      exact ⟨(‖a‖, Complex.arg a, b), ⟨hq, mem_univ _⟩,
        Prod.ext (Complex.norm_mul_exp_arg_mul_I a) rfl⟩
    · rintro ⟨⟨r, θ, b'⟩, ⟨hr, -⟩, e⟩
      rw [← e]
      have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (le_trans zero_le_one hr.1.le)]
      show ‖(r : ℂ) * _‖ ∈ Ioo (1 : ℝ) (5 / 4)
      rw [hn]
      exact hr
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (Continuous.continuousOn (by fun_prop))

/-- The point of the cylinder with given handle coordinates. -/
def slabMap (q : ℂ × ℂ) : cylinderSpace X := cylMk (2 - ‖q.1‖) (attach T q)

/-- On the open slab the point of the cylinder depends smoothly on the handle coordinates, with
bijective differential. -/
theorem contMDiffAt_slabMap {q : ℂ × ℂ} (hq : q ∈ openSlab) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (slabMap T) q ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (slabMap T) q) := by
  have hopen : openSlab ∈ 𝓝 q :=
    (isOpen_Ioo.preimage continuous_fst.norm).mem_nhds hq
  have hmem : ∀ p ∈ openSlab, 2 - ‖p.1‖ ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hne : q.1 ≠ 0 := norm_ne_zero_iff.1 (by linarith [hq.1])
  have hs : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (slabMap T) q :=
    contMDiffAt_cylMk ((contDiffAt_const.sub (contDiffAt_norm_fst hne)).contMDiffAt)
      (contMDiffAt_attach T hne) (Filter.mem_of_superset hopen hmem)
  have hback : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ)
      (fun z => toHandle T (cylTime z, cylPoint z)) (slabMap T q) := by
    refine ((contMDiffAt_toHandle T (z := (cylTime (slabMap T q), cylPoint (slabMap T q))) ?_).comp
      (slabMap T q) (contMDiff_cylTime.contMDiffAt.prodMk contMDiff_cylPoint.contMDiffAt)).mdifferentiableAt
        (by simp)
    exact attach_mem_range T q
  have hi : Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (slabMap T) q) := by
    refine Manifold.injective_mfderiv_of_comp_eventuallyEq (hs.mdifferentiableAt (by simp))
      hback (Φ := id) (Filter.mem_of_superset hopen fun p hp => ?_) ?_
    · show toHandle T (cylTime (slabMap T p), cylPoint (slabMap T p)) = p
      rw [slabMap, cylTime_cylMk (hmem p hp), cylPoint_cylMk, toHandle_attach]
    · rw [mfderiv_id]
      exact fun _ _ h => h
  let L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (slabMap T) q
  refine ⟨hs, hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) ?_).1 hi⟩
  rw [finrank_euclideanSpace_fin, finrank_prod, Complex.finrank_real_complex]

/-- The gluing map has bijective differential on the overlap. -/
theorem bijective_mfderiv_traceGlue {q : region} (hq : q ∈ handleOverlap) :
    Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (traceGlue T) q) := by
  have hi : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (traceGlue T) q) := by
    refine Manifold.injective_mfderiv_of_comp_eventuallyEq (g := traceGlueInv T) (Φ := id)
      ((contMDiffAt_traceGlue T hq).mdifferentiableAt (by simp))
      ((contMDiffAt_traceGlueInv T (traceGlue_mem T hq)).mdifferentiableAt (by simp))
      (Filter.mem_of_superset (handleOverlap.isOpen.mem_nhds hq)
        fun x hx => (traceGluing T).τ_σ x hx) ?_
    rw [mfderiv_id]
    exact fun _ _ h => h
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡∂ 4) (𝓡∂ 4) (traceGlue T) q
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hi⟩

/-- The trace has an orientation extending that of the cylinder. -/
theorem exists_orientation_traceSpace :
    ∃ oW : Manifold.Orientation (𝓡∂ 4) (traceSpace T),
      ((BordismB.cylinder X.toClosedOrientedManifold).orientation.restrictOpens
        (cylRegion T)).Preserves oW (traceGluing T).inr := by
  let oC : Manifold.Orientation (𝓡∂ 4) (cylinderSpace X) :=
    (BordismB.cylinder X.toClosedOrientedManifold).orientation
  obtain ⟨oN, hN⟩ : ∃ oN : Manifold.Orientation 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ),
      ∀ q ∈ openSlab, oN.PreservesAt oC (slabMap T) q := by
    have h0 : (((9 / 8 : ℝ) : ℂ), (0 : ℂ)) ∈ openSlab := by
      show ‖((9 / 8 : ℝ) : ℂ)‖ ∈ Ioo (1 : ℝ) (5 / 4)
      rw [Complex.norm_real]
      norm_num
    let o : Manifold.Orientation 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
      Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) (Module.finBasis ℝ (ℂ × ℂ)).orientation
    have hp : ∀ o' : Manifold.Orientation 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ),
        o'.PreservesAt oC (slabMap T) (((9 / 8 : ℝ) : ℂ), (0 : ℂ)) →
          ∀ q ∈ openSlab, o'.PreservesAt oC (slabMap T) q := fun o' h q hq =>
      h.of_isPreconnected isPreconnected_openSlab
        (fun p hp => (contMDiffAt_slabMap T hp).1.of_le (by simp))
        (fun p hp => (contMDiffAt_slabMap T hp).2) h0 hq
    rcases Manifold.Orientation.preservesAt_or_neg o oC (contMDiffAt_slabMap T h0).2 with h | h
    · exact ⟨o, hp o h⟩
    · have h' := h.neg
      rw [Manifold.Orientation.neg_neg] at h'
      exact ⟨_, hp _ h'⟩
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (ℂ × ℂ) := by
    rw [finrank_euclideanSpace_fin, finrank_prod, Complex.finrank_real_complex]
  have hR := Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4) exists_domainChart
  have hRb := Manifold.DomainChart.bijective_mfderiv_val (I := 𝓡∂ 4) exists_domainChart hE
  obtain ⟨oA, hoA, -⟩ := Manifold.Orientation.existsUnique_preserves oN (hR.of_le (by simp)) hRb
  have hD : (traceGluing T).IsSmooth (𝓡∂ 4) 1 :=
    ⟨fun x hx => ((traceGluing_isSmooth T).1 x hx).of_le (by simp),
      fun y hy => ((traceGluing_isSmooth T).2 y hy).of_le (by simp)⟩
  let oB : Manifold.Orientation (𝓡∂ 4) (cylRegion T) := oC.restrictOpens (cylRegion T)
  have hin : ∀ q ∈ handleOverlap, (q : ℂ × ℂ) ∈ openSlab →
      oA.PreservesAt oB (traceGlue T) q := fun q hq hs => by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (oC.restrictOpens_preserves (cylRegion T) _) ?_
      ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
      ((contMDiffAt_traceGlue T hq).mdifferentiableAt (by simp))
    exact ((hN _ hs).comp (f := (Subtype.val : region → ℂ × ℂ)) (hoA q)
      ((contMDiffAt_slabMap T hs).1.mdifferentiableAt (by simp))
      ((hR q).mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Filter.mem_of_superset (handleOverlap.isOpen.mem_nhds hq)
          fun x hx => (val_traceGlue T hx).symm)
  have hσ : ∀ q ∈ (traceGluing T).U, oA.PreservesAt oB (traceGluing T).σ q := fun q hq => by
    refine Manifold.Orientation.preservesAt_of_mem_closure (hD.1 q hq)
      (bijective_mfderiv_traceGlue T hq) ?_
    obtain ⟨hsh, h1⟩ := mem_shell_of_mem_handleOverlap hq
    rcases h1.lt_or_eq with hlt | heq
    · exact subset_closure (hin q hq ⟨hlt, hsh.2⟩)
    · have hb : 11 / 10 < ‖(q : ℂ × ℂ).2‖ := hq.2.resolve_left fun h => by linarith
      rw [closure_subtype]
      refine mem_closure_of_tendsto (f := fun ε : ℝ =>
        ((1 + ε) • (q : ℂ × ℂ).1, (q : ℂ × ℂ).2)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · have hc : Continuous fun ε : ℝ => ((1 + ε) • (q : ℂ × ℂ).1, (q : ℂ × ℂ).2) := by fun_prop
        have h := hc.tendsto 0
        rw [add_zero, one_smul] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))]
          with ε hε0 hε1
        rw [mem_Ioi] at hε0
        rw [mem_Iio] at hε1
        set p : ℂ × ℂ := ((1 + ε) • (q : ℂ × ℂ).1, (q : ℂ × ℂ).2) with hp
        have hn : ‖p.1‖ = 1 + ε := by
          rw [hp, norm_smul, ← heq, mul_one, Real.norm_of_nonneg (by linarith)]
        have hpr : p ∈ region := by
          refine (mem_region_iff_of_push_eq_zero (push_eq_zero (Or.inr (Or.inr (Or.inr ?_))))).2
            ⟨by linarith, Or.inl (by linarith)⟩
          show _ ≤ ‖(q : ℂ × ℂ).2‖
          linarith
        exact ⟨⟨p, hpr⟩, hin _ ⟨show 3 / 4 < ‖p.1‖ by linarith, Or.inr hb⟩
          ⟨show 1 < ‖p.1‖ by linarith, show ‖p.1‖ < 5 / 4 by linarith⟩, rfl⟩
  obtain ⟨oS, -, h⟩ := Manifold.OpenGluing.exists_orientation hD oA oB hσ
  exact ⟨oS, h⟩

end FloerAnalysis

end
