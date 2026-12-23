/-
A map of the disc that solves the equation in the charts of the triangle is holomorphic.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts

/-!
# From the charts to the triangle

A map of the disc whose form in the coordinates of the strip solves the equation on the upper and
on the lower domain is smooth on the closed disc without the three vertices and solves the
equation of a triangle inside.

## Main results

* `FloerAnalysis.contMDiffWithinAt_of_cornerForm`, `FloerAnalysis.mfderiv_I_eq_of_isStripSolution`:
  smoothness up to the boundary and the equation at the points over one chart.
* `FloerAnalysis.contMDiffOn_of_cornerForm`: smoothness up to the boundary off the vertices.
* `FloerAnalysis.mfderiv_I_eq_of_cornerForm`: the equation.
-/

open Complex Filter Set HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₀' T₁ : Set X} {f : ℂ → X}
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Where the form in the strip solves the equation the map is smooth up to the boundary. -/
theorem contMDiffWithinAt_of_cornerForm {D : Set (ℝ × ℝ)}
    {J₁ : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hsol : IsStripSolution T₀ T₁ J₁ D (cornerForm 1 f)) {z : ℂ}
    (hz : z ∈ Metric.closedBall 0 1 \ {-I, I})
    (hzD : ((stripInv z).re, (stripInv z).im) ∈ D) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.closedBall 0 1 \ {-I, I}) z := by
  have hne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1 \ {-I, I}, w ≠ I ∧ w ≠ -I := fun w hw =>
    ⟨fun h => hw.2 (Or.inr h), fun h => hw.2 (Or.inl h)⟩
  -- a smooth right inverse of the strip map near the point
  obtain ⟨h, hsm, hinv⟩ : ∃ h : ℂ → ℂ, ContDiffAt ℝ ∞ h z ∧
      ∀ w ∈ Metric.closedBall (0 : ℂ) 1 \ {-I, I},
        (h w).re ∈ Icc (0 : ℝ) 1 ∧ stripMap (h w) = w := by
    rcases StripDisc.mem_slitPlane_or_neg (hne z hz).1 (hne z hz).2 with hs | hs
    · exact ⟨stripInv, StripDisc.contDiffAt_stripInv (hne z hz).2 hs, fun w h =>
        ⟨StripDisc.re_stripInv_mem h.1, StripDisc.stripMap_stripInv (hne w h).1 (hne w h).2⟩⟩
    · refine ⟨fun w => 1 - stripInv (-w), contDiffAt_const.sub
        ((StripDisc.contDiffAt_stripInv (fun h => (hne z hz).1 (by simpa using h)) hs).comp z
          contDiffAt_id.neg), fun w h => ⟨?_,
        StripDisc.stripMap_one_sub_stripInv_neg h.1 (hne w h).1 (hne w h).2⟩⟩
      have := StripDisc.re_stripInv_mem (z := -w) (by simpa using h.1)
      simp only [sub_re, one_re, mem_Icc]
      constructor <;> linarith [this.1, this.2]
  set c : ℂ → ℝ × ℝ := fun w => Complex.equivRealProdCLM (h w) with hc
  have hform : ∀ w ∈ Metric.closedBall (0 : ℂ) 1 \ {-I, I}, f w = cornerForm 1 f (c w) := by
    intro w hw
    simp [cornerForm, discChart, hc, (hinv w hw).2]
  have hcs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ c z :=
    (Complex.equivRealProdCLM.contDiff.contDiffAt.comp z hsm).contMDiffAt
  have hcS : ∀ w ∈ Metric.closedBall (0 : ℂ) 1 \ {-I, I},
      c w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw =>
    ⟨by simpa [hc] using (hinv w hw).1, mem_univ _⟩
  have hcz : c z ∈ D := by
    have h' := congrArg stripInv (hinv z hz).2
    rw [stripInv_stripMap (hinv z hz).1] at h'
    simpa [hc, h'] using hzD
  set N := c ⁻¹' D ∩ (Metric.closedBall (0 : ℂ) 1 \ {-I, I})
  have hN : N ∈ 𝓝[Metric.closedBall 0 1 \ {-I, I}] z := inter_mem
    (nhdsWithin_le_nhds (hcs.continuousAt.preimage_mem_nhds (hsol.isOpen.mem_nhds hcz)))
    self_mem_nhdsWithin
  have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (cornerForm 1 f ∘ c) N z :=
    (hsol.contMDiffOn _ ⟨hcz, hcS z hz⟩).comp z (hcs.contMDiffWithinAt)
      fun w hw => ⟨hw.1, hcS w hw.2⟩
  exact (hcomp.congr (fun w hw => hform w hw.2) (hform z hz)).mono_of_mem_nhdsWithin hN

/-- Away from the three vertices the map is smooth up to the boundary. -/
theorem contMDiffOn_of_cornerForm
    (hup : IsStripSolution T₀ T₁ (fun p => J (discChart 1 (p.1 + p.2 * I))) upperDomain
      (cornerForm 1 f))
    (hlow : IsStripSolution T₀' T₁ (fun p => J (discChart 1 (p.1 + p.2 * I))) lowerDomain
      (cornerForm 1 f)) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.closedBall 0 1 \ triangleVertices) := by
  intro z hz
  simp only [triangleVertices, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 \ {-I, I} := ⟨hz.1, by simp [hz.2.1, hz.2.2.2]⟩
  have hsub : Metric.closedBall (0 : ℂ) 1 \ triangleVertices ⊆
      Metric.closedBall 0 1 \ {-I, I} := fun w hw =>
    ⟨hw.1, fun h => hw.2 (h.imp id fun h => Or.inr h)⟩
  refine ContMDiffWithinAt.mono ?_ hsub
  by_cases hD : 0 < (stripInv z).re ∨ 0 < (stripInv z).im
  · exact contMDiffWithinAt_of_cornerForm hup hz' hD
  · refine contMDiffWithinAt_of_cornerForm hlow hz' (Or.inr ?_)
    simp only [not_or, not_lt] at hD
    refine lt_of_le_of_ne hD.2 fun h0 => hz.2.2.1 ?_
    have hw0 : stripInv z = 0 := Complex.ext
      (le_antisymm hD.1 (StripDisc.re_stripInv_mem hz'.1).1) h0
    rw [← StripDisc.stripMap_stripInv hz.2.2.2 hz.2.1, hw0, stripMap_zero_eq]

/-- Inside the disc, where the form in the strip solves the equation the map solves that of the
disc. -/
theorem mfderiv_I_eq_of_isStripSolution {D : Set (ℝ × ℝ)}
    (hJ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      J z x (J z x v) = -v)
    (hsol : IsStripSolution T₀ T₁ (fun p => J (discChart 1 (p.1 + p.2 * I))) D
      (cornerForm 1 f)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hzD : ((stripInv z).re, (stripInv z).im) ∈ D) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I = J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)) := by
  have hn := mem_ball_zero_iff.1 hz
  set w := stripInv z with hw
  set F : ℂ → X := cornerForm 1 f ∘ Complex.equivRealProdCLM with hF
  have hev : f =ᶠ[𝓝 z] F ∘ stripInv := eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
    fun y hy => by simp [hF, cornerForm, discChart, stripMap_stripInv (mem_ball_zero_iff.1 hy)]
  have hwI : w.re ∈ Ioo (0 : ℝ) 1 := ⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩
  have hp : Complex.equivRealProdCLM w ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ :=
    ⟨by simpa [hw] using hzD, by simpa using hwI, mem_univ _⟩
  have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (cornerForm 1 f)
      (Complex.equivRealProdCLM w) :=
    (hsol.contMDiffOn.contMDiffAt (inter_mem (hsol.isOpen.mem_nhds hp.1)
      (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp.2)
        (prod_mono Ioo_subset_Icc_self subset_rfl)))).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) Complex.equivRealProdCLM w :=
    Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w := hvd.comp w hed
  have hfd : ∀ a : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (cornerForm 1 f) (Complex.equivRealProdCLM w)
        (Complex.equivRealProdCLM a) := fun a => by
    rw [hF, mfderiv_comp w hvd hed, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have hchart : discChart 1 ((Complex.equivRealProdCLM w).1 +
      (Complex.equivRealProdCLM w).2 * I) = z := by
    simp [discChart, hw, stripMap_stripInv hn]
  have hI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w I =
      J z (F w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w (1 : ℂ)) := by
    have h := hsol.equation _ hp
    simp only [hchart] at h
    have h10 : Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp
    have h01 : Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hfd, hfd, h10, h01]
    set a := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (cornerForm 1 f) (Complex.equivRealProdCLM w)
      ((1 : ℝ), (0 : ℝ))
    set b := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (cornerForm 1 f) (Complex.equivRealProdCLM w)
      ((0 : ℝ), (1 : ℝ))
    change b = J z (cornerForm 1 f (Complex.equivRealProdCLM w)) a
    rw [eq_neg_of_add_eq_zero_left h, map_neg, hJ z hz, neg_neg]
  have key := HeegaardFloer.mfderiv_comp_I_eq (f := F) (g := stripInv) (w := z) (hJ z hz _) hd
    ((differentiableOn_stripInv.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt) hI
  rw [hev.mfderiv_eq, hev.eq_of_nhds]
  exact key

/-- Inside the disc the map solves the equation of a triangle. -/
theorem mfderiv_I_eq_of_cornerForm
    (hJ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      J z x (J z x v) = -v)
    (hup : IsStripSolution T₀ T₁ (fun p => J (discChart 1 (p.1 + p.2 * I))) upperDomain
      (cornerForm 1 f)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I = J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)) :=
  mfderiv_I_eq_of_isStripSolution hJ hup hz (Or.inl (re_stripInv_pos (mem_ball_zero_iff.1 hz)))

end FloerAnalysis
