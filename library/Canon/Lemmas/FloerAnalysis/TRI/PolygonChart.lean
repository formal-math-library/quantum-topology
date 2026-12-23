/-
Holomorphic polygons in a chart of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Lemmas.HeegaardFloer.CauchyRiemann

/-!
# A polygon in a chart

A polygon is a map of the closed disc, smooth off a set of vertices and holomorphic inside.  Read
through a holomorphic map of a part of the closed strip into the disc without the vertices it
solves the equation of the strip.

## Main results

* `FloerAnalysis.mfderiv_comp_chart_equation`: the equation, from smoothness inside alone.
* `FloerAnalysis.isStripSolution_comp_chart`: the solution.
-/

open Complex Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **The equation in a chart.**  A map that is smooth inside the disc and holomorphic there
satisfies the equation of the strip at a point that a holomorphic chart carries inside. -/
theorem mfderiv_comp_chart_equation
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J z x (J z x v) = -v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I =
      J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)))
    {κ : ℂ → ℂ} {p : ℝ × ℝ} (hz : κ (p.1 + p.2 * I) ∈ ball 0 1)
    (hκd : DifferentiableAt ℂ κ (p.1 + p.2 * I)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun q : ℝ × ℝ => f (κ (q.1 + q.2 * I))) p (1, 0) +
      J (κ (p.1 + p.2 * I)) (f (κ (p.1 + p.2 * I)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun q : ℝ × ℝ => f (κ (q.1 + q.2 * I))) p (0, 1)) = 0 := by
  set w : ℂ := p.1 + p.2 * I with hw
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (κ w) :=
    (hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  set g : ℂ → X := f ∘ κ with hg
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g w :=
    hd.comp w (hκd.restrictScalars ℝ).mdifferentiableAt
  have hL := HeegaardFloer.mfderiv_comp_I_eq (hJ _ hz _) hd hκd.hasDerivAt (heq _ hz)
  have hform : (fun q : ℝ × ℝ => f (κ (q.1 + q.2 * I))) =
      g ∘ Complex.equivRealProdCLM.symm := by
    funext q
    simp [hg, Complex.equivRealProdCLM_symm_apply]
  have hwp : Complex.equivRealProdCLM.symm p = w := by
    simp [hw, Complex.equivRealProdCLM_symm_apply]
  have hed : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) Complex.equivRealProdCLM.symm p :=
    Complex.equivRealProdCLM.symm.differentiableAt.mdifferentiableAt
  have hfd : ∀ a : ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun q : ℝ × ℝ => f (κ (q.1 + q.2 * I))) p a =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g w (Complex.equivRealProdCLM.symm a) := by
    intro a
    rw [hform, mfderiv_comp p (hwp.symm ▸ hgd) hed, mfderiv_eq_fderiv,
      ContinuousLinearEquiv.fderiv, hwp]
    rfl
  have h10 : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = (1 : ℂ) := by
    simp [Complex.equivRealProdCLM_symm_apply]
  have h01 : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I := by
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [hfd, hfd, h10, h01, hL]
  have hJ2 := hJ _ hz (g w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g w (1 : ℂ))
  exact (congrArg₂ (fun a b : E => a + b) rfl hJ2).trans (add_neg_cancel _)

/-- A map that is smooth on the closed disc off `V` and holomorphic inside solves the equation of
the strip in a chart `κ` of an open set of the plane that is smooth up to the edges, holomorphic
inside, and carries the closed strip off `V` and the open strip into the open disc. -/
theorem isStripSolution_comp_chart {V : Set ℂ} (hV : Disjoint (ball (0 : ℂ) 1) V)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J z x (J z x v) = -v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (closedBall 0 1 \ V))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I =
      J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)))
    {κ : ℂ → ℂ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hκ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => κ (p.1 + p.2 * I)) (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hmem : ∀ p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, κ (p.1 + p.2 * I) ∈ closedBall 0 1 \ V)
    (hin : ∀ p ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      κ (p.1 + p.2 * I) ∈ ball 0 1 ∧ DifferentiableAt ℂ κ (p.1 + p.2 * I))
    {T₀ T₁ : Set X} (h0 : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → f (κ ((0 : ℝ) + t * I)) ∈ T₀)
    (h1 : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D → f (κ ((1 : ℝ) + t * I)) ∈ T₁) :
    IsStripSolution T₀ T₁ (fun p => J (κ (p.1 + p.2 * I))) D fun p => f (κ (p.1 + p.2 * I)) := by
  refine ⟨hD, hsm.comp (contMDiffOn_iff_contDiffOn.2 hκ) hmem, fun p hp => ?_, h0, h1⟩
  exact mfderiv_comp_chart_equation hJ
    (hsm.mono fun y hy => ⟨ball_subset_closedBall hy, disjoint_left.1 hV hy⟩) heq (hin p hp).1
    (hin p hp).2

end FloerAnalysis
