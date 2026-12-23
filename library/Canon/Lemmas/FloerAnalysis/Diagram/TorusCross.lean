/-
Crossed coordinate circles and families of graphs on the torus of two angles.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Crossed circles and moving graphs on the torus of two angles

A meridian and a longitude leave one region, so with a basepoint in it they form an admissible
diagram.  The graphs `x = g y` of smooth functions are smoothly embedded circles, and they move
smoothly with their functions.

## Main results

* `FloerAnalysis.TorusCross.isAdmissibleDiagram_cross`: the crossed diagram is admissible.
* `FloerAnalysis.TorusCross.contMDiff_graph_family`: graphs move smoothly with their functions.
-/

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer

namespace FloerAnalysis.TorusCross

open TorusCircles

/-- A meridian and a longitude with a basepoint off them form an admissible diagram. -/
theorem isAdmissibleDiagram_cross {a b : Circle} {w : AngleTorus} (h1 : w.1 ≠ a) (h2 : w.2 ≠ b)
    {s : Set AngleTorus} (hs : w ∈ s) :
    Manifold3.IsAdmissibleDiagram (univ : Set AngleTorus) (meridianCurve b) (longitudeCurve a)
      s := by
  have heq : (univ : Set AngleTorus) \
      (Manifold3.circleSet (meridianCurve b) ∪ Manifold3.circleSet (longitudeCurve a)) =
      (({a}ᶜ : Set Circle) ×ˢ ({b}ᶜ : Set Circle)) := by
    ext q
    exact ⟨fun h => ⟨fun e => h.2 (Or.inr (mem_longitude.2 e)),
      fun e => h.2 (Or.inl (mem_meridian.2 e))⟩,
      fun h => ⟨trivial, fun e => e.elim (fun e => h.2 (mem_meridian.1 e))
        fun e => h.1 (mem_longitude.1 e)⟩⟩
  have hconn : IsPreconnected ((univ : Set AngleTorus) \
      (Manifold3.circleSet (meridianCurve b) ∪ Manifold3.circleSet (longitudeCurve a))) := by
    rw [heq]
    exact (isPreconnected_circle_compl a).prod (isPreconnected_circle_compl b)
  refine Manifold3.isAdmissibleDiagram_of_forall_not_disjoint fun y hy =>
    not_disjoint_iff.2 ⟨w, ?_, hs⟩
  rw [hconn.connectedComponentIn hy, heq]
  exact ⟨h1, h2⟩

/-- The projection of the plane onto the torus is smooth. -/
theorem contMDiff_proj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ AngleTorus.proj := by
  intro z₀
  rw [contMDiffAt_iff]
  refine ⟨AngleTorus.continuous_proj.continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (AngleTorus.proj z₀) z₀
    (mem_chart_source ℂ _)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, id]
  exact ((contDiffAt_id.add (contDiffAt_const (c := c))).congr_of_eventuallyEq
    hc).contDiffWithinAt

/-- The graph `x = g y` of a function of the second coordinate, as a closed curve. -/
noncomputable def graph (g : ℂ → ℝ) (_ : Fin 1) (u : Circle) : AngleTorus :=
  AngleTorus.mk (Circle.exp (g u)) u

/-- The graph of a smooth function is a smoothly embedded circle. -/
theorem isSmoothEmbedding_graph {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graph g i) := by
  set φ : ℝ → ℂ := fun θ => (g (Complex.exp (θ * Complex.I)) : ℂ) + (θ : ℂ) * Complex.I with hφ
  have hφd : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff.comp (hg.comp
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))).add
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have heq : ∀ θ : ℝ, graph g i (Circle.exp θ) = AngleTorus.proj (φ θ) := fun θ => by
    simp only [hφ, AngleTorus.proj_ofReal_add, graph, Circle.coe_exp]
  have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  refine SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun _ _ h => congrArg Prod.snd h) (AngleTorus.contMDiff_of_eq_proj heq hφd) fun s => ?_
  show velocity (graph g i) s ≠ 0
  set a := (s : ℂ).arg
  have hd : HasDerivAt (fun θ : ℝ => φ (a + θ)) (deriv φ a) 0 := by
    have := ((hφd.differentiable (by simp)) a).hasDerivAt
    simpa using HasDerivAt.comp_const_add (f := φ) a (0 : ℝ) (by simpa using this)
  have hv : velocity (graph g i) s = deriv φ a :=
    AngleTorus.deriv_chartAt_of_eq_proj (φ := fun θ => φ (a + θ))
      (fun θ => by rw [← heq, Circle.exp_add, Circle.exp_arg]) hd
  rw [hv]
  intro h0
  have him : HasDerivAt (fun θ : ℝ => (φ θ).im) (deriv φ a).im a :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt a ((hφd.differentiable (by simp)) a).hasDerivAt
  have h1 : (fun θ : ℝ => (φ θ).im) = fun θ => θ := funext fun θ => by simp [hφ]
  rw [h1, h0, Complex.zero_im] at him
  exact zero_ne_one (him.unique (hasDerivAt_id a))

/-- The graphs `x = g (t, y)` form a smooth family of circles when `g` is smooth. -/
theorem contMDiff_graph_family {g : ℝ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Circle => graph (fun q => g (p.1, q)) i p.2 := by
  intro p₀
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  set v₀ := p₀.2 with hv₀
  have heq : (fun p : ℝ × Circle => graph (fun q => g (p.1, q)) i p.2) =
      fun p : ℝ × Circle => AngleTorus.proj ((g (p.1, (p.2 : ℂ)) : ℂ) +
        (((Complex.log ((p.2 : ℂ) / (v₀ : ℂ))).im + (v₀ : ℂ).arg : ℝ) : ℂ) * Complex.I) := by
    funext p
    rw [AngleTorus.proj_ofReal_add, Complex.log_im, Circle.exp_add, Circle.exp_arg,
      ← Circle.coe_div, Circle.exp_arg, div_mul_cancel]
    rfl
  rw [heq]
  refine (contMDiff_proj _).comp p₀ ?_
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × Circle => (p.2 : ℂ)) p₀ :=
    ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_snd).contMDiffAt
  have hd : ContDiffAt ℝ ∞ (fun q : ℂ => Complex.log (q / (v₀ : ℂ))) (v₀ : ℂ) := by
    refine ((Complex.contDiffAt_log ?_).restrict_scalars ℝ).comp _
      (contDiffAt_id.div_const (v₀ : ℂ))
    simp only [div_self (Circle.coe_ne_zero v₀)]
    exact Complex.one_mem_slitPlane
  have himd : ContDiffAt ℝ ∞ (fun q : ℂ => (Complex.log (q / (v₀ : ℂ))).im) (v₀ : ℂ) :=
    Complex.imCLM.contDiff.contDiffAt.comp _ hd
  have hre : ContDiffAt ℝ ∞
      (fun q : ℂ => (Complex.log (q / (v₀ : ℂ))).im + (v₀ : ℂ).arg) (v₀ : ℂ) :=
    himd.add contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ =>
      (((Complex.log (q / (v₀ : ℂ))).im + (v₀ : ℂ).arg : ℝ) : ℂ) * Complex.I) (v₀ : ℂ) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hre).mul contDiffAt_const
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × Circle => (g (p.1, (p.2 : ℂ)) : ℂ)) p₀ :=
    (Complex.ofRealCLM.contDiff.comp hg).contMDiff.contMDiffAt.comp p₀
      (contMDiffAt_fst.prodMk_space h1)
  have h4 := (h2.contMDiffAt).comp p₀ h1
  exact h3.add h4

end FloerAnalysis.TorusCross
