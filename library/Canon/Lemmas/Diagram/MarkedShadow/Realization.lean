/-
A marked diagram is a marked shadow of the cores of its framed links.
-/
import Canon.Skein.Realization
import Canon.Lemmas.Skein.MarkedReidemeister.Basic
import Canon.Lemmas.Skein.MarkedReidemeister.Framed
import Canon.Lemmas.Diagram.MarkedShadow.Vertex
import Canon.Lemmas.Skein.SameBands.Components

/-!
# The cores of a framed link of a marked diagram

Let the family of bands `b` realise the marked diagram `D` on the surface `F`, in the oriented
three-manifold `M` over `F` (`Diagram.MarkedDiagram.IsRealizationBand`), so that the union of the
bands is a framed link of `D`.  This file shows that `D` is a marked shadow
(`Diagram.MarkedDiagram.IsMarkedShadow`) of the cores `s ↦ b i (s, 0)`: the coordinates about a
vertex which the definition of a framed link of `D` provides order the two points of the cores
over the vertex as every fibre chart does.

## Main results

* `Skein.Fibred.isCoreSystem_of_isTwistedBandFamily`: the cores of a family of annuli and Möbius
  bands, run through at the speed `2π`, form a core system.
* `Diagram.MarkedDiagram.IsRealizationBand.isMarkedShadow`: a marked diagram is a marked shadow
  of the cores of the bands of any of its framed links.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The cores of a family of annuli and Möbius bands, run through at the speed `2π` so that they
have period `1`, form a core system. -/
theorem isCoreSystem_of_isTwistedBandFamily {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) : IsCoreSystem I fun i s => b i (2 * Real.pi * s, 0) := by
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      fun s : ℝ => ((2 * Real.pi * s, 0) : ℝ × ℝ) :=
    ((contDiff_const.mul contDiff_id).prodMk contDiff_const).contMDiff
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (hb.1 i).comp hline, fun i s => ?_, fun i s => ?_, fun i j s s' h => ?_,
    fun i s => hb.2.2.2.2 i _ 0 (by simp)⟩
  · have h1 := hb.apply_add_int_mul i 1 (2 * Real.pi * s) 0
    simp only [Int.cast_one, one_mul, mul_zero] at h1
    show b i (2 * Real.pi * (s + 1), 0) = b i (2 * Real.pi * s, 0)
    rw [mul_add, mul_one]
    exact h1
  · have hcomp : mfderiv 𝓘(ℝ, ℝ) I (b i ∘ fun s : ℝ => ((2 * Real.pi * s, 0) : ℝ × ℝ)) s =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (2 * Real.pi * s, 0)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((2 * Real.pi * s, 0) : ℝ × ℝ)) s) :=
      mfderiv_comp s ((hb.1 i).mdifferentiable (by simp) _) (hline.mdifferentiable (by simp) s)
    have hd : HasFDerivAt (fun s : ℝ => ((2 * Real.pi * s, 0) : ℝ × ℝ))
        (((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
      ((hasFDerivAt_id s).const_mul (2 * Real.pi)).prodMk (hasFDerivAt_const (0 : ℝ) s)
    intro (x : ℝ) (y : ℝ) hxy
    have hxy' : mfderiv 𝓘(ℝ, ℝ) I (b i ∘ fun s : ℝ => ((2 * Real.pi * s, 0) : ℝ × ℝ)) s x =
        mfderiv 𝓘(ℝ, ℝ) I (b i ∘ fun s : ℝ => ((2 * Real.pi * s, 0) : ℝ × ℝ)) s y := hxy
    rw [hcomp, mfderiv_eq_fderiv, hd.fderiv] at hxy'
    have h0 := hb.2.2.1 i (2 * Real.pi * s) 0 (by simp) hxy'
    have h1 : 2 * Real.pi * x = 2 * Real.pi * y := congrArg Prod.fst h0
    have h2 : x = y := mul_left_cancel₀ hpi h1
    exact h2
  · obtain ⟨hij, k, hk, -⟩ := hb.eq_and_exists_int_of_apply_eq (by simp) (by simp) h
    refine ⟨hij, k, mul_left_cancel₀ hpi ?_⟩
    rw [hk]
    ring

end Skein.Fibred

namespace Diagram.MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {D : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F}

/-- The velocity at `0` of a plane curve run from the parameter `s` in the direction of the marked
half-branch is the marked direction. -/
theorem deriv_chart_aheadSign (D : MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i : Fin n) (s : ℝ) :
    deriv (fun τ : ℝ => e (D i (s + D.aheadSign i s * τ))) 0 = D.markedDir e i s := by
  have h1 : deriv (fun τ : ℝ => (fun y : ℝ => e (D i (s + y))) (D.aheadSign i s * τ)) 0 =
      D.aheadSign i s • deriv (fun y : ℝ => e (D i (s + y))) (D.aheadSign i s * 0) :=
    deriv_comp_mul_left (D.aheadSign i s) (fun y : ℝ => e (D i (s + y))) 0
  have h2 : deriv (fun y : ℝ => (fun u : ℝ => e (D i u)) (s + y)) (D.aheadSign i s * 0) =
      deriv (fun u : ℝ => e (D i u)) (s + D.aheadSign i s * 0) :=
    deriv_comp_const_add (fun u : ℝ => e (D i u)) s (D.aheadSign i s * 0)
  rw [markedDir, h1, h2, mul_zero, add_zero]

/-- **A marked diagram is a marked shadow of the cores of its framed links.**  If the family of
bands `b` realises the marked diagram `D`, then `D` is a marked shadow of the cores of the bands:
in every fibre chart about a vertex, if the branch through `(i, s)` is the upper one, then the
marks make it pass over the other branch in the base chart. -/
theorem IsRealizationBand.isMarkedShadow {b : Fin n → ℝ × ℝ → M}
    (hb : IsRealizationBand D o p b) : IsMarkedShadow o p (fun i s => b i (s, 0)) D := by
  obtain ⟨-, hcore, -, hvert⟩ := hb
  refine ⟨hcore, fun e ψ hψ i j s t hst hne hsrc hlt => ?_⟩
  obtain ⟨Ψ, hΨ, hfib, hpres, hev⟩ := hvert i j s t hst hne
  have h0 := hev.self_of_nhds
  simp only [mul_zero, add_zero] at h0
  have hsrc' : p (Ψ !₂[0, 0, 0]) ∈ e.source := by
    rw [h0.2, hcore, ← hst]
    exact hsrc
  have key := hψ.planeDet_mul_chartHeight_sub_pos_of_fibred hΨ hfib hpres hsrc'
  have e1 : deriv (fun x : ℝ => e (p (Ψ !₂[x, 0, 1]))) 0 = D.markedDir e i s := by
    rw [← D.deriv_chart_aheadSign e i s]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [hev] with τ hτ
    rw [hτ.1, hcore]
  have e2 : deriv (fun y : ℝ => e (p (Ψ !₂[0, y, 0]))) 0 = D.markedDir e j t := by
    rw [← D.deriv_chart_aheadSign e j t]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [hev] with τ hτ
    rw [hτ.2, hcore]
  rw [e1, e2, h0.1, h0.2] at key
  exact (pos_iff_pos_of_mul_pos key).2 (sub_pos.2 hlt)

end Diagram.MarkedDiagram
