/-
Smooth simple closed curves are the smoothly embedded circles in the interior of a surface.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Surface.CircleImmersion
import Canon.Lemmas.Surface.SmoothCurveTopology
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Smooth simple closed curves as embedded circles

Charles and Marché, in their paper on multicurves (page 10), speak of an embedded circle.  The
definition `Surface.IsSmoothSimpleClosedCurve` uses a periodic curve with non-vanishing velocity
instead.  This file shows that its subsets are exactly the images of the smooth embeddings of the
circle, in the sense of Mathlib, into the interior of the surface.

Mathlib asks an immersion to be linear in suitable charts.  For a map into a manifold with
boundary which takes a point to an interior point this follows from the case without boundary,
after a translation which moves the image of the point off the origin of the model.

## Main statements

* `Checks.isImmersionAtOfComplement_of_isInteriorPoint`: the immersion criterion at a point that
  is mapped to an interior point.
* `Checks.isSmoothSimpleClosedCurve_iff_isSmoothEmbedding`: smooth simple closed curves are the
  smoothly embedded circles.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Module Manifold

noncomputable section

namespace Checks

section Criterion

variable {E E'' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E'' H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- **Immersion criterion at an interior point.**  A `C^n` map from a manifold without boundary,
of positive dimension, into a manifold with boundary which takes `x` to an interior point and has
an injective differential at `x` is an immersion at `x`. -/
theorem isImmersionAtOfComplement_of_isInteriorPoint {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [IsManifold J n N] [Nontrivial E] (hn : n ≠ 0) (hF : finrank ℝ E + finrank ℝ F = finrank ℝ E'')
    {f : M → N} {x : M} (hf : ContMDiff 𝓘(ℝ, E) J n f) (hx : J.IsInteriorPoint (f x))
    (hinj : Injective (mfderiv 𝓘(ℝ, E) J f x)) :
    IsImmersionAtOfComplement F 𝓘(ℝ, E) J n f x := by
  -- coordinates of `N` at `f x` with values in the model vector space
  let e : OpenPartialHomeomorph N E'' := (chartAt H (f x)).trans (interiorModel J)
  have hes : ContMDiffOn J 𝓘(ℝ, E'') n e e.source :=
    (contMDiffOn_interiorModel J n).comp (contMDiffOn_chart.mono fun y hy => hy.1)
      fun y hy => hy.2
  have het : ContMDiffOn 𝓘(ℝ, E'') J n e.symm e.target :=
    contMDiffOn_chart_symm.comp ((contMDiffOn_interiorModel_symm J n).mono fun z hz => hz.1)
      fun z hz => hz.2
  have hfx : f x ∈ e.source := ⟨mem_chart_source H _, hx⟩
  have hld : IsLocalDiffeomorphAt J 𝓘(ℝ, E'') n e (f x) :=
    ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, hes, het⟩, hfx, fun _ _ => rfl⟩
  have hs : f ⁻¹' e.source ∈ 𝓝 x :=
    hf.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hfx)
  have hginj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') (e ∘ f) x) := by
    rw [mfderiv_comp x (hld.mdifferentiableAt hn) (hf.mdifferentiableAt hn)]
    exact (hld.mfderivToContinuousLinearEquiv hn).injective.comp hinj
  have h := isImmersionAtOfComplement_of_injective_mfderiv hn F hF hs
    (hes.comp hf.contMDiffOn fun y hy => hy) hginj
  -- a translation which moves the image of the point into the interior of the model
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hw : h.equiv (v, 0) ≠ 0 := fun h0 => hv (congrArg Prod.fst (h.equiv.map_eq_zero_iff.1 h0))
  have : Nontrivial E'' := ⟨⟨_, _, hw⟩⟩
  obtain ⟨p, hp, hp0⟩ := (dense_compl_singleton (0 : E'')).inter_open_nonempty
    (interior (range J)) isOpen_interior J.nonempty_interior
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hw hp0
  let c : E := v - h.domChart x
  let O : Set E := {u | A (h.equiv (u, 0)) ∈ interior (range J)}
  have hO : IsOpen O := isOpen_interior.preimage
    (A.continuous.comp (h.equiv.continuous.comp (by fun_prop)))
  let T : E'' ≃ₜ E'' := (Homeomorph.addRight (h.equiv (c, 0))).trans A.toHomeomorph
  have hT : ContDiff ℝ n T := A.contDiff.comp (contDiff_id.add contDiff_const)
  have hT' : ContDiff ℝ n T.symm := (contDiff_id.add contDiff_const).comp A.symm.contDiff
  let dom : OpenPartialHomeomorph M E := h.domChart.trans
    ((Homeomorph.addRight c).toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.ofSet O hO))
  let cod : OpenPartialHomeomorph N H :=
    e.trans (h.codChart.trans (T.toOpenPartialHomeomorph.trans (interiorModel J).symm))
  have hwr : ∀ u ∈ h.domChart.target,
      h.codChart (e (f (h.domChart.symm u))) = h.equiv (u, 0) := fun u hu =>
    h.writtenInCharts (by simpa using hu)
  have hTu : ∀ u : E, T (h.equiv (u - c, 0)) = A (h.equiv (u, 0)) := fun u => by
    show A (h.equiv (u - c, 0) + h.equiv (c, 0)) = _
    rw [← map_add, Prod.mk_add_mk, sub_add_cancel, add_zero]
  have hTx : T (h.codChart (e (f x))) = p := by
    have h1 := hwr _ (h.domChart.map_source h.mem_domChart_source)
    rw [h.domChart.left_inv h.mem_domChart_source] at h1
    rw [h1, ← hA, ← hTu]
    simp [c]
  refine IsImmersionAtOfComplement.mk_of_continuousAt hf.continuous.continuousAt (h.equiv.trans A)
    dom cod ⟨h.mem_domChart_source, trivial, ?_⟩ ⟨hfx, h.mem_codChart_source, trivial, ?_⟩ ?_ ?_ ?_
  · show A (h.equiv (h.domChart x + c, 0)) ∈ interior (range J)
    simpa [c, hA] using hp
  · show T (h.codChart (e (f x))) ∈ interior (range J)
    rwa [hTx]
  · refine dom.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mono fun y hy => hy.1)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun u hu => hu.2
  · refine cod.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contMDiffOn_interiorModel_symm J n).comp (hT.contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
          (hes.mono fun y hy => hy.1) fun y hy => hy.2.1)) fun y hy => hy.2.2.2
    · exact het.comp ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        (hT'.contMDiff.comp_contMDiffOn ((contMDiffOn_interiorModel J n).mono
          fun y hy => hy.1.1.1)) fun y hy => hy.1.2) fun y hy => hy.2
  · intro u hu
    have hu' : u ∈ dom.target := by simpa using hu
    show J (J.symm (T (h.codChart (e (f (h.domChart.symm (u + -c))))))) = A (h.equiv (u, 0))
    rw [← sub_eq_add_neg, hwr (u - c) (sub_eq_add_neg u c ▸ hu'.2), hTu,
      J.right_inv (interior_subset hu'.1.1)]

end Criterion

section Level

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {U : TopologicalSpace.Opens M} (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), I⟯ U) (r : ℝ)

omit [IsManifold I ∞ M] in
/-- The level circles of a smoothly embedded open annulus are smooth. -/
theorem contMDiff_level : ContMDiff (𝓡 1) I ∞ fun z : Circle => (Ψ (z, r) : M) :=
  contMDiff_subtype_val.comp (Ψ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))

/-- The level circles of a smoothly embedded open annulus are immersed. -/
theorem injective_mfderiv_level (z : Circle) :
    Injective (mfderiv (𝓡 1) I (fun z : Circle => (Ψ (z, r) : M)) z) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hv := (contMDiff_subtype_val (n := ∞) (U := U) (I := I)).mdifferentiableAt (by simp)
    (x := Ψ (z, r))
  have hj : MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun z : Circle => (z, r)) z :=
    (contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (n := ∞) (by simp)
  have hΨ := Ψ.mdifferentiable (by simp) (z, r)
  have h1 : mfderiv (𝓡 1) I ((Subtype.val : U → M) ∘ Ψ ∘ fun z => (z, r)) z = _ :=
    mfderiv_comp z hv (hΨ.comp z hj)
  rw [mfderiv_comp z hΨ hj] at h1
  have h2 : Injective (mfderiv (𝓡 1) I ((Subtype.val : U → M) ∘ Ψ ∘ fun z => (z, r)) z) := by
    rw [h1]
    refine Injective.comp (g := mfderiv I I (Subtype.val : U → M) _) ?_
      (Injective.comp (g := mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) I Ψ _)
        (Ψ.mfderivToContinuousLinearEquiv (by simp) (z, r)).injective ?_)
    · rw [mfderiv_opens_subtype_val]
      exact injective_id
    · rw [mfderiv_prod_left]
      exact fun v w h => congrArg Prod.fst h
  exact h2

end Level

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **Smooth simple closed curves are the embedded circles.**  A subset of a surface is a smooth
simple closed curve exactly when it is the image of a smooth embedding of the circle into the
interior of the surface. -/
theorem isSmoothSimpleClosedCurve_iff_isSmoothEmbedding {C : Set S} :
    Surface.IsSmoothSimpleClosedCurve C ↔ ∃ f : Circle → S,
      IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ f ∧ (∀ z, (𝓡∂ 2).IsInteriorPoint (f z)) ∧
        range f = C := by
  have hpi : (2 * π) ≠ 0 := by positivity
  constructor
  · rintro ⟨γ, hsm, hper, himm, hinj, hint, rfl⟩
    have hsm' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ (t / (2 * π)) :=
      hsm.comp (contDiff_id.div_const (2 * π)).contMDiff
    have hper' := Surface.periodic_comp_div_two_pi hper
    set f := circleDescent fun t : ℝ => γ (t / (2 * π)) with hf
    have hfs : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ f := contMDiff_circleDescent hsm' hper'
    have hcomp : f ∘ Circle.exp = fun t : ℝ => γ (t / (2 * π)) :=
      funext (circleDescent_exp hper')
    have hfi : ∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 2) f z) := fun z => by
      have h1 := injective_mfderiv_of_comp_circleExp (e := f) (t := Complex.arg z)
        (hfs.mdifferentiableAt (by simp)) (by
          rw [hcomp]
          exact Surface.mfderiv_comp_div_two_pi_ne_zero hsm himm _)
      rwa [Circle.exp_arg] at h1
    have hfn : ∀ z, (𝓡∂ 2).IsInteriorPoint (f z) := fun z => hint _
    refine ⟨f, ⟨?_, ?_⟩, hfn, ?_⟩
    · suffices h : IsImmersionOfComplement (EuclideanSpace ℝ (Fin 1)) (𝓡 1) (𝓡∂ 2) ∞ f from
        h.isImmersion
      exact fun z => isImmersionAtOfComplement_of_isInteriorPoint (by simp) (by simp) hfs (hfn z)
        (hfi z)
    · exact (hfs.continuous.isClosedEmbedding (injective_circleDescent fun s t =>
        Surface.exists_sub_eq_of_comp_div_two_pi hinj)).isEmbedding
    · rw [range_circleDescent hper', Surface.range_comp_div_two_pi]
  · rintro ⟨f, hf, hfn, rfl⟩
    have hfs : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ f := hf.contMDiff
    have hexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (f ∘ Circle.exp) := hfs.comp contMDiff_circleExp
    refine ⟨fun t => f (Circle.exp (2 * π * t)),
      hexp.comp (contDiff_const.mul contDiff_id).contMDiff, fun t => ?_, fun t => ?_,
      fun t t' h => ?_, fun t => hfn _, ?_⟩
    · show f (Circle.exp _) = f (Circle.exp _)
      rw [mul_add, mul_one, Circle.periodic_exp]
    · exact injective_of_ne_zero_of_finrank_eq_one (V := ℝ) (W := EuclideanSpace ℝ (Fin 2))
        (finrank_self ℝ) (Surface.CircleImmersion.mfderiv_comp_mul_ne_zero hexp hpi
          (mfderiv_comp_circleExp_ne_zero (hfs.mdifferentiableAt (by simp))
            ((hf.isImmersion.isImmersionAt _).mfderiv_injective (by simp))))
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hf.isEmbedding.injective h)
      refine ⟨-m, mul_left_cancel₀ hpi ?_⟩
      push_cast
      linarith
    · refine (range_comp_subset_range (fun t : ℝ => Circle.exp (2 * π * t)) f).antisymm ?_
      rintro _ ⟨z, rfl⟩
      refine ⟨Complex.arg z / (2 * π), ?_⟩
      show f (Circle.exp (2 * π * _)) = f z
      rw [mul_div_cancel₀ _ hpi, Circle.exp_arg]

end Checks
