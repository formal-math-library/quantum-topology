/-
Smooth bijections of the plane that move the points along vertical or horizontal lines.
-/
import Canon.Lemmas.Analysis.PlanePartials
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth bijections of the plane along lines

A smooth bijection of a finite-dimensional space with injective derivative at every point is a
homeomorphism with smooth inverse.  For a map of the plane `ℝ × ℝ` that moves every point along
its vertical line, or along its horizontal line, both conditions are read off the restrictions
to the lines.

## Main results

* `LineGerm.exists_homeomorph_of_bijective`: a smooth bijection with injective derivatives is a
  homeomorphism with smooth inverse.
* `LineGerm.bijective_of_deriv_pos`: a differentiable function on the line with positive
  derivative and bounded displacement is bijective.
* `LineGerm.bijective_vertical`, `LineGerm.injective_fderiv_vertical`,
  `LineGerm.bijective_horizontal`, `LineGerm.injective_fderiv_horizontal`: maps of the plane along
  vertical and horizontal lines.
-/

open scoped ContDiff Topology
open Set

namespace LineGerm

/-- A smooth bijection of a finite-dimensional space whose derivative is injective at every
point is a homeomorphism with smooth inverse. -/
theorem exists_homeomorph_of_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : E → E} (hK : ContDiff ℝ ∞ K) (hbij : Function.Bijective K)
    (hinj : ∀ p, Function.Injective (fderiv ℝ K p)) :
    ∃ e : E ≃ₜ E, ⇑e = K ∧ ContDiff ℝ ∞ e.symm := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A : E → E ≃L[ℝ] E := fun p =>
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ K p : E →ₗ[ℝ] E) (hinj p)).toContinuousLinearEquiv
  have hA : ∀ p, (A p : E →L[ℝ] E) = fderiv ℝ K p := by
    intro p
    ext v
    simp [A]
  have hd : ∀ p, HasFDerivAt K (A p : E →L[ℝ] E) p := fun p => by
    rw [hA]
    exact ((hK.differentiable (by simp)) p).hasFDerivAt
  have hs : ∀ p, HasStrictFDerivAt K (A p : E →L[ℝ] E) p := fun p =>
    hK.contDiffAt.hasStrictFDerivAt' (hd p) (by simp)
  let e : E ≃ₜ E := (Equiv.ofBijective K hbij).toHomeomorphOfContinuousOpen hK.continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv hs)
  exact ⟨e, rfl, e.contDiff_symm hd hK⟩

/-- A differentiable function on the line with positive derivative that stays within a bounded
distance of the identity is bijective. -/
theorem bijective_of_deriv_pos {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hd : ∀ t, 0 < deriv f t)
    {C : ℝ} (hC : ∀ t, |f t - t| ≤ C) : Function.Bijective f := by
  refine ⟨(strictMono_of_deriv_pos hd).injective, hf.continuous.surjective ?_ ?_⟩
  · refine Filter.tendsto_atTop_mono (fun t => ?_)
      (Filter.tendsto_atTop_add_const_right _ (-C) Filter.tendsto_id)
    have := abs_le.1 (hC t)
    simp only [id]
    linarith
  · refine Filter.tendsto_atBot_mono (fun t => ?_)
      (Filter.tendsto_atBot_add_const_right _ C Filter.tendsto_id)
    have := abs_le.1 (hC t)
    simp only [id]
    linarith

/-- A map of the plane that moves every point along its vertical line is bijective when its
restriction to every vertical line is. -/
theorem bijective_vertical {v : ℝ × ℝ → ℝ} (h : ∀ s, Function.Bijective fun t => v (s, t)) :
    Function.Bijective fun p : ℝ × ℝ => (p.1, v p) := by
  constructor
  · rintro ⟨s, t⟩ ⟨s', t'⟩ hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, h2⟩ := hp
    exact Prod.ext rfl ((h s).1 h2)
  · rintro ⟨s, y⟩
    obtain ⟨t, ht⟩ := (h s).2 y
    exact ⟨(s, t), Prod.ext rfl ht⟩

/-- A map of the plane that moves every point along its horizontal line is bijective when its
restriction to every horizontal line is. -/
theorem bijective_horizontal {u : ℝ × ℝ → ℝ} (h : ∀ t, Function.Bijective fun s => u (s, t)) :
    Function.Bijective fun p : ℝ × ℝ => (u p, p.2) := by
  constructor
  · rintro ⟨s, t⟩ ⟨s', t'⟩ hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨h1, rfl⟩ := hp
    exact Prod.ext ((h t).1 h1) rfl
  · rintro ⟨x, t⟩
    obtain ⟨s, hs⟩ := (h t).2 x
    exact ⟨(s, t), Prod.ext hs rfl⟩

/-- The derivative of a map of the plane along vertical lines is injective at a point where the
derivative of its restriction to the vertical line does not vanish. -/
theorem injective_fderiv_vertical {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v) {p : ℝ × ℝ} {B : ℝ}
    (hB : HasDerivAt (fun t => v (p.1, t)) B p.2) (hB0 : B ≠ 0) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => (p.1, v p)) p) := by
  obtain ⟨s, t⟩ := p
  have hA : HasDerivAt (fun s' => v (s', t)) (deriv (fun s' => v (s', t)) s) s :=
    ((hv (s, t)).comp s ((differentiableAt_id).prodMk (differentiableAt_const t))).hasDerivAt
  refine injective_fderiv_of_partials (h := fun p : ℝ × ℝ => (p.1, v p))
    (A := (1, deriv (fun s' => v (s', t)) s)) (B := (0, B))
    ((differentiableAt_fst).prodMk (hv (s, t))) ((hasDerivAt_id' s).prodMk hA)
    ((hasDerivAt_const t s).prodMk hB) ?_
  simpa using hB0

/-- The derivative of a map of the plane along horizontal lines is injective at a point where
the derivative of its restriction to the horizontal line does not vanish. -/
theorem injective_fderiv_horizontal {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) {p : ℝ × ℝ}
    {A : ℝ} (hA : HasDerivAt (fun s => u (s, p.2)) A p.1) (hA0 : A ≠ 0) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => (u p, p.2)) p) := by
  obtain ⟨s, t⟩ := p
  have hB : HasDerivAt (fun t' => u (s, t')) (deriv (fun t' => u (s, t')) t) t :=
    ((hu (s, t)).comp t ((differentiableAt_const s).prodMk (differentiableAt_id))).hasDerivAt
  refine injective_fderiv_of_partials (h := fun p : ℝ × ℝ => (u p, p.2))
    (A := (A, 0)) (B := (deriv (fun t' => u (s, t')) t, 1))
    ((hu (s, t)).prodMk differentiableAt_snd) (hA.prodMk (hasDerivAt_const s t))
    (hB.prodMk (hasDerivAt_id' t)) ?_
  simpa using hA0

end LineGerm
