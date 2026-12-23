/-
Relabelling and reversal of marked diagrams on a surface.
-/
import Canon.Diagram.Marked
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Relabelling and reversal of marked diagrams

The components of a marked diagram are numbered and directed by its parametrisation.  This file
provides the two operations which change these choices and nothing else: relabelling of the
components along a bijection, and reversal of the directions of some components.  The vertices
and their marked corners stay the same; along a reversed component the half-branch ahead of a
vertex becomes the half-branch behind it, so the recorded marks are negated there.

## Main definitions

* `Diagram.MarkedDiagram.reindex`: relabelling of the components.
* `Diagram.MarkedDiagram.reorient`: reversal of the directions of some components.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {m n : ℕ}

/-- The marked diagram `D` with its components relabelled along a bijection `e`: the `i`-th
component of `D.reindex e` is the `e i`-th component of `D`, with the same marked corners.

See more: standard textbooks -/
def reindex (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n) : MarkedDiagram J F m where
  toFun i := D (e i)
  isManifold := D.isManifold
  t2Space := D.t2Space
  finrank_eq_two' := D.finrank_eq_two'
  contMDiff' i := D.contMDiff (e i)
  periodic' i := D.periodic (e i)
  interior' i := D.interior' (e i)
  mfderiv_ne_zero' i := D.mfderiv_ne_zero' (e i)
  transversal' i j s t h hne := D.transversal h fun h' => hne ⟨e.injective h'.1, h'.2⟩
  no_triple' i j k s t u h h' := by
    rcases D.no_triple h h' with h1 | h1 | h1
    · exact Or.inl ⟨e.injective h1.1, h1.2⟩
    · exact Or.inr (Or.inl ⟨e.injective h1.1, h1.2⟩)
    · exact Or.inr (Or.inr ⟨e.injective h1.1, h1.2⟩)
  IsAhead i := D.IsAhead (e i)
  isAhead_periodic' i := D.isAhead_periodic (e i)
  isAhead_crossing' i s h := by
    obtain ⟨j, t, h1, h2⟩ := D.isAhead_crossing h
    refine ⟨e.symm j, t, by simpa using h1, fun h3 => h2 ⟨?_, h3.2⟩⟩
    rw [h3.1, Equiv.apply_symm_apply]

/-- The differential of a curve run through backwards is the opposite of its differential. -/
theorem mfderiv_comp_neg {f : ℝ → F} (hf : MDifferentiable 𝓘(ℝ, ℝ) J f) (t : ℝ) (v : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) J (fun t => f (-t)) t v : E) = -(mfderiv 𝓘(ℝ, ℝ) J f (-t) v : E) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) t :=
    (differentiable_neg t).mdifferentiableAt
  have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := J) t (hf (-t)) h1
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) t = -ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_id t).neg.fderiv
  have h4 : (fun t => f (-t)) = f ∘ fun t : ℝ => -t := rfl
  rw [h4, h2, h3]
  exact map_neg (mfderiv 𝓘(ℝ, ℝ) J f (-t)) v

/-- The differential of a curve composed with `PlaneDiagram.flipParam b`. -/
theorem mfderiv_comp_flipParam {f : ℝ → F} (hf : MDifferentiable 𝓘(ℝ, ℝ) J f) (b : Bool)
    (t : ℝ) (v : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) J (fun t => f (PlaneDiagram.flipParam b t)) t v : E) =
      (bif b then (-1 : ℝ) else 1) • (mfderiv 𝓘(ℝ, ℝ) J f (PlaneDiagram.flipParam b t) v : E) := by
  cases b
  · exact (one_smul ℝ (mfderiv 𝓘(ℝ, ℝ) J f t v : E)).symm
  · exact (mfderiv_comp_neg hf t v).trans (neg_one_smul ℝ (mfderiv 𝓘(ℝ, ℝ) J f (-t) v : E)).symm

/-- The marked diagram `D` with the direction of the `i`-th component reversed for every `i` with
`ε i = true`: such a component is run through by `t ↦ D i (-t)`.  The marked corners are the same
corners of the same vertices: along a reversed component the half-branch ahead of a vertex is the
half-branch that was behind it, so there the marking is negated at the parameters of vertices.

See more: standard textbooks -/
def reorient (D : MarkedDiagram J F n) (ε : Fin n → Bool) : MarkedDiagram J F n where
  toFun i t := D i (PlaneDiagram.flipParam (ε i) t)
  isManifold := D.isManifold
  t2Space := D.t2Space
  finrank_eq_two' := D.finrank_eq_two'
  contMDiff' i := by
    refine (D.contMDiff i).comp ?_
    cases ε i
    · exact contMDiff_id
    · exact contDiff_neg.contMDiff
  periodic' i t := by
    cases h : ε i
    · simpa [PlaneDiagram.flipParam] using D.periodic i t
    · simp only [PlaneDiagram.flipParam, cond_true]
      rw [neg_add, ← sub_eq_add_neg]
      exact (D.periodic i).sub_eq (-t)
  interior' i t := D.interior' i _
  mfderiv_ne_zero' i t := by
    intro h0
    refine D.mfderiv_ne_zero' i (PlaneDiagram.flipParam (ε i) t) (ContinuousLinearMap.ext fun v => ?_)
    have h := mfderiv_comp_flipParam (fun x => (D.contMDiff i x).mdifferentiableAt (by simp))
      (ε i) t v
    rw [h0] at h
    have h2 : (bif ε i then (-1 : ℝ) else 1) ≠ 0 := by cases ε i <;> simp
    exact ((smul_eq_zero.1 h.symm).resolve_left h2)
  transversal' i j s t h hne := by
    have h1 := D.transversal h fun h' => hne ((PlaneDiagram.sameParam_flipParam ε).1 h')
    rw [mfderiv_comp_flipParam (fun x => (D.contMDiff i x).mdifferentiableAt (by simp)),
      mfderiv_comp_flipParam (fun x => (D.contMDiff j x).mdifferentiableAt (by simp))]
    have key : ∀ (x y : E) (a b c d : ℝ), a • c • x + b • d • y = 0 →
        (a * c) • x + (b * d) • y = 0 := fun x y a b c d h => by
      rw [mul_smul, mul_smul]
      exact h
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h2 := LinearIndependent.pair_iff.1 h1 (a * (bif ε i then (-1 : ℝ) else 1))
      (b * (bif ε j then (-1 : ℝ) else 1)) (key _ _ _ _ _ _ hab)
    have hi : (bif ε i then (-1 : ℝ) else 1) ≠ 0 := by cases ε i <;> simp
    have hj : (bif ε j then (-1 : ℝ) else 1) ≠ 0 := by cases ε j <;> simp
    exact ⟨(mul_eq_zero.1 h2.1).resolve_right hi, (mul_eq_zero.1 h2.2).resolve_right hj⟩
  no_triple' i j k s t u h h' := by
    rcases D.no_triple h h' with h1 | h1 | h1
    · exact Or.inl ((PlaneDiagram.sameParam_flipParam ε).1 h1)
    · exact Or.inr (Or.inl ((PlaneDiagram.sameParam_flipParam ε).1 h1))
    · exact Or.inr (Or.inr ((PlaneDiagram.sameParam_flipParam ε).1 h1))
  IsAhead i t :=
    (∃ j u, D i (PlaneDiagram.flipParam (ε i) t) = D j u ∧
        ¬ SameParam i j (PlaneDiagram.flipParam (ε i) t) u) ∧
      (D.IsAhead i (PlaneDiagram.flipParam (ε i) t) ↔ ε i = false)
  isAhead_periodic' i t := by
    have key : ∀ P : ℝ → Prop, (∀ x, P (x + 2 * Real.pi) ↔ P x) →
        (P (PlaneDiagram.flipParam (ε i) (t + 2 * Real.pi)) ↔
          P (PlaneDiagram.flipParam (ε i) t)) := by
      intro P hP
      cases ε i
      · simpa [PlaneDiagram.flipParam] using hP t
      · simp only [PlaneDiagram.flipParam, cond_true]
        have := hP (-(t + 2 * Real.pi))
        rw [neg_add, neg_add_cancel_right] at this
        rw [neg_add]
        exact this.symm
    refine key (fun x => (∃ j u, D i x = D j u ∧ ¬ SameParam i j x u) ∧
      (D.IsAhead i x ↔ ε i = false)) fun x => ?_
    rw [D.periodic i x, D.isAhead_periodic]
    refine and_congr_left fun _ => exists_congr fun j => exists_congr fun u =>
      and_congr_right fun _ => not_congr (and_congr_right fun _ => ⟨?_, ?_⟩)
    · rintro ⟨k, hk⟩
      exact ⟨k - 1, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by push_cast; linarith⟩
  isAhead_crossing' i s h := by
    obtain ⟨⟨j, t, h1, h2⟩, -⟩ := h
    have hj : PlaneDiagram.flipParam (ε j) (PlaneDiagram.flipParam (ε j) t) = t := by
      cases ε j <;> simp [PlaneDiagram.flipParam]
    refine ⟨j, PlaneDiagram.flipParam (ε j) t, ?_, fun h3 => h2 ?_⟩
    · rw [hj]
      exact h1
    · have h4 := (PlaneDiagram.sameParam_flipParam ε).2 h3
      rwa [hj] at h4

end MarkedDiagram

end Diagram
