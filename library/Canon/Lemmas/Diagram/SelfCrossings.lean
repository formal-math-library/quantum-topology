/-
Double points of a single component of a plane diagram, and the crossing of the curl.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.WitnessBigon
import Canon.Lemmas.Knot.Curl

/-!
# Double points of one component

The points at which a component of a plane diagram meets itself are crossings of the diagram; for
a diagram with one component they are all the crossings, and for a component that is an injective
curve there are none.  The file also computes the only crossing of the diagram of the curl
`t ↦ (cos t, sin 2t, sin t)`: it is positive.  Everything is stated with the notions of
`Canon.Diagram.Plane` alone.
-/

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The double points of a single component lie among the crossings of the diagram. -/
theorem setOf_self_double_subset (D : PlaneDiagram n) (i : Fin n) :
    {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t} ⊆ D.crossings :=
  fun _ ⟨s, t, h1, h2, hne⟩ => ⟨i, i, s, t, h1, h2, hne⟩

/-- The double points of a single component are finite in number. -/
theorem finite_setOf_self_double (D : PlaneDiagram n) (i : Fin n) :
    {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t}.Finite :=
  D.finite_crossings.subset (D.setOf_self_double_subset i)

/-- For a diagram with one component every crossing is a double point of that component. -/
theorem setOf_self_double_eq_crossings (D : PlaneDiagram 1) :
    {p | ∃ s t, D 0 s = p ∧ D 0 t = p ∧ ¬ SameParam (0 : Fin 1) 0 s t} = D.crossings := by
  refine Set.Subset.antisymm (D.setOf_self_double_subset 0) ?_
  rintro p ⟨i, j, s, t, h1, h2, hne⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨s, t, h1, h2, hne⟩

/-- A component that is an injective curve has no double point. -/
theorem setOf_self_double_eq_empty (D : PlaneDiagram n) (i : Fin n)
    (h : ∀ s t, D i s = D i t → SameParam i i s t) :
    {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro p ⟨s, t, h1, h2, hne⟩
  exact hne (h s t (h1.trans h2.symm))

/-- The components of the two-component witness diagram with a finger are injective curves. -/
theorem sameParam_of_bigonDiagram_eq (e o₁ o₂ : Bool) (i : Fin 2) (s t : ℝ)
    (h : Witness.bigonDiagram e o₁ o₂ i s = Witness.bigonDiagram e o₁ o₂ i t) :
    SameParam i i s t :=
  Witness.sameParam_iff_sin_cos.2 ⟨rfl, (Witness.bigonDiagram_eq_self_iff e o₁ o₂ i s t).1 h⟩

end PlaneDiagram

end Diagram

namespace Knot

open Diagram

/-- The diagram of the curl passes through the origin at the parameter `π / 2`. -/
theorem curlDiagram_pi_div_two : curlDiagram 0 (Real.pi / 2) = 0 := by
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  show vertProj (curl 0 (Real.pi / 2)) = 0
  rw [vertProj_curl, hpi, Real.cos_pi_div_two, Real.sin_pi]
  ext k
  fin_cases k <;> simp

/-- The diagram of the curl passes through the origin at the parameter `-π / 2`. -/
theorem curlDiagram_neg_pi_div_two : curlDiagram 0 (-(Real.pi / 2)) = 0 := by
  have hpi : 2 * (-(Real.pi / 2)) = -Real.pi := by ring
  show vertProj (curl 0 (-(Real.pi / 2))) = 0
  rw [vertProj_curl, hpi, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi]
  ext k
  fin_cases k <;> simp

/-- The parameters `π / 2` and `-π / 2` are different points of the circle. -/
theorem not_sameParam_pi_div_two (i j : Fin 1) :
    ¬ SameParam i j (Real.pi / 2) (-(Real.pi / 2)) := by
  rintro ⟨_, k, hk⟩
  have hpos := Real.pi_pos
  have h' : Real.pi * 1 = Real.pi * (2 * k) := by linarith
  have h2 : (1 : ℝ) = 2 * k := mul_left_cancel₀ hpos.ne' h'
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

/-- The velocity of the diagram of the curl at `t` is `(-sin t, 2 cos 2t)`. -/
theorem deriv_curlDiagram (i : Fin 1) (t : ℝ) :
    deriv (curlDiagram i) t = !₂[-Real.sin t, 2 * Real.cos (2 * t)] := by
  have hdiff : DifferentiableAt ℝ (curl i) t := (curl.contDiff i).differentiable (by simp) t
  have h := deriv_vertProj_comp hdiff
  rw [vertProj_deriv_curl] at h
  exact h

/-- The branch of the diagram of the curl through the parameter `π / 2` is the overcrossing. -/
theorem curlDiagram_isOver_pi_div_two : curlDiagram.IsOver 0 (Real.pi / 2) := by
  refine ⟨0, -(Real.pi / 2), curlDiagram_pi_div_two.trans curlDiagram_neg_pi_div_two.symm,
    not_sameParam_pi_div_two 0 0, ?_⟩
  simp [curl_apply, curlCurve]

/-- The branch of the diagram of the curl through the parameter `-π / 2` is the
undercrossing. -/
theorem curlDiagram_not_isOver_neg_pi_div_two : ¬ curlDiagram.IsOver 0 (-(Real.pi / 2)) :=
  (curlDiagram.isOver_xor (curlDiagram_pi_div_two.trans curlDiagram_neg_pi_div_two.symm)
    (not_sameParam_pi_div_two 0 0)).1 curlDiagram_isOver_pi_div_two

/-- The crossing of the diagram of the curl is positive. -/
theorem localWrithe_curlDiagram : curlDiagram.localWrithe 0 = 1 := by
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  have hpi' : 2 * (-(Real.pi / 2)) = -Real.pi := by ring
  have hw : curlDiagram.localWrithe (curlDiagram 0 (Real.pi / 2)) = 1 := by
    refine curlDiagram.localWrithe_eq_one
      (curlDiagram_pi_div_two.trans curlDiagram_neg_pi_div_two.symm)
      curlDiagram_isOver_pi_div_two curlDiagram_not_isOver_neg_pi_div_two ?_
    rw [deriv_curlDiagram, deriv_curlDiagram, hpi, hpi']
    simp [planeDet]
  rwa [curlDiagram_pi_div_two] at hw

/-- The diagram of the curl has writhe `1`. -/
theorem writhe_curlDiagram : curlDiagram.writhe = 1 := by
  rw [PlaneDiagram.writhe, crossings_curlDiagram, finsum_mem_singleton, localWrithe_curlDiagram]

end Knot
