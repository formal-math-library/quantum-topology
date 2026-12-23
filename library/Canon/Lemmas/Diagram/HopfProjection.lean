/-
The vertical projection of the flattened Hopf link and its code.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.WitnessTools
import Canon.Lemmas.Grid.LinkExamples

/-!
# A diagram of the Hopf link

The flattened Hopf link `Grid.Diagram.hopfFlat`, isotopic to the standard Hopf link, has the
components

`s ↦ (3/2 - cos s - sin s, 3/2 + cos s - sin s, 0)` and
`t ↦ (5/2 - cos t - sin t, 5/2 + cos t - sin t, cos t)`.

Its vertical projection consists of two round circles, which meet at two points: the first circle
passes through them at the parameters `-π/6` and `7π/6`, the second at `π/6` and `5π/6`, and the
second circle is the higher one at the first point and the lower one at the second.

## Main definitions and results

* `Diagram.hopfFlatPlane`: this projection as a plane diagram with two components.
* `Diagram.Example.hopfCode`, `Diagram.Example.hopfCodeOrientation`: the code of the standard
  diagram of the Hopf link with two crossings, directed so that both crossings are negative.
* `Diagram.PD.presents_hopfCode_hopfFlatPlane`: this oriented code is the code of the plane
  diagram.
* `Diagram.PD.isDiagramOf_hopfCode_hopfLink`: hence it is a diagram of the standard Hopf link.
-/

open scoped Manifold ContDiff

open Real

noncomputable section

namespace Diagram

open Grid.Diagram

namespace HopfProjection

/-- The two circles of the projection have the centres `(3/2, 3/2)` and `(5/2, 5/2)`. -/
def centre (k : Fin 2) : ℝ := if k = 0 then 3 / 2 else 5 / 2

/-- The vertical projection of the flattened Hopf link, in coordinates. -/
theorem vertProj_hopfFlat (k : Fin 2) (s : ℝ) :
    vertProj (hopfFlat k s) = Witness.planeCurve (fun t => centre k - cos t - sin t)
      (fun t => centre k + cos t - sin t) s := by
  revert k
  rw [Fin.forall_fin_two]
  constructor
  · rw [hopfFlat_zero]
    simp [vertProj, Witness.planeCurve, centre]
  · rw [hopfFlat_one]
    simp [vertProj, Witness.planeCurve, centre]

/-- The heights of the two circles of the flattened Hopf link. -/
theorem hopfFlat_height (k : Fin 2) (s : ℝ) : hopfFlat k s 2 = if k = 0 then 0 else cos s := by
  revert k
  rw [Fin.forall_fin_two]
  constructor
  · rw [hopfFlat_zero]
    simp
  · rw [hopfFlat_one]
    simp

/-- The velocity of the vertical projection of the flattened Hopf link. -/
theorem deriv_vertProj_hopfFlat (k : Fin 2) (t : ℝ) :
    deriv (fun s => vertProj (hopfFlat k s)) t = !₂[sin t - cos t, -sin t - cos t] := by
  rw [funext (vertProj_hopfFlat k)]
  exact Witness.deriv_planeCurve
    ((((hasDerivAt_cos t).const_sub _).sub (hasDerivAt_sin t)).congr_deriv (by ring))
    (((hasDerivAt_cos t).const_add _).sub (hasDerivAt_sin t))

/-- The planar velocity of the flattened Hopf link. -/
theorem vertProj_deriv_hopfFlat (k : Fin 2) (t : ℝ) :
    vertProj (deriv (hopfFlat k) t) = !₂[sin t - cos t, -sin t - cos t] := by
  rw [← deriv_vertProj_comp ((hopfFlat.contDiff k).differentiable (by simp) t)]
  exact deriv_vertProj_hopfFlat k t

/-- **The double points of the projection**: two different points of the circles have the same
projection only if they lie on different circles, have the same cosine, and the sine is `-1/2` on
the first circle and `1/2` on the second. -/
theorem double_point {i j : Fin 2} {s t : ℝ}
    (h : vertProj (hopfFlat i s) = vertProj (hopfFlat j t)) (hne : ¬ SameParam i j s t) :
    cos s = cos t ∧ ((i = 0 ∧ j = 1 ∧ sin s = -1 / 2 ∧ sin t = 1 / 2) ∨
      (i = 1 ∧ j = 0 ∧ sin s = 1 / 2 ∧ sin t = -1 / 2)) := by
  rw [vertProj_hopfFlat, vertProj_hopfFlat, Witness.planeCurve_eq_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hc : cos s = cos t := by linarith
  have es := sin_sq_add_cos_sq s
  have et := sin_sq_add_cos_sq t
  have hm : (sin s - sin t) * (sin s + sin t) = 0 := by
    linear_combination es - et - (cos s + cos t) * hc
  refine ⟨hc, ?_⟩
  revert i j
  rw [Fin.forall_fin_two]
  constructor
  · rw [Fin.forall_fin_two]
    constructor
    · intro hne h1 h2
      exact absurd (Witness.sameParam_iff_sin_cos.2 ⟨rfl, by linarith, hc⟩) hne
    · intro _ h1 h2
      simp only [centre, if_true, one_ne_zero, if_false] at h1 h2
      have hs : sin s - sin t = -1 := by linarith
      rw [hs] at hm
      exact Or.inl ⟨rfl, rfl, by linarith, by linarith⟩
  · rw [Fin.forall_fin_two]
    constructor
    · intro _ h1 h2
      simp only [centre, if_true, one_ne_zero, if_false] at h1 h2
      have hs : sin s - sin t = 1 := by linarith
      rw [hs] at hm
      exact Or.inr ⟨rfl, rfl, by linarith, by linarith⟩
    · intro hne h1 h2
      exact absurd (Witness.sameParam_iff_sin_cos.2 ⟨rfl, by linarith, hc⟩) hne

/-- At a double point of the projection the square of the cosine is `3/4`. -/
theorem cos_sq_of_double_point {i j : Fin 2} {s t : ℝ}
    (h : vertProj (hopfFlat i s) = vertProj (hopfFlat j t)) (hne : ¬ SameParam i j s t) :
    cos s ^ 2 = 3 / 4 := by
  have es := sin_sq_add_cos_sq s
  rcases (double_point h hne).2 with ⟨-, -, hs, -⟩ | ⟨-, -, hs, -⟩ <;>
  · rw [hs] at es
    linarith

/-- The planar velocity of the flattened Hopf link vanishes nowhere. -/
theorem immersed (i : Fin 2) (t : ℝ) : vertProj (deriv (hopfFlat i) t) ≠ 0 := by
  rw [vertProj_deriv_hopfFlat]
  refine Witness.mk_ne_zero ?_
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  have e := sin_sq_add_cos_sq t
  have h1 : sin t = 0 := by linarith [hc.1, hc.2]
  have h2 : cos t = 0 := by linarith [hc.1, hc.2]
  rw [h1, h2] at e
  norm_num at e

/-- The double points of the projection are transversal. -/
theorem transversal (i j : Fin 2) (s t : ℝ)
    (h : vertProj (hopfFlat i s) = vertProj (hopfFlat j t)) (hne : ¬ SameParam i j s t) :
    LinearIndependent ℝ ![vertProj (deriv (hopfFlat i) s), vertProj (deriv (hopfFlat j) t)] := by
  rw [vertProj_deriv_hopfFlat, vertProj_deriv_hopfFlat]
  refine Witness.linearIndependent_of_planeDet_ne_zero ?_
  rw [Witness.planeDet_mk]
  have hsq := cos_sq_of_double_point h hne
  obtain ⟨hc, hd⟩ := double_point h hne
  have h0 : cos s ≠ 0 := by
    intro h0
    rw [h0] at hsq
    norm_num at hsq
  intro hdet
  rcases hd with ⟨-, -, hs, ht⟩ | ⟨-, -, hs, ht⟩
  · rw [← hc, hs, ht] at hdet
    exact h0 (by linarith)
  · rw [← hc, hs, ht] at hdet
    exact h0 (by linarith)

/-- The projection has no triple points. -/
theorem no_triple (i j k : Fin 2) (s t u : ℝ)
    (h : vertProj (hopfFlat i s) = vertProj (hopfFlat j t))
    (h' : vertProj (hopfFlat j t) = vertProj (hopfFlat k u)) :
    SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  by_cases h1 : SameParam i j s t
  · exact Or.inl h1
  by_cases h2 : SameParam j k t u
  · exact Or.inr (Or.inl h2)
  obtain ⟨hc, hd⟩ := double_point h h1
  obtain ⟨hc', hd'⟩ := double_point h' h2
  refine Or.inr (Or.inr (Witness.sameParam_iff_sin_cos.2 ?_))
  rcases hd with ⟨hi, hj, hs, ht⟩ | ⟨hi, hj, hs, ht⟩
  · rcases hd' with ⟨hj', -, -, -⟩ | ⟨-, hk, -, hu⟩
    · rw [hj] at hj'
      exact absurd hj' (by decide)
    · exact ⟨hi.trans hk.symm, hs.trans hu.symm, hc.trans hc'⟩
  · rcases hd' with ⟨-, hk, -, hu⟩ | ⟨hj', -, -, -⟩
    · exact ⟨hi.trans hk.symm, hs.trans hu.symm, hc.trans hc'⟩
    · rw [hj] at hj'
      exact absurd hj' (by decide)

end HopfProjection

open HopfProjection

/-- The vertical projection of the flattened Hopf link as a plane diagram: the two round circles
`s ↦ (3/2 - cos s - sin s, 3/2 + cos s - sin s)` and
`t ↦ (5/2 - cos t - sin t, 5/2 + cos t - sin t)`, with the higher branch passing over at each of
their two common points. -/
def hopfFlatPlane : PlaneDiagram 2 :=
  PlaneDiagram.ofLink hopfFlat immersed transversal no_triple

/-- The plane diagram `Diagram.hopfFlatPlane` is the vertical projection of the flattened Hopf
link. -/
theorem hopfFlatPlane_isProjectionOf : hopfFlatPlane.IsProjectionOf hopfFlat :=
  PlaneDiagram.isProjectionOf_ofLink hopfFlat immersed transversal no_triple

/-- The curves of `Diagram.hopfFlatPlane`, in coordinates. -/
theorem hopfFlatPlane_apply (k : Fin 2) (s : ℝ) :
    hopfFlatPlane k s = Witness.planeCurve (fun t => centre k - cos t - sin t)
      (fun t => centre k + cos t - sin t) s :=
  vertProj_hopfFlat k s

/-- The velocity of the curves of `Diagram.hopfFlatPlane`. -/
theorem deriv_hopfFlatPlane (k : Fin 2) (t : ℝ) :
    deriv (hopfFlatPlane k) t = !₂[sin t - cos t, -sin t - cos t] :=
  deriv_vertProj_hopfFlat k t

/-- The curve of `Diagram.hopfFlatPlane` through a crossing: the sine of the parameter is `-1/2`
on the first circle and `1/2` on the second. -/
theorem sin_eq_of_mem_crossings {i : Fin 2} {s : ℝ}
    (h : hopfFlatPlane i s ∈ hopfFlatPlane.crossings) :
    sin s = if i = 0 then -1 / 2 else 1 / 2 := by
  obtain ⟨i', j', s', t', h1, h2, hne⟩ := h
  have h12 : hopfFlatPlane i' s' = hopfFlatPlane j' t' := h1.trans h2.symm
  obtain ⟨-, hd⟩ := double_point h12 hne
  rcases hopfFlatPlane.sameParam_or_sameParam h12 h1.symm hne with hp | hp
  · obtain ⟨rfl, hs, -⟩ := Witness.sameParam_iff_sin_cos.1 hp
    rcases hd with ⟨hi, -, hs', -⟩ | ⟨hi, -, hs', -⟩
    · rw [hs, hs', hi, if_pos rfl]
    · rw [hs, hs', hi, if_neg (by decide)]
  · obtain ⟨rfl, hs, -⟩ := Witness.sameParam_iff_sin_cos.1 hp
    rcases hd with ⟨-, hj, -, ht'⟩ | ⟨-, hj, -, ht'⟩
    · rw [hs, ht', hj, if_neg (by decide)]
    · rw [hs, ht', hj, if_pos rfl]

namespace HopfProjection

/-- The circle of `Diagram.hopfFlatPlane` on which a dart of the standard code of the Hopf link is
placed: at the first crossing the strand through the darts `0`, `2` lies on the first circle and
the strand through `1`, `3` on the second; at the second crossing it is the other way round. -/
def comp : Fin 2 × ZMod 4 → Fin 2
  | (0, 0) => 0
  | (0, 1) => 1
  | (0, 2) => 0
  | (0, 3) => 1
  | (1, 0) => 1
  | (1, 1) => 0
  | (1, 2) => 1
  | (1, 3) => 0

/-- The parameter at which a dart of the standard code of the Hopf link is placed: the first
crossing is the point of parameter `-π/6` of the first circle and `π/6` of the second, the second
crossing the point of parameter `7π/6` of the first circle and `5π/6` of the second. -/
def par : Fin 2 × ZMod 4 → ℝ
  | (0, 0) => -(π / 6)
  | (0, 1) => π / 6
  | (0, 2) => -(π / 6)
  | (0, 3) => π / 6
  | (1, 0) => π - π / 6
  | (1, 1) => π / 6 + π
  | (1, 2) => π - π / 6
  | (1, 3) => π / 6 + π

theorem sqrt_three_pos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)

theorem sqrt_three_sq : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The first crossing: the point of parameter `-π/6` of the first circle is the point of
parameter `π/6` of the second. -/
theorem crossing_zero : hopfFlatPlane 0 (-(π / 6)) = hopfFlatPlane 1 (π / 6) := by
  rw [hopfFlatPlane_apply, hopfFlatPlane_apply, Witness.planeCurve_eq_iff]
  simp only [centre, if_true, one_ne_zero, if_false, cos_neg, sin_neg, cos_pi_div_six,
    sin_pi_div_six]
  constructor <;> ring

/-- The second crossing: the point of parameter `5π/6` of the second circle is the point of
parameter `7π/6` of the first. -/
theorem crossing_one : hopfFlatPlane 1 (π - π / 6) = hopfFlatPlane 0 (π / 6 + π) := by
  rw [hopfFlatPlane_apply, hopfFlatPlane_apply, Witness.planeCurve_eq_iff]
  simp only [centre, if_true, one_ne_zero, if_false, cos_pi_sub, sin_pi_sub, cos_add_pi,
    sin_add_pi, cos_pi_div_six, sin_pi_div_six]
  constructor <;> ring

/-- Different circles carry different parameter points. -/
theorem not_sameParam_zero_one (s t : ℝ) : ¬ SameParam (0 : Fin 2) 1 s t := fun h =>
  absurd h.1 (by decide)

theorem not_sameParam_one_zero (s t : ℝ) : ¬ SameParam (1 : Fin 2) 0 s t := fun h =>
  absurd h.1 (by decide)

/-- A point of the first circle whose parameter has sine `-1/2` is one of the two crossings. -/
theorem apply_zero_eq_of_sin {s : ℝ} (hs : sin s = -1 / 2) :
    hopfFlatPlane 0 s = hopfFlatPlane 0 (-(π / 6)) ∨
      hopfFlatPlane 0 s = hopfFlatPlane 1 (π - π / 6) := by
  have es := sin_sq_add_cos_sq s
  rw [hs] at es
  have hm : (cos s - √3 / 2) * (cos s + √3 / 2) = 0 := by
    linear_combination es - (1 / 4) * sqrt_three_sq
  rcases mul_eq_zero.1 hm with hc | hc
  · left
    rw [hopfFlatPlane_apply, hopfFlatPlane_apply, Witness.planeCurve_eq_iff]
    simp only [cos_neg, sin_neg, cos_pi_div_six, sin_pi_div_six, hs]
    constructor <;> linarith
  · right
    rw [hopfFlatPlane_apply, hopfFlatPlane_apply, Witness.planeCurve_eq_iff]
    simp only [centre, if_true, one_ne_zero, if_false, cos_pi_sub, sin_pi_sub, cos_pi_div_six,
      sin_pi_div_six, hs]
    constructor <;> linarith

/-- The cosine is larger than `-1/2` on the open interval `(-2π/3, 2π/3)`. -/
theorem neg_half_lt_cos {u : ℝ} (h : |u| < 2 * π / 3) : -1 / 2 < cos u := by
  have h1 : cos (2 * π / 3) = -1 / 2 := by
    have e : 2 * π / 3 = π - π / 3 := by ring
    rw [e, cos_pi_sub, cos_pi_div_three]
    ring
  rw [← h1, ← cos_abs u]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith [pi_pos]) h

/-- The cosine is larger than `1/2` on the open interval `(-π/3, π/3)`. -/
theorem half_lt_cos {u : ℝ} (h : |u| < π / 3) : 1 / 2 < cos u := by
  rw [← cos_pi_div_three, ← cos_abs u]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith [pi_pos]) h

end HopfProjection

namespace Example

/-- The code with two crossings and the arcs of the standard diagram of the Hopf link, from the
dart `i` of one crossing to the dart `3 - i` of the other; the strands through the darts `1` and
`3` pass over. -/
def hopfCode : PD :=
  ⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The orientation of the Hopf code in which the curves run out of both crossings along the
darts `2` and `3`, and arrive along the darts `0` and `1`; both crossings are then negative. -/
def hopfCodeOrientation : hopfCode.Orientation where
  out d := decide (d.2 = 2 ∨ d.2 = 2 + 1)
  out_edge := by decide
  out_opp := by decide
  loopDir i := i.elim0

end Example

namespace PD

open Example

/-- **The code of the projection of the flattened Hopf link.**  The darts of the Hopf code,
directed so that both crossings are negative, are placed on the plane diagram
`Diagram.hopfFlatPlane` by `Diagram.HopfProjection.comp` and `Diagram.HopfProjection.par`. -/
theorem isMarking_hopfCode_hopfFlatPlane :
    hopfCode.IsMarking hopfCodeOrientation hopfFlatPlane HopfProjection.comp
      HopfProjection.par := by
  have h3 := sqrt_three_pos
  have hpair : ∀ c : Fin 2, hopfFlatPlane (comp (c, 0)) (par (c, 0)) =
      hopfFlatPlane (comp (c, 1)) (par (c, 1)) ∧
        ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)) := by
    rw [Fin.forall_fin_two]
    exact ⟨⟨crossing_zero, not_sameParam_zero_one _ _⟩, crossing_one, not_sameParam_one_zero _ _⟩
  have hmem : ∀ c : Fin 2, hopfFlatPlane (comp (c, 0)) (par (c, 0)) ∈ hopfFlatPlane.crossings :=
    fun c => hopfFlatPlane.mem_crossings (hpair c).1 (hpair c).2
  refine ⟨?_, hpair, ?_, ?_, ⟨fun c _ => hmem c, ?_, ?_⟩, ?_, ?_⟩
  · -- the two darts of a strand
    rintro ⟨c, i⟩
    fin_cases c <;> fin_cases i <;> exact ⟨rfl, rfl⟩
  · -- the overcrossings
    intro c
    fin_cases c
    · refine iff_of_true rfl ⟨0, -(π / 6), crossing_zero.symm, not_sameParam_one_zero _ _, ?_⟩
      show hopfFlat 0 (-(π / 6)) 2 < hopfFlat 1 (π / 6) 2
      rw [hopfFlat_height, hopfFlat_height, if_pos rfl, if_neg (by decide), cos_pi_div_six]
      positivity
    · refine iff_of_true rfl ⟨1, π - π / 6, crossing_one.symm, not_sameParam_zero_one _ _, ?_⟩
      show hopfFlat 1 (π - π / 6) 2 < hopfFlat 0 (π / 6 + π) 2
      rw [hopfFlat_height, hopfFlat_height, if_pos rfl, if_neg (by decide), cos_pi_sub,
        cos_pi_div_six]
      linarith
  · -- the cyclic order of the darts
    intro c
    fin_cases c
    · refine iff_of_true rfl ?_
      show 0 < planeDet (deriv (hopfFlatPlane 0) (-(π / 6))) (deriv (hopfFlatPlane 1) (π / 6))
      rw [deriv_hopfFlatPlane, deriv_hopfFlatPlane, Witness.planeDet_mk]
      simp only [cos_neg, sin_neg, cos_pi_div_six, sin_pi_div_six]
      nlinarith
    · refine iff_of_true rfl ?_
      show 0 < planeDet (deriv (hopfFlatPlane 1) (π - π / 6))
        (deriv (hopfFlatPlane 0) (π / 6 + π))
      rw [deriv_hopfFlatPlane, deriv_hopfFlatPlane, Witness.planeDet_mk]
      simp only [cos_pi_sub, sin_pi_sub, cos_add_pi, sin_add_pi, cos_pi_div_six, sin_pi_div_six]
      nlinarith
  · -- different crossings of the code sit at different crossings of the diagram
    intro c _ c' _ h
    by_contra hcc
    have key : hopfFlatPlane 0 (-(π / 6)) = hopfFlatPlane 1 (π - π / 6) := by
      fin_cases c <;> fin_cases c'
      · exact absurd rfl hcc
      · exact h
      · exact h.symm
      · exact absurd rfl hcc
    rw [hopfFlatPlane_apply, hopfFlatPlane_apply, Witness.planeCurve_eq_iff] at key
    simp only [centre, if_true, one_ne_zero, if_false, cos_neg, sin_neg, cos_pi_sub, sin_pi_sub,
      cos_pi_div_six, sin_pi_div_six] at key
    linarith [key.1]
  · -- every crossing of the diagram carries a crossing of the code
    rintro p ⟨i, j, s, t, h1, h2, hne⟩
    have h12 : hopfFlatPlane i s = hopfFlatPlane j t := h1.trans h2.symm
    have hcases : p = hopfFlatPlane 0 (-(π / 6)) ∨ p = hopfFlatPlane 1 (π - π / 6) := by
      rcases (double_point h12 hne).2 with ⟨rfl, -, hs, -⟩ | ⟨-, rfl, -, ht⟩
      · rw [← h1]
        exact apply_zero_eq_of_sin hs
      · rw [← h2]
        exact apply_zero_eq_of_sin ht
    rcases hcases with hp | hp
    · exact ⟨(0 : Fin 2), Set.mem_univ _, hp.symm⟩
    · exact ⟨(1 : Fin 2), Set.mem_univ _, hp.symm⟩
  · -- the arcs
    have hno : ∀ (i : Fin 2) (s : ℝ), sin s ≠ (if i = 0 then -1 / 2 else 1 / 2) →
        hopfFlatPlane i s ∉ hopfFlatPlane.crossings := fun i s hs hc =>
      hs (sin_eq_of_mem_crossings hc)
    rintro ⟨c, i⟩ hd
    fin_cases c <;> fin_cases i
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · -- along the first circle from the first crossing to the second
      refine ⟨4 * π / 3, by positivity, ⟨rfl, 0, ?_⟩, fun θ hθ => hno 0 _ ?_⟩
      · show π / 6 + π - (-(π / 6) + 4 * π / 3) = ((0 : ℤ) : ℝ) * (2 * π)
        push_cast
        ring
      · show sin (-(π / 6) + θ) ≠ _
        have e : -(π / 6) + θ = (θ - 2 * π / 3) + π / 2 := by ring
        rw [e, sin_add_pi_div_two, if_pos rfl]
        exact (neg_half_lt_cos (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).ne'
    · -- along the second circle from the first crossing to the second
      refine ⟨2 * π / 3, by positivity, ⟨rfl, 0, ?_⟩, fun θ hθ => hno 1 _ ?_⟩
      · show π - π / 6 - (π / 6 + 2 * π / 3) = ((0 : ℤ) : ℝ) * (2 * π)
        push_cast
        ring
      · show sin (π / 6 + θ) ≠ _
        have e : π / 6 + θ = (θ - π / 3) + π / 2 := by ring
        rw [e, sin_add_pi_div_two, if_neg (by decide)]
        exact (half_lt_cos (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).ne'
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · -- along the second circle from the second crossing back to the first
      refine ⟨4 * π / 3, by positivity, ⟨rfl, -1, ?_⟩, fun θ hθ => hno 1 _ ?_⟩
      · show π / 6 - (π - π / 6 + 4 * π / 3) = ((-1 : ℤ) : ℝ) * (2 * π)
        push_cast
        ring
      · show sin (π - π / 6 + θ) ≠ _
        have e : π - π / 6 + θ = (θ - 2 * π / 3) + π / 2 + π := by ring
        rw [e, sin_add_pi, sin_add_pi_div_two, if_neg (by decide)]
        have := neg_half_lt_cos (u := θ - 2 * π / 3)
          (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
        linarith
    · -- along the first circle from the second crossing back to the first
      refine ⟨2 * π / 3, by positivity, ⟨rfl, -1, ?_⟩, fun θ hθ => hno 0 _ ?_⟩
      · show -(π / 6) - (π / 6 + π + 2 * π / 3) = ((-1 : ℤ) : ℝ) * (2 * π)
        push_cast
        ring
      · show sin (π / 6 + π + θ) ≠ _
        have e : π / 6 + π + θ = (θ - π / 3) + π / 2 + π := by ring
        rw [e, sin_add_pi, sin_add_pi_div_two, if_pos rfl]
        have := half_lt_cos (u := θ - π / 3)
          (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
        linarith
  · -- no component without crossings
    show (0 : ℕ) = Nat.card {i : Fin 2 // ∀ t, hopfFlatPlane i t ∉ hopfFlatPlane.crossings}
    rw [eq_comm, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨i, hi⟩ => ?_⟩
    revert i
    rw [Fin.forall_fin_two]
    refine ⟨fun hi => hi _ (hmem 0), fun hi => hi (π / 6) ?_⟩
    exact hopfFlatPlane.mem_crossings crossing_zero.symm (not_sameParam_one_zero _ _)

/-- The Hopf code, directed so that both crossings are negative, is the code of the plane diagram
`Diagram.hopfFlatPlane`. -/
theorem presents_hopfCode_hopfFlatPlane : hopfCode.Presents hopfCodeOrientation hopfFlatPlane :=
  ⟨_, _, isMarking_hopfCode_hopfFlatPlane⟩

/-- **A diagram of the Hopf link**: the Hopf code, directed so that both crossings are negative,
is a diagram of the standard Hopf link `Knot.hopfLink`, as the code of the vertical projection of
the flattened Hopf link isotopic to it. -/
theorem isDiagramOf_hopfCode_hopfLink : hopfCode.IsDiagramOf hopfCodeOrientation Knot.hopfLink :=
  ⟨hopfFlatPlane, presents_hopfCode_hopfFlatPlane, hopfFlat, isotopic_hopfLink_hopfFlat,
    hopfFlatPlane_isProjectionOf⟩

end PD

end Diagram
