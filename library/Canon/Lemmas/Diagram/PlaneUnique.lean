/-
The link of a plane diagram is unique up to isotopy.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# Uniqueness of the link of a plane diagram

Two parametrized links in `ℝ³` with the same vertical projection, as a plane diagram with its
overcrossings, are isotopic: the straight-line homotopy between them moves every point vertically
and never creates an intersection, because at every crossing of the diagram the two links agree on
which branch is higher.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The coordinates of the vertical projection of a point. -/
theorem vertProj_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : vertProj p 0 = p 0 := by
  simp [vertProj]

theorem vertProj_apply_one (p : EuclideanSpace ℝ (Fin 3)) : vertProj p 1 = p 1 := by
  simp [vertProj]

/-- The first two coordinates of the velocity of a link whose projection is the diagram `D` are
the coordinates of the velocity of `D`. -/
theorem IsProjectionOf.deriv_apply {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (i : Fin n) (t : ℝ) :
    deriv (L i) t 0 = deriv (D i) t 0 ∧ deriv (L i) t 1 = deriv (D i) t 1 := by
  have hL : DifferentiableAt ℝ (L i) t := (L.contDiff i).differentiable (by simp) t
  have hD : DifferentiableAt ℝ (D i) t := (D.contDiff i).differentiable (by simp) t
  have h0 : (fun x => D i x 0) = fun x => L i x 0 := by
    funext x
    rw [h.1 i x, vertProj_apply_zero]
  have h1 : (fun x => D i x 1) = fun x => L i x 1 := by
    funext x
    rw [h.1 i x, vertProj_apply_one]
  rw [deriv_euclidean_apply hL, deriv_euclidean_apply hL, deriv_euclidean_apply hD,
    deriv_euclidean_apply hD, h0, h1]
  exact ⟨rfl, rfl⟩

/-- At a crossing of the diagram `D`, a link that projects onto `D` has two distinct heights, and
the higher one belongs to the overcrossing. -/
theorem IsProjectionOf.height_lt_or {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) {i j : Fin n} {s t : ℝ} (hD : D i s = D j t)
    (hne : ¬ SameParam i j s t) :
    (D.IsOver i s ∧ L j t 2 < L i s 2) ∨ (¬ D.IsOver i s ∧ L i s 2 < L j t 2) := by
  have hne' : ¬ SameParam j i t s := by
    rintro ⟨rfl, k, hk⟩
    exact hne ⟨rfl, -k, by push_cast; linarith⟩
  by_cases ho : D.IsOver i s
  · exact Or.inl ⟨ho, (h.2 i j s t hD hne).1 ho⟩
  · have ho' : D.IsOver j t := by
      by_contra hc
      exact ho ((D.isOver_xor hD hne).2 hc)
    exact Or.inr ⟨ho, (h.2 j i t s hD.symm hne').1 ho'⟩

/-- No convex combination of two links over the same plane diagram has a vanishing velocity: the
horizontal part of its velocity is the velocity of the diagram. -/
theorem IsProjectionOf.segment_deriv_ne_zero {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D.IsProjectionOf L') (a : ℝ) (i : Fin n) (t : ℝ) :
    (1 - a) • deriv (L i) t + a • deriv (L' i) t ≠ 0 := by
  intro h0
  apply D.deriv_ne_zero i t
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    (h.deriv_apply i t).1, (h.deriv_apply i t).2, (h'.deriv_apply i t).1,
    (h'.deriv_apply i t).2] at e0 e1
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, PiLp.zero_apply]
    linarith
  · simp only [Fin.mk_one, PiLp.zero_apply]
    linarith

/-- A convex combination of two links over the same plane diagram takes the same value at two
parameters only if they are the same point of the same circle: the two links agree on which branch
is higher at every crossing. -/
theorem IsProjectionOf.segment_injective {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D.IsProjectionOf L') {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {i j : Fin n} {s t : ℝ}
    (heq : (1 - a) • L i s + a • L' i s = (1 - a) • L j t + a • L' j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hD : D i s = D j t := by
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
    rw [← vertProj_apply_zero, ← vertProj_apply_zero (L' i s), ← vertProj_apply_zero (L j t),
      ← vertProj_apply_zero (L' j t), ← h.1, ← h'.1, ← h.1, ← h'.1] at e0
    rw [← vertProj_apply_one, ← vertProj_apply_one (L' i s), ← vertProj_apply_one (L j t),
      ← vertProj_apply_one (L' j t), ← h.1, ← h'.1, ← h.1, ← h'.1] at e1
    ext k
    fin_cases k
    · simp only [Fin.zero_eta]
      linarith
    · simp only [Fin.mk_one]
      linarith
  by_contra hne
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e2
  have ha0 : 0 ≤ a := ha.1
  have ha1 : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  rcases h.height_lt_or hD hne with ⟨ho, hz⟩ | ⟨ho, hz⟩
  · rcases h'.height_lt_or hD hne with ⟨_, hz'⟩ | ⟨ho', _⟩
    · rcases eq_or_lt_of_le ha0 with rfl | hpos
      · linarith
      · nlinarith [mul_pos hpos (sub_pos.2 hz'), mul_nonneg ha1 (sub_nonneg.2 hz.le)]
    · exact ho' ho
  · rcases h'.height_lt_or hD hne with ⟨ho', _⟩ | ⟨_, hz'⟩
    · exact ho ho'
    · rcases eq_or_lt_of_le ha0 with rfl | hpos
      · linarith
      · nlinarith [mul_pos hpos (sub_pos.2 hz'), mul_nonneg ha1 (sub_nonneg.2 hz.le)]

/-- **The link of a plane diagram is unique up to isotopy.**  Two parametrized links in `ℝ³` whose
vertical projection is the same plane diagram, with the same overcrossings, are isotopic. -/
theorem IsProjectionOf.isotopic {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D.IsProjectionOf L') : L.IsotopicB L' :=
  Knot.Link.isotopic_of_segment L L' (fun a _ i t => h.segment_deriv_ne_zero h' a i t)
    fun _ ha _ _ _ _ heq => h.segment_injective h' ha heq

end PlaneDiagram

end Diagram
