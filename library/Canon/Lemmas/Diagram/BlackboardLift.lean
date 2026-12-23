/-
Framed links over a plane diagram: the field of horizontal normals.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Knot.Framed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Framed links over a plane diagram

A link in `ℝ³` whose vertical projection is immersed carries a field of horizontal vectors that
are perpendicular to it: the quarter turn of the horizontal part of the velocity.  This file
constructs the framed link with this field and shows that any two framed links over one plane
diagram whose fields are horizontal and perpendicular to the link are isotopic as framed links.

## Main definitions and results

* `Diagram.leftNormal`: the map `(x, y, z) ↦ (-y, x, 0)`.
* `Diagram.horizontalFramed`: a link with immersed vertical projection, framed by the quarter turn
  of the horizontal part of its velocity.
* `Diagram.PlaneDiagram.IsProjectionOf.framed_isotopic`: two framed links over the same diagram
  with horizontal fields perpendicular to the links are isotopic framed links.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- The quarter turn of the horizontal part of a vector of `ℝ³`: `(x, y, z) ↦ (-y, x, 0)`. -/
def leftNormal (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[-(v 1), v 0, 0]

@[simp] theorem leftNormal_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : leftNormal v 0 = -(v 1) :=
  rfl

@[simp] theorem leftNormal_apply_one (v : EuclideanSpace ℝ (Fin 3)) : leftNormal v 1 = v 0 := rfl

@[simp] theorem leftNormal_apply_two (v : EuclideanSpace ℝ (Fin 3)) : leftNormal v 2 = 0 := rfl

/-- The inner product of two vectors of `ℝ³` in coordinates. -/
theorem inner_eq_sum_three (v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The quarter turn of a vector is perpendicular to it. -/
theorem inner_leftNormal_self (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ (leftNormal v) v = 0 := by
  rw [inner_eq_sum_three]
  simp
  ring

/-- A vector of `ℝ³` whose horizontal part is not zero has a nonzero quarter turn, and a linear
combination of the quarter turn and of the vertical unit vector is a multiple of the vector only
if it is zero. -/
theorem leftNormal_combination_ne {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 ≠ 0 ∨ v 1 ≠ 0)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    a • leftNormal v + b • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ c • v := by
  intro h
  have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  simp at e0 e1 e2
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    rcases hv with hv | hv
    · have := pow_pos (abs_pos.2 hv) 2
      rw [sq_abs] at this
      positivity
    · have := pow_pos (abs_pos.2 hv) 2
      rw [sq_abs] at this
      positivity
  have hc : c * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination (-(v 0)) * e0 - (v 1) * e1
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 hc with h | h
    · exact h
    · exact absurd h hpos.ne'
  rw [hc0] at e0 e1 e2
  have ha : a * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination (-(v 1)) * e0 + (v 0) * e1
  have ha0 : a = 0 := by
    rcases mul_eq_zero.1 ha with h | h
    · exact h
    · exact absurd h hpos.ne'
  rcases hab with hab | hab
  · exact hab ha0
  · apply hab
    simpa using e2

/-- The quarter turn of a vector with nonzero horizontal part is not a multiple of it. -/
theorem leftNormal_ne_smul {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) (c : ℝ) :
    leftNormal v ≠ c • v := by
  have h := leftNormal_combination_ne hv (a := 1) (b := 0) (Or.inl one_ne_zero) c
  simpa using h

/-- The quarter turn of a smooth family of vectors is smooth. -/
theorem contDiff_leftNormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => leftNormal (g x) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (contDiff_euclidean.1 hg 1).neg
  · exact contDiff_euclidean.1 hg 0
  · exact contDiff_const

/-- The quarter turn depends only on the horizontal part. -/
theorem leftNormal_congr {v w : EuclideanSpace ℝ (Fin 3)} (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    leftNormal v = leftNormal w := by
  simp only [leftNormal, h0, h1]

/-- A horizontal vector perpendicular to a vector `v` with nonzero horizontal part is a multiple of
the quarter turn of `v`. -/
theorem eq_smul_leftNormal {v f : EuclideanSpace ℝ (Fin 3)} (hv : v 0 ≠ 0 ∨ v 1 ≠ 0)
    (h2 : f 2 = 0) (hperp : inner ℝ f v = 0) :
    f = (inner ℝ f (leftNormal v) / (v 0 ^ 2 + v 1 ^ 2)) • leftNormal v := by
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    rcases hv with hv | hv
    · have := pow_pos (abs_pos.2 hv) 2
      rw [sq_abs] at this
      positivity
    · have := pow_pos (abs_pos.2 hv) 2
      rw [sq_abs] at this
      positivity
  rw [inner_eq_sum_three] at hperp
  rw [h2, zero_mul, add_zero] at hperp
  rw [inner_eq_sum_three]
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, leftNormal_apply_zero,
      leftNormal_apply_one, leftNormal_apply_two]
    field_simp
    linear_combination (v 0) * hperp
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, leftNormal_apply_zero,
      leftNormal_apply_one, leftNormal_apply_two]
    field_simp
    linear_combination (v 1) * hperp
  · simpa using h2

variable {n : ℕ}

/-- The velocity of a smooth periodic curve is periodic. -/
theorem periodic_deriv_link
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    Function.Periodic (deriv (L i)) (2 * Real.pi) := by
  intro t
  have h1 : (fun x => L i (x + 2 * Real.pi)) = L i := funext (L.periodic i)
  have h2 : deriv (fun x => L i (x + 2 * Real.pi)) t = deriv (L i) (t + 2 * Real.pi) :=
    deriv_comp_add_const _ _ _
  rw [← h2, h1]

/-- A link in `ℝ³` whose vertical projection is immersed, framed by the quarter turn of the
horizontal part of its velocity: the field of horizontal vectors perpendicular to the link that
point to the left of its projection. -/
noncomputable def horizontalFramed
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, deriv (L i) t 0 ≠ 0 ∨ deriv (L i) t 1 ≠ 0) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n where
  toLink := L
  framing i t := leftNormal (deriv (L i) t)
  contDiff_framing' i := contDiff_leftNormal (contDiff_infty_iff_deriv.1 (L.contDiff i)).2
  periodic_framing' i t := congrArg leftNormal (periodic_deriv_link L i t)
  not_tangent' i t c := leftNormal_ne_smul (h i t) c

@[simp] theorem horizontalFramed_toLink
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, deriv (L i) t 0 ≠ 0 ∨ deriv (L i) t 1 ≠ 0) : (horizontalFramed L h).toLink = L :=
  rfl

@[simp] theorem horizontalFramed_framing
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, deriv (L i) t 0 ≠ 0 ∨ deriv (L i) t 1 ≠ 0) (i : Fin n) (t : ℝ) :
    (horizontalFramed L h).framing i t = leftNormal (deriv (L i) t) := rfl

namespace PlaneDiagram

/-- The horizontal part of the velocity of a link over a plane diagram vanishes nowhere. -/
theorem IsProjectionOf.deriv_horizontal {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (i : Fin n) (t : ℝ) :
    deriv (L i) t 0 ≠ 0 ∨ deriv (L i) t 1 ≠ 0 := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  apply D.deriv_ne_zero i t
  ext k
  fin_cases k
  · simpa [(h.deriv_apply i t).1] using hc.1
  · simpa [(h.deriv_apply i t).2] using hc.2

/-- Two links over the same plane diagram, each framed by the quarter turn of the horizontal part
of its velocity, are isotopic as framed links: the straight vertical homotopy between them carries
the common field. -/
theorem IsProjectionOf.horizontalFramed_isotopic {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D.IsProjectionOf L') :
    (horizontalFramed L h.deriv_horizontal).IsotopicB
      (horizontalFramed L' h'.deriv_horizontal) := by
  have hN : ∀ (u : ℝ) (i : Fin n) (t : ℝ), leftNormal (deriv (L i) t) =
      leftNormal ((1 - u) • deriv (L i) t + u • deriv (L' i) t) := by
    intro u i t
    apply leftNormal_congr
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h.deriv_apply i t).1,
        (h'.deriv_apply i t).1]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h.deriv_apply i t).2,
        (h'.deriv_apply i t).2]
      ring
  refine Knot.FramedLink.isotopic_of_family _ _ (fun u i t => (1 - u) • L i t + u • L' i t)
    (fun _ i t => leftNormal (deriv (L i) t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact ((contDiff_const.sub contDiff_fst).smul ((L.contDiff i).comp contDiff_snd)).add
      (contDiff_fst.smul ((L'.contDiff i).comp contDiff_snd))
  · intro i
    exact (contDiff_leftNormal (contDiff_infty_iff_deriv.1 (L.contDiff i)).2).comp contDiff_snd
  · intro u _ i t
    simp only [L.periodic i t, L'.periodic i t]
  · intro u _ i t
    rw [Knot.Link.deriv_segment]
    exact h.segment_deriv_ne_zero h' u i t
  · intro u hu i j s t heq
    exact h.segment_injective h' hu heq
  · intro u _ i t
    exact congrArg leftNormal (periodic_deriv_link L i t)
  · intro u _ i t c
    rw [Knot.Link.deriv_segment, hN u i t]
    refine leftNormal_ne_smul ?_ c
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    have e0 := hc.1
    have e1 := hc.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h.deriv_apply i t).1,
      (h'.deriv_apply i t).1, (h.deriv_apply i t).2, (h'.deriv_apply i t).2] at e0 e1
    apply D.deriv_ne_zero i t
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.zero_apply]
      linarith
    · simp only [Fin.mk_one, PiLp.zero_apply]
      linarith
  · intro i t
    simp
  · intro i t
    rfl
  · intro i t
    simp
  · intro i t
    rw [horizontalFramed_framing]
    exact leftNormal_congr ((h.deriv_apply i t).1.trans (h'.deriv_apply i t).1.symm)
      ((h.deriv_apply i t).2.trans (h'.deriv_apply i t).2.symm)

/-- A framed link over a plane diagram whose field is horizontal and perpendicular to the link is
isotopic, as a framed link, to the same link framed by the quarter turn of the horizontal part of
its velocity.  Along a component the field is a multiple of the quarter turn by a function without
zeros; where this function is negative the field is turned through the vertical direction. -/
theorem IsProjectionOf.isotopic_horizontalFramed {D : PlaneDiagram n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0) :
    K.IsotopicB (horizontalFramed K.toLink h.deriv_horizontal) := by
  classical
  have hdiff : ∀ i, ContDiff ℝ ∞ fun t => leftNormal (deriv (K.toFun i) t) := fun i =>
    contDiff_leftNormal (contDiff_infty_iff_deriv.1 (K.toLink.contDiff i)).2
  -- the coefficient of the field along the quarter turn
  have hq : ∀ i t, 0 < deriv (K.toFun i) t 0 ^ 2 + deriv (K.toFun i) t 1 ^ 2 := by
    intro i t
    rcases h.deriv_horizontal i t with hv | hv
    · have := pow_pos (abs_pos.2 hv) 2
      rw [sq_abs] at this
      positivity
    · have := pow_pos (abs_pos.2 hv) 2
      rw [sq_abs] at this
      positivity
  have hf : ∀ i t, K.framing i t =
      (inner ℝ (K.framing i t) (leftNormal (deriv (K.toFun i) t)) /
        (deriv (K.toFun i) t 0 ^ 2 + deriv (K.toFun i) t 1 ^ 2)) •
        leftNormal (deriv (K.toFun i) t) := fun i t =>
    eq_smul_leftNormal (h.deriv_horizontal i t) (hK i t).1 (hK i t).2
  have ha : ∀ i t, inner ℝ (K.framing i t) (leftNormal (deriv (K.toFun i) t)) ≠ 0 := by
    intro i t h0
    apply K.framing_ne_zero i t
    rw [hf i t, h0, zero_div, zero_smul]
  have hcont : ∀ i, Continuous fun t =>
      inner ℝ (K.framing i t) (leftNormal (deriv (K.toFun i) t)) := fun i =>
    (K.contDiff_framing i).continuous.inner (hdiff i).continuous
  have hsign : ∀ i, ¬ 0 < inner ℝ (K.framing i 0) (leftNormal (deriv (K.toFun i) 0)) →
      ∀ t, inner ℝ (K.framing i t) (leftNormal (deriv (K.toFun i) t)) < 0 := by
    intro i h0 t
    by_contra ht
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (hcont i) ⟨0, not_lt.1 h0⟩
      ⟨t, not_lt.1 ht⟩
    exact ha i x hx
  have hsign' : ∀ i, 0 < inner ℝ (K.framing i 0) (leftNormal (deriv (K.toFun i) 0)) →
      ∀ t, 0 < inner ℝ (K.framing i t) (leftNormal (deriv (K.toFun i) t)) := by
    intro i h0 t
    by_contra ht
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (hcont i) ⟨t, not_lt.1 ht⟩
      ⟨0, h0.le⟩
    exact ha i x hx
  refine Knot.FramedLink.isotopic_of_framing_family K _ (fun _ _ => rfl)
    (fun u i t => if 0 < inner ℝ (K.framing i 0) (leftNormal (deriv (K.toFun i) 0)) then
      (1 - u) • K.framing i t + u • leftNormal (deriv (K.toFun i) t)
      else Real.cos (Real.pi * u) •
          ((1 - u) • K.framing i t - u • leftNormal (deriv (K.toFun i) t)) +
        Real.sin (Real.pi * u) • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
    ?_ ?_ ?_ ?_ ?_
  · intro i
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => K.framing i p.2 :=
      (K.contDiff_framing i).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => leftNormal (deriv (K.toFun i) p.2) :=
      (hdiff i).comp contDiff_snd
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
    by_cases h0 : 0 < inner ℝ (K.framing i 0) (leftNormal (deriv (K.toFun i) 0))
    · simp only [if_pos h0]
      exact ((contDiff_const.sub hu).smul h1).add (hu.smul h2)
    · simp only [if_neg h0]
      have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (Real.pi * p.1) :=
        Real.contDiff_cos.comp (contDiff_const.mul hu)
      have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (Real.pi * p.1) :=
        Real.contDiff_sin.comp (contDiff_const.mul hu)
      exact (hc.smul (((contDiff_const.sub hu).smul h1).sub (hu.smul h2))).add
        (hs.smul contDiff_const)
  · intro u _ i t
    simp only [K.periodic_framing i t, periodic_deriv_link K.toLink i t]
  · intro u hu i t c
    by_cases h0 : 0 < inner ℝ (K.framing i 0) (leftNormal (deriv (K.toFun i) 0))
    · simp only [if_pos h0]
      have hpos := div_pos (hsign' i h0 t) (hq i t)
      rw [hf i t, smul_smul, ← add_smul]
      have hne : (1 - u) * (inner ℝ (K.framing i t) (leftNormal (deriv (K.toFun i) t)) /
          (deriv (K.toFun i) t 0 ^ 2 + deriv (K.toFun i) t 1 ^ 2)) + u ≠ 0 := by
        rcases eq_or_lt_of_le hu.1 with hu0 | hu0
        · rw [← hu0]
          simpa using hpos.ne'
        · have := mul_nonneg (sub_nonneg.2 hu.2) hpos.le
          linarith
      have key := leftNormal_combination_ne (h.deriv_horizontal i t) (b := 0) (Or.inl hne) c
      simpa using key
    · simp only [if_neg h0]
      have hneg := div_neg_of_neg_of_pos (hsign i h0 t) (hq i t)
      rw [hf i t, smul_smul, ← sub_smul, smul_smul]
      have hne : (1 - u) * (inner ℝ (K.framing i t) (leftNormal (deriv (K.toFun i) t)) /
          (deriv (K.toFun i) t 0 ^ 2 + deriv (K.toFun i) t 1 ^ 2)) - u ≠ 0 := by
        rcases eq_or_lt_of_le hu.1 with hu0 | hu0
        · rw [← hu0]
          simpa using hneg.ne
        · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2) hneg.le
          linarith
      refine leftNormal_combination_ne (h.deriv_horizontal i t) ?_ c
      by_cases hcos : Real.cos (Real.pi * u) = 0
      · right
        intro hsin
        have := Real.sin_sq_add_cos_sq (Real.pi * u)
        rw [hcos, hsin] at this
        norm_num at this
      · left
        exact mul_ne_zero hcos hne
  · intro i t
    simp
  · intro i t
    simp

/-- A horizontal field perpendicular to a link over the plane diagram `D` is, at every point, a
nonzero multiple of the quarter turn of the velocity of `D`: the field is read off the diagram up
to a factor. -/
theorem IsProjectionOf.exists_framing_eq_smul {D : PlaneDiagram n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    (i : Fin n) (t : ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ K.framing i t =
      c • (!₂[-(deriv (D i) t 1), deriv (D i) t 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
  have hf := eq_smul_leftNormal (h.deriv_horizontal i t) (hK i t).1 (hK i t).2
  have hN : leftNormal (deriv (K.toFun i) t) =
      (!₂[-(deriv (D i) t 1), deriv (D i) t 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    have h0 : deriv (K.toFun i) t 0 = deriv (D i) t 0 := (h.deriv_apply i t).1
    have h1 : deriv (K.toFun i) t 1 = deriv (D i) t 1 := (h.deriv_apply i t).2
    rw [leftNormal, h0, h1]
  rw [hN] at hf
  refine ⟨_, ?_, hf⟩
  intro h0
  apply K.framing_ne_zero i t
  rw [hf, h0, zero_smul]

/-- **Two framed links over one plane diagram with horizontal perpendicular fields are isotopic.**
If the plane diagram `D` is the vertical projection of the links of the framed links `K` and `K'`
and both fields are horizontal and perpendicular to the velocity, then `K` and `K'` are isotopic
as framed links. -/
theorem IsProjectionOf.framed_isotopic {D : PlaneDiagram n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsProjectionOf K.toLink)
    (h' : D.IsProjectionOf K'.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    (hK' : ∀ i t, K'.framing i t 2 = 0 ∧ inner ℝ (K'.framing i t) (deriv (K'.toFun i) t) = 0) :
    K.IsotopicB K' :=
  ((h.isotopic_horizontalFramed hK).trans (h.horizontalFramed_isotopic h')).trans
    (h'.isotopic_horizontalFramed hK').symm

end PlaneDiagram

end Diagram
