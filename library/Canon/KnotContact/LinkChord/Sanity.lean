/-
Tests of the link of a conormal torus and a fibre sphere, its chords and their degrees.
-/
import Canon.KnotContact.LinkChord
import Canon.KnotContact.Conormal.Sanity
import Canon.KnotContact.CylindricalStructure.Sanity
import Canon.Lemmas.Checks.KnotContact.LagrangianProjection
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests of the chords of `Λ_K ∪ Λ_p`

An ellipse with a point on its axis, an ellipse with a point at a centre of curvature, and the
round circle.
-/

noncomputable section

namespace KnotContact.LinkChordSanity

open scoped RealInnerProductSpace ContDiff Manifold
open Real ConormalSanity StructureModels

variable {K : SpaceKnot} {p : Space}

/-! ### The fibre sphere -/

/-- The fibre sphere is the image of the unit sphere. -/
theorem unitFibre_eq_image (p : Space) :
    unitFibre p = (fun v => ((p, v) : Phase)) '' Metric.sphere 0 1 := by
  ext ⟨q, v⟩
  simp [unitFibre, and_comm, eq_comm]

/-- A unit covector at `p` lies on it. -/
theorem mem_unitFibre : ((!₂[0, 0, 1], !₂[1, 0, 0]) : Phase) ∈ unitFibre !₂[0, 0, 1] :=
  ⟨rfl, norm_vec_eq_one (by ring)⟩

/-- Neither a covector of another length nor one at another point does. -/
theorem not_mem_unitFibre (p : Space) : ((p, 0) : Phase) ∉ unitFibre p ∧
    ((p, (2 : ℝ) • !₂[1, 0, 0]) : Phase) ∉ unitFibre p ∧
    ((!₂[1, 0, 0], !₂[1, 0, 0]) : Phase) ∉ unitFibre !₂[0, 0, 1] := by
  refine ⟨fun h => by simpa using h.2, fun h => ?_, fun h => ?_⟩
  · have := h.2
    rw [norm_smul, norm_vec_eq_one (by ring)] at this
    norm_num at this
  · simpa using congrArg (fun v : Space => v 0) h.1

/-- The cone over it consists of its positive multiples. -/
theorem mem_fibreCone_iff (p : Space) (x : Phase) :
    x ∈ fibreCone p ↔ x.2 ≠ 0 ∧ (x.1, ‖x.2‖⁻¹ • x.2) ∈ unitFibre p := by
  refine ⟨fun h => ⟨h.2, h.1, ?_⟩, fun h => ⟨h.2.1, h.1⟩⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h.2)]

/-! ### Chords in general -/

/-- There is no chord from the fibre to itself. -/
theorem not_fibre_to_fibre (c : LinkChord K p) :
    ¬ (c.start ∈ unitFibre p ∧ c.finish ∈ unitFibre p) := by
  rintro ⟨⟨h1, h2⟩, h3, -⟩
  simp only [LinkChord.finish, reebFlow, h1] at h3
  rw [add_eq_left, smul_eq_zero] at h3
  rcases h3 with h | h
  · exact c.length_pos.ne' h
  · simp [h] at h2

/-- Off the knot the three kinds are exhaustive and exclusive. -/
theorem kinds (hp : ∀ s, K 0 s ≠ p) (c : LinkChord K p) :
    (c.IsPure ∨ c.IsToKnot ∨ c.IsFromKnot) ∧ ¬ (c.IsPure ∧ c.IsToKnot) ∧
      ¬ (c.IsPure ∧ c.IsFromKnot) ∧ ¬ (c.IsToKnot ∧ c.IsFromKnot) := by
  have hd : ∀ x, x ∈ unitConormal K → x ∉ unitFibre p := fun x hx hf => by
    obtain ⟨s, hs, -⟩ := hx
    exact hp s (hs.trans hf.1)
  have hff := not_fibre_to_fibre c
  refine ⟨?_, fun h => hd _ h.1.1 h.2.1, fun h => hd _ h.1.2 h.2.2, fun h => hd _ h.2.1 h.1.1⟩
  rcases c.start_mem with h1 | h1 <;> rcases c.finish_mem with h2 | h2
  exacts [Or.inl ⟨h1, h2⟩, Or.inr (Or.inr ⟨h1, h2⟩), Or.inr (Or.inl ⟨h1, h2⟩),
    (hff ⟨h1, h2⟩).elim]

/-- A segment from `p` that is normal to the knot at its end gives a chord in each direction. -/
theorem exists_mixed (hp : ∀ s, K 0 s ≠ p) {s : ℝ} (hs : ⟪K 0 s - p, deriv (K 0) s⟫ = 0) :
    (∃ c : LinkChord K p, c.IsToKnot ∧ c.finish.1 = K 0 s ∧ c.length = ‖K 0 s - p‖) ∧
      ∃ c : LinkChord K p, c.IsFromKnot ∧ c.start.1 = K 0 s ∧ c.length = ‖K 0 s - p‖ := by
  have h0 : ‖K 0 s - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hp s))
  have hpos : 0 < ‖K 0 s - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  set v := ‖K 0 s - p‖⁻¹ • (K 0 s - p) with hv
  have hn : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have ho : ⟪v, deriv (K 0) s⟫ = 0 := by rw [hv, real_inner_smul_left, hs, mul_zero]
  have hl : ‖K 0 s - p‖ • v = K 0 s - p := by
    rw [hv, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hK : ((K 0 s, v) : Phase) ∈ unitConormal K := ⟨s, rfl, hn, ho⟩
  have hK' : ((K 0 s, -v) : Phase) ∈ unitConormal K := neg_mem_unitConormal K hK
  have hF : reebFlow ‖K 0 s - p‖ (p, v) = (K 0 s, v) := by simp [reebFlow, hl]
  have hF' : reebFlow ‖K 0 s - p‖ (K 0 s, -v) = (p, -v) := by
    simp [reebFlow, hl]
  have hf : ((p, v) : Phase) ∈ unitFibre p := ⟨rfl, hn⟩
  have hf' : ((p, -v) : Phase) ∈ unitFibre p := ⟨rfl, by simpa using hn⟩
  exact ⟨⟨⟨(p, v), _, hpos, Or.inr hf, Or.inl (by rw [hF]; exact hK)⟩,
      ⟨hf, show reebFlow _ _ ∈ _ by rw [hF]; exact hK⟩,
      by simp [LinkChord.finish, hF], rfl⟩,
    ⟨⟨(K 0 s, -v), _, hpos, Or.inl hK', Or.inr (by rw [hF']; exact hf')⟩,
      ⟨hK', show reebFlow _ _ ∈ _ by rw [hF']; exact hf'⟩, rfl, rfl⟩⟩

/-- A chord to `K` from `p` is the segment to a critical point of the distance from `p`. -/
theorem foot_of_toKnot (c : LinkChord K p) (h : c.IsToKnot) :
    ∃ s, K 0 s = c.finish.1 ∧ ⟪K 0 s - p, deriv (K 0) s⟫ = 0 ∧ ‖K 0 s - p‖ = c.length := by
  obtain ⟨⟨h1, h2⟩, s, hs, -, ho⟩ := h
  have key : c.finish.1 - c.start.1 = c.length • c.start.2 := by
    simp [LinkChord.finish, reebFlow]
  have hd : K 0 s - p = c.length • c.start.2 := by simpa [hs, h1] using key
  refine ⟨s, hs, ?_, ?_⟩
  · rw [hd, real_inner_smul_left]
    exact mul_eq_zero_of_right _ ho
  · rw [hd, norm_smul, h2, mul_one, Real.norm_of_nonneg c.length_pos.le]

/-- A chord to `p` from `K` is the reverse segment. -/
theorem foot_of_fromKnot (c : LinkChord K p) (h : c.IsFromKnot) :
    ∃ s, K 0 s = c.start.1 ∧ ⟪K 0 s - p, deriv (K 0) s⟫ = 0 ∧ ‖K 0 s - p‖ = c.length := by
  obtain ⟨⟨s, hs, hn, ho⟩, h1, -⟩ := h
  have key : c.start.1 - c.finish.1 = (-c.length) • c.start.2 := by
    simp [LinkChord.finish, reebFlow]
  have hd : K 0 s - p = (-c.length) • c.start.2 := by simpa [hs, h1] using key
  refine ⟨s, hs, ?_, ?_⟩
  · rw [hd, real_inner_smul_left, ho, mul_zero]
  · rw [hd, norm_smul, hn, mul_one, norm_neg, Real.norm_of_nonneg c.length_pos.le]

/-- The number `footHessian` is the second derivative of half the squared distance. -/
theorem footHessian_eq_deriv (K : SpaceKnot) (p : Space) (s : ℝ) :
    footHessian K p (K 0 s) = deriv (deriv fun u => ‖K 0 u - p‖ ^ 2 / 2) s := by
  obtain ⟨k, hk⟩ := parameter_congr K s
  have p1 := periodic_deriv (K.periodic 0)
  have p2 := periodic_deriv p1
  have hK : ∀ u, HasDerivAt (K 0) (deriv (K 0) u) u := fun u =>
    ((K.contDiff 0).differentiable (by simp) u).hasDerivAt
  have hK' : HasDerivAt (deriv (K 0)) (deriv (deriv (K 0)) s) s :=
    (((contDiff_infty_iff_deriv.1 (K.contDiff 0)).2).differentiable (by simp) s).hasDerivAt
  have h1 : deriv (fun u => ‖K 0 u - p‖ ^ 2 / 2) = fun u => ⟪K 0 u - p, deriv (K 0) u⟫ := by
    funext u
    exact (((hK u).sub_const p).norm_sq.div_const 2).deriv.trans (by ring)
  rw [h1, (((hK s).sub_const p).inner ℝ hK').deriv, footHessian]
  simp only [hk, p1.int_mul k s, p2.int_mul k s]
  ring

/-- The degree of a pure chord is that of the chord of the torus. -/
theorem degree_pure (c : LinkChord K p) (h : c.IsPure) :
    c.degree = (c.toReebChord h).degree := by
  rw [LinkChord.degree, dif_pos h]

/-- Degrees lie in `{0, 1, 2}`, `{0, 1}` and `{1, 2}`. -/
theorem degree_range (hp : ∀ s, K 0 s ≠ p) (c : LinkChord K p) :
    (c.IsPure → c.degree ≤ 2) ∧ (c.IsToKnot → c.degree ≤ 1) ∧
      (c.IsFromKnot → 1 ≤ c.degree ∧ c.degree ≤ 2) := by
  obtain ⟨-, h1, h2, h3⟩ := kinds hp c
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [degree_pure c h]
    exact degree_le_two K _
  · rw [LinkChord.degree, dif_neg fun g => h1 ⟨g, h⟩, if_neg fun g => h3 ⟨h, g⟩]
    split_ifs <;> omega
  · rw [LinkChord.degree, dif_neg fun g => h2 ⟨g, h⟩, if_pos h]
    split_ifs <;> omega

/-- Turning a mixed chord about raises its degree by one when it then goes to `p`. -/
theorem degree_fromKnot_eq (hp : ∀ s, K 0 s ≠ p) {c d : LinkChord K p} (hc : c.IsToKnot)
    (hd : d.IsFromKnot) (h : c.finish.1 = d.start.1) : d.degree = c.degree + 1 := by
  obtain ⟨-, h1, -, h3⟩ := kinds hp c
  obtain ⟨-, -, g2, -⟩ := kinds hp d
  rw [LinkChord.degree, LinkChord.degree, dif_neg fun g => g2 ⟨g, hd⟩, if_pos hd,
    dif_neg fun g => h1 ⟨g, hc⟩, if_neg fun g => h3 ⟨hc, g⟩, h]
  split_ifs <;> rfl

/-! ### An ellipse and a point on its axis -/

/-- A point on the axis of the ellipse, off it. -/
theorem ellipse_off (s : ℝ) : ellipse 0 s ≠ !₂[0, 0, 1] := fun h => by
  have := congrArg (fun v : Space => v 2) h
  simp [ellipse_apply] at this

/-- The critical points are the vertices. -/
theorem ellipse_foot_iff (s : ℝ) :
    ⟪ellipse 0 s - !₂[0, 0, 1], deriv (ellipse 0) s⟫ = 0 ↔ sin s * cos s = 0 := by
  rw [deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, inner_vec]
  constructor <;> intro h <;> nlinarith

/-- The second derivative at a point of the ellipse. -/
theorem ellipse_footHessian (s : ℝ) :
    footHessian ellipse !₂[0, 0, 1] (ellipse 0 s) = 3 * (sin s ^ 2 - cos s ^ 2) := by
  obtain ⟨k, hk⟩ := parameter_congr ellipse s
  have p1 := periodic_deriv (ellipse.periodic 0)
  have p2 := periodic_deriv p1
  rw [footHessian]
  simp only [hk, p1.int_mul k s, p2.int_mul k s]
  rw [deriv_deriv_ellipse, deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, inner_vec,
    inner_vec]
  ring

/-- The chords to the knot from the axis point: degree one at the ends of the long axis, zero at
those of the short one. -/
theorem degree_toKnot :
    (∀ c : LinkChord ellipse !₂[0, 0, 1], c.IsToKnot → c.finish.1 = !₂[2, 0, 0] → c.degree = 1) ∧
    ∀ c : LinkChord ellipse !₂[0, 0, 1], c.IsToKnot → c.finish.1 = !₂[0, 1, 0] →
      c.degree = 0 := by
  constructor <;> intro c hc he <;>
    obtain ⟨-, h1, -, h3⟩ := kinds ellipse_off c
  · rw [LinkChord.degree, dif_neg fun g => h1 ⟨g, hc⟩, if_neg fun g => h3 ⟨hc, g⟩, he,
      show (!₂[2, 0, 0] : Space) = ellipse 0 0 by simp [ellipse_apply], ellipse_footHessian]
    norm_num
  · rw [LinkChord.degree, dif_neg fun g => h1 ⟨g, hc⟩, if_neg fun g => h3 ⟨hc, g⟩, he,
      show (!₂[0, 1, 0] : Space) = ellipse 0 (π / 2) by simp [ellipse_apply], ellipse_footHessian]
    norm_num

/-- The chords from the knot to the axis point: degree two at the ends of the long axis, one at
those of the short one. -/
theorem degree_fromKnot :
    (∀ c : LinkChord ellipse !₂[0, 0, 1], c.IsFromKnot → c.start.1 = !₂[2, 0, 0] → c.degree = 2) ∧
    ∀ c : LinkChord ellipse !₂[0, 0, 1], c.IsFromKnot → c.start.1 = !₂[0, 1, 0] →
      c.degree = 1 := by
  constructor <;> intro c hc he <;>
    obtain ⟨-, -, h2, -⟩ := kinds ellipse_off c
  · rw [LinkChord.degree, dif_neg fun g => h2 ⟨g, hc⟩, if_pos hc, he,
      show (!₂[2, 0, 0] : Space) = ellipse 0 0 by simp [ellipse_apply], ellipse_footHessian]
    norm_num
  · rw [LinkChord.degree, dif_neg fun g => h2 ⟨g, hc⟩, if_pos hc, he,
      show (!₂[0, 1, 0] : Space) = ellipse 0 (π / 2) by simp [ellipse_apply], ellipse_footHessian]
    norm_num

/-- All four mixed chords at these vertices exist. -/
theorem exists_mixed_ellipse :
    (∃ c : LinkChord ellipse !₂[0, 0, 1], c.IsToKnot ∧ c.finish.1 = !₂[2, 0, 0]) ∧
    (∃ c : LinkChord ellipse !₂[0, 0, 1], c.IsToKnot ∧ c.finish.1 = !₂[0, 1, 0]) ∧
    (∃ c : LinkChord ellipse !₂[0, 0, 1], c.IsFromKnot ∧ c.start.1 = !₂[2, 0, 0]) ∧
    ∃ c : LinkChord ellipse !₂[0, 0, 1], c.IsFromKnot ∧ c.start.1 = !₂[0, 1, 0] := by
  have h0 := exists_mixed ellipse_off ((ellipse_foot_iff 0).2 (by simp))
  have h1 := exists_mixed ellipse_off ((ellipse_foot_iff (π / 2)).2 (by simp))
  obtain ⟨⟨a, a1, a2, -⟩, b, b1, b2, -⟩ := h0
  obtain ⟨⟨c, c1, c2, -⟩, d, d1, d2, -⟩ := h1
  exact ⟨⟨a, a1, by simpa [ellipse_apply] using a2⟩, ⟨c, c1, by simpa [ellipse_apply] using c2⟩,
    ⟨b, b1, by simpa [ellipse_apply] using b2⟩, ⟨d, d1, by simpa [ellipse_apply] using d2⟩⟩

/-- The long axis is a pure chord of degree two. -/
theorem exists_pure_ellipse :
    ∃ c : LinkChord ellipse !₂[0, 0, 1], c.IsPure ∧ c.degree = 2 := by
  obtain ⟨⟨c, hc⟩, -⟩ := exists_axes
  refine ⟨⟨c.start, c.length, c.length_pos, Or.inl c.start_mem, Or.inl c.finish_mem⟩,
    ⟨c.start_mem, c.finish_mem⟩, ?_⟩
  rw [degree_pure _ ⟨c.start_mem, c.finish_mem⟩]
  exact degree_long_axis _ hc

/-- With the point beyond the end of the long axis, the chord to it through the whole axis has
degree two and the short one from it degree zero. -/
theorem degree_beyond_axis :
    (∀ c : LinkChord ellipse !₂[3, 0, 0], c.start = (!₂[-2, 0, 0], !₂[1, 0, 0]) → c.length = 5 →
      c.degree = 2) ∧
    ∀ c : LinkChord ellipse !₂[3, 0, 0], c.start = (!₂[3, 0, 0], !₂[-1, 0, 0]) → c.length = 1 →
      c.degree = 0 := by
  have hp : ∀ s, ellipse 0 s ≠ !₂[3, 0, 0] := fun s h => by
    have := congrArg (fun v : Space => v 0) h
    simp [ellipse_apply] at this
    linarith [cos_le_one s]
  have hK : ∀ x : Phase, x.1 = !₂[3, 0, 0] → x ∉ unitConormal ellipse := fun x hx => by
    rintro ⟨s, hs, -⟩
    exact hp s (hs.trans hx)
  have hH : ∀ s, footHessian ellipse !₂[3, 0, 0] (ellipse 0 s) =
      3 * (sin s ^ 2 - cos s ^ 2) + 6 * cos s := fun s => by
    obtain ⟨k, hk⟩ := parameter_congr ellipse s
    have p1 := periodic_deriv (ellipse.periodic 0)
    have p2 := periodic_deriv p1
    rw [footHessian]
    simp only [hk, p1.int_mul k s, p2.int_mul k s]
    rw [deriv_deriv_ellipse, deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, inner_vec,
      inner_vec]
    ring
  constructor <;> intro c hs hl
  · have hf : c.finish = (!₂[3, 0, 0], !₂[1, 0, 0]) := by
      rw [LinkChord.finish, hs, hl, reebFlow]
      refine Prod.ext ?_ rfl
      ext i
      fin_cases i <;> norm_num
    have hF : c.IsFromKnot := ⟨hs ▸ ⟨π, by simp [ellipse_apply], norm_vec_eq_one (by ring), by
      rw [deriv_ellipse, inner_vec]; simp⟩, hf ▸ ⟨rfl, norm_vec_eq_one (by ring)⟩⟩
    rw [LinkChord.degree, dif_neg fun g => hK _ (by rw [hf]) g.2, if_pos hF, hs,
      show (!₂[-2, 0, 0] : Space) = ellipse 0 π by simp [ellipse_apply], hH]
    norm_num
  · have hf : c.finish = (!₂[2, 0, 0], !₂[-1, 0, 0]) := by
      rw [LinkChord.finish, hs, hl, reebFlow]
      refine Prod.ext ?_ rfl
      ext i
      fin_cases i <;> norm_num
    rw [LinkChord.degree, dif_neg fun g => hK _ (by rw [hs]) g.1,
      if_neg fun g => hK _ (by rw [hs]) g.1, hf,
      show (!₂[2, 0, 0] : Space) = ellipse 0 0 by simp [ellipse_apply], hH]
    norm_num

/-! ### General position -/

open Checks.LagrangianProjection in
/-- **General position for the Lagrangian projection**: the point is off the knot, the projection
takes no value at three points of the link, and its double points are transverse. -/
theorem nondegenerate_iff_projection (K : SpaceKnot) (p : Space) :
    HasNondegenerateLinkChords K p ↔ (∀ s, K 0 s ≠ p) ∧
      (∀ x ∈ unitConormal K ∪ unitFibre p, ∀ y ∈ unitConormal K ∪ unitFibre p,
        ∀ z ∈ unitConormal K ∪ unitFibre p,
          projection x = projection y → projection x = projection z → x = y ∨ x = z ∨ y = z) ∧
      HasTransverseDoublePoints (unitConormal K ∪ unitFibre p) := by
  have hn {x : Phase} (hx : x ∈ unitConormal K ∪ unitFibre p) : ‖x.2‖ = 1 :=
    hx.elim (fun ⟨_, _, h, _⟩ => h) And.right
  refine ⟨fun h => ⟨h.notMem, fun x hx y hy z hz hxy hxz => ?_,
    (hasMorseLinkChords_iff h.notMem).1 h.hasMorseLinkChords⟩, fun ⟨hp, h, hT⟩ =>
      ((hasMorseLinkChords_iff hp).2 hT).nondegenerate fun x =>
        encard_inter_range_le_two fun {u v w} hu hv hw huv huw => ?_⟩
  · by_contra hne
    simp only [not_or] at hne
    refine absurd ((Set.encard_le_encard ?_).trans (h.encard_le_two x))
      (by rw [Set.encard_eq_three.2 ⟨x, y, z, hne.1, hne.2.1, hne.2.2, rfl⟩]; decide)
    obtain ⟨a, ha⟩ := (projection_eq_iff (hn hx)).1 hxy
    obtain ⟨b, hb⟩ := (projection_eq_iff (hn hx)).1 hxz
    rintro _ (rfl | rfl | rfl)
    exacts [⟨hx, 0, by simp [reebFlow]⟩, ⟨hy, a, ha.symm⟩, ⟨hz, b, hb.symm⟩]
  · have hx0 : x.2 ≠ 0 := norm_ne_zero_iff.1 ((hn (x := reebFlow u x) hu).trans_ne one_ne_zero)
    have hinj {a b : ℝ} (hab : reebFlow a x = reebFlow b x) : a = b :=
      smul_left_injective ℝ hx0 (add_left_cancel (congrArg Prod.fst hab))
    have hpr (t : ℝ) : projection (reebFlow u x) = projection (reebFlow t x) :=
      (projection_eq_iff (hn hu)).2 ⟨t - u, by rw [reebFlow_reebFlow, sub_add_cancel]⟩
    rcases h _ hu _ hv _ hw (hpr v) (hpr w) with e | e | e
    exacts [absurd (hinj e) huv.ne, absurd (hinj e) huw.ne, hinj e]

/-- The link is in general position exactly if the torus is, the point lies neither on the knot nor
on a line that meets the knot at right angles twice, and the distance to it is a Morse function on
the knot. -/
theorem nondegenerate_iff_normals (K : SpaceKnot) (p : Space) :
    HasNondegenerateLinkChords K p ↔ HasNondegenerateChords K ∧ (∀ s, K 0 s ≠ p) ∧
      (∀ (c : ReebChord K) (l : ℝ), c.start.1 + l • c.start.2 ≠ p) ∧
      ∀ s, ⟪K 0 s - p, deriv (K 0) s⟫ = 0 → deriv (deriv fun u => ‖K 0 u - p‖ ^ 2 / 2) s ≠ 0 := by
  simp only [← footHessian_eq_deriv]
  refine ⟨fun h => ⟨h.hasNondegenerateChords, h.notMem, fun c l hl => ?_, h.mixed⟩,
    fun ⟨hK, hp, hl, hm⟩ => ⟨hp, HasSimpleLines.encard_le_two (HasSimpleLines.union_unitFibre
      (fun x hx σ τ hσ hτ h h' => congrArg ReebChord.length
        (hK.start_injective (a₁ := ⟨x, σ, hσ, hx, h⟩) (a₂ := ⟨x, τ, hτ, hx, h'⟩) rfl)) hl),
      hK.det_ne_zero, hm⟩⟩
  have hf : reebFlow l c.start ∈ unitFibre p := ⟨hl, let ⟨_, _, h, _⟩ := c.start_mem; h⟩
  have hne {x : Phase} (hx : x ∈ unitConormal K) : x ≠ reebFlow l c.start := fun e =>
    let ⟨s, hs, _⟩ := hx
    h.notMem s (hs.trans ((congrArg Prod.fst e).trans hl))
  have h12 : c.start ≠ c.finish := fun e => by
    obtain ⟨s, t, hs, ht, hst, -⟩ := binormal_of_chord K c
    exact hst (hs.trans ((congrArg Prod.fst e).trans ht.symm))
  refine absurd ((Set.encard_le_encard ?_).trans (h.encard_le_two c.start))
    (by rw [Set.encard_eq_three.2 ⟨_, _, _, h12, hne c.start_mem, hne c.finish_mem, rfl⟩]; decide)
  rintro _ (rfl | rfl | rfl)
  exacts [⟨.inl c.start_mem, 0, by simp [reebFlow]⟩, ⟨.inl c.finish_mem, _, rfl⟩,
    ⟨.inr hf, l, rfl⟩]

/-- The ellipse and its axis point are in general position. -/
theorem nondegenerate_ellipse_point : HasNondegenerateLinkChords ellipse !₂[0, 0, 1] := by
  refine (nondegenerate_iff_normals _ _).2 ⟨nondegenerate_ellipse, ellipse_off, fun c l h => ?_,
    fun s hs => ?_⟩
  · obtain ⟨s, t, hs, ht, -⟩ := ellipse_chord_ends c
    have h0 : c.start.1 2 = 0 := by simp [← hs, ellipse_apply]
    have ht' : ellipse 0 t = c.start.1 + c.length • c.start.2 := ht
    have h1 : c.start.2 2 = 0 := by
      simpa [ellipse_apply, h0, c.length_pos.ne'] using congrArg (fun v : Space => v 2) ht'
    simpa [h0, h1] using congrArg (fun v : Space => v 2) h
  · rw [← footHessian_eq_deriv, ellipse_footHessian]
    have h := sin_sq_add_cos_sq s
    rcases mul_eq_zero.1 ((ellipse_foot_iff s).1 hs) with e | e <;> rw [e] at h ⊢ <;> nlinarith

/-- **Double points**: the ellipse and its centre are not in general position, for the long axis meets
this link in three points; but the torus is, and the distance to the centre is a Morse function. -/
theorem not_nondegenerate_ellipse_zero : ¬ HasNondegenerateLinkChords ellipse 0 ∧
    HasNondegenerateChords ellipse ∧ (∀ s, ellipse 0 s ≠ 0) ∧
      ∀ s, ⟪ellipse 0 s - 0, deriv (ellipse 0) s⟫ = 0 → footHessian ellipse 0 (ellipse 0 s) ≠ 0 := by
  refine ⟨fun h => ?_, nondegenerate_ellipse, fun s h => ?_, fun s hs => ?_⟩
  · obtain ⟨⟨c, -⟩, -⟩ := exists_axes
    obtain ⟨s, t, hs, ht, h1, h2, -⟩ := ellipse_chord_ends c
    have e : c.start.1 + c.length • c.start.2 = -c.start.1 := by
      refine (ht.symm : c.finish.1 = _).trans ?_
      rw [← hs, ellipse_apply, ellipse_apply, h1, h2]
      ext i
      fin_cases i <;> simp
    exact ((nondegenerate_iff_normals _ _).1 h).2.2.1 c (c.length / 2) (by
      rw [div_eq_inv_mul, mul_smul, eq_sub_of_add_eq' e]
      module)
  · have a := congrArg (fun v : Space => v 0) h
    have b := congrArg (fun v : Space => v 1) h
    simp [ellipse_apply] at a b
    nlinarith [sin_sq_add_cos_sq s]
  · have h := sin_sq_add_cos_sq s
    rw [sub_zero, deriv_ellipse, ellipse_apply, inner_vec] at hs
    rw [footHessian, (deriv_parameter ellipse s).1, (deriv_parameter ellipse s).2, sub_zero,
      deriv_deriv_ellipse, deriv_ellipse, ellipse_apply, inner_vec, inner_vec]
    rcases mul_eq_zero.1 (show sin s * cos s = 0 by linarith) with e | e <;> rw [e] at h ⊢ <;>
      nlinarith

/-- A point over a centre of curvature of the ellipse gives a degenerate mixed chord. -/
theorem not_nondegenerate_centre : ¬ HasNondegenerateLinkChords ellipse !₂[3 / 2, 0, 1] :=
  fun h => h.mixed 0
    (by rw [deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, inner_vec]; simp)
    (by
      rw [footHessian, (deriv_parameter ellipse 0).1, (deriv_parameter ellipse 0).2,
        deriv_deriv_ellipse, deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, inner_vec,
        inner_vec]
      norm_num)

/-- A point on the knot is not allowed. -/
theorem not_nondegenerate_onKnot : ¬ HasNondegenerateLinkChords ellipse !₂[2, 0, 0] :=
  fun h => h.notMem 0 (by simp [ellipse_apply])

/-- The round circle is degenerate for every point. -/
theorem not_nondegenerate_circle (p : Space) : ¬ HasNondegenerateLinkChords Knot.unknot p :=
  fun h => not_nondegenerate_unknot h.hasNondegenerateChords

/-! ### The frame of the cone -/

/-- At the fibre the frame is vertical. -/
theorem linkFrame_fibre (x : Phase) (hx : x.1 = p) (v : Fin 3 → ℝ) :
    linkFrame K p x v = (0, -(‖x.2‖ • (EuclideanSpace.equiv (Fin 3) ℝ).symm v)) := by
  simp [linkFrame, hx]

/-- Away from it, it is the frame of the cone over the torus. -/
theorem linkFrame_torus (x : Phase) (hx : x.1 ≠ p) : linkFrame K p x = coneFrame K x := by
  simp [linkFrame, hx]

/-- In the standard structure the fibre gives the imaginary axes, positively: the determinant of
the boundary condition is `-i`. -/
theorem linkCondition_fibre (x : Phase) (hx : x.1 = p) (h0 : x.2 ≠ 0) (v : Fin 3 → ℝ) :
    linkCondition K p standard x v = fun i => Complex.I * v i := by
  have hinj := CylindricalStructureSanity.injective_complexFrame
    CylindricalStructureSanity.isCylindrical_standard h0
  set e := (complexFrame standard x).toLinearMap.linearEquivOfInjective hinj
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]) with he
  have hF : complexFrame standard x = (e.toContinuousLinearEquiv : Vec →L[ℝ] Phase) := by
    ext a <;> rfl
  have key : complexFrame standard x (fun i => Complex.I * v i) = linkFrame K p x v := by
    rw [linkFrame_fibre x hx]
    refine Prod.ext ?_ ?_ <;> ext i <;>
      simp [complexFrame, horizontalRe, horizontalIm, standard_apply]
  rw [linkCondition, ContinuousLinearMap.comp_apply, ← key, hF,
    ContinuousLinearMap.inverse_equiv]
  simp

end KnotContact.LinkChordSanity

end
