/-
A hypersurface over a line, closed up by the sides and the bottom of a box.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.StraightDirections

/-!
# The closed-up hypersurface

Let `p : ℝ³ × ℝ² → ℝ²` be a continuous map that agrees with the projection outside a tube around the
plane, and also far below. The hypersurface `p₂ = b` leaves the tube as a horizontal hyperplane.
Here it is cut off at the walls of a large box and continued by these walls and the bottom of the
box, so that it becomes proper over the line of the first coordinate. Cut at both ends, on the right
by the first coordinate itself and on the left by `p₁`, it is compact.

## Main definitions

* `KirbySiebenmann.inside p b K`: the function that vanishes on the closed-up hypersurface and is
  negative inside it.
* `KirbySiebenmann.bend p b K c`: the same for the hypersurface that is also closed up on the right.

## Main results

* `KirbySiebenmann.isCompact_bend`: the part of the bent hypersurface where `-N ≤ p₁` is compact.
* `KirbySiebenmann.exists_isStraightAt_bend`, `KirbySiebenmann.isStraightPairAt_bend`,
  `KirbySiebenmann.isStraightPairAt_end`: straight directions for `p` give straight directions for
  these functions, since on the walls everything is standard.
* `KirbySiebenmann.exists_standard_below`: a map at bounded distance from the projection can be
  changed far below, so that it becomes the projection there.
-/

open Set Topology Filter

namespace KirbySiebenmann

/-- The function of the hypersurface `p₂ = b`, closed up by the sides and the bottom of a box. It is
negative inside. -/
def inside (p : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ) (b K : ℝ) (x : (Fin 3 → ℝ) × ℝ × ℝ) : ℝ :=
  max ((p x).2 - b) (max (‖x.1‖ - (K + 1)) (-(K + 1) - x.2.2))

section Inside

variable {p : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ} {b c C N K : ℝ} {x : (Fin 3 → ℝ) × ℝ × ℝ}

theorem continuous_inside (hp : Continuous p) : Continuous (inside p b K) := by
  unfold inside
  fun_prop

/-- At a point of the closed hypersurface that is not on the sides or the bottom the function is
`p₂ - b`. -/
theorem inside_eventuallyEq_top (hp : Continuous p) (hx : inside p b K x = 0)
    (h : ‖x.1‖ < K + 1 ∧ -(K + 1) < x.2.2) :
    (p x).2 = b ∧ inside p b K =ᶠ[𝓝 x] fun y => (p y).2 - b := by
  have h1 : max (‖x.1‖ - (K + 1)) (-(K + 1) - x.2.2) < 0 :=
    max_lt (by linarith [h.1]) (by linarith [h.2])
  have h2 : (p x).2 - b = 0 := by
    by_contra h2
    rcases max_choice ((p x).2 - b) (max (‖x.1‖ - (K + 1)) (-(K + 1) - x.2.2)) with h3 | h3
    · exact h2 (h3.symm.trans hx)
    · exact h1.ne (h3.symm.trans hx)
  refine ⟨by linarith, max_eventuallyEq_left (by fun_prop) (by fun_prop) (by rw [h2]; exact h1)⟩

/-- On the sides and the bottom everything is standard. -/
theorem eventually_eq_snd (hout : ∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p (z, s) = s)
    (h : ¬ (‖x.1‖ < K + 1 ∧ -(K + 1) < x.2.2)) : ∀ᶠ y in 𝓝 x, p y = y.2 := by
  rw [not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · have h1 : ContinuousAt (fun y : (Fin 3 → ℝ) × ℝ × ℝ => ‖y.1‖) x := by fun_prop
    filter_upwards [h1.eventually_mem (Ioi_mem_nhds (show K < ‖x.1‖ by linarith))] with y hy
    exact hout _ _ (.inl (le_of_lt hy))
  · have h1 : ContinuousAt (fun y : (Fin 3 → ℝ) × ℝ × ℝ => y.2.2) x := by fun_prop
    filter_upwards [h1.eventually_mem (Iio_mem_nhds (show x.2.2 < -K by linarith))] with y hy
    exact hout _ _ (.inr (le_of_lt hy))

/-- On the sides and the bottom the function and the first coordinate are straight. -/
theorem isStraightPairAt_side (hout : ∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p (z, s) = s) (hK : 0 < K)
    (hb : -K < b) (hx : inside p b K x = 0) (h : ¬ (‖x.1‖ < K + 1 ∧ -(K + 1) < x.2.2)) :
    IsStraightPairAt (inside p b K) (fun y => y.2.1) x := by
  have h1 := eventually_eq_snd hout h
  have h2 : inside p b K =ᶠ[𝓝 x]
      fun y => max (y.2.2 - b) (max (‖y.1‖ - (K + 1)) (-(K + 1) - y.2.2)) :=
    h1.mono fun y hy => by simp only [inside, hy]
  rw [h2.self_of_nhds] at hx
  obtain ⟨v, hv, hv'⟩ := exists_isStraightAt_box (by linarith) (by linarith) hx
  refine .congr ⟨v, (0, 1, 0), hv', .of_forall fun y => by simp, .of_forall fun y => by simp [hv],
    .of_forall fun y => by simp⟩ h2 .rfl

/-- The function of the closed-up hypersurface, cut off and closed up once more at the place `c` of
the first coordinate. -/
def bend (p : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ) (b K c : ℝ) (x : (Fin 3 → ℝ) × ℝ × ℝ) : ℝ :=
  max (inside p b K x) (x.2.1 - c)

/-- To the right of `p₁ = -N` the bent hypersurface is compact. -/
theorem isCompact_bend (hp : Continuous p) (hC : ∀ z s, ‖p (z, s) - s‖ ≤ C) :
    IsCompact {x | bend p b K c x = 0 ∧ -N - (p x).1 ≤ 0} := by
  have hi := continuous_inside (b := b) (K := K) hp
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_
    (s := Icc (fun _ => -(K + 1)) (fun _ => K + 1) ×ˢ Icc (-N - C) c ×ˢ Icc (-(K + 1)) (b + C)) ?_
  · refine .and ?_ ?_
    · exact isClosed_eq (hi.max (by fun_prop)) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  · rintro ⟨z, s⟩ ⟨h1, h2⟩
    have h3 := max_le_iff.1 h1.le
    have h4 := max_le_iff.1 h3.1
    have h5 := max_le_iff.1 h4.2
    have h6 := (norm_prod_le_iff.1 (hC z s))
    simp only [Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub, abs_le] at h6
    have h7 : ∀ i, |z i| ≤ K + 1 := fun i => (norm_le_pi_norm z i).trans (by linarith [h5.1])
    refine ⟨⟨fun i => (abs_le.1 (h7 i)).1, fun i => (abs_le.1 (h7 i)).2⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    all_goals simp only at *
    all_goals linarith [h3.2, h5.2, h6.1.1, h6.1.2, h6.2.1, h6.2.2, h4.1]

/-- Where `p₂` grows along a line, so does the function of the closed-up hypersurface. -/
theorem exists_isStraightAt_inside (hp : Continuous p)
    (hout : ∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p (z, s) = s) (hK : 0 < K) (hb : -K < b)
    (h1 : ∀ x, (p x).2 = b → ∃ v, IsStraightAt (fun y => (p y).2) x v 1)
    (hx : inside p b K x = 0) : ∃ v, IsStraightAt (inside p b K) x v 1 := by
  by_cases h : ‖x.1‖ < K + 1 ∧ -(K + 1) < x.2.2
  · obtain ⟨hb', he⟩ := inside_eventuallyEq_top hp hx h
    obtain ⟨v, hv⟩ := h1 x hb'
    exact ⟨v, (hv.sub_const b).congr he⟩
  · obtain ⟨v, -, hv, -⟩ := isStraightPairAt_side hout hK hb hx h
    exact ⟨v, hv⟩

/-- At the edge where the hypersurface is bent the two functions are coordinates. -/
theorem isStraightPairAt_bend (hp : Continuous p)
    (hout : ∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p (z, s) = s) (hK : 0 < K) (hb : -K < b)
    (h2 : ∀ x, (p x).2 = b → x.2.1 = c → IsStraightPairAt (fun y => (p y).2) (fun y => y.2.1) x)
    (hx : inside p b K x = 0) (hc : x.2.1 = c) :
    IsStraightPairAt (inside p b K) (fun y => y.2.1) x := by
  by_cases h : ‖x.1‖ < K + 1 ∧ -(K + 1) < x.2.2
  · obtain ⟨hb', he⟩ := inside_eventuallyEq_top hp hx h
    obtain ⟨v, w, h3, h4, h5, h6⟩ := h2 x hb' hc
    exact .congr ⟨v, w, h3.sub_const b, h4.sub_const b, h5, h6⟩ he .rfl
  · exact isStraightPairAt_side hout hK hb hx h

/-- At the left end, where `p₁ = -N`, the two functions are coordinates. -/
theorem isStraightPairAt_end (hp : Continuous p)
    (hout : ∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p (z, s) = s) (hK : 0 < K) (hb : -K < b)
    (h3 : ∀ x, p x = (-N, b) → IsStraightPairAt (fun y => (p y).2) (fun y => (p y).1) x)
    (hx : inside p b K x = 0) (hN : (p x).1 = -N) :
    IsStraightPairAt (inside p b K) (fun y => (p y).1) x := by
  by_cases h : ‖x.1‖ < K + 1 ∧ -(K + 1) < x.2.2
  · obtain ⟨hb', he⟩ := inside_eventuallyEq_top hp hx h
    obtain ⟨v, w, h4, h5, h6, h7⟩ := h3 x (Prod.ext hN hb')
    exact .congr ⟨v, w, h4.sub_const b, h5.sub_const b, h6, h7⟩ he .rfl
  · exact (isStraightPairAt_side hout hK hb hx h).congr .rfl
      ((eventually_eq_snd hout h).mono fun y hy => congrArg Prod.fst hy)

/-- Where `p₁ = -N`, the first coordinate is less than at the bend. -/
theorem fst_lt_of_fst_eq (hC : ∀ z s, ‖p (z, s) - s‖ ≤ C) (hc : C < c + N) (hx : (p x).1 = -N) :
    x.2.1 < c := by
  have h := (norm_prod_le_iff.1 (hC x.1 x.2)).1
  simp only [Real.norm_eq_abs, Prod.fst_sub, abs_le] at h
  linarith [h.1]

/-- Before the bend the bent hypersurface is the closed-up one. -/
theorem bend_eventuallyEq (hp : Continuous p) (hx : bend p b K c x = 0) (h : x.2.1 < c) :
    inside p b K x = 0 ∧ bend p b K c =ᶠ[𝓝 x] inside p b K := by
  have h1 : ¬ inside p b K x < 0 := fun h1 => (max_lt h1 (sub_neg.2 h)).ne hx
  have h2 : inside p b K x = 0 := le_antisymm ((le_max_left _ _).trans_eq hx) (not_lt.1 h1)
  exact ⟨h2, max_eventuallyEq_left (continuous_inside hp).continuousAt (by fun_prop)
    (by rw [h2]; exact sub_neg.2 h)⟩

/-- The function of the bent hypersurface grows along a line. -/
theorem exists_isStraightAt_bend (hp : Continuous p)
    (hout : ∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p (z, s) = s) (hK : 0 < K) (hb : -K < b)
    (h1 : ∀ x, (p x).2 = b → ∃ v, IsStraightAt (fun y => (p y).2) x v 1)
    (h2 : ∀ x, (p x).2 = b → x.2.1 = c → IsStraightPairAt (fun y => (p y).2) (fun y => y.2.1) x)
    (hx : bend p b K c x = 0) : ∃ v, IsStraightAt (bend p b K c) x v 1 := by
  rcases (sub_nonpos.1 ((le_max_right _ _).trans_eq hx)).lt_or_eq with h3 | h3
  · obtain ⟨h4, h5⟩ := bend_eventuallyEq hp hx h3
    obtain ⟨v, hv⟩ := exists_isStraightAt_inside hp hout hK hb h1 h4
    exact ⟨v, hv.congr h5⟩
  · rcases ((le_max_left _ _).trans_eq hx).lt_or_eq with h4 | h4
    · refine ⟨(0, 1, 0), .congr (f := fun y => y.2.1 - c) (.of_forall fun y => ?_)
        (max_eventuallyEq_right (continuous_inside hp).continuousAt (by fun_prop)
          (by rw [h3, sub_self]; exact h4))⟩
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      ring
    · obtain ⟨v, w, h5, h6, h7, h8⟩ := isStraightPairAt_bend hp hout hK hb h2 h4 h3
      refine ⟨v + w, .max ?_ (.sub_const ?_ c)⟩
      · simpa using h5.add_right h6
      · simpa using h7.add_right h8

/-- Let the closed-up hypersurface be the product of a space `M` and the line. Then the end
`p₁ = -N` of the bent hypersurface is `M`. -/
theorem nonempty_end_homeomorph {M : Type*} [TopologicalSpace M] (hp : Continuous p)
    (hC : ∀ z s, ‖p (z, s) - s‖ ≤ C) (hc : C < c + N)
    (e : {x // inside p b K x = 0} ≃ₜ M × ℝ) (he : ∀ x, (e x).2 = (p x.1).1) :
    Nonempty ({x : {x // bend p b K c x = 0 ∧ -N - (p x).1 ≤ 0} // -N - (p x.1).1 = 0} ≃ₜ M) := by
  have h1 (m : M) : (p (e.symm (m, -N)).1).1 = -N := by rw [← he, e.apply_symm_apply]
  have h2 (m : M) : bend p b K c (e.symm (m, -N)).1 = 0 := by
    show max _ _ = _
    rw [(e.symm (m, -N)).2]
    exact max_eq_left (sub_neg.2 (fst_lt_of_fst_eq hC hc (h1 m))).le
  have h3 (m : M) : -N - (p (e.symm (m, -N)).1).1 = 0 := by rw [h1, sub_self]
  have h4 {x} (h : bend p b K c x = 0) (h' : -N - (p x).1 = 0) : inside p b K x = 0 :=
    (bend_eventuallyEq hp h (fst_lt_of_fst_eq hC hc (by linarith))).1
  refine ⟨{
    toFun := fun x => (e ⟨x.1.1, h4 x.1.2.1 x.2⟩).1
    invFun := fun m => ⟨⟨(e.symm (m, -N)).1, h2 m, (h3 m).le⟩, h3 m⟩
    left_inv := fun x => Subtype.ext (Subtype.ext ?_)
    right_inv := fun m => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩
  have h5 : ((e ⟨x.1.1, h4 x.1.2.1 x.2⟩).1, -N) = e ⟨x.1.1, h4 x.1.2.1 x.2⟩ :=
    Prod.ext rfl (by rw [he]; linarith [x.2])
  show (e.symm _).1 = _
  rw [h5, e.symm_apply_apply]

end Inside

/-- A map at bounded distance from the projection, and equal to it outside a tube, agrees above some
height with a map that is the projection far below as well. -/
theorem exists_standard_below {p : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ} (hp : Continuous p) {R C K : ℝ}
    (hout : ∀ z s, R ≤ ‖z‖ → p (z, s) = s) (hC : ∀ z s, ‖p (z, s) - s‖ ≤ C) (hK : R ≤ K) :
    ∃ p' : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ, Continuous p' ∧
      (∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p' (z, s) = s) ∧ (∀ z s, ‖p' (z, s) - s‖ ≤ C) ∧
      ∀ x, C - K ≤ x.2.2 → p' x = p x := by
  let θ : (Fin 3 → ℝ) × ℝ × ℝ → ℝ := fun x => max 0 (x.2.2 + K)
  have hθ (x) : 0 ≤ θ x := le_max_left _ _
  have hC' (x : (Fin 3 → ℝ) × ℝ × ℝ) : |(p x).1 - x.2.1| ≤ C ∧ |(p x).2 - x.2.2| ≤ C :=
    norm_prod_le_iff.1 (hC x.1 x.2)
  have h1 (r d : ℝ) (hr : 0 ≤ r) : |max (-r) (min r d)| ≤ |d| := by
    rw [abs_le]
    constructor
    · exact le_max_of_le_right (le_min ((neg_nonpos.2 (abs_nonneg d)).trans hr) (neg_abs_le d))
    · exact max_le ((neg_nonpos.2 hr).trans (abs_nonneg d))
        ((min_le_right _ _).trans (le_abs_self d))
  have h2 (r d : ℝ) (hr : |d| ≤ r) : max (-r) (min r d) = d := by
    rw [min_eq_right (abs_le.1 hr).2, max_eq_right (abs_le.1 hr).1]
  refine ⟨fun x => x.2 + (max (-θ x) (min (θ x) ((p x).1 - x.2.1)),
    max (-θ x) (min (θ x) ((p x).2 - x.2.2))), by fun_prop, fun z s h => ?_, fun z s => ?_,
    fun x hx => ?_⟩
  · rcases h with h | h
    · have h3 := hout z s (hK.trans h)
      simp [h3, hθ]
    · have h3 : θ (z, s) = 0 := max_eq_left (by linarith)
      simp [h3]
  · simp only [add_sub_cancel_left]
    exact norm_prod_le_iff.2 ⟨(h1 _ _ (hθ _)).trans (hC' (z, s)).1,
      (h1 _ _ (hθ _)).trans (hC' (z, s)).2⟩
  · have h3 : C ≤ θ x := le_max_of_le_right (by linarith)
    simp only [h2 _ _ ((hC' x).1.trans h3), h2 _ _ ((hC' x).2.trans h3)]
    exact Prod.ext (by simp) (by simp)

end KirbySiebenmann
