/-
The discs of a diagram of the solid torus with an α-circle.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.StabilisedPieces
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Torus

/-!
# The discs of the stabilised diagram

In the solid torus with a tunnel the disc across the tunnel bounds the α-circle, and two discs of
the drilled inner torus bound the β-circles: a meridian disc, and the half of another one between
the tunnel and the inner side of the annulus.

## Main definitions

* `BorderedFloer.BorderedDiagramTest.stabilisedAlpha`,
  `BorderedFloer.BorderedDiagramTest.stabilisedBeta`: the circles.

## Main results

* `BorderedFloer.BorderedDiagramTest.tunnelDisc_spec`,
  `BorderedFloer.BorderedDiagramTest.stabilised_upper_bounds`: their discs.
-/

open Set Topology Metric

namespace BorderedFloer.BorderedDiagramTest

open SolidTorus

noncomputable section

/-- Points near the tunnel have negative abscissa and an angle in the right half of the circle. -/
theorem near_tunnel {p : Space} (h : ‖ringCoord p - 1‖ < 5 / 8) :
    abscissa p < 0 ∧ 0 < (p.2 : ℂ).re := by
  constructor
  · by_contra! h0
    have h1 := norm_sub_norm_le (ringCoord p) 1
    rw [norm_ringCoord, ringRadius_eq (by linarith), norm_one] at h1
    linarith
  · by_contra! h0
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (ringCoord p - 1))).1
    rw [ringCoord, Complex.sub_re, Complex.re_ofReal_mul, Complex.one_re] at h1
    have := mul_nonpos_of_nonneg_of_nonpos (ringRadius_pos (abscissa p)).le h0
    rw [ringCoord] at h
    linarith

theorem continuousOn_ringPoint {α : Type*} [TopologicalSpace α] {q : α → ℂ} {y : α → ℝ} {s : Set α}
    (hq : ContinuousOn q s) (hy : ContinuousOn y s) (hs : ∀ a ∈ s, q a ∈ Complex.slitPlane) :
    ContinuousOn (fun a => ringPoint (q a) (y a)) s := by
  have h : ContinuousOn (fun a => (q a).arg) s := fun a ha =>
    (Complex.continuousAt_arg (hs a ha)).comp_continuousWithinAt (hq a ha)
  exact continuous_boxPoint.comp_continuousOn (f := fun a =>
    ((8 * ‖q a‖ - 13) / 11, y a, Circle.exp (q a).arg)) (by fun_prop)

/-! ### The disc across the tunnel -/

/-- The disc across the tunnel at half height. -/
def tunnelDisc (z : closedBall (0 : ℂ) 1) : Space := ringPoint (1 + z / 4) 0

/-- The α-circle of the stabilised diagram: the circle round the tunnel at half height. -/
def stabilisedAlpha (_ : Fin 1) (u : Circle) : Space := ringPoint (1 + u / 4) 0

theorem near_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    3 / 4 ≤ ‖1 + z / 4‖ ∧ ‖1 + z / 4‖ ≤ 5 / 4 ∧ 1 + z / 4 ∈ Complex.slitPlane := by
  have h4 : ‖z / 4‖ = ‖z‖ / 4 := by rw [norm_div]; norm_num
  have h1 := norm_add_le 1 (z / 4)
  have h2 := norm_sub_le_norm_add 1 (z / 4)
  have h3 := abs_le.1 (Complex.abs_re_le_norm (z / 4))
  rw [norm_one, h4] at h1 h2
  refine ⟨by linarith, by linarith, Or.inl ?_⟩
  rw [Complex.add_re, Complex.one_re]
  linarith [h3.1]

theorem coords_tunnelDisc {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ringCoord (ringPoint (1 + z / 4) 0) = 1 + z / 4 ∧ ordinate (ringPoint (1 + z / 4) 0) = 0 ∧
      |abscissa (ringPoint (1 + z / 4) 0)| < 1 := by
  obtain ⟨h1, h2, -⟩ := near_one hz
  obtain ⟨e1, e2⟩ := abscissa_ringPoint (q := 1 + z / 4) (y := 0) (by linarith) (by linarith)
    (by norm_num)
  refine ⟨ringCoord_ringPoint (by linarith) (by linarith) (by norm_num), e2, ?_⟩
  rw [e1, abs_lt]
  constructor <;> linarith

theorem norm_tunnelDisc (z : closedBall (0 : ℂ) 1) :
    ‖ringCoord (tunnelDisc z) - 1‖ = ‖(z : ℂ)‖ / 4 := by
  rw [tunnelDisc, (coords_tunnelDisc (mem_closedBall_zero_iff.1 z.2)).1, add_sub_cancel_left,
    norm_div, Complex.norm_ofNat]

theorem tunnelDisc_spec : IsEmbedding tunnelDisc ∧ range tunnelDisc ⊆ joinedCollar ∧
    Disjoint (range tunnelDisc) edge ∧ (∀ z, tunnelDisc z ∈ drilledCore ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ i (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
      tunnelDisc z = stabilisedAlpha i u := by
  have hz : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  have hd := norm_tunnelDisc
  refine ⟨?_, range_subset_iff.2 fun z => Or.inr ?_, disjoint_left.2 ?_, fun z => ?_,
    fun _ z u h => by rw [tunnelDisc, stabilisedAlpha, h]⟩
  · refine ((?_ : Continuous tunnelDisc).isClosedEmbedding fun z w h => Subtype.ext ?_).isEmbedding
    · exact continuousOn_univ.1 (continuousOn_ringPoint (by fun_prop) (by fun_prop)
        fun z _ => (near_one (hz z)).2.2)
    · have := congrArg ringCoord h
      rw [tunnelDisc, tunnelDisc, (coords_tunnelDisc (hz z)).1,
        (coords_tunnelDisc (hz w)).1] at this
      linear_combination 4 * this
  · rw [hd]
    linarith [hz z]
  · rintro _ ⟨z, rfl⟩ h
    obtain ⟨-, h0, h1⟩ := coords_tunnelDisc (hz z)
    have : ‖((tunnelDisc z).1 : ℂ)‖ = 2 := h
    rw [norm_eq_max, tunnelDisc, h0, abs_zero, max_eq_left (abs_nonneg _)] at this
    linarith
  · obtain ⟨-, h0, h1⟩ := coords_tunnelDisc (hz z)
    simp only [drilledCore, mem_ofPred_eq, (mem_core_iff _).1, hd]
    rw [tunnelDisc, h0]
    constructor
    · exact fun h => le_antisymm (hz z) (by linarith [h.2])
    · exact fun h => ⟨⟨h1.le, by norm_num⟩, by rw [h]⟩

/-! ### The discs of the β-circles -/

/-- Half a meridian disc, between the tunnel and the inner side of the annulus. -/
def sideDisc (z : closedBall (0 : ℂ) 1) : Space :=
  boxPoint ((2 * (toSquare z).re - 9) / 11) (toSquare z).im 1

/-- The β-circles of the stabilised diagram: a meridian, and the rim of half another meridian
disc. -/
def stabilisedBeta (j : Fin (1 + 1)) (u : Circle) : Space :=
  if j = 0 then solidBeta 0 u else boxPoint ((2 * (toSquare u).re - 9) / 11) (toSquare u).im 1

theorem coords_sideDisc {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let p := boxPoint ((2 * (toSquare z).re - 9) / 11) (toSquare z).im 1
    |(toSquare z).re| ≤ 1 ∧ |(toSquare z).im| ≤ 1 ∧ abscissa p = (2 * (toSquare z).re - 9) / 11 ∧
      ordinate p = (toSquare z).im ∧ ‖ringCoord p - 1‖ = (2 - (toSquare z).re) / 4 := by
  intro p
  have h := supNorm_toSquare z ▸ hz
  rw [supNorm_apply, max_le_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := abs_le.1 h1
  obtain ⟨e1, e2⟩ := coords_boxPoint (x := (2 * (toSquare z).re - 9) / 11) (y := (toSquare z).im)
    (abs_le.2 ⟨by linarith, by linarith⟩) (h2.trans one_le_two) 1
  refine ⟨h1, h2, e1, e2, ?_⟩
  have e3 : ringCoord p = (((2 + (toSquare z).re) / 4 : ℝ) : ℂ) := by
    rw [ringCoord, e1, ringRadius_eq (by linarith)]
    change _ * ((1 : Circle) : ℂ) = _
    rw [Circle.coe_one, mul_one]
    congr 1
    ring
  rw [e3, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  ring

theorem sideDisc_spec : IsEmbedding sideDisc ∧ range sideDisc ⊆ drilledCore ∧
    (∀ z, sideDisc z ∈ joinedCollar ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → sideDisc z = stabilisedBeta 1 u := by
  have hz : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  refine ⟨?_, range_subset_iff.2 fun z => ?_, fun z => ?_,
    fun z u h => by simp [sideDisc, stabilisedBeta, h]⟩
  · refine ((?_ : Continuous sideDisc).isClosedEmbedding fun z w h => Subtype.ext ?_).isEmbedding
    · have := toSquare.continuous
      exact continuous_boxPoint.comp (f := fun z : closedBall (0 : ℂ) 1 =>
        ((2 * (toSquare z).re - 9) / 11, (toSquare z).im, (1 : Circle))) (by fun_prop)
    · obtain ⟨-, -, a1, a2, -⟩ := coords_sideDisc (hz z)
      obtain ⟨-, -, b1, b2, -⟩ := coords_sideDisc (hz w)
      have h1 := congrArg abscissa h
      have h2 := congrArg ordinate h
      rw [sideDisc, sideDisc] at h1 h2
      rw [a1, b1] at h1
      rw [a2, b2] at h2
      exact toSquare.injective (Complex.ext (by linarith) h2)
  · obtain ⟨h1, h2, a1, a2, a3⟩ := coords_sideDisc (hz z)
    have h1' := abs_le.1 h1
    refine ⟨(mem_core_iff _).1.2 ?_, ?_⟩
    · rw [sideDisc, a1, a2]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, h2⟩
    · rw [sideDisc, a3]
      linarith
  · obtain ⟨h1, h2, a1, a2, a3⟩ := coords_sideDisc (hz z)
    have h1' := abs_le.1 h1
    simp only [joinedCollar, mem_ofPred_eq, (mem_core_iff _).2]
    rw [← supNorm_toSquare (z : ℂ), supNorm_apply, sideDisc, a1, a2, a3]
    constructor
    · rintro ((h | h) | h)
      · refine le_antisymm (max_le h1 h2) (le_max_of_le_left (le_abs.2 (Or.inr ?_)))
        rcases le_abs.1 h with h | h <;> linarith
      · exact le_antisymm (max_le h1 h2) (le_max_of_le_right h)
      · exact le_antisymm (max_le h1 h2) (le_max_of_le_left (le_abs.2 (Or.inl (by linarith))))
    · intro h
      rcases le_max_iff.1 h.ge with h | h
      · rcases le_abs.1 h with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (Or.inl (le_abs.2 (Or.inr (by linarith))))
      · exact Or.inl (Or.inr h)

/-- The β-circles bound discs in the drilled solid torus. -/
theorem stabilised_upper_bounds (j : Fin (1 + 1)) : ∃ F : closedBall (0 : ℂ) 1 → Space,
    IsEmbedding F ∧ range F ⊆ drilledCore ∧
    (∀ z : closedBall (0 : ℂ) 1, F z ∈ joinedCollar ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = stabilisedBeta j u := by
  fin_cases j
  · obtain ⟨h1, h2, h3, h4⟩ := disc_spec
    have h : ∀ z, 5 / 8 ≤ ‖ringCoord (disc z) - 1‖ := fun z => by
      by_contra! h
      have := (near_tunnel h).2
      simp [disc] at this
      linarith
    refine ⟨disc, h1, range_subset_iff.2 fun z => ⟨h2 ⟨z, rfl⟩, by linarith [h z]⟩, fun z => ?_,
      fun z u hu => h4 z u hu⟩
    rw [← h3]
    exact or_iff_left (by linarith [h z])
  · exact ⟨sideDisc, sideDisc_spec⟩

end

end BorderedFloer.BorderedDiagramTest
