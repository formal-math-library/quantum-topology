/-
Tests for string links over the disc and their link homotopy.
-/
import Canon.Knot.DiscStringLink
import Canon.Knot.DiscStringLink.Markov
import Canon.Lemmas.Clasper.StraightHeights
import Canon.Lemmas.Knot.DiscStringLink.Cusp
import Canon.Lemmas.Knot.DiscStringLink.Smooth
import Canon.Lemmas.Knot.DiscStringLink.Units
import Canon.Models.LinkingNumber.DiscStringLink
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for string links over the disc

Examples, non-examples and properties of string links over the disc, of link homotopy, of the
non-examples.  The main example is the twist of two strings: it is not link-homotopic to the
trivial string link.
-/

noncomputable section

namespace DiscStringLink.Sanity

open Set
open scoped Manifold ContDiff

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- Value. The open disc consists of the numbers of norm less than one. -/
theorem mem_openDisc (z : ℂ) : z ∈ openDisc ↔ ‖z‖ < 1 := mem_ball_zero_iff

/-- Non-example. The point `1` of the circle is not in the open disc. -/
theorem one_not_mem_openDisc : (1 : ℂ) ∉ openDisc := fun h => by
  simpa using (mem_openDisc 1).1 h

/-- Property. A string runs from `(p i, 0)` to `(p i, 1)`, is vertical at unit speed near both
ends and has its interior points in the open cylinder. -/
theorem curve_props (γ : DiscStringLink p) (i : Fin n) :
    γ.curve i 0 = ((p i : ℂ), 0) ∧ γ.curve i 1 = ((p i : ℂ), 1) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1, γ.curve i s = ((p i : ℂ), s)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ‖(γ.curve i s).1‖ < 1 ∧ (γ.curve i s).2 ∈ Ioo (0 : ℝ) 1) ∧
      ContDiff ℝ ∞ (γ.curve i) := by
  obtain ⟨ε, hε, -, h⟩ := γ.exists_collar
  refine ⟨γ.curve_zero i, γ.curve_one i, ⟨ε, hε, fun s hs => ?_⟩, fun s hs =>
    ⟨(mem_openDisc _).1 (γ.strand i s).2, γ.height_mem_Ioo i hs.1 hs.2⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := h i s (hs.imp (fun h => h.2) fun h => h.1)
    exact Prod.ext (congrArg Subtype.val h1) h2
  · exact ((contMDiff_subtype_val.comp (γ.contMDiff_strand i)).contDiff).prodMk
      (γ.contDiff_height i)

/-- Property. All strings together are injective: a string does not cross itself or another. -/
theorem curve_injective (γ : DiscStringLink p) :
    Function.Injective fun w : Fin n × ℝ => γ.curve w.1 w.2 := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  obtain ⟨rfl, rfl⟩ := γ.eq_of_eq (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h)
  rfl

/-- Property. The strings are immersed: their velocity vanishes nowhere. -/
theorem deriv_curve_ne_zero :
    ∀ {n : ℕ} {p : Fin n ↪ openDisc} (γ : DiscStringLink p) (i : Fin n) (s : ℝ),
      deriv (γ.curve i) s ≠ 0 :=
  fun γ i s => DiscStringLink.deriv_curve_ne_zero γ i s

/-- Non-example. A smooth arc that climbs the vertical segment with a cusp, its speed vanishing
half way up, is no string of a string link, though it is injective and vertical near both
ends. -/
theorem exists_not_curve_cusp :
    ∃ h : ℝ → ℝ, (ContDiff ℝ ∞ h ∧ StrictMono h ∧
      (∀ t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → h t = t) ∧ deriv h (1 / 2) = 0) ∧
      ∀ {n : ℕ} {p : Fin n ↪ openDisc} (γ : DiscStringLink p) (i : Fin n),
        γ.curve i ≠ fun s => ((p i : ℂ), h s) := by
  obtain ⟨h, hh, hm, hc, hd⟩ := exists_height_deriv_eq_zero
  refine ⟨h, ⟨hh, hm, hc, hd⟩, fun {n p} γ i e => deriv_curve_ne_zero γ i (1 / 2) ?_⟩
  have h1 : HasDerivAt h 0 (1 / 2) :=
    hd ▸ (hh.differentiable (by simp)).differentiableAt.hasDerivAt
  rw [e]
  exact ((hasDerivAt_const (1 / 2 : ℝ) (p i : ℂ)).hasFDerivAt.prodMk
    h1.hasFDerivAt).hasDerivAt.deriv.trans (by simp)

/-- Property. A string link over given points exists. -/
theorem nonempty (p : Fin n ↪ openDisc) : Nonempty (DiscStringLink p) := ⟨trivial p⟩

/-- Value. The trivial string link is made of the vertical strings. -/
theorem curve_trivial (p : Fin n ↪ openDisc) (i : Fin n) (s : ℝ) :
    (trivial p).curve i s = ((p i : ℂ), s) := rfl

/-- Non-example. A vertical arc run at exponential speed has the right ends but is not at unit
speed near them, so it is no string of a string link. -/
theorem not_curve_exp :
    ∀ {n : ℕ} {p : Fin n ↪ openDisc} (γ : DiscStringLink p) (i : Fin n),
      γ.curve i ≠ fun s => ((p i : ℂ), (Real.exp s - 1) / (Real.exp 1 - 1)) := by
  intro n p γ i e
  obtain ⟨ε, hε, hε1, h⟩ := γ.exists_collar
  have hh : γ.height i ε = (Real.exp ε - 1) / (Real.exp 1 - 1) :=
    congrArg Prod.snd (congrFun e ε)
  rw [(h i ε (Or.inl le_rfl)).2, eq_div_iff (sub_pos.2 (Real.one_lt_exp_iff.2 one_pos)).ne']
    at hh
  have hc := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ 1) zero_ne_one
    (show 0 < 1 - ε by linarith) hε (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hc
  linarith

/-- Property. A string link closes up to loops, one for each string: the two ends of a string
give one point of the solid torus, so each component comes back after one turn. -/
theorem closure_loops (γ : DiscStringLink p) (i : Fin n) :
    toSphere (γ.curve i 1).1 (γ.curve i 1).2 = toSphere (γ.curve i 0).1 (γ.curve i 0).2 ∧
      ∀ θ, γ.closure i (θ + 2 * Real.pi) = γ.closure i θ := by
  refine ⟨?_, fun θ => ?_⟩
  · rw [γ.curve_one, γ.curve_zero]
    refine Subtype.ext ?_
    simp [toSphere, Circle.exp_two_pi]
  · rw [closure, closure, add_div, div_self (by positivity), Int.fract_add_one]

/-- Value. The closure of the trivial string link runs round the solid torus at a fixed point of
the disc, once in a period. -/
theorem closure_trivial (p : Fin n ↪ openDisc) (i : Fin n) (θ : ℝ) :
    (trivial p).closure i θ = toSphere (p i) (Int.fract (θ / (2 * Real.pi))) :=
  rfl

/-- Value. Half way up, the second string of the twist is opposite to its end point. -/
theorem curve_twist_half : twist.curve 1 (1 / 2) = (-(1 / 2), 1 / 2) := by
  rw [curve_twist_one, twistCurve, Circle.coe_exp, twistAngle, TorusStrand.ramp_half,
    show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]
  simp

/-- Example. The trivial strings and the first string of the twist are straight. -/
theorem isStraight_examples (i : Fin n) : (trivial p).IsStraight i ∧ twist.IsStraight 0 :=
  ⟨fun _ => rfl, isStraight_twist_zero⟩

/-- Example. A straight string need not rise at unit speed: over any points there is a string link
whose strings are straight and are not half way up at the parameter `1 / 2`. -/
theorem exists_isStraight_height_ne {n : ℕ} (p : Fin n ↪ openDisc) :
    ∃ γ : DiscStringLink p, ∀ i, γ.IsStraight i ∧ γ.height i (1 / 2) ≠ 1 / 2 := by
  obtain ⟨h, hne, hh⟩ :=
    Clasper.exists_isVerticalStringLink_const_height_ne (interiorPoints p)
  let γ : DiscStringLink p :=
    ⟨(fun i _ => (interiorPoints p i : openDisc), fun _ => h), hh⟩
  exact ⟨γ, fun _ => ⟨fun _ => rfl, hne⟩⟩

/-- Non-example. The second string of the twist is not straight. -/
theorem not_isStraight_twist_one : ¬ twist.IsStraight 1 := fun h => by
  have e : (-(1 / 2) : ℂ) = 1 / 2 :=
    (congrArg Prod.fst curve_twist_half).symm.trans (h (1 / 2))
  norm_num at e

/-- Example. Strings need not rise monotonically, so a string link need not be a braid: there is
a string link with one string that goes down at some parameter. -/
theorem exists_height_deriv_neg :
    ∃ (p : Fin 1 ↪ openDisc) (γ : DiscStringLink p) (t : ℝ),
      t ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun s => (γ.curve 0 s).2) t < 0 := by
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let q : Fin 1 ↪ openDisc :=
    ⟨fun _ => ⟨0, Metric.mem_ball_self one_pos⟩, fun a b _ => Subsingleton.elim a b⟩
  let σ : ℝ → openDisc := fun t => ⟨((φ t / 2 : ℝ) : ℂ), mem_ball_zero_iff.2 (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [φ.nonneg (x := t), φ.le_one (x := t)])⟩
  let h : ℝ → ℝ := fun t => t - φ t / 4
  have hφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    ((φ.contDiff (n := ⊤)).differentiable (by simp)).differentiableAt.hasDerivAt
  have hd : ∀ t, deriv h t = 1 - deriv φ t / 4 := fun t =>
    ((hasDerivAt_id t).sub ((hφ t).div_const 4)).deriv
  have hz : ∀ t, t ≤ 1 / 4 ∨ 1 - 1 / 4 ≤ t → φ t = 0 := fun t ht => φ.zero_of_le_dist (by
    rw [Real.dist_eq]
    rcases ht with ht | ht
    · exact le_trans (show (1 / 4 : ℝ) ≤ -(t - 1 / 2) by linarith) (neg_le_abs _)
    · exact le_trans (show (1 / 4 : ℝ) ≤ t - 1 / 2 by linarith) (le_abs_self _))
  have hs : ContDiff ℝ ∞ fun t => (σ t : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (φ.contDiff.div_const 2)
  have hσ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ σ := fun t =>
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞) σ Set.univ t).1 (hs.contMDiff t)
  have hv : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) σ t ≠ 0 ∨ deriv h t ≠ 0 := fun t => by
    refine or_iff_not_imp_right.2 fun h1 h0 => ?_
    rw [not_not, hd] at h1
    have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Subtype.val ∘ σ) t = 0 := by
      rw [mfderiv_comp t (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
        (hσ.mdifferentiableAt (by simp)), h0]
      exact ContinuousLinearMap.comp_zero _
    have e2 : deriv (fun u => (σ u : ℂ)) t = 0 := by
      rw [← fderiv_apply_one_eq_deriv,
        show fderiv ℝ (fun u => (σ u : ℂ)) t = 0 from mfderiv_eq_fderiv.symm.trans e1]
      rfl
    rw [((hφ t).div_const 2).ofReal_comp.deriv, Complex.ofReal_eq_zero] at e2
    linarith
  have hh : ∀ t, 0 < t → t < 1 → 0 < h t ∧ h t < 1 := fun t h0 h1 => by
    have := φ.nonneg (x := t)
    have := φ.le_one (x := t)
    refine ⟨?_, by simp only [h]; linarith⟩
    rcases le_or_gt t (1 / 4) with h2 | h2
    · simpa [h, hz t (Or.inl h2)] using h0
    · simp only [h]; linarith
  have hinj : ∀ t t', σ t = σ t' → h t = h t' → t = t' := fun t t' a b => by
    have : φ t = φ t' := by simpa [σ, div_left_inj'] using a
    simpa [h, this] using b
  let γ : DiscStringLink q :=
    ⟨(fun _ => σ, fun _ => h), fun _ => hσ,
      fun _ => contDiff_id.sub (φ.contDiff.div_const 4),
      ⟨1 / 4, by norm_num, fun i t ht =>
        ⟨Subtype.ext (by simp [σ, q, interiorPoints, hz t ht]; rfl), by simp [h, hz t ht]⟩⟩,
      fun i t => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _,
      fun _ t => hh t, fun _ => hv, fun _ _ _ _ a b => ⟨Subsingleton.elim _ _, hinj _ _ a b⟩⟩
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope φ (deriv φ)
    (show (1 / 4 : ℝ) < 3 / 8 by norm_num) φ.continuous.continuousOn fun t _ => hφ t
  have e1 : φ (3 / 8 : ℝ) = 1 := φ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq]; norm_num)
  rw [e1, hz _ (Or.inl le_rfl)] at e
  refine ⟨q, γ, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  show deriv h t < 0
  rw [hd, e]
  norm_num

/-- Property. A straight string has the vertical segment over its point as image. -/
theorem image_of_isStraight {γ : DiscStringLink p} {i : Fin n} (h : γ.IsStraight i) :
    γ.curve i '' Icc 0 1 = {(p i : ℂ)} ×ˢ Icc 0 1 := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨h s, (γ.curve_mem_cylinder i hs).2⟩
  · obtain ⟨q1, q2⟩ := q
    obtain ⟨h1, h2⟩ := hq
    obtain rfl : q1 = p i := h1
    have h01 := intermediate_value_Icc zero_le_one (γ.contDiff_height i).continuous.continuousOn
    rw [γ.height_of_nonpos i le_rfl, γ.height_of_one_le i le_rfl] at h01
    obtain ⟨s, hs, rfl⟩ := h01 h2
    exact ⟨s, hs, Prod.ext (h s) rfl⟩

/-- Value. The strings of the trivial string link are the vertical segments over the points, and
what is left of it after strings are deleted is again trivial. -/
theorem trivial_segments {m : ℕ} (p : Fin n ↪ openDisc) (f : Fin m ↪ Fin n) :
    (∀ i, (trivial p).curve i '' Icc 0 1 = {(p i : ℂ)} ×ˢ Icc 0 1) ∧
      (trivial p).sublink f = trivial (f.trans p) :=
  ⟨fun _ => image_of_isStraight fun _ => rfl, rfl⟩

/-- Value. The first factor of a stack is squeezed into the lower half, the second into the
upper half. -/
theorem stack_halves (γ δ : DiscStringLink p) (i : Fin n) :
    (∀ s ∈ Icc (0 : ℝ) (1 / 2),
      (γ.stack δ).curve i s = ((γ.curve i (2 * s)).1, (γ.curve i (2 * s)).2 / 2)) ∧
    ∀ s ∈ Ioc (1 / 2 : ℝ) 1,
      (γ.stack δ).curve i s = ((δ.curve i (2 * s - 1)).1, (1 + (δ.curve i (2 * s - 1)).2) / 2) := by
  refine ⟨fun s hs => by rw [curve_stack, if_pos hs.2], fun s hs => ?_⟩
  rw [curve_stack, if_neg (not_le.2 hs.1), add_div]

/-- Non-example. Stacking is not commutative on string links: with the twist below, its second
string is over `-1 / 2` at the height `1 / 4`; with the twist above, it still is over `1 / 2`. -/
theorem stack_twist_ne : twist.stack (trivial twistPts) ≠ (trivial twistPts).stack twist := by
  intro h
  have e := congrArg (fun γ : DiscStringLink twistPts => (γ.curve 1 (1 / 4)).1) h
  change ((twist.stack (trivial twistPts)).curve 1 (1 / 4)).1 =
    (((trivial twistPts).stack twist).curve 1 (1 / 4)).1 at e
  rw [curve_stack, curve_stack, if_pos (by norm_num), if_pos (by norm_num),
    show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, curve_twist_half, curve_trivial, twistPts_one] at e
  norm_num at e

/-- Property. Stacking is associative up to isotopy. -/
theorem stack_assoc (γ δ η : DiscStringLink p) :
    Clasper.VerticalStringLink.Isotopic ((γ.stack δ).stack η) (γ.stack (δ.stack η)) :=
  isotopic_stack_assoc γ δ η

/-- Property. Stacks of isotopic string links are isotopic, so that stacking is defined on the
isotopy classes. -/
theorem stack_isotopic {γ γ' δ δ' : DiscStringLink p}
    (h : Clasper.VerticalStringLink.Isotopic γ γ')
    (h' : Clasper.VerticalStringLink.Isotopic δ δ') :
    Clasper.VerticalStringLink.Isotopic (γ.stack δ) (γ'.stack δ') :=
  isotopic_stack h h'

/-- Example. The twist and the trivial string link are pure braids. -/
theorem isPureBraid_examples :
    Clasper.VerticalStringLink.IsPureBraid twist ∧
      Clasper.VerticalStringLink.IsPureBraid (trivial p) :=
  ⟨isPureBraid_twist, Clasper.VerticalStringLink.isPureBraid_trivial _⟩

/-- Property. The pure braids are units: each has a string link that is its inverse on both sides
up to isotopy. -/
theorem exists_inverse_of_isPureBraid {γ : DiscStringLink p}
    (h : Clasper.VerticalStringLink.IsPureBraid γ) :
    ∃ δ : DiscStringLink p, Clasper.VerticalStringLink.Isotopic (γ.stack δ) (trivial p) ∧
      Clasper.VerticalStringLink.Isotopic (δ.stack γ) (trivial p) :=
  exists_stack_inverse h

/-! ### Link homotopy -/

/-- Property. A link homotopy relates only families in the cylinder with the given ends and
disjoint members. -/
theorem ends_of_linkHomotopic {q : Fin n → ℂ} {γ δ : Fin n → ℝ → ℂ × ℝ}
    (h : LinkHomotopic q γ δ) :
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖(γ i s).1‖ ≤ 1 ∧ (γ i s).2 ∈ Icc (0 : ℝ) 1) ∧
    (∀ i, γ i 0 = (q i, 0) ∧ γ i 1 = (q i, 1) ∧ δ i 0 = (q i, 0) ∧ δ i 1 = (q i, 1)) ∧
    ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s ≠ γ j t := by
  obtain ⟨H, -, hm, he, hs, hd⟩ := h
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun i s hs' => ?_, fun i => ?_, fun i j hij s hs' t ht => ?_⟩
  · rw [← (hs i s hs').1]
    exact ⟨mem_closedBall_zero_iff.1 (hm i 0 z s hs').1, (hm i 0 z s hs').2⟩
  · rw [← (hs i 0 z).1, ← (hs i 1 o).1, ← (hs i 0 z).2, ← (hs i 1 o).2]
    exact ⟨(he i 0 z).1, (he i 0 z).2, (he i 1 o).1, (he i 1 o).2⟩
  · rw [← (hs i s hs').1, ← (hs j t ht).1]
    exact hd 0 z i j hij s hs' t ht

/-- Non-example. A path that leaves the cylinder is not link-homotopic even to itself. -/
theorem not_linkHomotopic_outside :
    ¬ LinkHomotopic (fun _ : Fin 1 => (0 : ℂ)) (fun _ s => (((8 * s * (1 - s) : ℝ) : ℂ), s))
      fun _ s => (((8 * s * (1 - s) : ℝ) : ℂ), s) := fun h => by
  have := ((ends_of_linkHomotopic h).1 0 (1 / 2) ⟨by norm_num, by norm_num⟩).1
  norm_num at this

/-- Non-example. Two paths that meet, if at different parameters, are not link-homotopic even to
themselves. -/
theorem not_linkHomotopic_meeting :
    ¬ LinkHomotopic (![0, 1 / 2] : Fin 2 → ℂ)
      ![fun s => (((4 / 3 * (s * (1 - s)) : ℝ) : ℂ), s),
        fun s => (((1 / 2 - s * (1 - s) : ℝ) : ℂ), s ^ 2)]
      ![fun s => (((4 / 3 * (s * (1 - s)) : ℝ) : ℂ), s),
        fun s => (((1 / 2 - s * (1 - s) : ℝ) : ℂ), s ^ 2)] :=
  fun h => (ends_of_linkHomotopic h).2.2 0 1 (by decide) (1 / 4) ⟨by norm_num, by norm_num⟩
    (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- Example. A single path may pass through itself: any two paths in the cylinder with the same
ends are link-homotopic, the cylinder being convex. -/
theorem linkHomotopic_one {q : Fin 1 → ℂ} {γ δ : Fin 1 → ℝ → ℂ × ℝ}
    (hγ : ContinuousOn (γ 0) (Icc 0 1)) (hδ : ContinuousOn (δ 0) (Icc 0 1))
    (mγ : MapsTo (γ 0) (Icc 0 1) cylinder) (mδ : MapsTo (δ 0) (Icc 0 1) cylinder)
    (eγ : γ 0 0 = (q 0, 0) ∧ γ 0 1 = (q 0, 1)) (eδ : δ 0 0 = (q 0, 0) ∧ δ 0 1 = (q 0, 1)) :
    LinkHomotopic q γ δ := by
  refine ⟨fun _ w => (1 - w.1) • γ 0 w.2 + w.1 • δ 0 w.2, fun _ => ?_, fun i t ht s hs => ?_,
    fun i t ht => ?_, fun i s hs => ?_, fun t ht i j hij => absurd (Subsingleton.elim i j) hij⟩
  · have m : MapsTo (fun w : ℝ × ℝ => w.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
      fun w hw => hw.2
    exact ((continuous_const.sub continuous_fst).continuousOn.smul
      (hγ.comp continuous_snd.continuousOn m)).add
      (continuous_fst.continuousOn.smul (hδ.comp continuous_snd.continuousOn m))
  · exact ((convex_closedBall 0 1).prod (convex_Icc 0 1)) (mγ hs) (mδ hs) (by linarith [ht.2])
      ht.1 (by ring)
  · obtain rfl := Fin.fin_one_eq_zero i
    simp only [eγ.1, eγ.2, eδ.1, eδ.2, ← add_smul, sub_add_cancel, one_smul, and_self]
  · obtain rfl := Fin.fin_one_eq_zero i
    simp


/-- Property. During a link homotopy of string links the interior points may be kept in the open
cylinder, so that the variant which demands this is the same relation. -/
theorem linkHomotopic_iff_interior (γ γ' : DiscStringLink p) :
    LinkHomotopic (centres p) γ.curve γ'.curve ↔
      ∃ H : Fin n → ℝ × ℝ → ℂ × ℝ,
        (∀ i, ContinuousOn (H i) (Icc 0 1 ×ˢ Icc 0 1)) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1,
          H i (t, s) ∈ Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H i (t, 0) = ((p i : ℂ), 0) ∧ H i (t, 1) = ((p i : ℂ), 1)) ∧
        (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, H i (0, s) = γ.curve i s ∧ H i (1, s) = γ'.curve i s) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j →
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, H i (t, s) ≠ H j (t, s') := by
  constructor
  · intro h
    obtain ⟨H, hc, hm, he, hs, hd, hst⟩ := h.exists_strict
      (fun k s h => γ.height_mem_Ioo k h.1 h.2) (fun k s h => γ'.height_mem_Ioo k h.1 h.2)
    obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖(γ.curve i s).1‖ ≤ r ∧ ‖(γ'.curve i s).1‖ ≤ r := by
      have hsingle : ∀ δ : DiscStringLink p, ∃ r : ℝ, r < 1 ∧
          ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖(δ.curve i s).1‖ ≤ r := by
        intro δ
        have hK : IsCompact (⋃ i, (fun s => ‖(δ.curve i s).1‖) '' Icc 0 1) :=
          isCompact_iUnion fun i => isCompact_Icc.image (δ.continuous_curve i).fst.norm
        rcases (⋃ i, (fun s => ‖(δ.curve i s).1‖) '' Icc 0 1).eq_empty_or_nonempty with e | e
        · exact ⟨0, one_pos, fun i s hs =>
            absurd (e ▸ (mem_iUnion.2 ⟨i, mem_image_of_mem _ hs⟩ : ‖(δ.curve i s).1‖ ∈
              ⋃ i, (fun s => ‖(δ.curve i s).1‖) '' Icc 0 1)) (notMem_empty _)⟩
        · obtain ⟨m, hm, hmax⟩ := hK.exists_isGreatest e
          refine ⟨m, ?_, fun i s hs => hmax (mem_iUnion.2 ⟨i, s, hs, rfl⟩)⟩
          obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hm
          exact (mem_openDisc _).1 (δ.strand i s).2
      obtain ⟨a, ha, ha'⟩ := hsingle γ
      obtain ⟨b, hb, hb'⟩ := hsingle γ'
      exact ⟨max (max a b) (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
        max_lt (max_lt ha hb) (by norm_num), fun i s hs =>
          ⟨(ha' i s hs).trans ((le_max_left _ _).trans (le_max_left _ _)),
            (hb' i s hs).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
    let g : ℂ → ℂ := fun z => ((max ‖z‖ r + r) / (2 * max ‖z‖ r) : ℝ) • z
    have hg : Continuous g := by
      refine ((((continuous_norm.max continuous_const).add continuous_const).div
        (continuous_const.mul (continuous_norm.max continuous_const)) fun z => ?_)).smul
        continuous_id
      exact (mul_pos two_pos (lt_max_of_lt_right hr0)).ne'
    have hnorm : ∀ z, ‖g z‖ = if ‖z‖ ≤ r then ‖z‖ else (‖z‖ + r) / 2 := by
      intro z
      have h0 : 0 < max ‖z‖ r := lt_max_of_lt_right hr0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      split_ifs with h
      · rw [max_eq_right h]; field_simp; ring
      · rw [max_eq_left (not_le.1 h).le]
        have := hr0.trans (not_le.1 h)
        field_simp
    have hfix : ∀ z, ‖z‖ ≤ r → g z = z := fun z h => by
      simp only [g, max_eq_right h]
      rw [show (r + r) / (2 * r) = 1 by field_simp; ring, one_smul]
    have hinj : Function.Injective g := fun z z' e => by
      have h1 := congrArg (‖·‖) e
      simp only [hnorm] at h1
      have hn : ‖z‖ = ‖z'‖ := by split_ifs at h1 <;> linarith
      simp only [g, hn] at e
      have h0 : 0 < max ‖z'‖ r := lt_max_of_lt_right hr0
      exact smul_right_injective ℂ (by positivity : ((max ‖z'‖ r + r) / (2 * max ‖z'‖ r) : ℝ) ≠ 0) e
    refine ⟨fun i w => (g (H i w).1, (H i w).2), fun i => (hg.comp_continuousOn (hc i).fst).prodMk
      (hc i).snd, fun i t ht s hs' => ⟨mem_ball_zero_iff.2 ?_, hst i t ht s hs'⟩,
      fun i t ht => ?_, fun i s hs' => ?_, fun t ht i j hij s hs₁ s' hs₂ e => ?_⟩
    · have := mem_closedBall_zero_iff.1 (hm i t ht s (Ioo_subset_Icc_self hs')).1
      rw [hnorm]
      split_ifs <;> linarith
    · have hp : ‖(p i : ℂ)‖ ≤ r := by
        simpa [γ.curve_zero i] using (hr i 0 ⟨le_rfl, zero_le_one⟩).1
      simp [(he i t ht).1, (he i t ht).2, hfix _ hp]
    · simp [(hs i s hs').1, (hs i s hs').2, hfix _ (hr i s hs').1, hfix _ (hr i s hs').2]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact hd t ht i j hij s hs₁ s' hs₂ (Prod.ext (hinj e1) e2)
  · rintro ⟨H, hc, hm, he, hs, hd⟩
    refine ⟨H, hc, fun i t ht s hs' => ?_, he, hs, hd⟩
    have hp : (p i : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall (p i).2
    rcases eq_or_lt_of_le hs'.1 with h0 | h0
    · rw [← h0, (he i t ht).1]; exact ⟨hp, le_rfl, zero_le_one⟩
    rcases eq_or_lt_of_le hs'.2 with h1 | h1
    · rw [h1, (he i t ht).2]; exact ⟨hp, zero_le_one, le_rfl⟩
    exact ⟨Metric.ball_subset_closedBall (hm i t ht s ⟨h0, h1⟩).1,
      Ioo_subset_Icc_self (hm i t ht s ⟨h0, h1⟩).2⟩

/-- Non-example. The twist is not link-homotopic to the trivial string link, though each of its
strings is, by itself. -/
theorem not_linkHomotopic_twist :
    ¬ LinkHomotopic (centres twistPts) twist.curve (trivial twistPts).curve ∧
      ∀ f : Fin 1 ↪ Fin 2, LinkHomotopic (centres (f.trans twistPts))
        (twist.sublink f).curve (trivial (f.trans twistPts)).curve :=
  ⟨not_linkHomotopic_twist_trivial, fun _ => linkHomotopic_one
    ((twist.sublink _).continuous_curve 0).continuousOn ((trivial _).continuous_curve 0).continuousOn
    (fun _ hs => curve_mem_cylinder _ 0 hs) (fun _ hs => curve_mem_cylinder _ 0 hs)
    ⟨curve_zero _ 0, curve_one _ 0⟩ ⟨curve_zero _ 0, curve_one _ 0⟩⟩

/-- Property. Over the disc every string link is homotopically trivial: each of its strings, by
itself, can be moved to the vertical one. -/
theorem homotopicallyTrivial (γ : DiscStringLink p) (f : Fin 1 ↪ Fin n) :
    LinkHomotopic (centres (f.trans p)) (γ.sublink f).curve (trivial (f.trans p)).curve :=
  linkHomotopic_one ((γ.sublink f).continuous_curve 0).continuousOn
    ((trivial _).continuous_curve 0).continuousOn (fun _ hs => curve_mem_cylinder _ 0 hs)
    (fun _ hs => curve_mem_cylinder _ 0 hs) ⟨curve_zero _ 0, curve_one _ 0⟩
    ⟨curve_zero _ 0, curve_one _ 0⟩

/-- Property. Isotopic string links are link-homotopic. -/
theorem linkHomotopic_isotopic {γ γ' : DiscStringLink p}
    (h : Clasper.VerticalStringLink.Isotopic γ γ') :
    LinkHomotopic (fun i => (p i : ℂ)) γ.curve γ'.curve :=
  linkHomotopic_of_isotopic h

/-- Property. The trivial string link is a unit for stacking, on either side: the stack is
isotopic, hence link-homotopic, to the other factor. -/
theorem stack_trivial (γ : DiscStringLink p) :
    (Clasper.VerticalStringLink.Isotopic (γ.stack (trivial p)) γ ∧
      Clasper.VerticalStringLink.Isotopic ((trivial p).stack γ) γ) ∧
    LinkHomotopic (centres p) (γ.stack (trivial p)).curve γ.curve ∧
      LinkHomotopic (centres p) ((trivial p).stack γ).curve γ.curve :=
  have hr : Clasper.VerticalStringLink.Isotopic (γ.stack (trivial p)) γ :=
    Eq.mpr (congrArg (fun δ => Clasper.VerticalStringLink.Isotopic δ γ)
      (Clasper.VerticalStringLink.stack_trivial_right one_half_pos one_half_lt_one γ))
      (Clasper.VerticalStringLink.isotopic_rescale γ _ _ _)
  have hl : Clasper.VerticalStringLink.Isotopic ((trivial p).stack γ) γ :=
    Eq.mpr (congrArg (fun δ => Clasper.VerticalStringLink.Isotopic δ γ)
      (Clasper.VerticalStringLink.stack_trivial_left one_half_pos one_half_lt_one γ))
      (Clasper.VerticalStringLink.isotopic_rescale γ _ _ _)
  ⟨⟨hr, hl⟩, linkHomotopic_of_isotopic hr, linkHomotopic_of_isotopic hl⟩

end DiscStringLink.Sanity

end
