/-
The conformal map of the disc onto a rectangle, with its corners marked.
-/
import Canon.Lemmas.FloerAnalysis.HS.BoundaryTurn
import Canon.Lemmas.FloerAnalysis.HS.TriangleDiscChart
import Canon.Lemmas.Port.Topology.Plane.Caratheodory
import Canon.Lemmas.Port.Topology.Plane.RiemannMap
import Canon.Lemmas.Port.Topology.Plane.SimplyConnected
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The conformal rectangle

The rectangle `[0, 2π] × [-π, 0]` is, by the theorems of Riemann and Carathéodory, the image of the
closed disc under a homeomorphism that is holomorphic inside.  Read in an explicit homeomorphism of
the rectangle onto the disc, this turns the circle forwards, so an automorphism of the disc makes it
send `1`, `i`, `-1` to three consecutive corners.

## Main results

* `BorderedFloer.ConformalRectangle.exists_conformal`: the normalised conformal map.
-/

noncomputable section

open Set Filter Metric FloerAnalysis FloerAnalysis.NICE
open scoped ContDiff Topology Real

namespace BorderedFloer.ConformalRectangle

/-- The open rectangle. -/
def openRect : Set ℂ := Ioo 0 (2 * π) ×ℂ Ioo (-π) 0

/-- The closed rectangle. -/
def closedRect : Set ℂ := Icc 0 (2 * π) ×ℂ Icc (-π) 0

/-- The coordinates that make the rectangle the square `[-1, 1] × [-1, 1]`. -/
def toSquare (w : ℂ) : ℂ := ⟨(w.re - π) / π, (2 * w.im + π) / π⟩

/-- A homeomorphism of the square onto the closed disc, taking the sides onto the four arcs between
the diagonals. -/
def squareDisc (p : ℂ) : ℂ := ⟨p.re * √(1 - p.im ^ 2 / 2), p.im * √(1 - p.re ^ 2 / 2)⟩

/-- The rectangle read in the disc. -/
def toDisc (w : ℂ) : ℂ := squareDisc (toSquare w)

theorem toSquare_mem {w : ℂ} (hw : w ∈ closedRect) :
    |(toSquare w).re| ≤ 1 ∧ |(toSquare w).im| ≤ 1 := by
  have hπ := Real.pi_pos
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  simp only [toSquare]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    first | rw [le_div_iff₀ hπ]; linarith | rw [div_le_iff₀ hπ]; linarith

theorem squareDisc_sqrt {p : ℂ} (h : |p.re| ≤ 1 ∧ |p.im| ≤ 1) :
    √(1 - p.im ^ 2 / 2) ^ 2 = 1 - p.im ^ 2 / 2 ∧ √(1 - p.re ^ 2 / 2) ^ 2 = 1 - p.re ^ 2 / 2 ∧
      0 < √(1 - p.im ^ 2 / 2) ∧ 0 < √(1 - p.re ^ 2 / 2) := by
  have h1 := (sq_le_one_iff_abs_le_one p.re).2 h.1
  have h2 := (sq_le_one_iff_abs_le_one p.im).2 h.2
  exact ⟨Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sqrt_pos.2 (by linarith),
    Real.sqrt_pos.2 (by linarith)⟩

theorem normSq_squareDisc {p : ℂ} (h : |p.re| ≤ 1 ∧ |p.im| ≤ 1) :
    ‖squareDisc p‖ ^ 2 = 1 - (1 - p.re ^ 2) * (1 - p.im ^ 2) := by
  obtain ⟨h1, h2, -, -⟩ := squareDisc_sqrt h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [squareDisc]
  linear_combination p.re ^ 2 * h1 + p.im ^ 2 * h2

theorem sq_sub_squareDisc {p : ℂ} (h : |p.re| ≤ 1 ∧ |p.im| ≤ 1) :
    (squareDisc p).re ^ 2 - (squareDisc p).im ^ 2 = p.re ^ 2 - p.im ^ 2 := by
  obtain ⟨h1, h2, -, -⟩ := squareDisc_sqrt h
  simp only [squareDisc]
  linear_combination p.re ^ 2 * h1 - p.im ^ 2 * h2

theorem squareDisc_injOn : InjOn squareDisc {p | |p.re| ≤ 1 ∧ |p.im| ≤ 1} := by
  intro p hp p' hp' e
  have a1 := (sq_le_one_iff_abs_le_one p.re).2 hp.1
  have a2 := (sq_le_one_iff_abs_le_one p.im).2 hp.2
  have b1 := (sq_le_one_iff_abs_le_one p'.re).2 hp'.1
  have b2 := (sq_le_one_iff_abs_le_one p'.im).2 hp'.2
  have hn : 1 - (1 - p.re ^ 2) * (1 - p.im ^ 2) = 1 - (1 - p'.re ^ 2) * (1 - p'.im ^ 2) := by
    rw [← normSq_squareDisc hp, ← normSq_squareDisc hp', e]
  have hd : p.re ^ 2 - p.im ^ 2 = p'.re ^ 2 - p'.im ^ 2 := by
    rw [← sq_sub_squareDisc hp, ← sq_sub_squareDisc hp', e]
  have hs : p.re ^ 2 = p'.re ^ 2 := by
    have key : (p.re ^ 2 - p'.re ^ 2) * ((1 - p.im ^ 2) + (1 - p'.re ^ 2)) = 0 := by
      linear_combination hn + (1 - p'.re ^ 2) * hd
    rcases mul_eq_zero.1 key with k | k <;> nlinarith
  have ht : p.im ^ 2 = p'.im ^ 2 := by linarith
  have he1 := congrArg Complex.re e
  have he2 := congrArg Complex.im e
  simp only [squareDisc] at he1 he2
  rw [hs] at he2
  rw [ht] at he1
  exact Complex.ext (mul_right_cancel₀ (squareDisc_sqrt hp').2.2.1.ne' he1)
    (mul_right_cancel₀ (squareDisc_sqrt hp').2.2.2.ne' he2)

theorem toSquare_injective : Function.Injective toSquare := fun w w' e => by
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  simp only [toSquare] at h1 h2
  field_simp at h1 h2
  exact Complex.ext (by linarith) (by linarith)

theorem toDisc_injOn : InjOn toDisc closedRect := fun _ hw _ hw' e =>
  toSquare_injective (squareDisc_injOn (toSquare_mem hw) (toSquare_mem hw') e)

theorem continuous_toDisc : Continuous toDisc := by
  have h1 : Continuous toSquare :=
    Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  have h2 : Continuous squareDisc :=
    Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  exact h2.comp h1

theorem openRect_subset : openRect ⊆ closedRect := fun _ h =>
  ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩

theorem norm_toDisc {w : ℂ} (hw : w ∈ closedRect) :
    ‖toDisc w‖ ≤ 1 ∧ (‖toDisc w‖ < 1 ↔ w ∈ openRect) := by
  have hπ := Real.pi_pos
  obtain ⟨a1, a2⟩ := toSquare_mem hw
  have hn := normSq_squareDisc (p := toSquare w) ⟨a1, a2⟩
  have c1 : 0 ≤ 1 - (toSquare w).re ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 a1)
  have c2 : 0 ≤ 1 - (toSquare w).im ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 a2)
  have hnn := norm_nonneg (toDisc w)
  refine ⟨by rw [toDisc] at hnn ⊢; nlinarith, ?_⟩
  have e : ‖toDisc w‖ < 1 ↔ |(toSquare w).re| < 1 ∧ |(toSquare w).im| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, ← sq_lt_one_iff_abs_lt_one, ← sq_lt_one_iff₀ hnn, toDisc, hn]
    constructor
    · intro h
      constructor <;> by_contra hc <;> nlinarith [not_lt.1 hc]
    · rintro ⟨u1, u2⟩
      nlinarith [mul_pos (sub_pos.2 u1) (sub_pos.2 u2)]
  rw [e]
  simp only [toSquare, abs_lt, openRect, Complex.mem_reProdIm, mem_Ioo, lt_div_iff₀ hπ,
    div_lt_iff₀ hπ]
  constructor <;> rintro ⟨⟨u1, u2⟩, u3, u4⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem toDisc_side {w : ℂ} (hw : w ∈ closedRect) (h1 : ‖toDisc w‖ = 1) :
    (|(toDisc w).im| ≤ (toDisc w).re → w.re = 2 * π) ∧
      (|(toDisc w).re| ≤ (toDisc w).im → w.im = 0) ∧
      (|(toDisc w).im| ≤ -(toDisc w).re → w.re = 0) ∧
      (|(toDisc w).re| ≤ -(toDisc w).im → w.im = -π) := by
  have hπ := Real.pi_pos
  obtain ⟨a1, a2⟩ := toSquare_mem hw
  obtain ⟨-, -, p1, p2⟩ := squareDisc_sqrt (p := toSquare w) ⟨a1, a2⟩
  have hd := sq_sub_squareDisc (p := toSquare w) ⟨a1, a2⟩
  have hn := normSq_squareDisc (p := toSquare w) ⟨a1, a2⟩
  rw [toDisc] at h1 ⊢
  rw [h1, one_pow] at hn
  have hz : (1 - (toSquare w).re ^ 2) * (1 - (toSquare w).im ^ 2) = 0 := by linarith
  have c1 := (sq_le_one_iff_abs_le_one _).2 a1
  have c2 := (sq_le_one_iff_abs_le_one _).2 a2
  have hre : ∀ {x : ℝ}, x = (squareDisc (toSquare w)).re ∨ x = -(squareDisc (toSquare w)).re →
      |(squareDisc (toSquare w)).im| ≤ x →
      (x = (squareDisc (toSquare w)).re → (toSquare w).re = 1) ∧
        (x = -(squareDisc (toSquare w)).re → (toSquare w).re = -1) := by
    intro x hx h
    have h' : (squareDisc (toSquare w)).im ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hx2 : x ^ 2 = (squareDisc (toSquare w)).re ^ 2 := by rcases hx with rfl | rfl <;> ring
    have hu : (toSquare w).re ^ 2 = 1 := by
      rcases mul_eq_zero.1 hz with k | k <;> nlinarith
    have hx0 : 0 ≤ x := (abs_nonneg _).trans h
    constructor <;> rintro rfl <;> rcases sq_eq_one_iff.1 hu with k | k <;>
      first | exact k | (simp only [squareDisc] at hx0; rw [k] at hx0; linarith)
  have him : ∀ {x : ℝ}, x = (squareDisc (toSquare w)).im ∨ x = -(squareDisc (toSquare w)).im →
      |(squareDisc (toSquare w)).re| ≤ x →
      (x = (squareDisc (toSquare w)).im → (toSquare w).im = 1) ∧
        (x = -(squareDisc (toSquare w)).im → (toSquare w).im = -1) := by
    intro x hx h
    have h' : (squareDisc (toSquare w)).re ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hx2 : x ^ 2 = (squareDisc (toSquare w)).im ^ 2 := by rcases hx with rfl | rfl <;> ring
    have hu : (toSquare w).im ^ 2 = 1 := by
      rcases mul_eq_zero.1 hz with k | k <;> nlinarith
    have hx0 : 0 ≤ x := (abs_nonneg _).trans h
    constructor <;> rintro rfl <;> rcases sq_eq_one_iff.1 hu with k | k <;>
      first | exact k | (simp only [squareDisc] at hx0; rw [k] at hx0; linarith)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (hre (Or.inl rfl) h).1 rfl
    simp only [toSquare] at this
    field_simp at this
    linarith
  · have := (him (Or.inl rfl) h).1 rfl
    simp only [toSquare] at this
    field_simp at this
    linarith
  · have := (hre (Or.inr rfl) h).2 rfl
    simp only [toSquare] at this
    field_simp at this
    linarith
  · have := (him (Or.inr rfl) h).2 rfl
    simp only [toSquare] at this
    field_simp at this
    linarith

/-- A homeomorphism of the closed disc onto the closed rectangle, holomorphic inside, that sends
`-i` to the corner `-iπ`. -/
theorem exists_riemann : ∃ F g : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧
    InjOn F (closedBall 0 1) ∧ DifferentiableOn ℂ F (ball 0 1) ∧
    DifferentiableOn ℂ g openRect ∧ InvOn g F (ball 0 1) openRect ∧ MapsTo g openRect (ball 0 1) ∧
    F '' ball 0 1 = openRect ∧ F '' closedBall 0 1 = closedRect ∧
    F (-Complex.I) = -(π * Complex.I) := by
  have hπ := Real.pi_pos
  have hop : IsOpen openRect := isOpen_Ioo.reProdIm isOpen_Ioo
  have hbdd : Bornology.IsBounded openRect := (isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)
  have hconn : IsConnected openRect := by
    refine ⟨⟨⟨π, -π / 2⟩, ⟨hπ, by linarith⟩, by linarith, by linarith⟩, ?_⟩
    exact (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected
  have hcc : IsPreconnected openRectᶜ := by
    have e : openRectᶜ = (({w : ℂ | w.re ≤ 0} ∪ {w | w.im ≤ -π}) ∪ {w | 2 * π ≤ w.re}) ∪
        {w | 0 ≤ w.im} := by
      ext w
      simp only [openRect, mem_compl_iff, Complex.mem_reProdIm, mem_Ioo, mem_union, mem_ofPred_eq]
      constructor
      · intro h
        by_contra hc
        simp only [not_or, not_le] at hc
        exact h ⟨⟨hc.1.1.1, hc.1.2⟩, hc.1.1.2, hc.2⟩
      · rintro h ⟨⟨u1, u2⟩, u3, u4⟩
        rcases h with ((h | h) | h) | h <;> linarith
    rw [e]
    refine IsPreconnected.union ⟨0, 1⟩ ?_ ?_ (IsPreconnected.union ⟨3 * π, -π⟩ ?_ ?_
      (IsPreconnected.union ⟨0, -π⟩ ?_ ?_ (convex_halfSpace_re_le 0).isPreconnected
        (convex_halfSpace_im_le _).isPreconnected) (convex_halfSpace_re_ge _).isPreconnected)
      (convex_halfSpace_im_ge 0).isPreconnected <;>
      simp [mem_ofPred_eq] <;> linarith
  obtain ⟨f, g, hf, hm, hg, hgm, hinv⟩ := Port.exists_invOn_ball_of_hasLogOn hop hconn hbdd
    fun h hh h0 => Port.hasLogOn_of_isPreconnected_compl hop hbdd hcc hh.continuousOn h0
  -- the boundary as a Jordan curve
  let S : ℂ → ℝ := fun z => max |z.re| |z.im|
  have hS : ∀ u : Circle, 0 < S u := fun u => by
    rcases lt_or_ge 0 |(u : ℂ).re| with h | h
    · exact lt_max_of_lt_left h
    · refine lt_max_of_lt_right (abs_pos.2 fun h0 => Circle.coe_ne_zero u (Complex.ext ?_ h0))
      exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
  let γ : Circle → ℂ := fun u =>
    ⟨π * ((u : ℂ).re / S u) + π, (π * ((u : ℂ).im / S u) - π) / 2⟩
  have hsq : ∀ u, toSquare (γ u) = ⟨(u : ℂ).re / S u, (u : ℂ).im / S u⟩ := fun u => by
    apply Complex.ext <;> simp only [toSquare, γ] <;> field_simp <;> ring
  have hmax : ∀ u, max |(toSquare (γ u)).re| |(toSquare (γ u)).im| = 1 := fun u => by
    rw [hsq]
    simp only [abs_div, abs_of_pos (hS u)]
    rw [max_div_div_right (hS u).le, div_self (hS u).ne']
  have hγ : Continuous γ := by
    have hSc : Continuous fun u : Circle => S u := by fun_prop
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact ((continuous_const.mul ((Complex.continuous_re.comp continuous_subtype_val).div hSc
        fun u => (hS u).ne')).add continuous_const)
    · exact (((continuous_const.mul ((Complex.continuous_im.comp continuous_subtype_val).div hSc
        fun u => (hS u).ne')).sub continuous_const).div_const _)
  have hγi : Function.Injective γ := fun u v h => by
    have e := congrArg toSquare h
    rw [hsq, hsq] at e
    have e1 : (u : ℂ) = ((S u / S v : ℝ) : ℂ) * (v : ℂ) := by
      have e1 := congrArg Complex.re e
      have e2 := congrArg Complex.im e
      simp only at e1 e2
      have := (hS u).ne'
      have := (hS v).ne'
      apply Complex.ext <;> simp <;> field_simp at e1 e2 ⊢ <;> linarith
    have hn := congrArg (‖·‖) e1
    simp only [norm_mul, Circle.norm_coe, Complex.norm_real, mul_one, Real.norm_eq_abs,
      abs_of_pos (div_pos (hS u) (hS v))] at hn
    rw [← hn, Complex.ofReal_one, one_mul] at e1
    exact Subtype.ext e1
  have hdisj : Disjoint openRect (range γ) := by
    refine disjoint_left.2 ?_
    rintro _ hw ⟨u, rfl⟩
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := hw
    refine (hmax u).not_lt (max_lt (abs_lt.2 ?_) (abs_lt.2 ?_)) <;>
      simp only [toSquare, lt_div_iff₀ hπ, div_lt_iff₀ hπ] <;> constructor <;> linarith
  have hcl : closure openRect = closedRect := by
    rw [openRect, Complex.closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by linarith)]
    rfl
  have hfr : frontier openRect ⊆ range γ := by
    rw [hop.frontier_eq, hcl]
    rintro w ⟨hw, hw'⟩
    obtain ⟨a1, a2⟩ := toSquare_mem hw
    have h1 : max |(toSquare w).re| |(toSquare w).im| = 1 := by
      refine le_antisymm (max_le a1 a2) (not_lt.1 fun h => hw' ?_)
      obtain ⟨b1, b2⟩ := max_lt_iff.1 h
      simp only [toSquare, abs_lt, lt_div_iff₀ hπ, div_lt_iff₀ hπ] at b1 b2
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hp : toSquare w ≠ 0 := fun h => by simp [h] at h1
    refine ⟨Circle.exp (toSquare w).arg, toSquare_injective ?_⟩
    rw [hsq]
    have hn : 0 < ‖toSquare w‖ := norm_pos_iff.2 hp
    set u := Circle.exp (toSquare w).arg
    have hu : toSquare w = (‖toSquare w‖ : ℂ) * (u : ℂ) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    have er : (toSquare w).re = ‖toSquare w‖ * (u : ℂ).re := by
      conv_lhs => rw [hu]
      simp
    have ei : (toSquare w).im = ‖toSquare w‖ * (u : ℂ).im := by
      conv_lhs => rw [hu]
      simp
    have hSu : ‖toSquare w‖ * S u = 1 := by
      rw [← h1, er, ei, abs_mul, abs_mul, abs_of_pos hn, ← mul_max_of_nonneg _ _ hn.le]
    have := (hS u).ne'
    apply Complex.ext <;> simp only [er, ei] <;> field_simp <;>
      first | linear_combination -(u : ℂ).re * hSu | linear_combination -(u : ℂ).im * hSu
  obtain ⟨F, hFc, hFi, hFeq, hFS⟩ := Port.exists_continuousOn_closedBall_extension hop
    hconn.isPreconnected hfr hdisj hγ hγi hbdd hf hm hg.continuousOn hgm hinv
  have him : F '' ball 0 1 = openRect := by
    rw [hFeq.image_eq]
    exact hm.image_subset.antisymm fun x hx => ⟨g x, hgm hx, hinv.2 hx⟩
  have himc : F '' closedBall 0 1 = closedRect := by
    rw [← hcl]
    refine Subset.antisymm ?_ (closure_minimal (him ▸ image_mono ball_subset_closedBall)
      ((isCompact_closedBall 0 1).image_of_continuousOn hFc).isClosed)
    rw [← him, ← closure_ball (0 : ℂ) one_ne_zero]
    exact (by rwa [closure_ball _ one_ne_zero] : ContinuousOn F _).image_closure
  -- the rotation
  obtain ⟨z₀, hz₀, e₀⟩ : -(π * Complex.I) ∈ F '' closedBall 0 1 :=
    himc ▸ ⟨by simp [hπ.le], by simp [hπ.le]⟩
  have hz1 : ‖z₀‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hz₀) (not_lt.1 fun h => ?_)
    have := him ▸ mem_image_of_mem F (mem_ball_zero_iff.2 h)
    rw [e₀] at this
    simpa using this.1.1
  set c := Complex.I * z₀ with hc
  have hc1 : ‖c‖ = 1 := by simp [hc, hz1]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  have hmul : MapsTo (fun z => c * z) (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    simpa [hc1] using hz
  have hmulb : MapsTo (fun z => c * z) (ball 0 1) (ball 0 1) := fun z hz => by
    simpa [hc1] using hz
  have himg : ∀ s : Set ℂ, (s = ball 0 1 ∨ s = closedBall 0 1) → (fun z => c * z) '' s = s := by
    intro s hs
    refine Subset.antisymm ?_ fun w hw => ⟨c⁻¹ * w, ?_, mul_inv_cancel_left₀ hc0 w⟩
    · rcases hs with rfl | rfl
      exacts [hmulb.image_subset, hmul.image_subset]
    · rcases hs with rfl | rfl <;> simpa [hc1] using hw
  refine ⟨fun z => F (c * z), fun x => g x / c, hFc.comp (by fun_prop) hmul,
    fun a ha b hb e => mul_left_cancel₀ hc0 (hFi (hmul ha) (hmul hb) e),
    (hf.congr hFeq).comp (by fun_prop) hmulb, hg.div_const c, ⟨fun z hz => ?_, fun x hx => ?_⟩,
    fun x hx => by simpa [hc1] using hgm hx, ?_, ?_, ?_⟩
  · show g (F (c * z)) / c = z
    rw [hFeq (hmulb hz), hinv.1 (hmulb hz), mul_div_cancel_left₀ z hc0]
  · show F (c * (g x / c)) = x
    rw [mul_div_cancel₀ _ hc0, hFeq (hgm hx)]
    exact hinv.2 hx
  · rw [← image_image F, himg _ (Or.inl rfl), him]
  · rw [← image_image F, himg _ (Or.inr rfl), himc]
  · show F (c * -Complex.I) = _
    rw [show c * -Complex.I = z₀ by rw [hc]; linear_combination -z₀ * Complex.I_sq, e₀]

/-- At an inner point the passage to the disc has positive determinant. -/
theorem hasFDerivAt_toDisc_centre :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt toDisc L ⟨π, -π / 2⟩ ∧ 0 < L.det := by
  have hπ := Real.pi_pos
  set p : ℂ := ⟨π, -π / 2⟩
  have hu : HasFDerivAt (fun w : ℂ => (w.re - π) / π) (π⁻¹ • Complex.reCLM) p := by
    simpa [div_eq_mul_inv] using ((Complex.reCLM.hasFDerivAt).sub_const π).mul_const π⁻¹
  have hv : HasFDerivAt (fun w : ℂ => (2 * w.im + π) / π) ((2 / π) • Complex.imCLM) p := by
    simpa [div_eq_mul_inv, smul_smul, mul_comm] using
      (((Complex.imCLM.hasFDerivAt).const_mul (2 : ℝ)).add_const π).mul_const π⁻¹
  have hu0 : (p.re - π) / π = 0 := by simp [p]
  have hv0 : (2 * p.im + π) / π = 0 := by simp [p]; ring
  have h1 := hu.fun_mul
    ((((hv.pow 2).mul_const (1 / 2 : ℝ)).const_sub (1 : ℝ)).sqrt (by simp [hv0]))
  have h2 := hv.fun_mul
    ((((hu.pow 2).mul_const (1 / 2 : ℝ)).const_sub (1 : ℝ)).sqrt (by simp [hu0]))
  have h := (Complex.ofRealCLM.hasFDerivAt.comp p h1).fun_add
    ((Complex.ofRealCLM.hasFDerivAt.comp p h2).mul_const Complex.I)
  refine ⟨_, h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_), ?_⟩
  · apply Complex.ext <;>
      simp [toDisc, squareDisc, toSquare, div_eq_mul_inv, mul_comm, mul_left_comm]
  · rw [HeegaardFloer.ModelDisk.clm_det]
    simp [hu0, hv0, HeegaardFloer.ModelDisk.clmHol, HeegaardFloer.ModelDisk.clmAnti,
      Complex.normSq_apply]
    have h' : (0 : ℝ) < π⁻¹ := inv_pos.2 hπ
    simp only [div_eq_mul_inv]
    nlinarith [mul_pos h' h']

theorem abs_sin_le_cos {φ : ℝ} (h : |φ| ≤ π / 4) : |Real.sin φ| ≤ Real.cos φ := by
  have hπ := Real.pi_pos
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith), ← Real.cos_pi_div_two_sub,
    ← Real.cos_abs φ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [abs_nonneg φ]) (by linarith)

/-- The point of the circle of each angle is beside the side of its quarter. -/
theorem quarter_sides (φ : ℝ) :
    (|φ| ≤ π / 4 → |(circlePoint φ).im| ≤ (circlePoint φ).re) ∧
      (|φ - π / 2| ≤ π / 4 → |(circlePoint φ).re| ≤ (circlePoint φ).im) ∧
      (|φ - π| ≤ π / 4 → |(circlePoint φ).im| ≤ -(circlePoint φ).re) ∧
      (|φ + π / 2| ≤ π / 4 → |(circlePoint φ).re| ≤ -(circlePoint φ).im) := by
  simp only [circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine ⟨abs_sin_le_cos, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := abs_sin_le_cos h
  · simpa [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two] using this
  · simpa [Real.sin_sub_pi, Real.cos_sub_pi] using this
  · simpa [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two] using this

/-- **The conformal rectangle.**  A homeomorphism of the closed disc onto the closed rectangle,
holomorphic inside, sends `-1`, `1`, `i` and a point `v` after them to the corners `-iπ`,
`2π - iπ`, `2π`, `0`, the lower half circle to the side below and the upper one to the other
three sides, those that meet at `i` and at `v` being on the two sides of these points. -/
theorem exists_conformal : ∃ (Φ : ℂ → ℂ) (v : ℂ), ContinuousOn Φ (closedBall 0 1) ∧
    InjOn Φ {z | ‖z‖ ≤ 1} ∧ DifferentiableOn ℂ Φ (ball 0 1) ∧
    Φ '' ball 0 1 = openRect ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → Φ z ∈ closedRect) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → (Φ z).im = -π) ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → (Φ z).re = 2 * π ∨ (Φ z).im = 0 ∨ (Φ z).re = 0) ∧
    Φ 1 = 2 * π - π * Complex.I ∧ Φ (-1) = -(π * Complex.I) ∧ Φ Complex.I = 2 * π ∧
    Φ v = 0 ∧ ‖v‖ = 1 ∧ v.re < 0 ∧ 0 < v.im ∧
    (∀ U ∈ 𝓝 Complex.I, (∃ z ∈ U, ‖z‖ = 1 ∧ z ≠ Complex.I ∧ (Φ z).re = 2 * π) ∧
      ∃ z ∈ U, ‖z‖ = 1 ∧ z ≠ Complex.I ∧ (Φ z).im = 0) ∧
    ∀ U ∈ 𝓝 v, (∃ z ∈ U, ‖z‖ = 1 ∧ z ≠ v ∧ (Φ z).im = 0) ∧
      ∃ z ∈ U, ‖z‖ = 1 ∧ z ≠ v ∧ (Φ z).re = 0 := by
  obtain ⟨F, g, hFc, hFi, hFd, hgd, hinv, hgm, him, himc, hF0⟩ := exists_riemann
  have hπ := Real.pi_pos
  have hcb : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z ∈ closedBall (0 : ℂ) 1 := fun h => mem_closedBall_zero_iff.2 h
  have hmem : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → F z ∈ closedRect := fun hz =>
    himc ▸ mem_image_of_mem F hz
  set h : ℂ → ℂ := toDisc ∘ F with hdef
  have hb : MapsTo h (ball 0 1) (ball 0 1) := fun z hz => mem_ball_zero_iff.2
    ((norm_toDisc (hmem (ball_subset_closedBall hz))).2.2 (him ▸ mem_image_of_mem F hz))
  have hs : MapsTo h (sphere 0 1) (sphere 0 1) := fun z hz => by
    have hzc := sphere_subset_closedBall hz
    refine mem_sphere_zero_iff_norm.2 (le_antisymm (norm_toDisc (hmem hzc)).1
      (not_lt.1 fun hlt => ?_))
    obtain ⟨w, hw, e⟩ := him.symm ▸ (norm_toDisc (hmem hzc)).2.1 hlt
    exact (mem_ball_zero_iff.1 hw).ne (hFi (ball_subset_closedBall hw) hzc e ▸
      mem_sphere_zero_iff_norm.1 hz)
  have hi : InjOn h (closedBall 0 1) := fun a ha b hb e =>
    hFi ha hb (toDisc_injOn (hmem ha) (hmem hb) e)
  -- the derivative at an inner point
  obtain ⟨L, hL, hLdet⟩ := hasFDerivAt_toDisc_centre
  have hcen : (⟨π, -π / 2⟩ : ℂ) ∈ openRect :=
    ⟨⟨hπ, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
  set a := g ⟨π, -π / 2⟩
  have ha : a ∈ ball (0 : ℂ) 1 := hgm hcen
  have hFa : F a = ⟨π, -π / 2⟩ := hinv.2 hcen
  have hFd' := (hFd.differentiableAt (isOpen_ball.mem_nhds ha))
  have hd0 : deriv F a ≠ 0 := fun h0 => by
    have hev : g ∘ F =ᶠ[𝓝 a] id := by
      filter_upwards [isOpen_ball.mem_nhds ha] with z hz using hinv.1 hz
    have hgF : HasDerivAt g (deriv g (F a)) (F a) := by
      rw [hFa]
      exact (hgd.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hcen)).hasDerivAt
    have := (hgF.comp a hFd'.hasDerivAt).unique ((hasDerivAt_id a).congr_of_eventuallyEq hev)
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  set M : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ (deriv F a)).restrictScalars ℝ
  have hMdet : M.det = Complex.normSq (deriv F a) := by
    rw [HeegaardFloer.ModelDisk.clm_det]
    simp [M, HeegaardFloer.ModelDisk.clmHol, HeegaardFloer.ModelDisk.clmAnti, Complex.normSq_apply]
    ring
  have hd : HasFDerivAt h (L.comp M) a :=
    (hFa ▸ hL : HasFDerivAt toDisc L (F a)).comp a (hFd'.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  obtain ⟨ψ₀, hψ₀, hmono₀, hend₀⟩ := exists_increasing_boundary
    (continuous_toDisc.comp_continuousOn hFc) hi hs hb (mem_ball_zero_iff.1 ha) hd (by
      rw [show (L.comp M).det = L.det * M.det from LinearMap.det_comp _ _, hMdet]
      exact mul_pos hLdet (Complex.normSq_pos.2 hd0))
  -- the angle at `-i` made `-3π/4`
  have e0 : circlePoint (-(π / 2)) = -Complex.I := by
    apply Complex.ext <;>
      simp only [circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> simp
  have hh0 : h (-Complex.I) = circlePoint (-(3 * π / 4)) := by
    show toDisc (F (-Complex.I)) = _
    rw [hF0, show -(3 * π / 4) = π / 4 - π by ring]
    apply Complex.ext <;>
      simp only [circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      simp [toDisc, squareDisc, toSquare, Real.sin_sub_pi, Real.cos_sub_pi] <;>
      field_simp <;> norm_num <;> rw [← div_eq_mul_inv, Real.div_sqrt]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ψ₀ (-(π / 2)) = -(3 * π / 4) + m * (2 * π) := by
    refine (Circle.exp_eq_exp.1 (Circle.ext ?_))
    exact ((hψ₀ _ ⟨le_rfl, by linarith⟩).trans (e0 ▸ rfl)).trans hh0
  set ψ : ℝ → ℝ := fun t => ψ₀ t - m * (2 * π) with hψdef
  have hψ : ∀ t ∈ Icc (-(π / 2)) (3 * π / 2), circlePoint (ψ t) = h (circlePoint t) :=
      fun t ht => by
    show _ = (toDisc ∘ F) _
    rw [← hψ₀ t ht]
    exact congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨-m, by simp only [hψdef]; push_cast; ring⟩ :
      Circle.exp (ψ t) = Circle.exp (ψ₀ t))
  have hmono : StrictMonoOn ψ (Icc (-(π / 2)) (3 * π / 2)) := fun x hx y hy hxy =>
    sub_lt_sub_right (hmono₀ hx hy hxy) _
  have hlo : ψ (-(π / 2)) = -(3 * π / 4) := by simp only [hψdef]; linarith
  have hhi : ψ (3 * π / 2) = 5 * π / 4 := by simp only [hψdef]; linarith
  have hrange : ∀ t ∈ Icc (-(π / 2)) (3 * π / 2), ψ t ∈ Icc (-(3 * π / 4)) (5 * π / 4) :=
    fun t ht => ⟨hlo ▸ hmono.monotoneOn (left_mem_Icc.2 (by linarith)) ht ht.1,
      hhi ▸ hmono.monotoneOn ht (right_mem_Icc.2 (by linarith)) ht.2⟩
  -- the corners
  have hcorner : ∀ α ∈ Ioo (-(3 * π / 4)) (5 * π / 4), ∀ w ∈ closedRect,
      toDisc w = circlePoint α →
      ∃ t ∈ Ioo (-(π / 2)) (3 * π / 2), ψ t = α ∧ F (circlePoint t) = w := by
    intro α hα w hw e
    obtain ⟨z, hz, rfl⟩ := himc.symm ▸ hw
    have hz1 : ‖z‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun hlt => ?_)
      have := mem_ball_zero_iff.1 (hb (mem_ball_zero_iff.2 hlt))
      rw [hdef, Function.comp_apply, e, norm_circlePoint] at this
      exact this.false
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (-(π / 2)) (3 * π / 2), circlePoint t = z := by
      refine ⟨toIcoMod Real.two_pi_pos (-(π / 2)) (Complex.arg z), ?_, ?_⟩
      · rw [show 3 * π / 2 = -(π / 2) + 2 * π by ring]
        exact toIcoMod_mem_Ico Real.two_pi_pos _ _
      · rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos, zsmul_eq_mul, circlePoint]
        refine Eq.trans ?_ (by simpa [hz1] using Complex.norm_mul_exp_arg_mul_I z :
          Complex.exp (Complex.arg z * Complex.I) = z)
        exact congrArg Subtype.val (Circle.periodic_exp.sub_int_mul_eq _)
    have hr := hrange t (Ico_subset_Icc_self ht)
    have he : ψ t = α := by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.ext
        ((hψ t (Ico_subset_Icc_self ht)).trans e) : Circle.exp (ψ t) = Circle.exp α)
      have h0 : (k : ℝ) < 1 := by nlinarith [hr.2, hα.1]
      have h1 : (-1 : ℝ) < k := by nlinarith [hr.1, hα.2]
      norm_cast at h0 h1
      obtain rfl : k = 0 := by omega
      simpa using hk
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h' => ?_, ht.2⟩, he, rfl⟩
    rw [← h', hlo] at he
    exact hα.1.ne he
  obtain ⟨t₁, ht₁, hψ1, hF1⟩ := hcorner (-(π / 4)) ⟨by linarith, by linarith⟩
    (2 * π - π * Complex.I) ⟨by simp [hπ.le], by simp [hπ.le]⟩ (by
      rw [toDisc]
      apply Complex.ext <;>
        simp only [circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
        simp [squareDisc, toSquare] <;>
        field_simp <;> norm_num <;> rw [← div_eq_mul_inv, Real.div_sqrt])
  obtain ⟨t₂, ht₂, hψ2, hF2⟩ := hcorner (π / 4) ⟨by linarith, by linarith⟩
    (2 * π) ⟨by simp [hπ.le], by simp [hπ.le]⟩ (by
      rw [toDisc]
      apply Complex.ext <;>
        simp only [circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
        simp [squareDisc, toSquare] <;>
        field_simp <;> norm_num <;> rw [← div_eq_mul_inv, Real.div_sqrt])
  obtain ⟨t₃, ht₃, hψ3, hF3⟩ := hcorner (3 * π / 4) ⟨by linarith, by linarith⟩
    0 ⟨by simp [hπ.le], by simp [hπ.le]⟩ (by
      rw [toDisc, show 3 * π / 4 = π - π / 4 by ring]
      apply Complex.ext <;>
        simp only [circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
        simp [squareDisc, toSquare, Real.sin_pi_sub, Real.cos_pi_sub] <;>
        field_simp <;> norm_num <;> rw [← div_eq_mul_inv, Real.div_sqrt])
  have h12 : t₁ < t₂ := (hmono.lt_iff_lt (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂)).1
    (by rw [hψ1, hψ2]; linarith)
  have h23 : t₂ < t₃ := (hmono.lt_iff_lt (Ioo_subset_Icc_self ht₂) (Ioo_subset_Icc_self ht₃)).1
    (by rw [hψ2, hψ3]; linarith)
  -- the side of an angle
  have hside : ∀ t ∈ Icc (-(π / 2)) (3 * π / 2),
      (t ≤ t₁ → (F (circlePoint t)).im = -π) ∧
      (t₁ ≤ t → t ≤ t₂ → (F (circlePoint t)).re = 2 * π) ∧
      (t₂ ≤ t → t ≤ t₃ → (F (circlePoint t)).im = 0) ∧
      (t₃ ≤ t → (F (circlePoint t)).re = 0) := by
    intro t ht
    have hz := hcb (norm_circlePoint t).le
    obtain ⟨s1, s2, s3, s4⟩ := toDisc_side (hmem hz)
      (mem_sphere_zero_iff_norm.1 (hs (mem_sphere_zero_iff_norm.2 (norm_circlePoint t))))
    have e : toDisc (F (circlePoint t)) = circlePoint (ψ t) := (hψ t ht).symm
    rw [e] at s1 s2 s3 s4
    obtain ⟨q1, q2, q3, q4⟩ := quarter_sides (ψ t)
    obtain ⟨r1, r2⟩ := hrange t ht
    have hm' : ∀ {s}, s ∈ Ioo (-(π / 2)) (3 * π / 2) → (t ≤ s → ψ t ≤ ψ s) ∧ (s ≤ t → ψ s ≤ ψ t) :=
      fun hs' => ⟨hmono.monotoneOn ht (Ioo_subset_Icc_self hs'),
        hmono.monotoneOn (Ioo_subset_Icc_self hs') ht⟩
    refine ⟨fun u => ?_, fun u u' => ?_, fun u u' => ?_, fun u => ?_⟩
    · have := (hm' ht₁).1 u
      exact s4 (q4 (abs_le.2 ⟨by linarith, by linarith⟩))
    · have := (hm' ht₁).2 u
      have := (hm' ht₂).1 u'
      exact s1 (q1 (abs_le.2 ⟨by linarith, by linarith⟩))
    · have := (hm' ht₂).2 u
      have := (hm' ht₃).1 u'
      exact s2 (q2 (abs_le.2 ⟨by linarith, by linarith⟩))
    · have := (hm' ht₃).2 u
      exact s3 (q3 (abs_le.2 ⟨by linarith, by linarith⟩))
  -- the automorphism
  obtain ⟨f, f', hfc, hf'c, hfd, -, hfm, hf'm, hfb, hf'b, hlf, hrf, v0, v1, v2, a0, a1, a2⟩ :=
    exists_triangleAutomorphism ht₁.1 h12 (by linarith [ht₃.2] : t₂ < -(π / 2) + 2 * π)
  have hrot : ∀ {z : ℂ}, ‖z‖ ≤ 1 → Complex.I * z ∈ closedBall (0 : ℂ) 1 := fun h =>
    hcb (by simpa using h)
  -- points of the circle from angles
  let c : ℝ → ℂ := fun t => -Complex.I * f' (circlePoint t)
  have hcf : ∀ t, f (Complex.I * c t) = circlePoint t := fun t => by
    show f (Complex.I * (-Complex.I * _)) = _
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
      hrf _ (hcb (norm_circlePoint t).le)]
  have hcn : ∀ t, ‖c t‖ = 1 := fun t => by
    have hle : ‖f' (circlePoint t)‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (hf'm (hcb (norm_circlePoint t).le))
    simp only [c, norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have := mem_ball_zero_iff.1 (hfb (mem_ball_zero_iff.2 hlt))
    rw [hrf _ (hcb (norm_circlePoint t).le), norm_circlePoint] at this
    exact this.false
  have hcc : Continuous c := continuous_const.mul (hf'c.comp_continuous
    (by unfold circlePoint; fun_prop) fun t => hcb (norm_circlePoint t).le)
  have hc2 : c t₂ = Complex.I := by
    show -Complex.I * f' _ = _
    rw [← v2, hlf _ (hcb (by simp))]
    ring
  have hcne : ∀ {s t}, s ∈ Icc (-(π / 2)) (3 * π / 2) → t ∈ Ioo (-(π / 2)) (3 * π / 2) → s ≠ t →
      c s ≠ c t := fun {s t} hs' ht hne e => by
    have e' := congrArg (fun z => h (f (Complex.I * z))) e
    simp only [hcf] at e'
    rw [← hψ s hs', ← hψ t (Ioo_subset_Icc_self ht)] at e'
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.ext e' : Circle.exp (ψ s) = Circle.exp (ψ t))
    have b1 := hrange s hs'
    have b2 : ψ t ∈ Ioo (-(3 * π / 4)) (5 * π / 4) :=
      ⟨hlo ▸ hmono (left_mem_Icc.2 (by linarith)) (Ioo_subset_Icc_self ht) ht.1,
        hhi ▸ hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 (by linarith)) ht.2⟩
    have h0 : (k : ℝ) < 1 := by nlinarith [b1.2, b2.1]
    have h1 : (-1 : ℝ) < k := by nlinarith [b1.1, b2.2]
    norm_cast at h0 h1
    obtain rfl : k = 0 := by omega
    exact hne (hmono.injOn hs' (Ioo_subset_Icc_self ht) (by simpa using hk))
  have hnear : ∀ {t}, t ∈ Ioo (-(π / 2)) (3 * π / 2) → ∀ U ∈ 𝓝 (c t), ∀ r > 0,
      (∃ s ∈ Icc (-(π / 2)) (3 * π / 2), s ∈ Ioo (t - r) t ∧ c s ∈ U ∧ c s ≠ c t) ∧
        ∃ s ∈ Icc (-(π / 2)) (3 * π / 2), s ∈ Ioo t (t + r) ∧ c s ∈ U ∧ c s ≠ c t := by
    intro t ht U hU r hr
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hcc.continuousAt.preimage_mem_nhds hU)
      (isOpen_Ioo.mem_nhds ht))
    set δ := min (ε / 2) (r / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    have hδr : δ < r := (min_le_right _ _).trans_lt (by linarith)
    constructor
    · obtain ⟨u1, u2⟩ := hball (show t - δ ∈ ball t ε by
        simp [abs_of_pos hδ, hδε])
      exact ⟨t - δ, Ioo_subset_Icc_self u2, ⟨by linarith, by linarith⟩, u1,
        hcne (Ioo_subset_Icc_self u2) ht (by linarith)⟩
    · obtain ⟨u1, u2⟩ := hball (show t + δ ∈ ball t ε by
        simp [abs_of_pos hδ, hδε])
      exact ⟨t + δ, Ioo_subset_Icc_self u2, ⟨by linarith, by linarith⟩, u1,
        hcne (Ioo_subset_Icc_self u2) ht (by linarith)⟩
  have hup : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im →
      (0 ≤ z.re → (F (f (Complex.I * z))).re = 2 * π) ∧
      (z.re ≤ 0 → (F (f (Complex.I * z))).im = 0 ∨ (F (f (Complex.I * z))).re = 0) := by
    intro z hz hy
    have hw : ‖Complex.I * z‖ = 1 := by simpa using hz
    constructor <;> intro hx
    · obtain ⟨t, ht, e⟩ := a1 _ hw (by simp; linarith) (by simp; linarith)
      rw [← e]
      exact (hside t ⟨by linarith [ht.1, ht₁.1], by linarith [ht.2, ht₂.2]⟩).2.1 ht.1 ht.2
    · obtain ⟨t, ht, e⟩ := a2 _ hw (by simp; linarith) (by simp; linarith)
      rw [← e]
      have htI : t ∈ Icc (-(π / 2)) (3 * π / 2) :=
        ⟨by linarith [ht.1, ht₂.1], by linarith [ht.2]⟩
      rcases le_total t t₃ with h' | h'
      · exact Or.inl ((hside t htI).2.2.1 ht.1 h')
      · exact Or.inr ((hside t htI).2.2.2 h')
  have hlow : ∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → (F (f (Complex.I * z))).im = -π := by
    intro z hz hy
    obtain ⟨t, ht, e⟩ := a0 (Complex.I * z) (by simpa using hz) (by simp; linarith)
    rw [← e]
    exact (hside t ⟨ht.1, by linarith [ht.2, ht₁.2]⟩).1 ht.2
  have hv : F (f (Complex.I * c t₃)) = 0 := by rw [hcf, hF3]
  have hvim : 0 < (c t₃).im := not_le.1 fun hy => by
    have := hlow _ (hcn t₃) hy
    rw [hv] at this
    simp at this
  refine ⟨fun z => F (f (Complex.I * z)), c t₃, ?_, ?_, ?_, ?_, fun z hz => hmem (hfm (hrot hz)),
    hlow, fun z hz hy => ?_, ?_, ?_, ?_, hv, hcn t₃, ?_, hvim, fun U hU => ?_, fun U hU => ?_⟩
  · exact hFc.comp (hfc.comp (by fun_prop) fun z hz => hrot (mem_closedBall_zero_iff.1 hz))
      fun z hz => hfm (hrot (mem_closedBall_zero_iff.1 hz))
  · intro p hp p' hp' e
    have := congrArg f' (hFi (hfm (hrot hp)) (hfm (hrot hp')) e)
    rw [hlf _ (hrot hp), hlf _ (hrot hp')] at this
    exact mul_left_cancel₀ Complex.I_ne_zero this
  · have hr : MapsTo (fun z : ℂ => Complex.I * z) (ball 0 1) (ball 0 1) := fun z hz => by
      simpa using hz
    exact hFd.comp (hfd.comp (by fun_prop) hr) (hfb.comp hr)
  · rw [← him]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hfb (show Complex.I * z ∈ ball (0 : ℂ) 1 by simpa using hz), rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨-Complex.I * f' w, by simpa using hf'b hw, ?_⟩
      show F (f (Complex.I * (-Complex.I * f' w))) = F w
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
        hrf w (ball_subset_closedBall hw)]
  · rcases le_total 0 z.re with hx | hx
    · exact Or.inl ((hup z hz hy).1 hx)
    · exact Or.inr ((hup z hz hy).2 hx)
  · show F (f (Complex.I * 1)) = _
    rw [mul_one, v1, hF1]
  · show F (f (Complex.I * -1)) = _
    rw [mul_neg_one, v0, e0, hF0]
  · show F (f (Complex.I * Complex.I)) = _
    rw [Complex.I_mul_I, v2, hF2]
  · refine not_le.1 fun hx => ?_
    have := (hup _ (hcn t₃) hvim.le).1 hx
    rw [hv] at this
    simp at this
  · rw [← hc2] at hU
    obtain ⟨⟨s, hsI, hs1, hsU, hsne⟩, ⟨u, huI, hu1, huU, hune⟩⟩ :=
      hnear ht₂ U hU (min (t₂ - t₁) (t₃ - t₂)) (lt_min (by linarith) (by linarith))
    have := min_le_left (t₂ - t₁) (t₃ - t₂)
    have := min_le_right (t₂ - t₁) (t₃ - t₂)
    rw [hc2] at hsne hune
    refine ⟨⟨c s, hsU, hcn s, hsne, ?_⟩, c u, huU, hcn u, hune, ?_⟩
    · beta_reduce
      rw [hcf]
      exact (hside s hsI).2.1 (by linarith [hs1.1]) hs1.2.le
    · beta_reduce
      rw [hcf]
      exact (hside u huI).2.2.1 hu1.1.le (by linarith [hu1.2])
  · obtain ⟨⟨s, hsI, hs1, hsU, hsne⟩, ⟨u, huI, hu1, huU, hune⟩⟩ :=
      hnear ht₃ U hU (t₃ - t₂) (by linarith)
    refine ⟨⟨c s, hsU, hcn s, hsne, ?_⟩, c u, huU, hcn u, hune, ?_⟩
    · beta_reduce
      rw [hcf]
      exact (hside s hsI).2.2.1 (by linarith [hs1.1]) hs1.2.le
    · beta_reduce
      rw [hcf]
      exact (hside u huI).2.2.2 hu1.1.le

end BorderedFloer.ConformalRectangle
