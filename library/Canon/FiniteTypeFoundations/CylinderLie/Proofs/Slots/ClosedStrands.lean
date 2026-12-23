/-
Lines of a slab closed up by ovals, and their linking under congruence.
-/
import Canon.Bridge.Proofs.Clasper.BraidBallBox
import Canon.Bridge.Proofs.Clasper.PureBraid.SlabReading
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Stack
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LinkingInvariance
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Window
import Canon.Lemmas.Knot.CircleFields
import Canon.Lemmas.Knot.LoopLinking

/-!
# Closed strands

Each strand of a tangle in the slab is closed far away by an oval in the plane of its ends.  A
chart which squeezes the slab into a band makes the closed straight lines a link with straight
segments in the slab, so congruence modulo moves of weight four keeps their linking numbers,
which are zero.

## Main definitions and results

* `FiniteTypeFoundations.Slots.closedStrand`: a strand closed by an oval.
* `FiniteTypeFoundations.Slots.loopLinking_closedStrand_eq_zero`.
-/

open Set Function Topology
open Canon (SlabTangle IsSlabChart)
open Canon.SlabTangle (straight)
open Knot.CircleField (re_exp im_exp)
open scoped ContDiff Manifold

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {m : ℕ} {R : ℝ}

/-- The offset of an oval at a point of the circle with the real part `c`, for the size one. -/
def ovalWeight (c : ℝ) : ℝ := Real.smoothTransition (2 + 3 * c) * (1 + c)

/-- The point of the oval over the line `i` at the point `(c, s)` of the circle. -/
def ovalPoint (R : ℝ) (i : ℕ) (c s : ℝ) : Space := !₂[(i : ℝ) + 1, 6 * R * ovalWeight c, 4 * R * s]

/-- The oval over the line `i`, as a curve of period `2π`. -/
def lineOval (R : ℝ) (i : ℕ) (θ : ℝ) : Space := ovalPoint R i (Real.cos θ) (Real.sin θ)

/-- The strand `i` of a tangle closed by the oval. -/
def closedStrand (X : SlabTangle m 0) (R : ℝ) (i : Fin m) (z : Circle) : Space :=
  if (z : ℂ).re ≤ -(2 / 3) then X.toFun i (4 * R * (z : ℂ).im)
  else ovalPoint R i (z : ℂ).re (z : ℂ).im

/-- What a closed strand of `X` is made of: the strand and a part of the plane of its ends. -/
def strandSet (X : SlabTangle m 0) (R : ℝ) (i : Fin m) : Set Space :=
  X.toFun i '' Icc 0 1 ∪ {v | v 0 = (i : ℝ) + 1 ∧ (R ≤ v 1 ∨ v 2 ≤ 0 ∨ 1 ≤ v 2)}

theorem ovalWeight_eq_zero {c : ℝ} (h : c ≤ -(2 / 3)) : ovalWeight c = 0 := by
  rw [ovalWeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem ovalWeight_of_le {c : ℝ} (h : -(1 / 3) ≤ c) : ovalWeight c = 1 + c := by
  rw [ovalWeight, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- Off its segment an oval keeps out of the band and above or below the slab. -/
theorem ovalPoint_cases (hR : 0 ≤ R) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (h : -(2 / 3) < c) :
    6 * R ≤ 6 * R * ovalWeight c ∨ 2 * R ≤ |4 * R * s| := by
  rcases le_or_gt 0 c with hc | hc
  · left
    rw [ovalWeight_of_le (by linarith)]
    nlinarith
  · right
    have : 1 / 2 ≤ |s| := by nlinarith [sq_abs s, abs_nonneg s]
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * R)]
    nlinarith

/-- Beyond the slab a tangle runs on its line. -/
theorem toFun_eq_line (X : SlabTangle m 0) (i : Fin m) {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    X.toFun i t = !₂[(i : ℝ) + 1, 0, t] := by
  obtain ⟨δ, hδ, hv⟩ := X.vertical
  exact hv i t (ht.imp (fun h => by linarith) fun h => by linarith)

theorem sq_re_add_sq_im (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  nlinarith

theorem closedStrand_mem (X : SlabTangle m 0) (hR : 1 ≤ R) (i : Fin m) (z : Circle) :
    closedStrand X R i z ∈ strandSet X R i := by
  unfold closedStrand
  split_ifs with h
  · by_cases ht : 4 * R * (z : ℂ).im ∈ Icc (0 : ℝ) 1
    · exact Or.inl (mem_image_of_mem _ ht)
    · have ht' : 4 * R * (z : ℂ).im ≤ 0 ∨ 1 ≤ 4 * R * (z : ℂ).im := by
        rcases not_and_or.1 ht with h' | h'
        exacts [Or.inl (not_le.1 h').le, Or.inr (not_le.1 h').le]
      rw [toFun_eq_line X i ht']
      exact Or.inr ⟨by simp, Or.inr (by simpa using ht')⟩
  · refine Or.inr ⟨by simp [ovalPoint], ?_⟩
    rcases ovalPoint_cases (R := R) (by linarith) (sq_re_add_sq_im z) (not_le.1 h) with h' | h'
    · exact Or.inl (by simp [ovalPoint]; linarith)
    · refine Or.inr ((le_abs'.1 h').imp (fun h => ?_) fun h => ?_) <;>
        simp [ovalPoint] <;> linarith

/-- Closed strands of different lines are apart. -/
theorem eq_of_mem_strandSet {X : SlabTangle m 0} (hXR : ∀ i t, |X.toFun i t 1| < R) {i j : Fin m}
    {v : Space} (hi : v ∈ strandSet X R i) (hj : v ∈ strandSet X R j) : i = j := by
  have key : ∀ {i j : Fin m}, v ∈ X.toFun i '' Icc 0 1 → v 0 = (j : ℝ) + 1 →
      (R ≤ v 1 ∨ v 2 ≤ 0 ∨ 1 ≤ v 2) → i = j := by
    rintro i j ⟨t, ht, rfl⟩ h0 h
    have ht' : t ≤ 0 ∨ 1 ≤ t := by
      rcases h with h | h
      · linarith [(le_abs_self _).trans_lt (hXR i t)]
      · by_contra hc
        rw [not_or, not_le, not_le] at hc
        have := X.mem_slab i t hc
        rcases h with h | h <;> linarith [this.1, this.2]
    rw [toFun_eq_line X i ht'] at h0
    exact Fin.ext (by exact_mod_cast (by simpa using h0 : ((i : ℕ) : ℝ) = (j : ℕ)))
  rcases hi with hi | ⟨hi, hi'⟩ <;> rcases hj with hj | ⟨hj, hj'⟩
  · obtain ⟨t, ht, rfl⟩ := hi
    obtain ⟨t', ht', e⟩ := hj
    exact (X.injective j i t' ht' t ht e).1.symm
  · exact key hi hj hj'
  · exact (key hj hi hi').symm
  · exact Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ)))

/-! ### The link of the ovals -/

theorem contDiff_lineOval (R : ℝ) (i : ℕ) : ContDiff ℝ ∞ (lineOval R i) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact contDiff_const
  · show ContDiff ℝ ∞ fun θ => 6 * R * ovalWeight (Real.cos θ)
    exact contDiff_const.mul ((Real.smoothTransition.contDiff.comp
      (contDiff_const.add (contDiff_const.mul Real.contDiff_cos))).mul
      (contDiff_const.add Real.contDiff_cos))
  · exact contDiff_const.mul Real.contDiff_sin

theorem deriv_lineOval_ne_zero (hR : 0 < R) (i : ℕ) (θ : ℝ) : deriv (lineOval R i) θ ≠ 0 := by
  intro h0
  have hd := ((contDiff_lineOval R i).differentiable (by simp) θ).hasDerivAt
  rw [h0] at hd
  have hc : ∀ k : Fin 3, HasDerivAt (fun θ => lineOval R i θ k) 0 θ := fun k => by
    simpa [comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt θ hd
  have h2 : 4 * R * Real.cos θ = 0 :=
    (((Real.hasDerivAt_sin θ).const_mul (4 * R)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ => by simp [lineOval, ovalPoint])).unique (hc 2)
  have hcos : Real.cos θ = 0 := by
    simpa [hR.ne'] using h2
  have hev : (fun θ => lineOval R i θ 1) =ᶠ[𝓝 θ] fun θ => 6 * R * (1 + Real.cos θ) := by
    filter_upwards [Real.continuous_cos.continuousAt.eventually_mem
      (Ioi_mem_nhds (show -(1 / 3) < Real.cos θ by rw [hcos]; norm_num))] with u hu
    simp [lineOval, ovalPoint, ovalWeight_of_le (le_of_lt hu)]
  have h1 : 6 * R * -Real.sin θ = 0 :=
    ((((Real.hasDerivAt_cos θ).const_add 1).const_mul (6 * R)).congr_of_eventuallyEq hev).unique
      (hc 1)
  have hsin : Real.sin θ = 0 := by simpa [hR.ne'] using h1
  have := Real.sin_sq_add_cos_sq θ
  rw [hsin, hcos] at this
  norm_num at this

theorem lineOval_injective (hR : 0 < R) {i j : Fin m} {s t : ℝ}
    (h : lineOval R i s = lineOval R j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : ((i : ℕ) : ℝ) = (j : ℕ) := by
    simpa [lineOval, ovalPoint] using congrArg (fun v : Space => v 0) h
  have h1 : ovalWeight (Real.cos s) = ovalWeight (Real.cos t) := by
    have := congrArg (fun v : Space => v 1) h
    simpa [lineOval, ovalPoint, hR.ne'] using this
  have h2 : Real.sin s = Real.sin t := by
    have := congrArg (fun v : Space => v 2) h
    simpa [lineOval, ovalPoint, hR.ne'] using this
  have hsq : Real.cos s = Real.cos t ∨ Real.cos s = -Real.cos t := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    have := Real.sin_sq_add_cos_sq s
    rw [h2] at this
    linarith [Real.sin_sq_add_cos_sq t]
  have hw : ∀ c : ℝ, 0 < c → c ≤ 1 → ovalWeight (-c) < ovalWeight c := fun c hc hc1 => by
    rw [ovalWeight_of_le (c := c) (by linarith), ovalWeight]
    nlinarith [Real.smoothTransition.le_one (2 + 3 * -c), Real.smoothTransition.nonneg (2 + 3 * -c)]
  have hcos : Real.cos s = Real.cos t := hsq.elim id fun e => by
    rcases lt_trichotomy (Real.cos t) 0 with hn | hz | hp
    · have := hw (-Real.cos t) (by linarith) (by linarith [Real.neg_one_le_cos t])
      rw [neg_neg, ← e] at this
      linarith
    · rw [e, hz, neg_zero]
    · have := hw _ hp (Real.cos_le_one t)
      rw [← e] at this
      linarith
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.ext (Complex.ext
    (by rw [re_exp, re_exp, hcos]) (by rw [im_exp, im_exp, h2])) : Circle.exp s = Circle.exp t)
  exact ⟨Fin.ext (by exact_mod_cast h0), k, by rw [hk]; ring⟩

theorem periodic_lineOval (R : ℝ) (i : ℕ) : Periodic (lineOval R i) (2 * Real.pi) := fun θ => by
  simp only [lineOval, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The ovals as a link. -/
def ovalLink (hR : 0 < R) (m : ℕ) : Canon.ProperLink (𝓡 3) Space m 0 :=
  (Clasper.Link.ofLink (P := fun p : Fin 0 × Bool => p.1.elim0)
    (Knot.Link.ofContDiff (fun i : Fin m => lineOval R i) (fun i => contDiff_lineOval R i)
      (fun i => periodic_lineOval R i) (fun i => deriv_lineOval_ne_zero hR i)
      fun _ _ _ _ h => lineOval_injective hR h)).toProperLink

@[simp] theorem ovalLink_circle (hR : 0 < R) (i : Fin m) (t : ℝ) :
    (ovalLink hR m).circle i t = lineOval R i (2 * Real.pi * t) := rfl

/-- The slab squeezed into a band is a chart for the link of the ovals. -/
theorem exists_isSlabChart (hR : 1 ≤ R) (m : ℕ) :
    ∃ e : Space → Space,
      IsSlabChart (Manifold.Orientation.euclidean 3).toOther m e
          (ovalLink (zero_lt_one.trans_le hR) m) ∧
        (∀ v : Space, |v 1| ≤ R → e v = v) ∧ ∀ v, e v 2 = v 2 ∧ |e v 1| < 2 * R := by
  obtain ⟨q, hq, hqd, hqf, hqr⟩ :=
    Clasper.BraidBall.exists_squeeze (l := -R) (r := R) (δ := R) (by linarith) (by linarith)
  set g : Fin 3 → ℝ → ℝ := ![id, q, id] with hg
  have hgs : ∀ k, ContDiff ℝ ∞ (g k) := fun k => by
    fin_cases k
    exacts [contDiff_id, hq, contDiff_id]
  have hgd : ∀ k t, 0 < deriv (g k) t := fun k t => by
    fin_cases k <;> simp [hg, hqd]
  set e := Clasper.BraidBall.coordMap g
  have hfix : ∀ v : Space, |v 1| ≤ R → e v = v := fun v hv => by
    ext k
    fin_cases k <;> simp [e, hg, hqf _ (abs_le.1 hv)]
  have hval : ∀ v, e v 2 = v 2 ∧ |e v 1| < 2 * R := fun v => by
    have := hqr (v 1)
    simp [e, hg, abs_lt]
    constructor <;> linarith [this.1, this.2]
  refine ⟨e, ⟨?_, Subset.antisymm ?_ ?_⟩, hfix, hval⟩
  · rw [Manifold.Orientation.toOther_euclidean]
    exact Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving
      (Clasper.BraidBall.contDiff_coordMap hgs).contMDiff
      (Clasper.BraidBall.injective_coordMap fun k =>
        (strictMono_of_deriv_pos (hgd k)).injective)
      (Clasper.BraidBall.isOrientationPreserving_coordMap hgs hgd)
  · rintro _ ⟨hL, u, hu, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, e u ∈ range ((ovalLink (zero_lt_one.trans_le hR) m).circle i) := by
      rcases hL with h | h
      · exact mem_iUnion.1 h
      · exact (mem_iUnion.1 h).choose.elim0
    obtain ⟨t, ht⟩ := hi
    rw [ovalLink_circle] at ht
    set θ := 2 * Real.pi * t
    have h2 : 4 * R * Real.sin θ = u 2 := by
      rw [← (hval u).1, ← ht]
      simp [lineOval, ovalPoint]
    have hc : Real.cos θ ≤ -(2 / 3) := by
      by_contra hc
      rcases ovalPoint_cases (R := R) (by linarith) (Real.cos_sq_add_sin_sq θ) (not_le.1 hc) with
        h | h
      · have := (le_abs_self _).trans_lt (hval u).2
        rw [← ht] at this
        simp [lineOval, ovalPoint] at this
        linarith
      · rw [h2, abs_of_nonneg hu.1] at h
        linarith [hu.2]
    have hv : e u = !₂[(i : ℝ) + 1, 0, u 2] := by
      rw [← ht, ← h2, lineOval, ovalPoint, ovalWeight_eq_zero hc, mul_zero]
    refine ⟨_, mem_iUnion.2 ⟨i, u 2, hu, rfl⟩, ?_⟩
    rw [hfix _ (by simp [Canon.BraidWord.strand_nil]; linarith), Canon.BraidWord.strand_nil, hv]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hy
    refine ⟨?_, mem_image_of_mem _ (by simpa [Canon.BraidWord.strand_two] using hz)⟩
    rw [hfix _ (by simp [Canon.BraidWord.strand_nil]; linarith), Canon.BraidWord.strand_nil]
    set a := z / (4 * R)
    have ha0 : 0 ≤ a := div_nonneg hz.1 (by linarith)
    have ha1 : a ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith [hz.2]
    have hsin := Real.sin_arcsin (x := a) (by linarith) (by linarith)
    refine Or.inl (mem_iUnion.2 ⟨p, (Real.pi - Real.arcsin a) / (2 * Real.pi), ?_⟩)
    rw [ovalLink_circle, mul_div_cancel₀ _ (by positivity), lineOval, ovalPoint, Real.sin_pi_sub,
      hsin, Real.cos_pi_sub, ovalWeight_eq_zero, mul_zero,
      mul_div_cancel₀ z (by linarith : (4 * R : ℝ) ≠ 0)]
    have h3 : 2 / 3 ≤ Real.cos (Real.arcsin a) := by
      rw [Real.cos_arcsin]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    linarith

/-- The link with a tangle in place of the segments consists of the closed strands. -/
theorem scaledCircle_linkOf {e : Space → Space} {hR : 0 < R}
    (h : IsSlabChart (Manifold.Orientation.euclidean 3).toOther m e (ovalLink hR m))
    (hR1 : 1 ≤ R) (hfix : ∀ v : Space, |v 1| ≤ R → e v = v)
    (hval : ∀ v, e v 2 = v 2 ∧ |e v 1| < 2 * R) {X : SlabTangle m 0}
    (hXR : ∀ i t, |X.toFun i t 1| < R) (i : Fin m) (θ : ℝ) :
    scaledCircle (h.linkOf X) i θ = closedStrand X R i (Circle.exp θ) := by
  have hθ : 2 * Real.pi * ((2 * Real.pi)⁻¹ * θ) = θ :=
    mul_inv_cancel_left₀ (by positivity) θ
  show IsSlabChart.place e X (lineOval R i (2 * Real.pi * ((2 * Real.pi)⁻¹ * θ))) = _
  rw [hθ, closedStrand, re_exp, im_exp]
  split_ifs with hc
  · by_cases hz : 4 * R * Real.sin θ ∈ Icc (0 : ℝ) 1
    · have hs : lineOval R i θ =
          e (Canon.BraidWord.strand ([] : Canon.BraidWord m) i (4 * R * Real.sin θ)) := by
        rw [hfix _ (by simp [Canon.BraidWord.strand_nil]; linarith), Canon.BraidWord.strand_nil,
          lineOval, ovalPoint, ovalWeight_eq_zero hc, mul_zero]
      rw [hs, h.place_strand X i hz, hfix _ (hXR i _).le]
    · rw [IsSlabChart.place_of_notMem, toFun_eq_line X i, lineOval, ovalPoint,
        ovalWeight_eq_zero hc, mul_zero]
      · rcases not_and_or.1 hz with h' | h'
        exacts [Or.inl (not_le.1 h').le, Or.inr (not_le.1 h').le]
      · rintro ⟨u, hu, e1⟩
        refine hz ?_
        have := congrArg (fun v : Space => v 2) e1
        simp only [(hval u).1, lineOval, ovalPoint] at this
        rw [show 4 * R * Real.sin θ = u 2 by simpa using this.symm]
        exact hu
  · rw [IsSlabChart.place_of_notMem, lineOval]
    rintro ⟨u, hu, e1⟩
    rcases ovalPoint_cases (R := R) (by linarith) (Real.cos_sq_add_sin_sq θ) (not_le.1 hc) with
      h' | h'
    · have := (le_abs_self _).trans_lt (hval u).2
      rw [e1] at this
      simp [lineOval, ovalPoint] at this
      linarith
    · have h2 : 4 * R * Real.sin θ = u 2 := by
        rw [← (hval u).1, e1]
        simp [lineOval, ovalPoint]
      rw [h2, abs_of_nonneg hu.1] at h'
      linarith [hu.2]

/-- The strand `i` of a congruent tangle closed far away does not link the strand `j`. -/
theorem loopLinking_closedStrand_eq_zero {X : SlabTangle m 0} {w : ℕ} (hw : 4 ≤ w)
    (hX : X.IsCongruent w (straight m 0)) (hR : 1 ≤ R) (hXR : ∀ i t, |X.toFun i t 1| < R)
    {i j : Fin m} (hij : i ≠ j) {K : ℝ → Space} (hK : ContDiff ℝ 1 K)
    (hp : Periodic K (2 * Real.pi)) (hKj : ∀ θ, K θ = closedStrand X R j (Circle.exp θ))
    (ℓ : C(Circle, ↥(range K)ᶜ)) (hℓ : ∀ z, (ℓ z : Space) = closedStrand X R i z) :
    Knot.loopLinking hK hp ℓ = 0 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨e, h, hfix, hval⟩ := exists_isSlabChart hR m
  have hs : ∀ i t, |(straight m 0).toFun i t 1| < R := fun i t => by simp [straight]; linarith
  have heval : ∀ (Y : SlabTangle m 0), (∀ i t, |Y.toFun i t 1| < R) → ∀ i,
      scaledCircle (h.linkOf Y) i = fun θ => closedStrand Y R i (Circle.exp θ) := fun Y hY i =>
    funext fun θ => scaledCircle_linkOf h hR hfix hval hY i θ
  have hlk := linkingIntegral_circle_eq_of_isCkEquivalent le_rfl
    (h.isCkEquivalent_of_isCongruent (k := 2) (by omega) hX) (Ne.symm hij)
  rw [heval X hXR, heval X hXR, heval _ hs, heval _ hs] at hlk
  have hnil : ∀ i : Fin m, (fun θ => closedStrand (straight m 0) R i (Circle.exp θ)) =
      lineOval R i := fun i => funext fun θ => by
    rw [closedStrand, lineOval, re_exp, im_exp]
    split_ifs with hc
    · simp [straight, ovalPoint, ovalWeight_eq_zero hc]
    · rfl
  rw [hnil, hnil] at hlk
  -- two ovals in different planes do not link
  have hOi : ∀ u : ℝ, ∀ z : Circle, (1 - u) • ovalPoint R i (z : ℂ).re (z : ℂ).im +
      u • !₂[(i : ℝ) + 1, 0, 0] ∈ (range (lineOval R j))ᶜ := by
    rintro u z ⟨θ, hθ⟩
    have := congrArg (fun v : Space => v 0) hθ
    simp [lineOval, ovalPoint] at this
    exact hij (Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ))))
  have hcont : Continuous fun q : unitInterval × Circle =>
      (1 - (q.1 : ℝ)) • ovalPoint R i (q.2 : ℂ).re (q.2 : ℂ).im +
        (q.1 : ℝ) • (!₂[(i : ℝ) + 1, 0, 0] : Space) := by
    have hw : Continuous ovalWeight := by
      unfold ovalWeight
      exact (Real.smoothTransition.continuous.comp (by fun_prop)).mul (by fun_prop)
    have hc : Continuous fun z : Circle => ovalPoint R i (z : ℂ).re (z : ℂ).im := by
      unfold ovalPoint
      fun_prop
    have hu : Continuous fun q : unitInterval × Circle => (q.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub hu).smul (hc.comp continuous_snd)).add
      (hu.smul continuous_const)
  have hmem : ∀ z : Circle,
      ovalPoint R i (z : ℂ).re (z : ℂ).im ∈ (range (lineOval R j))ᶜ := fun z => by
    simpa using hOi 0 z
  let ℓ₀ : C(Circle, ↥(range (lineOval R j))ᶜ) := ⟨fun z => ⟨_, hmem z⟩,
    ((hcont.comp (by fun_prop : Continuous fun z : Circle => ((0 : unitInterval), z))).congr
      fun z => by simp).subtype_mk hmem⟩
  have hO : ContDiff ℝ 1 (lineOval R j) := (contDiff_lineOval R j).of_le ENat.LEInfty.out
  have h0 : Knot.loopLinking hO (periodic_lineOval R j) ℓ₀ = 0 := by
    let c : ↥(range (lineOval R j))ᶜ := ⟨!₂[(i : ℝ) + 1, 0, 0], by simpa using hOi 1 1⟩
    rw [Knot.loopLinking_eq_of_homotopic hO (periodic_lineOval R j) (ℓ' := ContinuousMap.const _ c)
      ⟨⟨⟨fun q => ⟨_, hOi (q.1 : ℝ) q.2⟩, hcont.subtype_mk _⟩, fun z => Subtype.ext (by simp [ℓ₀]),
        fun z => Subtype.ext (by simp [c])⟩⟩]
    exact Circle.degree_const (Knot.solidAngleCircle hO (periodic_lineOval R j) c)
  have hcs : ContDiff ℝ 1 fun θ => closedStrand X R i (Circle.exp θ) := by
    rw [← heval X hXR]
    exact ((((h.linkOf X).isProperLinkFamily.circle_smooth i).contDiff).comp
      (contDiff_const.mul contDiff_id)).of_le ENat.LEInfty.out
  have e1 := Knot.loopLinking_mul_eq_linkingIntegral hK hp hcs (fun u t e => (ℓ (Circle.exp t)).2
    ⟨u, e.trans (hℓ _).symm⟩) ℓ fun s => hℓ _
  have e0 := Knot.loopLinking_mul_eq_linkingIntegral hO (periodic_lineOval R j) (γ := lineOval R i)
    ((contDiff_lineOval R i).of_le ENat.LEInfty.out)
    (fun u t e => hij (lineOval_injective hR0 e).1.symm) ℓ₀ fun s => by
      simp only [ℓ₀, ContinuousMap.coe_mk, lineOval, re_exp, im_exp]
  have eK : Knot.linkingIntegral K (fun θ => closedStrand X R i (Circle.exp θ)) =
      Knot.linkingIntegral (fun θ => closedStrand X R j (Circle.exp θ))
        fun θ => closedStrand X R i (Circle.exp θ) := by rw [← funext hKj]
  rw [eK] at e1
  rw [hlk, h0, Int.cast_zero, zero_mul] at e0
  rw [← e0] at e1
  have hπ : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  exact_mod_cast (mul_eq_zero.1 e1).resolve_right hπ

end FiniteTypeFoundations.Slots

end
