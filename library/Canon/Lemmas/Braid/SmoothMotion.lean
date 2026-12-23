import Canon.Braid.Box
import Canon.Lemmas.Braid.GeometricIsotopy
import Canon.Lemmas.Knot.OneBridge

/-!
# Smooth isotopies of geometric braids and of the knots around them

`Canon.Lemmas.Braid.GeometricIsotopy` joins the strands of two words of the same braid by a
continuous family of braids. This file gives the smooth version: the family can be chosen jointly
smooth in the parameter of the family and the depth, and the strands keep their first coordinate
between `0` and `n - 1` throughout. A knot that contains a braid in the box of the braids, and is
planar outside the box, is then moved along such a family by an isotopy, so that the knot around
the geometric braid of a word depends, up to isotopy, only on the braid of the word.

## Main definitions

* `Braid.SmoothMotionIsotopic f g`: the families `f` and `g` of moving points are joined by a
  smooth family of families of distinct points.
* `Braid.braidPush Γ e v`: the horizontal push of space that carries the braid `Γ 0` to the braid
  `Γ v`.
* `Braid.twistMap c A χ`: the twist of space about a vertical line, through an angle that depends
  on the height and on the distance to the line.

## Main results

* `Braid.smoothMotionIsotopic_strand_of_mk_eq`: the strands of two words that represent the same
  braid are smoothly isotopic.
* `Braid.exists_smooth_isotopy_geometricBraid_of_mk_eq`: the same, with the strands run through
  within one unit of depth as in the geometric braids.
* `Braid.exists_isotopic_of_braid_family`: a knot that meets the box in the first braid of a
  smooth family of braids is isotopic to a knot that meets it in the last one.
* `Braid.exists_isotopic_of_mk_eq`: a knot that meets the box in the geometric braid of a word is
  isotopic to a knot that meets it in the geometric braid of any other word of the same braid.
* `Braid.exists_isotopic_twistMap`: the image of a knot under a twist of space is isotopic to the
  knot.
-/

open scoped Manifold ContDiff

namespace Braid

variable {n : ℕ}

/-! ### Smooth isotopies of families of moving points -/

/-- Two families `f`, `g` of `n` moving points of the plane are smoothly isotopic: there is a
deformation `H v`, jointly smooth in `v` and the depth, from `H 0 = f` to `H 1 = g` such that, for
`0 ≤ v ≤ 1`, the point `k` is at `k` at every depth `t ≤ 0` and at the end point of `f` at every
depth `t ≥ T`, the `n` points are distinct at every depth, and their first coordinates lie
between `0` and `n - 1`. -/
def SmoothMotionIsotopic (f g : Fin n → ℝ → ℂ) : Prop :=
  ∃ (T : ℝ) (H : ℝ → Fin n → ℝ → ℂ), 0 ≤ T ∧
    (∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 k p.2) ∧
    (∀ k t, H 0 k t = f k t) ∧ (∀ k t, H 1 k t = g k t) ∧
    (∀ v, 0 ≤ v → v ≤ 1 → ∀ k t, t ≤ 0 → H v k t = (k.val : ℂ)) ∧
    (∀ v, 0 ≤ v → v ≤ 1 → ∀ k t, T ≤ t → H v k t = f k T) ∧
    (∀ v, 0 ≤ v → v ≤ 1 → ∀ t, Function.Injective fun k => H v k t) ∧
    (∀ v, 0 ≤ v → v ≤ 1 → ∀ k t, 0 ≤ (H v k t).re ∧ (H v k t).re ≤ (n : ℝ) - 1)

/-- A smooth isotopy of families of moving points is an isotopy. -/
theorem SmoothMotionIsotopic.motionIsotopic {f g : Fin n → ℝ → ℂ}
    (h : SmoothMotionIsotopic f g) : MotionIsotopic f g := by
  obtain ⟨T, H, hT, hc, h0, h1, htop, hbot, hinj, -⟩ := h
  exact ⟨T, H, hT, fun k => (hc k).continuous, h0, h1, htop, hbot, hinj⟩

/-- A smooth family of moving points that are distinct at every depth, start at the points
`0, …, n - 1`, are at rest from some depth on and keep their first coordinates between `0` and
`n - 1` is smoothly isotopic to itself. -/
theorem SmoothMotionIsotopic.refl {f : Fin n → ℝ → ℂ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (h0 : ∀ k t, t ≤ 0 → f k t = (k.val : ℂ)) {T : ℝ} (hT : 0 ≤ T)
    (h1 : ∀ k t, T ≤ t → f k t = f k T) (hinj : ∀ t, Function.Injective fun k => f k t)
    (hre : ∀ k t, 0 ≤ (f k t).re ∧ (f k t).re ≤ (n : ℝ) - 1) :
    SmoothMotionIsotopic f f :=
  ⟨T, fun _ => f, hT, fun k => (hf k).comp contDiff_snd, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ k t ht => h0 k t ht, fun _ _ _ k t ht => h1 k t ht, fun _ _ _ t => hinj t,
    fun _ _ _ k t => hre k t⟩

/-- Smooth isotopy of families of moving points is symmetric. -/
theorem SmoothMotionIsotopic.symm {f g : Fin n → ℝ → ℂ} (h : SmoothMotionIsotopic f g) :
    SmoothMotionIsotopic g f := by
  obtain ⟨T, H, hT, hc, h0, h1, htop, hbot, hinj, hre⟩ := h
  refine ⟨T, fun v => H (1 - v), hT, fun k => ?_, fun k t => ?_, fun k t => ?_,
    fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 t => ?_,
    fun v hv0 hv1 k t => ?_⟩
  · exact (hc k).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  · simp only [sub_zero]
    exact h1 k t
  · simp only [sub_self]
    exact h0 k t
  · exact htop (1 - v) (by linarith) (by linarith) k t ht
  · show H (1 - v) k t = g k T
    rw [hbot (1 - v) (by linarith) (by linarith) k t ht, ← h1 k T,
      hbot 1 zero_le_one le_rfl k T le_rfl]
  · exact hinj (1 - v) (by linarith) (by linarith) t
  · exact hre (1 - v) (by linarith) (by linarith) k t

/-- Smooth isotopy of families of moving points is transitive: the two deformations are run
through one after the other, each by a smooth function that is constant near the ends. -/
theorem SmoothMotionIsotopic.trans {f g h : Fin n → ℝ → ℂ} (hfg : SmoothMotionIsotopic f g)
    (hgh : SmoothMotionIsotopic g h) : SmoothMotionIsotopic f h := by
  obtain ⟨T₁, H₁, hT₁, hc₁, h0₁, h1₁, htop₁, hbot₁, hinj₁, hre₁⟩ := hfg
  obtain ⟨T₂, H₂, hT₂, hc₂, h0₂, h1₂, htop₂, hbot₂, hinj₂, hre₂⟩ := hgh
  have hfT : ∀ k t, T₁ ≤ t → f k t = f k T₁ := fun k t ht => by
    rw [← h0₁ k t, hbot₁ 0 le_rfl zero_le_one k t ht]
  have hgT₁ : ∀ k t, T₁ ≤ t → g k t = f k T₁ := fun k t ht => by
    rw [← h1₁ k t, hbot₁ 1 zero_le_one le_rfl k t ht]
  have hgT₂ : ∀ k t, T₂ ≤ t → g k t = g k T₂ := fun k t ht => by
    rw [← h0₂ k t, hbot₂ 0 le_rfl zero_le_one k t ht]
  have hend : ∀ k, g k T₂ = f k (max T₁ T₂) := fun k => by
    rw [hfT k _ (le_max_left _ _), ← hgT₁ k _ (le_max_left T₁ T₂), hgT₂ k _ (le_max_right _ _)]
  have hφ : ∀ x : ℝ, 0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  -- the deformation at `v` is a member of the first or of the second deformation
  have hcase : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      (∀ k t, H₁ (Real.smoothTransition (2 * v)) k t +
        H₂ (Real.smoothTransition (2 * v - 1)) k t - g k t =
          H₁ (Real.smoothTransition (2 * v)) k t) ∨
      (∀ k t, H₁ (Real.smoothTransition (2 * v)) k t +
        H₂ (Real.smoothTransition (2 * v - 1)) k t - g k t =
          H₂ (Real.smoothTransition (2 * v - 1)) k t) := by
    intro v hv0 hv1
    rcases le_total v (1 / 2) with hv | hv
    · left
      intro k t
      have e : Real.smoothTransition (2 * v - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [e, h0₂]
      ring
    · right
      intro k t
      have e : Real.smoothTransition (2 * v) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      rw [e, h1₁]
      ring
  refine ⟨max T₁ T₂, fun v k t => H₁ (Real.smoothTransition (2 * v)) k t +
      H₂ (Real.smoothTransition (2 * v - 1)) k t - g k t,
    hT₁.trans (le_max_left _ _), fun k => ?_, fun k t => ?_, fun k t => ?_,
    fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 t => ?_,
    fun v hv0 hv1 k t => ?_⟩
  · have e1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition (2 * p.1), p.2) :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
    have e2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition (2 * p.1 - 1), p.2) :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
    have e3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => g k p.2 := by
      have e4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => H₁ 1 k p.2 :=
        (hc₁ k).comp (contDiff_const.prodMk contDiff_snd)
      have e5 : (fun p : ℝ × ℝ => g k p.2) = fun p : ℝ × ℝ => H₁ 1 k p.2 :=
        funext fun p => (h1₁ k p.2).symm
      rw [e5]
      exact e4
    exact (((hc₁ k).comp e1).add ((hc₂ k).comp e2)).sub e3
  · have e1 : Real.smoothTransition (2 * 0) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    have e2 : Real.smoothTransition (2 * 0 - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only
    rw [e1, e2, h0₁, h0₂]
    ring
  · have e1 : Real.smoothTransition (2 * 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have e2 : Real.smoothTransition (2 * 1 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only
    rw [e1, e2, h1₁, h1₂]
    ring
  · simp only
    rcases hcase v hv0 hv1 with e | e
    · rw [e]
      exact htop₁ _ (hφ _).1 (hφ _).2 k t ht
    · rw [e]
      exact htop₂ _ (hφ _).1 (hφ _).2 k t ht
  · simp only
    rcases hcase v hv0 hv1 with e | e
    · rw [e, hbot₁ _ (hφ _).1 (hφ _).2 k t ((le_max_left _ _).trans ht),
        hfT k _ (le_max_left _ _)]
    · rw [e, hbot₂ _ (hφ _).1 (hφ _).2 k t ((le_max_right _ _).trans ht), hend k]
  · rcases hcase v hv0 hv1 with e | e
    · have e' : (fun k => H₁ (Real.smoothTransition (2 * v)) k t +
          H₂ (Real.smoothTransition (2 * v - 1)) k t - g k t) =
          fun k => H₁ (Real.smoothTransition (2 * v)) k t := funext fun k => e k t
      rw [e']
      exact hinj₁ _ (hφ _).1 (hφ _).2 t
    · have e' : (fun k => H₁ (Real.smoothTransition (2 * v)) k t +
          H₂ (Real.smoothTransition (2 * v - 1)) k t - g k t) =
          fun k => H₂ (Real.smoothTransition (2 * v - 1)) k t := funext fun k => e k t
      rw [e']
      exact hinj₂ _ (hφ _).1 (hφ _).2 t
  · simp only
    rcases hcase v hv0 hv1 with e | e
    · rw [e]
      exact hre₁ _ (hφ _).1 (hφ _).2 k t
    · rw [e]
      exact hre₂ _ (hφ _).1 (hφ _).2 k t

/-- Two smooth families of moving points that have the same order pattern at every depth, start
at the points `0, …, n - 1`, rest at the same end points from the depth `T` on and keep their
first coordinates between `0` and `n - 1` are smoothly isotopic, along the straight segments that
join them. -/
theorem SmoothMotionIsotopic.of_sameOrderPattern {f g : Fin n → ℝ → ℂ}
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hg : ∀ k, ContDiff ℝ ∞ (g k))
    (h : ∀ t, SameOrderPattern (fun k => f k t) (fun k => g k t))
    (hf0 : ∀ k t, t ≤ 0 → f k t = (k.val : ℂ)) (hg0 : ∀ k t, t ≤ 0 → g k t = (k.val : ℂ))
    {T : ℝ} (hT : 0 ≤ T) (hf1 : ∀ k t, T ≤ t → f k t = f k T)
    (hg1 : ∀ k t, T ≤ t → g k t = f k T)
    (hfre : ∀ k t, 0 ≤ (f k t).re ∧ (f k t).re ≤ (n : ℝ) - 1)
    (hgre : ∀ k t, 0 ≤ (g k t).re ∧ (g k t).re ≤ (n : ℝ) - 1) : SmoothMotionIsotopic f g := by
  refine ⟨T, fun v k t => (1 - v) * f k t + v * g k t, hT, fun k => ?_, fun k t => ?_,
    fun k t => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 t => ?_,
    fun v hv0 hv1 k t => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => f k p.2 := (hf k).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => g k p.2 := (hg k).comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h3).mul h1).add (h3.mul h2)
  · simp
  · simp
  · simp only
    rw [hf0 k t ht, hg0 k t ht]
    ring
  · simp only
    rw [hf1 k t ht, hg1 k t ht]
    ring
  · exact (h t).segment_injective hv0 hv1
  · have e : ((1 - (v : ℂ)) * f k t + (v : ℂ) * g k t).re =
        (1 - v) * (f k t).re + v * (g k t).re := by
      simp
    rw [e]
    have h1 := hfre k t
    have h2 := hgre k t
    have hv1' : 0 ≤ 1 - v := by linarith
    constructor
    · exact add_nonneg (mul_nonneg hv1' h1.1) (mul_nonneg hv0 h2.1)
    · nlinarith [mul_le_mul_of_nonneg_left h1.2 hv1', mul_le_mul_of_nonneg_left h2.2 hv0]

/-! ### The strands of a word -/

/-- The strands of a word are smoothly isotopic to themselves. -/
theorem smoothMotionIsotopic_strand_refl (w : List (Fin (n - 1) × Bool)) :
    SmoothMotionIsotopic (strand w) (strand w) :=
  SmoothMotionIsotopic.refl (fun k => contDiff_strand w k)
    (fun k _ ht => strand_of_nonpos w k ht) (Nat.cast_nonneg w.length)
    (fun k t ht => by rw [strand_of_length_le w k ht, strand_length]) (strand_injective w)
    (fun k t => strand_re_mem w k t)

/-- The stacked strands keep their first coordinates between `0` and `n - 1`. -/
theorem stackAt_re_mem (a c : List (Fin (n - 1) × Bool)) {s : ℝ} (hs : (a.length : ℝ) ≤ s)
    (k : Fin n) (t : ℝ) :
    0 ≤ (stackAt a c s k t).re ∧ (stackAt a c s k t).re ≤ (n : ℝ) - 1 := by
  rcases le_total t s with ht | ht
  · rw [stackAt_of_le a c k ht]
    exact strand_re_mem a k t
  · rw [stackAt_of_ge a c k hs ht]
    exact strand_re_mem c _ _

/-- Moving the lower word of a stack up or down is a smooth isotopy. -/
theorem smoothMotionIsotopic_stackAt (a c : List (Fin (n - 1) × Bool)) {s s' : ℝ}
    (hs : (a.length : ℝ) ≤ s) (hs' : (a.length : ℝ) ≤ s') :
    SmoothMotionIsotopic (stackAt a c s) (stackAt a c s') := by
  have ha : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c.length := Nat.cast_nonneg _
  have hσ : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      (a.length : ℝ) ≤ (1 - v) * s + v * s' ∧ (1 - v) * s + v * s' ≤ max s s' := by
    intro v hv0 hv1
    have h1 : s ≤ max s s' := le_max_left _ _
    have h2 : s' ≤ max s s' := le_max_right _ _
    constructor <;> nlinarith
  have hend : ∀ σ : ℝ, (a.length : ℝ) ≤ σ → σ ≤ max s s' → ∀ k t, max s s' + c.length ≤ t →
      stackAt a c σ k t = ((strandPerm c (strandPerm a k)).val : ℂ) := by
    intro σ h1 h2 k t ht
    rw [stackAt_of_ge a c k h1 (by linarith), strand_of_length_le c _ (by linarith)]
  refine ⟨max s s' + c.length, fun v => stackAt a c ((1 - v) * s + v * s'), ?_, fun k => ?_,
    fun k t => ?_, fun k t => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 k t ht => ?_,
    fun v hv0 hv1 t => ?_, fun v hv0 hv1 k t => ?_⟩
  · have := le_max_left s s'
    linarith
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => strand a k p.2 :=
      (contDiff_strand a k).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        strand c (strandPerm a k) (p.2 - ((1 - p.1) * s + p.1 * s')) :=
      (contDiff_strand c _).comp
        (contDiff_snd.sub (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
          (contDiff_fst.mul contDiff_const)))
    exact h1.add (h2.sub contDiff_const)
  · simp
  · simp
  · show stackAt a c ((1 - v) * s + v * s') k t = (k.val : ℂ)
    rw [stackAt_of_le a c k (ht.trans (ha.trans (hσ v hv0 hv1).1)), strand_of_nonpos a k ht]
  · show stackAt a c ((1 - v) * s + v * s') k t = stackAt a c s k (max s s' + c.length)
    rw [hend _ (hσ v hv0 hv1).1 (hσ v hv0 hv1).2 k t ht, hend s hs (le_max_left _ _) k _ le_rfl]
  · exact stackAt_injective a c (hσ v hv0 hv1).1 t
  · exact stackAt_re_mem a c (hσ v hv0 hv1).1 k t

/-- A smooth isotopy between the strands of two words extends to the stacks with a third word
under them, when the third word is put deep enough. -/
theorem SmoothMotionIsotopic.exists_stackAt {a b : List (Fin (n - 1) × Bool)}
    (h : SmoothMotionIsotopic (strand a) (strand b)) (c : List (Fin (n - 1) × Bool)) :
    ∃ S : ℝ, (a.length : ℝ) ≤ S ∧ (b.length : ℝ) ≤ S ∧
      SmoothMotionIsotopic (stackAt a c S) (stackAt b c S) := by
  have hperm := strandPerm_eq_of_motionIsotopic h.motionIsotopic
  obtain ⟨T, H, hT, hc, h0, h1, htop, hbot, hinj, hre⟩ := h
  have hTS : T ≤ max T (max (a.length : ℝ) b.length) := le_max_left _ _
  have haS : (a.length : ℝ) ≤ max T (max (a.length : ℝ) b.length) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hbS : (b.length : ℝ) ≤ max T (max (a.length : ℝ) b.length) :=
    (le_max_right _ _).trans (le_max_right _ _)
  generalize max T (max (a.length : ℝ) b.length) = S at hTS haS hbS
  have hc0 : (0 : ℝ) ≤ c.length := Nat.cast_nonneg _
  have hrest : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k t, S ≤ t →
      H v k t = ((strandPerm a k).val : ℂ) := by
    intro v hv0 hv1 k t ht
    rw [hbot v hv0 hv1 k t (hTS.trans ht), ← hbot 0 le_rfl zero_le_one k S hTS, h0,
      strand_of_length_le a k haS]
  refine ⟨S, haS, hbS, S + c.length, fun v k t =>
    H v k t + (strand c (strandPerm a k) (t - S) - ((strandPerm a k).val : ℂ)), ?_, fun k => ?_,
    fun k t => ?_, fun k t => ?_, fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 k t ht => ?_,
    fun v hv0 hv1 t => ?_, fun v hv0 hv1 k t => ?_⟩
  · linarith
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => strand c (strandPerm a k) (p.2 - S) :=
      (contDiff_strand c _).comp (contDiff_snd.sub contDiff_const)
    exact (hc k).add (h2.sub contDiff_const)
  · show H 0 k t + _ = stackAt a c S k t
    rw [h0, stackAt]
  · show H 1 k t + _ = stackAt b c S k t
    rw [h1, stackAt, hperm]
  · show H v k t + _ = (k.val : ℂ)
    rw [htop v hv0 hv1 k t ht, strand_of_nonpos c _ (by linarith), sub_self, add_zero]
  · show H v k t + _ = stackAt a c S k (S + c.length)
    rw [hrest v hv0 hv1 k t (by linarith), add_sub_cancel,
      stackAt_of_ge a c k haS (by linarith), strand_of_length_le c _ (by linarith),
      strand_of_length_le c _ (by linarith)]
  · rcases le_total t S with ht | ht
    · have e : (fun k => H v k t +
          (strand c (strandPerm a k) (t - S) - ((strandPerm a k).val : ℂ))) = fun k => H v k t :=
        funext fun k => by rw [strand_of_nonpos c _ (sub_nonpos.2 ht), sub_self, add_zero]
      rw [e]
      exact hinj v hv0 hv1 t
    · have e : (fun k => H v k t +
          (strand c (strandPerm a k) (t - S) - ((strandPerm a k).val : ℂ))) =
          fun k => strand c (strandPerm a k) (t - S) :=
        funext fun k => by rw [hrest v hv0 hv1 k t ht, add_sub_cancel]
      rw [e]
      exact (strand_injective c (t - S)).comp (strandPerm a).injective
  · simp only
    rcases le_total t S with ht | ht
    · rw [strand_of_nonpos c _ (sub_nonpos.2 ht), sub_self, add_zero]
      exact hre v hv0 hv1 k t
    · rw [hrest v hv0 hv1 k t ht, add_sub_cancel]
      exact strand_re_mem c _ _

/-- Two words with smoothly isotopic strands still have smoothly isotopic strands when the same
word is written after both. -/
theorem SmoothMotionIsotopic.strand_append {a b : List (Fin (n - 1) × Bool)}
    (h : SmoothMotionIsotopic (strand a) (strand b)) (c : List (Fin (n - 1) × Bool)) :
    SmoothMotionIsotopic (strand (a ++ c)) (strand (b ++ c)) := by
  obtain ⟨S, haS, hbS, hS⟩ := h.exists_stackAt c
  rw [← stackAt_length a c, ← stackAt_length b c]
  exact ((smoothMotionIsotopic_stackAt a c le_rfl haS).trans hS).trans
    (smoothMotionIsotopic_stackAt b c hbS le_rfl)

/-! ### The elementary moves -/

/-- Two words of at most `m` letters that are layered with respect to the same ranking and have
the same permutation have smoothly isotopic strands when they are written after the same word. -/
theorem smoothMotionIsotopic_strand_of_strictLayered (u : List (Fin (n - 1) × Bool))
    {x y : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ} (hx : StrictLayered x ρ)
    (hy : StrictLayered y ρ) (hperm : strandPerm x = strandPerm y) {m : ℕ} (hxm : x.length ≤ m)
    (hym : y.length ≤ m) (hm2 : 2 ≤ m) :
    SmoothMotionIsotopic (strand (u ++ x)) (strand (u ++ y)) := by
  have hu : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ u.length + m := by linarith
  have hpat := sameOrderPattern_tail u hx hy hperm hxm hym hm2
  have hcont : ∀ (z : List (Fin (n - 1) × Bool)) (k : Fin n), ContDiff ℝ ∞ (strand (u ++ z) k) :=
    fun z k => contDiff_strand _ k
  have hcont' : ∀ (z : List (Fin (n - 1) × Bool)) (k : Fin n),
      ContDiff ℝ ∞ (tailLayeredStrand u z ρ m k) :=
    fun z k => contDiff_tailLayeredStrand u z ρ m k
  have htop : ∀ (z : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ), t ≤ 0 →
      strand (u ++ z) k t = (k.val : ℂ) := fun z k t ht => strand_of_nonpos _ k ht
  have htop' : ∀ (z : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ), t ≤ 0 →
      tailLayeredStrand u z ρ m k t = (k.val : ℂ) := fun z k t ht => by
    rw [tailLayeredStrand_of_le u z ρ m k (ht.trans hu), strand_of_nonpos u k ht]
  have hend : ∀ z : List (Fin (n - 1) × Bool), z.length ≤ m → ∀ (k : Fin n) (t : ℝ),
      (u.length : ℝ) + m ≤ t →
      strand (u ++ z) k t = ((strandPerm z (strandPerm u k)).val : ℂ) := by
    intro z hz k t ht
    have hz' : (z.length : ℝ) ≤ m := Nat.cast_le.2 hz
    rw [strand_append_of_ge u z k (by linarith), strand_of_length_le z _ (by linarith)]
  have hend' : ∀ z : List (Fin (n - 1) × Bool), z.length ≤ m → ∀ (k : Fin n) (t : ℝ),
      (u.length : ℝ) + m ≤ t →
      tailLayeredStrand u z ρ m k t = ((strandPerm z (strandPerm u k)).val : ℂ) := by
    intro z hz k t ht
    have hz' : (z.length : ℝ) ≤ m := Nat.cast_le.2 hz
    rw [tailLayeredStrand_of_ge u z ρ m k (by linarith),
      layeredStrand_of_layerBump_eq_zero z ρ m _ (layerBump_of_le m (by linarith)),
      strand_of_length_le z _ (by linarith)]
  have hre : ∀ (z : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ),
      0 ≤ (strand (u ++ z) k t).re ∧ (strand (u ++ z) k t).re ≤ (n : ℝ) - 1 :=
    fun z k t => strand_re_mem _ k t
  have hre' : ∀ (z : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ),
      0 ≤ (tailLayeredStrand u z ρ m k t).re ∧
        (tailLayeredStrand u z ρ m k t).re ≤ (n : ℝ) - 1 := fun z k t => by
    rw [tailLayeredStrand_re]
    exact strand_re_mem _ k t
  have s1 : SmoothMotionIsotopic (strand (u ++ x)) (tailLayeredStrand u x ρ m) :=
    SmoothMotionIsotopic.of_sameOrderPattern (hcont x) (hcont' x) (fun t => (hpat t).1) (htop x)
      (htop' x) hT (fun k t ht => by rw [hend x hxm k t ht, hend x hxm k _ le_rfl])
      (fun k t ht => by rw [hend' x hxm k t ht, hend x hxm k _ le_rfl]) (hre x) (hre' x)
  have s2 : SmoothMotionIsotopic (tailLayeredStrand u x ρ m) (tailLayeredStrand u y ρ m) :=
    SmoothMotionIsotopic.of_sameOrderPattern (hcont' x) (hcont' y) (fun t => (hpat t).2.1)
      (htop' x) (htop' y) hT
      (fun k t ht => by rw [hend' x hxm k t ht, hend' x hxm k _ le_rfl])
      (fun k t ht => by rw [hend' y hym k t ht, hend' x hxm k _ le_rfl, hperm]) (hre' x) (hre' y)
  have s3 : SmoothMotionIsotopic (tailLayeredStrand u y ρ m) (strand (u ++ y)) :=
    SmoothMotionIsotopic.of_sameOrderPattern (hcont' y) (hcont y) (fun t => (hpat t).2.2)
      (htop' y) (htop y) hT
      (fun k t ht => by rw [hend' y hym k t ht, hend' y hym k _ le_rfl])
      (fun k t ht => by rw [hend y hym k t ht, hend' y hym k _ le_rfl]) (hre' y) (hre y)
  exact (s1.trans s2).trans s3

/-- **Cancellation.** Removing a letter followed by its inverse from a word does not change the
smooth isotopy class of its strands. -/
theorem smoothMotionIsotopic_strand_cancel (u v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1))
    (b : Bool) :
    SmoothMotionIsotopic (strand (u ++ [(i, b), (i, !b)] ++ v)) (strand (u ++ v)) := by
  have h := (smoothMotionIsotopic_strand_of_strictLayered u (strictLayered_cancel i b)
    (strictLayered_nil (cancelRank i b)) (strandPerm_cancel i b) (m := 2) le_rfl
    (Nat.zero_le 2) le_rfl).strand_append v
  rwa [List.append_nil] at h

/-- **Far commutation.** Exchanging two adjacent far generators of a word does not change the
smooth isotopy class of its strands. -/
theorem smoothMotionIsotopic_strand_far (u v : List (Fin (n - 1) × Bool)) {i j : Fin (n - 1)}
    (h : i.val + 2 ≤ j.val) :
    SmoothMotionIsotopic (strand (u ++ [(i, true), (j, true)] ++ v))
      (strand (u ++ [(j, true), (i, true)] ++ v)) :=
  (smoothMotionIsotopic_strand_of_strictLayered u (strictLayered_far h) (strictLayered_far' h)
    (strandPerm_far h) (m := 2) le_rfl le_rfl le_rfl).strand_append v

/-- **The braid relation.** Replacing `σ i σ j σ i`, `j = i + 1`, by `σ j σ i σ j` inside a word
does not change the smooth isotopy class of its strands. -/
theorem smoothMotionIsotopic_strand_braid (u v : List (Fin (n - 1) × Bool)) {i j : Fin (n - 1)}
    (h : i.val + 1 = j.val) :
    SmoothMotionIsotopic (strand (u ++ [(i, true), (j, true), (i, true)] ++ v))
      (strand (u ++ [(j, true), (i, true), (j, true)] ++ v)) :=
  (smoothMotionIsotopic_strand_of_strictLayered u (strictLayered_braid h) (strictLayered_braid' h)
    (strandPerm_braid h) (m := 3) le_rfl le_rfl (by norm_num)).strand_append v

/-- **Words of the same braid have smoothly isotopic strands.** If two words in the Artin
generators and their inverses represent the same element of the braid group, the strands of the
one can be deformed into the strands of the other through a smooth family of families of `n`
distinct points at every depth, with the points at the top and at the bottom fixed. -/
theorem smoothMotionIsotopic_strand_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    SmoothMotionIsotopic (strand w) (strand w') :=
  BraidGroup.wordRel_of_mk_eq (fun x y => SmoothMotionIsotopic (strand x) (strand y))
    ⟨smoothMotionIsotopic_strand_refl, fun h => h.symm, fun h h' => h.trans h'⟩
    smoothMotionIsotopic_strand_cancel (fun u v _ _ hij => smoothMotionIsotopic_strand_far u v hij)
    (fun u v _ _ hij => smoothMotionIsotopic_strand_braid u v hij) h

/-! ### Geometric braids of height one -/

/-- Running through the strands of a word at another speed is a smooth isotopy: the strands of
`a` are smoothly isotopic to the same strands run through within one unit of depth. -/
theorem smoothMotionIsotopic_strand_rescale (a : List (Fin (n - 1) × Bool)) :
    SmoothMotionIsotopic (strand a) (fun k s => strand a k (a.length * s)) := by
  have ha : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
  have hl : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ (1 - v) + v * a.length := by
    intro v hv0 hv1
    have := mul_nonneg hv0 ha
    linarith
  refine ⟨max (a.length : ℝ) 1, fun v k t => strand a k (((1 - v) + v * a.length) * t), ?_,
    fun k => ?_, fun k t => ?_, fun k t => ?_, fun v hv0 hv1 k t ht => ?_,
    fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 t => ?_, fun v hv0 hv1 k t => ?_⟩
  · exact ha.trans (le_max_left _ _)
  · exact (contDiff_strand a k).comp
      (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).mul
        contDiff_snd)
  · simp
  · simp
  · exact strand_of_nonpos a k (mul_nonpos_of_nonneg_of_nonpos (hl v hv0 hv1) ht)
  · show strand a k (((1 - v) + v * a.length) * t) = strand a k (max (a.length : ℝ) 1)
    have h1 : (a.length : ℝ) ≤ t := (le_max_left _ _).trans ht
    have h2 : (1 : ℝ) ≤ t := (le_max_right _ _).trans ht
    have h3 : (a.length : ℝ) ≤ ((1 - v) + v * a.length) * t := by
      rcases Nat.eq_zero_or_pos a.length with h0 | h0
      · have h4 : (a.length : ℝ) = 0 := by rw [h0, Nat.cast_zero]
        have h5 := mul_nonneg (hl v hv0 hv1) (zero_le_one.trans h2)
        rwa [h4] at h5 ⊢
      · have h4 : (1 : ℝ) ≤ a.length := by exact_mod_cast h0
        have h5 : 0 ≤ v * ((a.length : ℝ) - 1) * t :=
          mul_nonneg (mul_nonneg hv0 (sub_nonneg.2 h4)) (zero_le_one.trans h2)
        nlinarith
    rw [strand_of_length_le a k h3, strand_of_length_le a k (le_max_left _ _)]
  · exact strand_injective a _
  · exact strand_re_mem a k _

/-- A smooth isotopy between two families of moving points that are at rest from the depth `1`
on can be run within the depths from `0` to `1`: there is a smooth deformation through families
of distinct points that are at the points `0, …, n - 1` above the depth `0` and at the end points
below the depth `1`. -/
theorem SmoothMotionIsotopic.exists_unit {f g : Fin n → ℝ → ℂ} (h : SmoothMotionIsotopic f g)
    (hf : ∀ k t, 1 ≤ t → f k t = f k 1) (hg : ∀ k t, 1 ≤ t → g k t = g k 1) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ, (∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ k s, Γ 0 k s = f k s) ∧ (∀ k s, Γ 1 k s = g k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, s ≤ 0 → Γ v k s = (k.val : ℂ)) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, 1 ≤ s → Γ v k s = f k 1) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, 0 ≤ (Γ v k s).re ∧ (Γ v k s).re ≤ (n : ℝ) - 1) := by
  obtain ⟨T, H, hT, hc, h0, h1, htop, hbot, hinj, hre⟩ := h
  have hTS : T ≤ max T 1 := le_max_left _ _
  have hS1 : (1 : ℝ) ≤ max T 1 := le_max_right _ _
  generalize max T 1 = S at hTS hS1
  have hend : ∀ k, f k T = f k 1 := fun k => by
    rw [← hbot 0 le_rfl zero_le_one k S hTS, h0, hf k S hS1]
  have hgend : ∀ k, g k 1 = f k 1 := fun k => by
    rw [← hg k S hS1, ← h1, hbot 1 zero_le_one le_rfl k S hTS, hend]
  -- the member of the deformation and the speed, as smooth functions of the parameter
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → ℝ, c = fun v => Real.smoothTransition (3 * v - 1) := ⟨_, rfl⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ → ℝ, τ = fun v =>
      1 + (S - 1) * (Real.smoothTransition (3 * v) * Real.smoothTransition (3 - 3 * v)) :=
    ⟨_, rfl⟩
  have hc01 : ∀ v : ℝ, 0 ≤ c v ∧ c v ≤ 1 := fun v => by
    rw [hcdef]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hτ1 : ∀ v : ℝ, 1 ≤ τ v := fun v => by
    have : 0 ≤ (S - 1) * (Real.smoothTransition (3 * v) * Real.smoothTransition (3 - 3 * v)) :=
      mul_nonneg (sub_nonneg.2 hS1)
        (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    rw [hτdef]
    simp only
    linarith
  have hcτ : ∀ v : ℝ, c v = 0 ∨ c v = 1 ∨ τ v = S := by
    intro v
    rcases le_or_gt v (1 / 3) with hv | hv
    · left
      rw [hcdef]
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · rcases le_or_gt v (2 / 3) with hv' | hv'
      · right
        right
        have e1 : Real.smoothTransition (3 * v) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        have e2 : Real.smoothTransition (3 - 3 * v) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        rw [hτdef]
        simp only
        rw [e1, e2]
        ring
      · right
        left
        rw [hcdef]
        exact Real.smoothTransition.one_of_one_le (by linarith)
  have hc0 : c 0 = 0 := by
    rw [hcdef]
    exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hc1 : c 1 = 1 := by
    rw [hcdef]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hτ0 : τ 0 = 1 := by
    have e1 : Real.smoothTransition (3 * 0) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    rw [hτdef]
    simp only
    rw [e1]
    ring
  have hτ1' : τ 1 = 1 := by
    have e1 : Real.smoothTransition (3 - 3 * 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    rw [hτdef]
    simp only
    rw [e1]
    ring
  have hcsm : ContDiff ℝ ∞ c := by
    rw [hcdef]
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hτsm : ContDiff ℝ ∞ τ := by
    rw [hτdef]
    exact contDiff_const.add (contDiff_const.mul
      ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        (Real.smoothTransition.contDiff.comp
          (contDiff_const.sub (contDiff_const.mul contDiff_id)))))
  refine ⟨fun v k s => H (c v) k (τ v * s), fun k => ?_, fun k s => ?_, fun k s => ?_,
    fun v hv0 hv1 k s hs => ?_, fun v hv0 hv1 k s hs => ?_, fun v hv0 hv1 s => ?_,
    fun v hv0 hv1 k s => ?_⟩
  · exact (hc k).comp
      ((hcsm.comp contDiff_fst).prodMk ((hτsm.comp contDiff_fst).mul contDiff_snd))
  · show H (c 0) k (τ 0 * s) = f k s
    rw [hc0, hτ0, one_mul, h0]
  · show H (c 1) k (τ 1 * s) = g k s
    rw [hc1, hτ1', one_mul, h1]
  · show H (c v) k (τ v * s) = (k.val : ℂ)
    exact htop _ (hc01 v).1 (hc01 v).2 k _
      (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (hτ1 v)) hs)
  · show H (c v) k (τ v * s) = f k 1
    have hτs : 1 ≤ τ v * s := by
      have := mul_le_mul (hτ1 v) hs zero_le_one (zero_le_one.trans (hτ1 v))
      linarith
    rcases hcτ v with e | e | e
    · rw [e, h0, hf k _ hτs]
    · rw [e, h1, hg k _ hτs, hgend]
    · have hSs : T ≤ τ v * s := by
        rw [e]
        have := mul_le_mul (le_refl S) hs zero_le_one (zero_le_one.trans hS1)
        linarith
      rw [hbot _ (hc01 v).1 (hc01 v).2 k _ hSs, hend]
  · exact hinj _ (hc01 v).1 (hc01 v).2 _
  · exact hre _ (hc01 v).1 (hc01 v).2 k _

/-- **Words of the same braid have smoothly isotopic geometric braids.** If two words in the
Artin generators and their inverses represent the same element of the braid group, their
geometric braids are joined by a smooth family of braids: for `0 ≤ v ≤ 1` the `n` curves
`s ↦ (Γ v k s, 1 - s)`, `0 ≤ s ≤ 1`, are at distinct points at every height, start at the points
`0, …, n - 1` of the top and end at fixed points of the bottom, they are vertical above the top
and below the bottom, and their first coordinates lie between `0` and `n - 1`; for `v = 0` they
are the strands of the first word and for `v = 1` those of the second, run through within one
unit of depth. -/
theorem exists_smooth_isotopy_geometricBraid_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ, (∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ k s, Γ 0 k s = strand w k (w.length * s)) ∧
      (∀ k s, Γ 1 k s = strand w' k (w'.length * s)) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, s ≤ 0 → Γ v k s = (k.val : ℂ)) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, 1 ≤ s → Γ v k s = Γ 0 k 1) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, 0 ≤ (Γ v k s).re ∧ (Γ v k s).re ≤ (n : ℝ) - 1) := by
  have hrest : ∀ (a : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ), 1 ≤ t →
      strand a k (a.length * t) = strand a k (a.length * 1) := by
    intro a k t ht
    have ha : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
    rw [strand_of_length_le a k (by nlinarith), strand_of_length_le a k (by linarith)]
  have hiso : SmoothMotionIsotopic (fun k s => strand w k (w.length * s))
      (fun k s => strand w' k (w'.length * s)) :=
    ((smoothMotionIsotopic_strand_rescale w).symm.trans
      (smoothMotionIsotopic_strand_of_mk_eq h)).trans (smoothMotionIsotopic_strand_rescale w')
  obtain ⟨Γ, hc, h0, h1, htop, hbot, hinj, hre⟩ := hiso.exists_unit (hrest w) (hrest w')
  refine ⟨Γ, hc, h0, h1, htop, fun v hv0 hv1 k s hs => ?_, hinj, hre⟩
  rw [hbot v hv0 hv1 k s hs, h0]

/-! ### Moving a knot along a smooth family of braids -/

/-- A smooth cut-off function: it is `1` up to `1`, vanishes from `2` on, and takes its values
between `0` and `1`. -/
noncomputable def cutoff (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

theorem cutoff_nonneg (x : ℝ) : 0 ≤ cutoff x := Real.smoothTransition.nonneg _

theorem cutoff_le_one (x : ℝ) : cutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_of_le_one {x : ℝ} (hx : x ≤ 1) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_of_two_le {x : ℝ} (hx : 2 ≤ x) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- Finitely many moving points of the plane that are distinct at every depth, and at rest
above the depth `0` and below the depth `1`, keep a positive distance from one another. -/
theorem exists_pos_le_norm_sub {f : Fin n → ℝ → ℂ} (hf : ∀ k, Continuous (f k))
    (h0 : ∀ k s, s ≤ 0 → f k s = f k 0) (h1 : ∀ k s, 1 ≤ s → f k s = f k 1)
    (hinj : ∀ s, Function.Injective fun k => f k s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ) (i j : Fin n), i ≠ j → δ ≤ ‖f i s - f j s‖ := by
  have hpair : ∀ p : Fin n × Fin n, ∃ δ : ℝ, 0 < δ ∧
      (p.1 ≠ p.2 → ∀ s, δ ≤ ‖f p.1 s - f p.2 s‖) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    · have hcont : ContinuousOn (fun s => ‖f i s - f j s‖) (Set.Icc (0 : ℝ) 1) :=
        ((hf i).sub (hf j)).norm.continuousOn
      obtain ⟨s₀, hs₀, hmin⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hcont
      have hmin' : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f i s₀ - f j s₀‖ ≤ ‖f i s - f j s‖ :=
        fun s hs => hmin hs
      refine ⟨‖f i s₀ - f j s₀‖, norm_pos_iff.2 (sub_ne_zero.2 fun h => hij (hinj s₀ h)),
        fun _ s => ?_⟩
      rcases le_total s 0 with hs | hs
      · rw [h0 i s hs, h0 j s hs]
        exact hmin' 0 ⟨le_rfl, zero_le_one⟩
      · rcases le_total s 1 with hs' | hs'
        · exact hmin' s ⟨hs, hs'⟩
        · rw [h1 i s hs', h1 j s hs']
          exact hmin' 1 ⟨zero_le_one, le_rfl⟩
  choose d hd using hpair
  rcases isEmpty_or_nonempty (Fin n × Fin n) with hemp | hne
  · exact ⟨1, one_pos, fun s i j _ => (hemp.false (i, j)).elim⟩
  · obtain ⟨p₀, hp₀⟩ := Finite.exists_min d
    exact ⟨d p₀, (hd p₀).1, fun s i j hij => (hp₀ (i, j)).trans ((hd (i, j)).2 hij s)⟩

/-- The squared distance, in a horizontal plane, between the point `p` of space and the point
of the moving point `γ` at the depth `1 - p 2` that corresponds to the height of `p`. -/
noncomputable def planeDistSq (γ : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p 0 - (γ (1 - p 2)).re) ^ 2 + (p 1 - (γ (1 - p 2)).im) ^ 2

/-- The push of space along a family of braids, in the horizontal plane: a point within the
distance `√e` of the strand `i` of the braid `Γ 0` is moved by the displacement, at its height,
from that strand to the strand `i` of `Γ v`; points at least `√(2e)` away from all strands are
not moved. The value is the complex number made of the first two coordinates of the image; the
height is not changed. -/
noncomputable def braidPush (Γ : ℝ → Fin n → ℝ → ℂ) (e v : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((p 0 : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I +
    ∑ i, ((cutoff (planeDistSq (Γ 0 i) p / e) : ℝ) : ℂ) * (Γ v i (1 - p 2) - Γ 0 i (1 - p 2))

/-- A point is not moved if, for every strand, it is far from the strand or the strand is not
displaced at its height. -/
theorem braidPush_of_forall {Γ : ℝ → Fin n → ℝ → ℂ} {e v : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i, cutoff (planeDistSq (Γ 0 i) p / e) = 0 ∨ Γ v i (1 - p 2) = Γ 0 i (1 - p 2)) :
    braidPush Γ e v p = ((p 0 : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I := by
  rw [braidPush, Finset.sum_eq_zero, add_zero]
  intro i _
  rcases h i with hi | hi
  · rw [hi, Complex.ofReal_zero, zero_mul]
  · rw [hi, sub_self, mul_zero]

/-- A point that is close to the strand `k` and far from the other strands is moved by the
displacement of the strand `k` at its height. -/
theorem braidPush_of_strand {Γ : ℝ → Fin n → ℝ → ℂ} {e v : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    {k : Fin n} (hk : cutoff (planeDistSq (Γ 0 k) p / e) = 1)
    (hi : ∀ i, i ≠ k → cutoff (planeDistSq (Γ 0 i) p / e) = 0) :
    braidPush Γ e v p = ((p 0 : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I +
      (Γ v k (1 - p 2) - Γ 0 k (1 - p 2)) := by
  rw [braidPush, Finset.sum_eq_single k, hk, Complex.ofReal_one, one_mul]
  · intro i _ hik
    rw [hi i hik, Complex.ofReal_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- **Moving a knot along a smooth family of braids.** Let `Γ v`, `0 ≤ v ≤ 1`, be a smooth family
of braids on `n` strands, drawn between the heights `1` and `0`: the strand `k` is at `Γ v k s`
at the height `1 - s`, the strands are vertical above the top and below the bottom, where they do
not depend on `v`, they are distinct at every height and their first coordinates lie between `0`
and `n - 1`. Let `K` be a knot that meets the box of the braids on `n` strands exactly in the
braid `Γ 0` and lies in the plane of vanishing second coordinate outside the box. Then `K` is
isotopic to a knot `K'` that has the same parameters outside the box and runs through the braid
`Γ 1` where `K` runs through `Γ 0`. -/
theorem exists_isotopic_of_braid_family
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (Γ : ℝ → Fin n → ℝ → ℂ)
    (hΓ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2)
    (htop : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, s ≤ 0 → Γ v k s = (k.val : ℂ))
    (hbot : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, 1 ≤ s → Γ v k s = Γ 0 k 1)
    (hinj : ∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s)
    (hre : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, 0 ≤ (Γ v k s).re ∧ (Γ v k s).re ≤ (n : ℝ) - 1)
    (hK : K.carrier ∩ braidBox n = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]})
    (hplane : ∀ p ∈ K.carrier, p ∉ braidBox n → p 1 = 0) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ (∀ t, K 0 t ∉ braidBox n → K' 0 t = K 0 t) ∧
      ∀ t, K 0 t ∈ braidBox n → ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        K 0 t = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s] ∧
        K' 0 t = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s] := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hmem : ∀ t, K 0 t ∈ K.carrier := fun t => Set.mem_iUnion.2 ⟨0, t, rfl⟩
  have hx : ContDiff ℝ ∞ fun t => K 0 t 0 := Knot.OneBridge.contDiff_coord K 0
  have hy : ContDiff ℝ ∞ fun t => K 0 t 1 := Knot.OneBridge.contDiff_coord K 1
  have hz : ContDiff ℝ ∞ fun t => K 0 t 2 := Knot.OneBridge.contDiff_coord K 2
  have hf : ∀ (v : ℝ) (k : Fin n), ContDiff ℝ ∞ (Γ v k) := fun v k =>
    (hΓ k).comp (contDiff_const.prodMk contDiff_id)
  -- the strands of the first braid keep a distance `δ`
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_norm_sub (f := Γ 0) (fun k => (hf 0 k).continuous)
    (fun k s hs => by rw [htop 0 le_rfl h01 k s hs, htop 0 le_rfl h01 k 0 le_rfl])
    (fun k s hs => hbot 0 le_rfl h01 k s hs) (hinj 0 le_rfl h01)
  obtain ⟨e, he, heδ, he4⟩ : ∃ e : ℝ, 0 < e ∧ 2 * e ≤ δ ^ 2 ∧ 2 * e ≤ 1 / 4 := by
    refine ⟨min (δ ^ 2 / 2) (1 / 8), lt_min (by positivity) (by norm_num), ?_, ?_⟩
    · have := min_le_left (δ ^ 2 / 2) (1 / 8)
      linarith
    · have := min_le_right (δ ^ 2 / 2) (1 / 8)
      linarith
  have hcut0 : ∀ d : ℝ, 2 * e ≤ d → cutoff (d / e) = 0 := fun d hd =>
    cutoff_of_two_le ((le_div_iff₀ he).2 hd)
  -- outside the box nothing moves
  have hfar : ∀ v, 0 ≤ v → v ≤ 1 → ∀ t, K 0 t ∉ braidBox n → ∀ i,
      cutoff (planeDistSq (Γ 0 i) (K 0 t) / e) = 0 ∨
        Γ v i (1 - K 0 t 2) = Γ 0 i (1 - K 0 t 2) := by
    intro v hv0 hv1 t ht i
    rcases lt_or_ge (K 0 t 2) 0 with h2 | h2
    · right
      rw [hbot v hv0 hv1 i (1 - K 0 t 2) (by linarith),
        hbot 0 le_rfl h01 i (1 - K 0 t 2) (by linarith)]
    rcases lt_or_ge 1 (K 0 t 2) with h2' | h2'
    · right
      rw [htop v hv0 hv1 i (1 - K 0 t 2) (by linarith),
        htop 0 le_rfl h01 i (1 - K 0 t 2) (by linarith)]
    left
    have h1 : K 0 t 1 = 0 := hplane _ (hmem t) ht
    have h0 : K 0 t 0 < -1 / 2 ∨ (n : ℝ) - 1 / 2 < K 0 t 0 := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact ht ⟨hcon.1, hcon.2, by rw [h1]; norm_num, by rw [h1]; norm_num, h2, h2'⟩
    have hr := hre 0 le_rfl h01 i (1 - K 0 t 2)
    apply hcut0
    rw [planeDistSq]
    have hsq : (1 : ℝ) / 4 ≤ (K 0 t 0 - (Γ 0 i (1 - K 0 t 2)).re) ^ 2 := by
      rcases h0 with h0 | h0
      · nlinarith
      · nlinarith
    nlinarith [sq_nonneg (K 0 t 1 - (Γ 0 i (1 - K 0 t 2)).im)]
  -- inside the box the knot is on one strand, far from the others
  have hon : ∀ t, K 0 t ∈ braidBox n → ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      K 0 t = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s] ∧
      cutoff (planeDistSq (Γ 0 k) (K 0 t) / e) = 1 ∧
      ∀ i, i ≠ k → cutoff (planeDistSq (Γ 0 i) (K 0 t) / e) = 0 := by
    intro t ht
    have h : K 0 t ∈ K.carrier ∩ braidBox n := ⟨hmem t, ht⟩
    rw [hK] at h
    obtain ⟨k, s, hs0, hs1, hp⟩ := h
    have e0 : K 0 t 0 = (Γ 0 k s).re := by rw [hp]; simp
    have e1 : K 0 t 1 = (Γ 0 k s).im := by rw [hp]; simp
    have e2 : 1 - K 0 t 2 = s := by rw [hp]; simp
    refine ⟨k, s, hs0, hs1, hp, ?_, fun i hik => ?_⟩
    · rw [planeDistSq, e2, e0, e1]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        zero_div]
      exact cutoff_of_le_one zero_le_one
    · apply hcut0
      rw [planeDistSq, e2, e0, e1]
      have h1 := hsep s k i (Ne.symm hik)
      have h2 : ‖Γ 0 k s - Γ 0 i s‖ ^ 2 =
          ((Γ 0 k s).re - (Γ 0 i s).re) ^ 2 + ((Γ 0 k s).im - (Γ 0 i s).im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
      rw [← h2]
      have h3 : δ ^ 2 ≤ ‖Γ 0 k s - Γ 0 i s‖ ^ 2 := pow_le_pow_left₀ hδ.le h1 2
      linarith
  -- the values of the push along the knot
  have hPfar : ∀ v, 0 ≤ v → v ≤ 1 → ∀ t, K 0 t ∉ braidBox n →
      braidPush Γ e v (K 0 t) = ((K 0 t 0 : ℝ) : ℂ) + ((K 0 t 1 : ℝ) : ℂ) * Complex.I :=
    fun v hv0 hv1 t ht => braidPush_of_forall (hfar v hv0 hv1 t ht)
  have hPon : ∀ (v : ℝ) (t : ℝ) (k : Fin n) (s : ℝ),
      K 0 t = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s] →
      cutoff (planeDistSq (Γ 0 k) (K 0 t) / e) = 1 →
      (∀ i, i ≠ k → cutoff (planeDistSq (Γ 0 i) (K 0 t) / e) = 0) →
      braidPush Γ e v (K 0 t) = Γ v k s := by
    intro v t k s hp hk hi
    have e0 : K 0 t 0 = (Γ 0 k s).re := by rw [hp]; simp
    have e1 : K 0 t 1 = (Γ 0 k s).im := by rw [hp]; simp
    have e2 : 1 - K 0 t 2 = s := by rw [hp]; simp
    rw [braidPush_of_strand hk hi, e0, e1, e2, Complex.re_add_im]
    ring
  have hP0 : ∀ t, braidPush Γ e 0 (K 0 t) =
      ((K 0 t 0 : ℝ) : ℂ) + ((K 0 t 1 : ℝ) : ℂ) * Complex.I :=
    fun t => braidPush_of_forall fun i => Or.inr rfl
  -- smoothness of the push along the knot
  have hPsm : ContDiff ℝ ∞ fun q : ℝ × ℝ => braidPush Γ e q.1 (K 0 q.2) := by
    have hx' : ContDiff ℝ ∞ fun q : ℝ × ℝ => K 0 q.2 0 := hx.comp contDiff_snd
    have hy' : ContDiff ℝ ∞ fun q : ℝ × ℝ => K 0 q.2 1 := hy.comp contDiff_snd
    have hz' : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - K 0 q.2 2 :=
      contDiff_const.sub (hz.comp contDiff_snd)
    have hΓ0 : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ 0 i (1 - K 0 q.2 2) := fun i =>
      (hf 0 i).comp hz'
    have hΓv : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i (1 - K 0 q.2 2) := fun i =>
      (hΓ i).comp (contDiff_fst.prodMk hz')
    have hd : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => planeDistSq (Γ 0 i) (K 0 q.2) := by
      intro i
      have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Γ 0 i (1 - K 0 q.2 2)).re :=
        Complex.reCLM.contDiff.comp (hΓ0 i)
      have hi : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Γ 0 i (1 - K 0 q.2 2)).im :=
        Complex.imCLM.contDiff.comp (hΓ0 i)
      exact ((hx'.sub hr).pow 2).add ((hy'.sub hi).pow 2)
    have hw : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        ((cutoff (planeDistSq (Γ 0 i) (K 0 q.2) / e) : ℝ) : ℂ) := fun i =>
      Complex.ofRealCLM.contDiff.comp (contDiff_cutoff.comp ((hd i).div_const e))
    have hsum : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        ∑ i, ((cutoff (planeDistSq (Γ 0 i) (K 0 q.2) / e) : ℝ) : ℂ) *
          (Γ q.1 i (1 - K 0 q.2 2) - Γ 0 i (1 - K 0 q.2 2)) :=
      ContDiff.sum fun i _ => (hw i).mul ((hΓv i).sub (hΓ0 i))
    exact ((Complex.ofRealCLM.contDiff.comp hx').add
      ((Complex.ofRealCLM.contDiff.comp hy').mul contDiff_const)).add hsum
  -- the derivative of the push along the knot where the height is stationary
  have hPderiv : ∀ v, 0 ≤ v → v ≤ 1 → ∀ t, deriv (fun s => K 0 s 2) t = 0 →
      HasDerivAt (fun s => braidPush Γ e v (K 0 s))
        (((deriv (fun s => K 0 s 0) t : ℝ) : ℂ) +
          ((deriv (fun s => K 0 s 1) t : ℝ) : ℂ) * Complex.I) t := by
    intro v hv0 hv1 t hz0
    have hxd : HasDerivAt (fun s => K 0 s 0) (deriv (fun s => K 0 s 0) t) t :=
      (hx.differentiable (by simp) t).hasDerivAt
    have hyd : HasDerivAt (fun s => K 0 s 1) (deriv (fun s => K 0 s 1) t) t :=
      (hy.differentiable (by simp) t).hasDerivAt
    have hzd : HasDerivAt (fun s => K 0 s 2) 0 t := by
      rw [← hz0]
      exact (hz.differentiable (by simp) t).hasDerivAt
    have hsd : HasDerivAt (fun s => 1 - K 0 s 2) 0 t := by
      have := hzd.const_sub 1
      rwa [neg_zero] at this
    have hterm : ∀ i, HasDerivAt (fun s => ((cutoff (planeDistSq (Γ 0 i) (K 0 s) / e) : ℝ) : ℂ) *
        (Γ v i (1 - K 0 s 2) - Γ 0 i (1 - K 0 s 2))) 0 t := by
      intro i
      -- the displacement is stationary
      have hG : HasDerivAt (fun s => Γ v i (1 - K 0 s 2) - Γ 0 i (1 - K 0 s 2)) 0 t := by
        have hg : HasDerivAt (fun s => Γ v i s - Γ 0 i s)
            (deriv (fun s => Γ v i s - Γ 0 i s) (1 - K 0 t 2)) (1 - K 0 t 2) :=
          (((hf v i).sub (hf 0 i)).differentiable (by simp) _).hasDerivAt
        have := hg.scomp t hsd
        rw [zero_smul] at this
        exact this
      -- the weight is smooth
      have hWsm : ContDiff ℝ ∞ fun s => cutoff (planeDistSq (Γ 0 i) (K 0 s) / e) := by
        have hΓ0 : ContDiff ℝ ∞ fun s : ℝ => Γ 0 i (1 - K 0 s 2) :=
          (hf 0 i).comp (contDiff_const.sub hz)
        have hr : ContDiff ℝ ∞ fun s : ℝ => (Γ 0 i (1 - K 0 s 2)).re :=
          Complex.reCLM.contDiff.comp hΓ0
        have hi : ContDiff ℝ ∞ fun s : ℝ => (Γ 0 i (1 - K 0 s 2)).im :=
          Complex.imCLM.contDiff.comp hΓ0
        exact contDiff_cutoff.comp ((((hx.sub hr).pow 2).add ((hy.sub hi).pow 2)).div_const e)
      have hW : HasDerivAt (fun s => cutoff (planeDistSq (Γ 0 i) (K 0 s) / e))
          (deriv (fun s => cutoff (planeDistSq (Γ 0 i) (K 0 s) / e)) t) t :=
        (hWsm.differentiable (by simp) t).hasDerivAt
      have hprod := hW.ofReal_comp.mul hG
      -- the weight is stationary or the displacement vanishes
      have hzero : deriv (fun s => cutoff (planeDistSq (Γ 0 i) (K 0 s) / e)) t = 0 ∨
          Γ v i (1 - K 0 t 2) - Γ 0 i (1 - K 0 t 2) = 0 := by
        have hmin : cutoff (planeDistSq (Γ 0 i) (K 0 t) / e) = 0 →
            deriv (fun s => cutoff (planeDistSq (Γ 0 i) (K 0 s) / e)) t = 0 := by
          intro h0
          have hloc : IsLocalMin (fun s => cutoff (planeDistSq (Γ 0 i) (K 0 s) / e)) t :=
            Filter.Eventually.of_forall fun s => by
              show cutoff (planeDistSq (Γ 0 i) (K 0 t) / e) ≤ _
              rw [h0]
              exact cutoff_nonneg _
          exact hloc.hasDerivAt_eq_zero hW
        have hmax : cutoff (planeDistSq (Γ 0 i) (K 0 t) / e) = 1 →
            deriv (fun s => cutoff (planeDistSq (Γ 0 i) (K 0 s) / e)) t = 0 := by
          intro h1
          have hloc : IsLocalMax (fun s => cutoff (planeDistSq (Γ 0 i) (K 0 s) / e)) t :=
            Filter.Eventually.of_forall fun s => by
              show _ ≤ cutoff (planeDistSq (Γ 0 i) (K 0 t) / e)
              rw [h1]
              exact cutoff_le_one _
          exact hloc.hasDerivAt_eq_zero hW
        by_cases hbox : K 0 t ∈ braidBox n
        · obtain ⟨k, s, -, -, -, hk, hik⟩ := hon t hbox
          by_cases hki : i = k
          · subst hki
            exact Or.inl (hmax hk)
          · exact Or.inl (hmin (hik i hki))
        · rcases hfar v hv0 hv1 t hbox i with h | h
          · exact Or.inl (hmin h)
          · exact Or.inr (sub_eq_zero.2 h)
      refine hprod.congr_deriv ?_
      rcases hzero with h | h
      · rw [h]
        simp
      · rw [h]
        simp
    have hsum : HasDerivAt (fun s => ∑ i, ((cutoff (planeDistSq (Γ 0 i) (K 0 s) / e) : ℝ) : ℂ) *
        (Γ v i (1 - K 0 s 2) - Γ 0 i (1 - K 0 s 2))) 0 t := by
      have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
      simpa using this
    have := (hxd.ofReal_comp.add (hyd.ofReal_comp.mul_const Complex.I)).add hsum
    rw [add_zero] at this
    exact this
  -- the family of knots
  obtain ⟨K', hiso, hK'⟩ := Knot.OneBridge.exists_isotopic_of_coordFamily K
    (fun v t => (braidPush Γ e v (K 0 t)).re) (fun v t => (braidPush Γ e v (K 0 t)).im)
    (fun _ t => K 0 t 2) (Complex.reCLM.contDiff.comp hPsm) (Complex.imCLM.contDiff.comp hPsm)
    (hz.comp contDiff_snd)
    (fun v _ t => by
      show (braidPush Γ e v (K 0 (t + 2 * Real.pi))).re = _
      rw [K.periodic 0 t])
    (fun v _ t => by
      show (braidPush Γ e v (K 0 (t + 2 * Real.pi))).im = _
      rw [K.periodic 0 t])
    (fun _ _ t => by
      show K 0 (t + 2 * Real.pi) 2 = _
      rw [K.periodic 0 t])
    (by
      intro v hv t hX0 hY0 hZ0
      have hd := hPderiv v hv.1 hv.2 t hZ0
      have hdre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
      have hdim := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
      have e0 : deriv (fun s => K 0 s 0) t = 0 := by
        have h1 : deriv (fun s => (braidPush Γ e v (K 0 s)).re) t =
            deriv (fun s => K 0 s 0) t := by
          rw [show (fun s => (braidPush Γ e v (K 0 s)).re) =
            (⇑Complex.reCLM ∘ fun s => braidPush Γ e v (K 0 s)) from rfl, hdre]
          simp
        rw [← h1]
        exact hX0
      have e1 : deriv (fun s => K 0 s 1) t = 0 := by
        have h1 : deriv (fun s => (braidPush Γ e v (K 0 s)).im) t =
            deriv (fun s => K 0 s 1) t := by
          rw [show (fun s => (braidPush Γ e v (K 0 s)).im) =
            (⇑Complex.imCLM ∘ fun s => braidPush Γ e v (K 0 s)) from rfl, hdim]
          simp
        rw [← h1]
        exact hY0
      exact Knot.OneBridge.deriv_coord_ne_zero K t e0 e1 hZ0)
    (by
      intro v hv s t hXst hYst hZst
      have hP : braidPush Γ e v (K 0 s) = braidPush Γ e v (K 0 t) := Complex.ext hXst hYst
      have hZ : K 0 s 2 = K 0 t 2 := hZst
      -- a point outside the box is not the image of a point inside
      have hmixed : ∀ a b : ℝ, K 0 a ∉ braidBox n → K 0 b ∈ braidBox n → K 0 a 2 = K 0 b 2 →
          braidPush Γ e v (K 0 a) = braidPush Γ e v (K 0 b) → False := by
        intro a b ha hb hab hPab
        obtain ⟨k, σ, hσ0, hσ1, hp, hk, hik⟩ := hon b hb
        rw [hPfar v hv.1 hv.2 a ha, hPon v b k σ hp hk hik] at hPab
        have hre' := congrArg Complex.re hPab
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre'
        have hr := hre v hv.1 hv.2 k σ
        have e2 : K 0 b 2 = 1 - σ := by rw [hp]; simp
        have h1 : K 0 a 1 = 0 := hplane _ (hmem a) ha
        exact ha ⟨by rw [hre']; linarith [hr.1], by rw [hre']; linarith [hr.2],
          by rw [h1]; norm_num, by rw [h1]; norm_num, by rw [hab, e2]; linarith,
          by rw [hab, e2]; linarith⟩
      by_cases hs : K 0 s ∈ braidBox n
      · by_cases ht : K 0 t ∈ braidBox n
        · obtain ⟨k, σ, hσ0, hσ1, hp, hk, hik⟩ := hon s hs
          obtain ⟨k', σ', hσ0', hσ1', hp', hk', hik'⟩ := hon t ht
          rw [hPon v s k σ hp hk hik, hPon v t k' σ' hp' hk' hik'] at hP
          have e2 : K 0 s 2 = 1 - σ := by rw [hp]; simp
          have e2' : K 0 t 2 = 1 - σ' := by rw [hp']; simp
          have hσ : σ = σ' := by linarith
          subst hσ
          have hkk : k = k' := hinj v hv.1 hv.2 σ hP
          subst hkk
          exact (K.injective (i := 0) (j := 0) (hp.trans hp'.symm)).2
        · exact (hmixed t s ht hs hZ.symm hP.symm).elim
      · by_cases ht : K 0 t ∈ braidBox n
        · exact (hmixed s t hs ht hZ hP).elim
        · rw [hPfar v hv.1 hv.2 s hs, hPfar v hv.1 hv.2 t ht] at hP
          have hre' := congrArg Complex.re hP
          have him' := congrArg Complex.im hP
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre'
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
            Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero] at him'
          exact Knot.OneBridge.injective_coord K hre' him' hZ)
    (by
      intro t
      simp only [hP0]
      ext j
      fin_cases j <;> simp)
  have h1mem : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨K', hiso, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hK' t, hPfar 1 h1mem.1 h1mem.2 t ht]
    ext j
    fin_cases j <;> simp
  · obtain ⟨k, s, hs0, hs1, hp, hk, hik⟩ := hon t ht
    refine ⟨k, s, hs0, hs1, hp, ?_⟩
    have e2 : K 0 t 2 = 1 - s := by rw [hp]; simp
    rw [hK' t, hPon 1 t k s hp hk hik, e2]

/-! ### The knot around a braid depends only on the braid -/

/-- **Moving a knot along a smooth family of braids to the geometric braid of a word.** In the
situation of `Braid.exists_isotopic_of_braid_family`, if the last braid `Γ 1` of the family is
the geometric braid of a word `w'`, then the knot `K` is isotopic to a knot `K'` that meets the
box exactly in the geometric braid of `w'`, lies in the plane of vanishing second coordinate
outside the box, and has the same parameters as `K` wherever `K` is outside the box or at the
height of its top or of its bottom. -/
theorem exists_isotopic_of_braid_family_strand {w' : List (Fin (n - 1) × Bool)}
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (Γ : ℝ → Fin n → ℝ → ℂ)
    (hΓ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2)
    (htop : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, s ≤ 0 → Γ v k s = (k.val : ℂ))
    (hbot : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, 1 ≤ s → Γ v k s = Γ 0 k 1)
    (hinj : ∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s)
    (hre : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k s, 0 ≤ (Γ v k s).re ∧ (Γ v k s).re ≤ (n : ℝ) - 1)
    (hK0 : K.carrier ∩ braidBox n = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]})
    (hplane : ∀ p ∈ K.carrier, p ∉ braidBox n → p 1 = 0)
    (h1 : ∀ k s, Γ 1 k s = strand w' k (w'.length * s)) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.carrier ∩ braidBox n = geometricBraid w' ∧
      (∀ p ∈ K'.carrier, p ∉ braidBox n → p 1 = 0) ∧
      (∀ t, K 0 t ∉ braidBox n → K' 0 t = K 0 t) ∧
      ∀ t, K 0 t 2 = 0 ∨ K 0 t 2 = 1 → K' 0 t = K 0 t := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨K', hiso, hout, hin⟩ :=
    exists_isotopic_of_braid_family K Γ hΓ htop hbot hinj hre hK0 hplane
  have hsub : ∀ (j : Fin n) (s : ℝ), 0 ≤ s → s ≤ 1 →
      !₂[(Γ 1 j s).re, (Γ 1 j s).im, 1 - s] ∈ geometricBraid w' := by
    intro j s hs0 hs1
    rw [h1]
    exact ⟨j, s, hs0, hs1, rfl⟩
  have hboxw' : geometricBraid w' ⊆ braidBox n := by
    intro p hp
    obtain ⟨⟨e1, e2⟩, e3, e4, e5⟩ := geometricBraid_subset_box hp
    rw [abs_le] at e3
    exact ⟨by linarith, by linarith, by linarith [e3.1], by linarith [e3.2], e4, e5⟩
  have hmem : ∀ t, K 0 t ∈ K.carrier := fun t => Set.mem_iUnion.2 ⟨0, t, rfl⟩
  have hmem' : ∀ t, K' 0 t ∈ K'.carrier := fun t => Set.mem_iUnion.2 ⟨0, t, rfl⟩
  have hex : ∀ p ∈ K.carrier, ∃ t, K 0 t = p := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hp
    exact ⟨t, by rw [Subsingleton.elim i 0]⟩
  have hex' : ∀ p ∈ K'.carrier, ∃ t, K' 0 t = p := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hp
    exact ⟨t, by rw [Subsingleton.elim i 0]⟩
  refine ⟨K', hiso, ?_, ?_, hout, ?_⟩
  · ext p
    constructor
    · rintro ⟨hp, hpb⟩
      obtain ⟨t, rfl⟩ := hex' p hp
      by_cases hb : K 0 t ∈ braidBox n
      · obtain ⟨j, s, hs0, hs1, -, hp'⟩ := hin t hb
        rw [hp']
        exact hsub j s hs0 hs1
      · rw [hout t hb] at hpb
        exact absurd hpb hb
    · intro hp
      refine ⟨?_, hboxw' hp⟩
      obtain ⟨j, s, hs0, hs1, rfl⟩ := hp
      have hq : !₂[(Γ 0 j s).re, (Γ 0 j s).im, 1 - s] ∈ K.carrier ∩ braidBox n := by
        rw [hK0]
        exact ⟨j, s, hs0, hs1, rfl⟩
      obtain ⟨t, ht⟩ := hex _ hq.1
      have hb : K 0 t ∈ braidBox n := by
        rw [ht]
        exact hq.2
      obtain ⟨j', s', hs0', hs1', hp, hp'⟩ := hin t hb
      have e : (!₂[(Γ 0 j s).re, (Γ 0 j s).im, 1 - s] : EuclideanSpace ℝ (Fin 3)) =
          !₂[(Γ 0 j' s').re, (Γ 0 j' s').im, 1 - s'] := ht.symm.trans hp
      have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) e
      have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) e
      have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e
      simp at e0 e1 e2
      subst e2
      have ej : j = j' := hinj 0 le_rfl h01 s (Complex.ext e0 e1)
      subst ej
      have : K' 0 t = !₂[(strand w' j (w'.length * s)).re, (strand w' j (w'.length * s)).im,
          1 - s] := by
        rw [hp', h1]
      rw [← this]
      exact hmem' t
  · intro p hp hpb
    obtain ⟨t, rfl⟩ := hex' p hp
    by_cases hb : K 0 t ∈ braidBox n
    · exfalso
      obtain ⟨j, s, hs0, hs1, -, hp'⟩ := hin t hb
      apply hpb
      rw [hp']
      exact hboxw' (hsub j s hs0 hs1)
    · rw [hout t hb]
      exact hplane _ (hmem t) hb
  · intro t ht
    by_cases hb : K 0 t ∈ braidBox n
    · obtain ⟨j, s, hs0, hs1, hp, hp'⟩ := hin t hb
      have e2 : K 0 t 2 = 1 - s := by rw [hp]; simp
      rcases ht with ht | ht
      · have hs : s = 1 := by linarith
        rw [hp', hp, hs, hbot 1 h01 le_rfl j 1 le_rfl]
      · have hs : s = 0 := by linarith
        rw [hp', hp, hs, htop 1 h01 le_rfl j 0 le_rfl, htop 0 le_rfl h01 j 0 le_rfl]
    · exact hout t hb

/-- **Words of the same braid give isotopic knots.** Let `K` be a knot that meets the box of the
braids on `n` strands exactly in the geometric braid of a word `w`, and lies in the plane of
vanishing second coordinate outside the box. If the word `w'` represents the same braid, then `K`
is isotopic to a knot `K'` that meets the box exactly in the geometric braid of `w'`, lies in the
same plane outside the box, and has the same parameters as `K` wherever `K` is outside the box
or at the height of its top or of its bottom. -/
theorem exists_isotopic_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hplane : ∀ p ∈ K.carrier, p ∉ braidBox n → p 1 = 0)
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.carrier ∩ braidBox n = geometricBraid w' ∧
      (∀ p ∈ K'.carrier, p ∉ braidBox n → p 1 = 0) ∧
      (∀ t, K 0 t ∉ braidBox n → K' 0 t = K 0 t) ∧
      ∀ t, K 0 t 2 = 0 ∨ K 0 t 2 = 1 → K' 0 t = K 0 t := by
  obtain ⟨Γ, hΓ, h0, h1, htop, hbot, hinj, hre⟩ :=
    exists_smooth_isotopy_geometricBraid_of_mk_eq h
  have hK0 : K.carrier ∩ braidBox n = {p | ∃ (j : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 0 j s).re, (Γ 0 j s).im, 1 - s]} := by
    rw [hbox]
    ext p
    simp only [mem_geometricBraid, Set.mem_ofPred_eq, h0]
  exact exists_isotopic_of_braid_family_strand K Γ hΓ htop hbot hinj hre hK0 hplane h1

/-! ### Twisting a knot about a vertical line -/

/-- The twist of space about the vertical line over the point `c` of the first axis: the point
`p` is turned about this line, in its horizontal plane, through the angle
`-A (p 2) * χ ((p 0 - c) ^ 2 + p 1 ^ 2)`, which depends on the height of `p` and on its distance
to the line. -/
noncomputable def twistMap (c : ℝ) (A χ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[c + (p 0 - c) * Real.cos (A (p 2) * χ ((p 0 - c) ^ 2 + p 1 ^ 2)) +
      p 1 * Real.sin (A (p 2) * χ ((p 0 - c) ^ 2 + p 1 ^ 2)),
    -(p 0 - c) * Real.sin (A (p 2) * χ ((p 0 - c) ^ 2 + p 1 ^ 2)) +
      p 1 * Real.cos (A (p 2) * χ ((p 0 - c) ^ 2 + p 1 ^ 2)),
    p 2]

theorem twistMap_mk (c : ℝ) (A χ : ℝ → ℝ) (a b h : ℝ) :
    twistMap c A χ !₂[a, b, h] =
      !₂[c + (a - c) * Real.cos (A h * χ ((a - c) ^ 2 + b ^ 2)) +
          b * Real.sin (A h * χ ((a - c) ^ 2 + b ^ 2)),
        -(a - c) * Real.sin (A h * χ ((a - c) ^ 2 + b ^ 2)) +
          b * Real.cos (A h * χ ((a - c) ^ 2 + b ^ 2)), h] := by
  simp [twistMap]

/-- A point at which the angle of the twist is a multiple of a full turn is not moved. -/
theorem twistMap_mk_of_cos_sin {c : ℝ} {A χ : ℝ → ℝ} {a b h : ℝ}
    (hc : Real.cos (A h * χ ((a - c) ^ 2 + b ^ 2)) = 1)
    (hs : Real.sin (A h * χ ((a - c) ^ 2 + b ^ 2)) = 0) :
    twistMap c A χ !₂[a, b, h] = !₂[a, b, h] := by
  rw [twistMap_mk, hc, hs]
  ext i
  fin_cases i <;> simp

/-- A twist does not change the height of a point. -/
theorem twistMap_apply_two (c : ℝ) (A χ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twistMap c A χ p 2 = p 2 := rfl

/-- **Twisting a knot.** The image of a knot under a twist of space about a vertical line, with a
smooth angle that depends on the height and on the distance to the line, is a knot isotopic to
it. -/
theorem exists_isotopic_twistMap
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (c : ℝ)
    {A χ : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hχ : ContDiff ℝ ∞ χ) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ ∀ t, K' 0 t = twistMap c A χ (K 0 t) := by
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ → ℝ, x = fun t => K 0 t 0 - c := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : ℝ → ℝ, y = fun t => K 0 t 1 := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ → ℝ, z = fun t => K 0 t 2 := ⟨_, rfl⟩
  have hx : ContDiff ℝ ∞ x := hxdef ▸ (Knot.OneBridge.contDiff_coord K 0).sub contDiff_const
  have hy : ContDiff ℝ ∞ y := hydef ▸ Knot.OneBridge.contDiff_coord K 1
  have hz : ContDiff ℝ ∞ z := hzdef ▸ Knot.OneBridge.contDiff_coord K 2
  have hxp : Function.Periodic x (2 * Real.pi) := fun t => by
    rw [hxdef]
    show K 0 (t + 2 * Real.pi) 0 - c = K 0 t 0 - c
    rw [K.periodic 0 t]
  have hyp : Function.Periodic y (2 * Real.pi) := hydef ▸ Knot.OneBridge.periodic_coord K 1
  have hzp : Function.Periodic z (2 * Real.pi) := hzdef ▸ Knot.OneBridge.periodic_coord K 2
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ → ℝ, θ = fun t => A (z t) * χ (x t ^ 2 + y t ^ 2) := ⟨_, rfl⟩
  have hθ : ContDiff ℝ ∞ θ := by
    rw [hθdef]
    exact (hA.comp hz).mul (hχ.comp ((hx.pow 2).add (hy.pow 2)))
  have hθp : Function.Periodic θ (2 * Real.pi) := fun t => by
    rw [hθdef]
    show A (z (t + 2 * Real.pi)) * χ (x (t + 2 * Real.pi) ^ 2 + y (t + 2 * Real.pi) ^ 2) = _
    rw [hxp t, hyp t, hzp t]
  have hdx : ∀ t, HasDerivAt x (deriv x t) t := fun t =>
    (hx.differentiable (by simp) t).hasDerivAt
  have hdy : ∀ t, HasDerivAt y (deriv y t) t := fun t =>
    (hy.differentiable (by simp) t).hasDerivAt
  have hdz : ∀ t, HasDerivAt z (deriv z t) t := fun t =>
    (hz.differentiable (by simp) t).hasDerivAt
  have hdxK : ∀ t, deriv x t = deriv (fun s => K 0 s 0) t := by
    intro t
    rw [hxdef]
    exact deriv_sub_const _
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ → ℝ,
      X = fun u t => c + x t * Real.cos (u * θ t) + y t * Real.sin (u * θ t) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ → ℝ,
      Y = fun u t => -x t * Real.sin (u * θ t) + y t * Real.cos (u * θ t) := ⟨_, rfl⟩
  have hφ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * θ p.2 :=
    contDiff_fst.mul (hθ.comp contDiff_snd)
  have hXs : ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 p.2 := by
    rw [hX]
    exact (contDiff_const.add ((hx.comp contDiff_snd).mul (Real.contDiff_cos.comp hφ2))).add
      ((hy.comp contDiff_snd).mul (Real.contDiff_sin.comp hφ2))
  have hYs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 p.2 := by
    rw [hY]
    exact ((hx.comp contDiff_snd).neg.mul (Real.contDiff_sin.comp hφ2)).add
      ((hy.comp contDiff_snd).mul (Real.contDiff_cos.comp hφ2))
  have hZs : ContDiff ℝ ∞ fun p : ℝ × ℝ => z p.2 := hz.comp contDiff_snd
  -- the distance to the axis is not changed
  have hρ : ∀ u t, (X u t - c) ^ 2 + Y u t ^ 2 = x t ^ 2 + y t ^ 2 := by
    intro u t
    rw [hX, hY]
    linear_combination (x t ^ 2 + y t ^ 2) * Real.cos_sq_add_sin_sq (u * θ t)
  have hXd : ∀ u t, DifferentiableAt ℝ (X u) t := fun u t =>
    ((hXs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t)
  have hYd : ∀ u t, DifferentiableAt ℝ (Y u) t := fun u t =>
    ((hYs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t)
  obtain ⟨K', hiso, hK'⟩ := Knot.OneBridge.exists_isotopic_of_coordFamily K X Y (fun _ => z)
    hXs hYs hZs
    (fun u _ t => by rw [hX]; show c + x (t + 2 * Real.pi) * _ + _ = _; rw [hxp t, hyp t, hθp t])
    (fun u _ t => by rw [hY]; show -x (t + 2 * Real.pi) * _ + _ = _; rw [hxp t, hyp t, hθp t])
    (fun _ _ => hzp)
    (fun u _ t h1 h2 h3 => by
      have hX0 : HasDerivAt (X u) 0 t := h1 ▸ (hXd u t).hasDerivAt
      have hY0 : HasDerivAt (Y u) 0 t := h2 ▸ (hYd u t).hasDerivAt
      have hz0 : HasDerivAt z 0 t := h3 ▸ hdz t
      have hρ0 : HasDerivAt (fun s => x s ^ 2 + y s ^ 2) 0 t := by
        have h : HasDerivAt (fun s => (X u s - c) * (X u s - c) + Y u s * Y u s)
            (0 * (X u t - c) + (X u t - c) * 0 + (0 * Y u t + Y u t * 0)) t :=
          ((hX0.sub_const c).mul (hX0.sub_const c)).add (hY0.mul hY0)
        have e : (fun s => x s ^ 2 + y s ^ 2) =
            fun s => (X u s - c) * (X u s - c) + Y u s * Y u s :=
          funext fun s => by rw [← hρ u s]; ring
        have h0 : 0 * (X u t - c) + (X u t - c) * 0 + (0 * Y u t + Y u t * 0) = 0 := by ring
        rw [e, ← h0]
        exact h
      have hA' : HasDerivAt (fun s => A (z s)) 0 t := by
        have := ((hA.differentiable (by simp) (z t)).hasDerivAt).comp t hz0
        simpa [Function.comp_def] using this
      have hχ' : HasDerivAt (fun s => χ (x s ^ 2 + y s ^ 2)) 0 t := by
        have := ((hχ.differentiable (by simp) (x t ^ 2 + y t ^ 2)).hasDerivAt).comp t hρ0
        simpa [Function.comp_def] using this
      have hφ0 : HasDerivAt (fun s => u * θ s) 0 t := by
        have h := (hA'.mul hχ').const_mul u
        rw [hθdef]
        simpa using h
      obtain ⟨g1, g2⟩ := Knot.OneBridge.hasDerivAt_rotation (hdx t) (hdy t) hφ0
      have e1 : deriv x t * Real.cos (u * θ t) + deriv y t * Real.sin (u * θ t) = 0 := by
        have h : HasDerivAt (X u) (deriv x t * Real.cos (u * θ t) +
            deriv y t * Real.sin (u * θ t)) t := by
          have eX : X u = fun s => c + (x s * Real.cos (u * θ s) + y s * Real.sin (u * θ s)) := by
            rw [hX]
            funext s
            ring
          rw [eX]
          exact g1.const_add c
        exact h.unique hX0
      have e2 : -deriv x t * Real.sin (u * θ t) + deriv y t * Real.cos (u * θ t) = 0 := by
        have h : HasDerivAt (Y u) (-deriv x t * Real.sin (u * θ t) +
            deriv y t * Real.cos (u * θ t)) t := by
          rw [hY]
          exact g2
        exact h.unique hY0
      obtain ⟨d1, d2⟩ := Knot.OneBridge.eq_zero_of_rotation_eq_zero
        (Real.cos_sq_add_sin_sq (u * θ t)) e1 e2
      refine Knot.OneBridge.deriv_coord_ne_zero K t ?_ ?_ ?_
      · rw [← hdxK, d1]
      · have : deriv y t = deriv (fun s => K 0 s 1) t := by rw [hydef]
        rw [← this, d2]
      · have : deriv z t = deriv (fun s => K 0 s 2) t := by rw [hzdef]
        rw [← this, h3])
    (fun u _ s t h1 h2 h3 => by
      have hρst : x s ^ 2 + y s ^ 2 = x t ^ 2 + y t ^ 2 := by
        rw [← hρ u s, ← hρ u t, h1, h2]
      have hθst : θ s = θ t := by
        rw [hθdef]
        show A (z s) * χ (x s ^ 2 + y s ^ 2) = A (z t) * χ (x t ^ 2 + y t ^ 2)
        rw [hρst, h3]
      rw [hX] at h1
      rw [hY] at h2
      simp only [hθst] at h1 h2
      obtain ⟨d1, d2⟩ := Knot.OneBridge.eq_zero_of_rotation_eq_zero (p := x s - x t)
        (q := y s - y t) (Real.cos_sq_add_sin_sq (u * θ t)) (by linarith) (by linarith)
      refine Knot.OneBridge.injective_coord K ?_ ?_ ?_
      · have : x s = x t := by linarith
        rw [hxdef] at this
        simpa using this
      · have : y s = y t := by linarith
        rw [hydef] at this
        exact this
      · rw [hzdef] at h3
        exact h3)
    (fun t => by
      rw [hX, hY, hxdef, hydef, hzdef]
      ext j
      fin_cases j <;> simp)
  refine ⟨K', hiso, fun t => ?_⟩
  rw [hK' t, hX, hY, hθdef, hxdef, hydef, hzdef]
  simp only [twistMap, one_mul]

end Braid
