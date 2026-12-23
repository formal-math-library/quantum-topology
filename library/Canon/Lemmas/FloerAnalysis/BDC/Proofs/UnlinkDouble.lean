/-
The double cover branched along the chord link is the double of a handlebody.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.UnlinkCover
import Canon.Lemmas.Manifold3.DoubleDiagram
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Topology.SquareBand

/-!
# The square roots over the sphere as a double

A point of the cover is a square root `w` over the point `x` of the axis with a height `s`, and
`s²` is a function of `(x, w)`.  The pairs `(x, w)` where it is non-negative fill a handlebody: the
square of the real part of `w` lies in an interval over `x`, the square of the imaginary part
below a bound.  Rescaling these squares, and then `s²`, turns the cover into the double of the
standard handlebody, on which the meridians are both families of a Heegaard diagram.

## Main results

* `FloerAnalysis.BDC.UnlinkChord.exists_isHeegaardDiagram`.
-/

open Set Metric Topology Manifold3
open Surface.StandardModel (hole profile)
open SquareBand (band)
open scoped Manifold

noncomputable section

namespace FloerAnalysis.BDC.UnlinkChord

/-- Four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The axis of the unit interval of heights. -/
private abbrev Axis : Set ℝ := Icc (-1 : ℝ) 1

/-- The least square of the real part over a point of the axis. -/
def lowerSq (g : ℕ) (x : Axis) : ℝ :=
  max 0 (height g x - √(1 - (x : ℝ) ^ 2))

/-- The greatest square of the real part over a point of the axis. -/
def upperSq (g : ℕ) (x : Axis) : ℝ :=
  height g x + √(1 - (x : ℝ) ^ 2)

/-- The least square in the standard planar domain. -/
def holeSq (g : ℕ) (x : Axis) : ℝ :=
  ∑ i : Fin g, max 0 (-hole g i x 0)

/-- The greatest square in the standard planar domain. -/
def rimSq (x : Axis) : ℝ :=
  1 - (x : ℝ) ^ 2

/-- The bound on the square of the imaginary part. -/
def depthSq {g : ℕ} (q : band (lowerSq g) (upperSq g)) : ℝ :=
  √(4 * height g q.1.1 * q.1.2 ^ 2 + (1 - (q.1.1 : ℝ) ^ 2)) - (q.1.2 ^ 2 + height g q.1.1)

/-- The square of the height of the cover over a point of the handlebody. -/
def coverSq {g : ℕ} (k : band (fun _ => 0) (depthSq (g := g))) : ℝ :=
  (1 - (k.1.1.1.1 : ℝ) ^ 2) -
    ((k.1.1.1.2 ^ 2 - k.1.2 ^ 2 - height g k.1.1.1.1) ^ 2 + 4 * k.1.1.1.2 ^ 2 * k.1.2 ^ 2)

/-- The factor of a hole off the axis. -/
theorem hole_eq_add (g : ℕ) (i : Fin g) (x y : ℝ) : hole g i x y = hole g i x 0 + y ^ 2 := by
  simp [hole]
  ring

/-- In a closed hole the least square is that of its circle. -/
theorem holeSq_eq {g : ℕ} {x : Axis} {i : Fin g} (h : hole g i x 0 ≤ 0) :
    holeSq g x = -hole g i x 0 := by
  rw [holeSq, Finset.sum_eq_single i (fun k _ hk => max_eq_left (by
    linarith [Surface.StandardModel.hole_pos_of_hole_nonpos (Ne.symm hk) h])) (by simp)]
  exact max_eq_right (by linarith)

/-- The least square in the planar domain vanishes exactly off the open holes. -/
theorem holeSq_eq_zero_iff {g : ℕ} (x : Axis) :
    holeSq g x = 0 ↔ ∀ i : Fin g, 0 ≤ hole g i x 0 := by
  rw [holeSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => le_max_left _ _]
  simp

/-- The planar domain is the band between the two squares. -/
theorem holeSq_le_iff {g : ℕ} (x : Axis) (y : ℝ) :
    holeSq g x ≤ y ^ 2 ↔ ∀ i : Fin g, 0 ≤ hole g i x y := by
  constructor
  · intro h i
    rw [hole_eq_add]
    rcases le_or_gt (hole g i x 0) 0 with hi | hi
    · rw [holeSq_eq hi] at h; linarith
    · nlinarith
  · intro h
    by_cases he : ∀ i : Fin g, 0 ≤ hole g i x 0
    · rw [(holeSq_eq_zero_iff x).2 he]; positivity
    · push Not at he
      obtain ⟨i, hi⟩ := he
      rw [holeSq_eq hi.le]
      linarith [hole_eq_add g i x y ▸ h i]

/-- The rim is outside the holes. -/
theorem holeSq_lt_rimSq {g : ℕ} {x : Axis} (h : holeSq g x ≠ 0) : holeSq g x < rimSq x := by
  rw [Ne, holeSq_eq_zero_iff, not_forall] at h
  obtain ⟨i, hi⟩ := h
  push Not at hi
  have h0 : hole g i x (√(-hole g i x 0)) ≤ 0 := by
    rw [hole_eq_add, Real.sq_sqrt (neg_nonneg.2 hi.le), add_neg_cancel]
  have := Surface.StandardModel.disc_pos_of_hole_nonpos h0
  rw [Real.sq_sqrt (neg_nonneg.2 hi.le)] at this
  rw [holeSq_eq hi.le, rimSq]
  linarith

variable {g : ℕ}

/-- The rim is non-negative on the axis. -/
theorem rimSq_nonneg (x : Axis) : 0 ≤ rimSq x := by
  rw [rimSq]
  nlinarith [x.2.1, x.2.2]

/-- The least square is non-negative. -/
theorem holeSq_nonneg (x : Axis) : 0 ≤ holeSq g x :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- The least square is at most the greatest. -/
theorem holeSq_le_rimSq (x : Axis) : holeSq g x ≤ rimSq x := by
  rcases eq_or_ne (holeSq g x) 0 with h | h
  · exact h.le.trans (rimSq_nonneg x)
  · exact (holeSq_lt_rimSq h).le

/-- The least squares vanish together. -/
theorem lowerSq_eq_zero_iff (hg : 0 < g) (x : Axis) : lowerSq g x = 0 ↔ holeSq g x = 0 := by
  rw [lowerSq, max_eq_left_iff, sub_nonpos, ← not_lt, lt_height_iff hg x.2, holeSq_eq_zero_iff,
    not_exists]
  simp only [not_lt]

/-- The least and greatest squares agree together, on the rim. -/
theorem lowerSq_eq_upperSq_iff (hg : 0 < g) (x : Axis) :
    lowerSq g x = upperSq g x ↔ holeSq g x = rimSq x := by
  have hψ := height_nonneg hg x.2
  have hρ := Real.sqrt_nonneg (1 - (x : ℝ) ^ 2)
  have h1 : lowerSq g x = upperSq g x ↔ rimSq x = 0 := by
    rw [rimSq, ← Real.sqrt_eq_zero (show 0 ≤ 1 - (x : ℝ) ^ 2 from rimSq_nonneg x), lowerSq,
      upperSq]
    rcases max_cases 0 (height g x - √(1 - (x : ℝ) ^ 2)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      constructor <;> intro <;> linarith
  rw [h1]
  refine ⟨fun h => le_antisymm (holeSq_le_rimSq x) (h ▸ holeSq_nonneg x), fun h => ?_⟩
  by_contra hne
  exact (holeSq_lt_rimSq (g := g) (h ▸ hne)).ne h

/-- Membership in the band of the real part. -/
theorem mem_band_iff (hg : 0 < g) (x : Axis) (y : ℝ) :
    (x, y) ∈ band (lowerSq g) (upperSq g) ↔ |y ^ 2 - height g x| ≤ √(1 - (x : ℝ) ^ 2) := by
  have hψ := height_nonneg hg x.2
  have hρ := Real.sqrt_nonneg (1 - (x : ℝ) ^ 2)
  simp only [band, lowerSq, upperSq, mem_ofPred_eq, max_le_iff, sq_nonneg, true_and, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The bound of the imaginary part vanishes where the real part is extreme. -/
theorem depthSq_spec (hg : 0 < g) (q : band (lowerSq g) (upperSq g)) :
    0 ≤ depthSq q ∧ (depthSq q = 0 ↔ q.1.2 ^ 2 = upperSq g q.1.1 ∨
      q.1.2 ^ 2 = height g q.1.1 - √(1 - (q.1.1 : ℝ) ^ 2)) := by
  obtain ⟨⟨x, y⟩, hq⟩ := q
  have hψ := height_nonneg hg x.2
  have hρ : √(1 - (x : ℝ) ^ 2) ^ 2 = 1 - (x : ℝ) ^ 2 := Real.sq_sqrt (rimSq_nonneg x)
  have hsum : 0 ≤ y ^ 2 + height g x := by positivity
  have hrad : 0 ≤ 4 * height g x * y ^ 2 + (1 - (x : ℝ) ^ 2) :=
    add_nonneg (by positivity) (rimSq_nonneg x)
  have habs := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).2 ((mem_band_iff hg x y).1 hq)
  rw [sq_abs, hρ] at habs
  refine ⟨sub_nonneg.2 (Real.le_sqrt_of_sq_le (by nlinarith)), ?_⟩
  simp only [depthSq, upperSq]
  rw [sub_eq_zero, Real.sqrt_eq_iff_eq_sq hrad hsum]
  constructor
  · intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1
      (show (y ^ 2 - height g x) ^ 2 = √(1 - (x : ℝ) ^ 2) ^ 2 by rw [hρ]; linear_combination -h)
      with h | h
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> · rw [h]; linear_combination -hρ

/-- The bound of the imaginary part and the profile vanish together. -/
theorem depthSq_eq_zero_iff (hg : 0 < g) (q : band (lowerSq g) (upperSq g)) {y : ℝ}
    (hy : holeSq g q.1.1 ≤ y ^ 2) (hy' : y ^ 2 ≤ rimSq q.1.1)
    (hlow : y ^ 2 = holeSq g q.1.1 ↔ q.1.2 ^ 2 = lowerSq g q.1.1)
    (hup : y ^ 2 = rimSq q.1.1 ↔ q.1.2 ^ 2 = upperSq g q.1.1) :
    depthSq q = 0 ↔ profile g q.1.1 y = 0 := by
  obtain ⟨⟨x, y₀⟩, hq⟩ := q
  simp only at hy hy' hlow hup ⊢
  rw [(depthSq_spec hg _).2, Surface.StandardModel.profile_eq_zero_iff]
  rcases eq_or_ne (y ^ 2) (rimSq x) with h | h
  · exact iff_of_true (Or.inl (hup.1 h)) (Or.inl (by rw [h, rimSq]; ring))
  rw [or_iff_right (fun h' => h (hup.2 h')),
    or_iff_right (show ¬ (1 - (x : ℝ) ^ 2 - y ^ 2 = 0) from fun h' => h (by rw [rimSq]; linarith))]
  have hx : (x : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · refine lt_of_le_of_ne x.2.1 fun he => h (le_antisymm hy' ?_)
      rw [rimSq, ← he]; norm_num; positivity
    · refine lt_of_le_of_ne x.2.2 fun he => h (le_antisymm hy' ?_)
      rw [rimSq, he]; norm_num; positivity
  constructor
  · intro he
    have hle : √(1 - (x : ℝ) ^ 2) ≤ height g x := by nlinarith [sq_nonneg y₀]
    obtain ⟨i, hi⟩ : ∃ i : Fin g, hole g i x 0 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      exact ((height_lt_iff hg hx).2 hcon).not_ge hle
    refine ⟨i, ?_⟩
    rw [hole_eq_add, hlow.2 (by rw [he, lowerSq, max_eq_right (sub_nonneg.2 hle)]), holeSq_eq hi,
      add_neg_cancel]
  · rintro ⟨i, hi⟩
    rw [hole_eq_add] at hi
    have hi0 : hole g i x 0 ≤ 0 := by nlinarith
    have hle : √(1 - (x : ℝ) ^ 2) ≤ height g x :=
      not_lt.1 fun hlt => ((height_lt_iff hg hx).1 hlt i).not_ge hi0
    have := hlow.1 (by rw [holeSq_eq hi0]; linarith)
    rw [this, lowerSq, max_eq_right (sub_nonneg.2 hle)]

/-- **The handlebody of the pairs**: the points where the square of the height is non-negative
form a copy of the standard handlebody, with the vanishing on the frontier. -/
theorem exists_homeomorph_handlebody (hg : 0 < g) :
    ∃ e : band (fun _ => 0) (depthSq (g := g)) ≃ₜ handlebody g,
      ∀ k, (e k : ℂ × ℝ) ∈ frontier (handlebody g) ↔ k.1.2 ^ 2 = depthSq k.1.1 := by
  have hh := continuous_height g
  obtain ⟨Θ, hΘ⟩ := SquareBand.exists_homeomorph (P := Axis) (a := lowerSq g) (b := upperSq g)
    (a' := holeSq g) (b' := rimSq) (by unfold lowerSq; fun_prop) (by unfold upperSq; fun_prop)
    (by unfold holeSq hole; fun_prop) (by unfold rimSq; fun_prop) (fun x => le_max_left _ _)
    holeSq_nonneg (fun x => by
      refine max_le ?_ ?_ <;>
        · simp only [upperSq]
          linarith [height_nonneg hg x.2, Real.sqrt_nonneg (1 - (x : ℝ) ^ 2)])
    holeSq_le_rimSq (lowerSq_eq_zero_iff hg) (lowerSq_eq_upperSq_iff hg)
  have hprof : ∀ q : band (lowerSq g) (upperSq g), 0 ≤ profile g q.1.1 (Θ q).1.2 := fun q => by
    obtain ⟨h₁, h₂⟩ := (Θ q).2
    rw [(hΘ q).1] at h₁ h₂
    exact Surface.StandardModel.profile_nonneg_iff.2
      ⟨by linarith [h₂, show rimSq q.1.1 = 1 - (q.1.1 : ℝ) ^ 2 from rfl],
        (holeSq_le_iff _ _).1 h₁⟩
  obtain ⟨Θ₂, hΘ₂⟩ := SquareBand.exists_homeomorph (P := band (lowerSq g) (upperSq g))
    (a := fun _ => 0) (b := depthSq (g := g)) (a' := fun _ => 0)
    (b' := fun q => profile g q.1.1 (Θ q).1.2) continuous_const (by unfold depthSq; fun_prop)
    continuous_const (by unfold profile; fun_prop) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun q => (depthSq_spec hg q).1) hprof (fun _ => Iff.rfl) fun q => by
      obtain ⟨h1, hlow, hup⟩ := hΘ q
      obtain ⟨h₁, h₂⟩ := (Θ q).2
      rw [h1] at h₁ h₂
      rw [eq_comm, depthSq_eq_zero_iff hg q h₁ h₂ hlow hup, eq_comm]
  -- the coordinates of the smooth model
  have hmem : ∀ v : smoothHandlebody g, ∃ hx : (v : EuclideanSpace ℝ (Fin 3)) 0 ∈ Axis,
      ((⟨_, hx⟩ : Axis), (v : EuclideanSpace ℝ (Fin 3)) 1) ∈ band (holeSq g) rimSq := fun v => by
    obtain ⟨hd, hh⟩ := Surface.StandardModel.profile_nonneg_iff.1
      ((sq_nonneg ((v : EuclideanSpace ℝ (Fin 3)) 2)).trans v.2)
    refine ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ?_), (holeSq_le_iff _ _).2 hh, ?_⟩
    · nlinarith [sq_nonneg ((v : EuclideanSpace ℝ (Fin 3)) 1)]
    · show _ ≤ rimSq _
      rw [rimSq]; linarith
  let up : smoothHandlebody g → band (lowerSq g) (upperSq g) := fun v =>
    Θ.symm ⟨(⟨_, (hmem v).1⟩, (v : EuclideanSpace ℝ (Fin 3)) 1), (hmem v).2⟩
  have hup : ∀ v, ((up v).1.1 : ℝ) = (v : EuclideanSpace ℝ (Fin 3)) 0 ∧
      (Θ (up v)).1.2 = (v : EuclideanSpace ℝ (Fin 3)) 1 := fun v => by
    refine ⟨?_, by simp [up]⟩
    have := (hΘ (up v)).1
    simp only [up, Homeomorph.apply_symm_apply] at this ⊢
    rw [← this]
  let eK : band (fun _ => 0) (fun q : band (lowerSq g) (upperSq g) => profile g q.1.1 (Θ q).1.2)
      ≃ₜ smoothHandlebody g :=
    { toFun := fun k => ⟨!₂[(k.1.1.1.1 : ℝ), (Θ k.1.1).1.2, k.1.2], by
        simpa [smoothHandlebody, profile] using k.2.2⟩
      invFun := fun v => ⟨(up v, (v : EuclideanSpace ℝ (Fin 3)) 2), sq_nonneg _, by
        show _ ≤ profile g _ _
        rw [(hup v).1, (hup v).2]
        exact v.2⟩
      left_inv := fun k => by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · refine (Θ.symm_apply_eq).2 (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))
          · simp [(hΘ k.1.1).1]
          · simp
        · simp
      right_inv := fun v => by
        refine Subtype.ext (PiLp.ext fun i => ?_)
        fin_cases i <;> simp [(hup v).1, (hup v).2]
      continuous_toFun := by fun_prop
      continuous_invFun := by simp only [up]; fun_prop }
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  refine ⟨Θ₂.trans (eK.trans e₀), fun k => ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, ← he₀,
    Manifold3.frontier_smoothHandlebody]
  obtain ⟨h1, -, h2⟩ := hΘ₂ k
  rw [← h2]
  show (Θ₂ k).1.2 ^ 2 = profile g _ _ ↔ _
  simp [eK, h1]

/-- The square of the height vanishes on the frontier and is positive elsewhere. -/
theorem coverSq_spec (hg : 0 < g) (k : band (fun _ => 0) (depthSq (g := g))) :
    0 ≤ coverSq k ∧ (coverSq k = 0 ↔ k.1.2 ^ 2 = depthSq k.1.1) := by
  obtain ⟨⟨⟨⟨x, y⟩, hq⟩, t⟩, hk⟩ := k
  have hψ := height_nonneg hg x.2
  have hrad : 0 ≤ 4 * height g x * y ^ 2 + (1 - (x : ℝ) ^ 2) :=
    add_nonneg (by positivity) (rimSq_nonneg x)
  have hS := Real.sq_sqrt hrad
  have hA : (0 : ℝ) ≤ t ^ 2 + (y ^ 2 + height g x) := by positivity
  have hle : t ^ 2 + (y ^ 2 + height g x) ≤ √(4 * height g x * y ^ 2 + (1 - (x : ℝ) ^ 2)) := by
    have := hk.2
    simp only [depthSq] at this
    linarith
  simp only [coverSq, depthSq]
  constructor
  · nlinarith [pow_le_pow_left₀ hA hle 2]
  · constructor
    · intro h
      have h' := (sq_eq_sq₀ hA (Real.sqrt_nonneg
        (4 * height g x * y ^ 2 + (1 - (x : ℝ) ^ 2)))).1 (by rw [hS]; linear_combination -h)
      linarith
    · intro h
      have h' : (t ^ 2 + (y ^ 2 + height g x)) ^ 2 =
          4 * height g x * y ^ 2 + (1 - (x : ℝ) ^ 2) := by
        rw [← hS]; congr 1; linarith
      linear_combination -h'

/-- **The cover as the double of the standard handlebody.** -/
theorem nonempty_homeomorph_double (hg : 0 < g) :
    Nonempty ({q : sphere (0 : E4) 1 × ℂ // cutFun g q.1 = q.2 ^ 2} ≃ₜ
      {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))}) := by
  have hh := continuous_height g
  obtain ⟨e, he⟩ := exists_homeomorph_handlebody hg
  have hne := frontier_handlebody_nonempty g
  set d : band (fun _ => 0) (depthSq (g := g)) → ℝ := fun k =>
    infDist (e k : ℂ × ℝ) (frontier (handlebody g)) ^ 2
  have hiff : ∀ k, coverSq k = 0 ↔ d k = 0 := fun k => by
    rw [(coverSq_spec hg k).2, ← he, pow_eq_zero_iff two_ne_zero,
      ← mem_closure_iff_infDist_zero hne, isClosed_frontier.closure_eq]
  obtain ⟨Θ, hΘ⟩ := SquareBand.exists_homeomorph (a := coverSq (g := g)) (b := coverSq (g := g))
    (a' := d) (b' := d) (by unfold coverSq; fun_prop) (by unfold coverSq; fun_prop)
    (by simp only [d]; fun_prop) (by simp only [d]; fun_prop) (fun k => (coverSq_spec hg k).1)
    (fun k => sq_nonneg _) (fun _ => le_rfl) (fun _ => le_rfl) hiff fun _ => by simp
  let eD : band d d ≃ₜ
      {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧ |q.2| = infDist q.1 (frontier (handlebody g))} :=
    { toFun := fun q => ⟨((e q.1.1 : ℂ × ℝ), q.1.2), (e q.1.1).2, by
        rw [← Real.sqrt_sq_eq_abs, le_antisymm q.2.2 q.2.1, Real.sqrt_sq infDist_nonneg]⟩
      invFun := fun q => ⟨(e.symm ⟨q.1.1, q.2.1⟩, q.1.2), by
        show d _ ≤ _ ∧ _ ≤ d _
        simp only [d, Homeomorph.apply_symm_apply, ← q.2.2, sq_abs, le_refl, and_self]⟩
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  -- the coordinates of a point of the cover
  have hkey : ∀ q : {q : sphere (0 : E4) 1 × ℂ // cutFun g q.1 = q.2 ^ 2},
      ∃ (hx : (q.1.1 : E4) 0 ∈ Axis)
        (hy : ((⟨_, hx⟩ : Axis), q.1.2.re) ∈ band (lowerSq g) (upperSq g))
        (ht : ((⟨_, hy⟩ : band (lowerSq g) (upperSq g)), q.1.2.im) ∈
          band (fun _ => 0) (depthSq (g := g))),
        coverSq ⟨_, ht⟩ = (q.1.1 : E4) 1 ^ 2 := by
    rintro ⟨⟨X, w⟩, hw⟩
    have hX := EuclideanSpace.norm_sq_eq (X : E4)
    rw [mem_sphere_zero_iff_norm.1 X.2, Fin.sum_univ_four] at hX
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at hX
    have hre : (X : E4) 3 + height g ((X : E4) 0) = w.re ^ 2 - w.im ^ 2 := by
      have := congrArg Complex.re hw
      simpa [cutFun, pow_two] using this
    have him : (X : E4) 2 = 2 * w.re * w.im := by
      have := congrArg Complex.im hw
      simp [cutFun, pow_two] at this
      linarith
    have hx : (X : E4) 0 ∈ Axis := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by
      nlinarith [sq_nonneg ((X : E4) 1), sq_nonneg ((X : E4) 2), sq_nonneg ((X : E4) 3)]))
    set x := (X : E4) 0
    have hψ := height_nonneg hg hx
    have hs : (1 - x ^ 2) - ((w.re ^ 2 - w.im ^ 2 - height g x) ^ 2
        + 4 * w.re ^ 2 * w.im ^ 2) = (X : E4) 1 ^ 2 := by
      rw [show w.re ^ 2 - w.im ^ 2 - height g x = (X : E4) 3 by linarith]
      linear_combination hX + ((X : E4) 2 + 2 * w.re * w.im) * him
    have h4 : (w.im ^ 2 + (w.re ^ 2 + height g x)) ^ 2 ≤
        4 * height g x * w.re ^ 2 + (1 - x ^ 2) := by nlinarith [sq_nonneg ((X : E4) 1)]
    have hsum : 0 ≤ w.re ^ 2 + height g x := by positivity
    refine ⟨hx, (mem_band_iff hg _ _).2 ?_, ⟨sq_nonneg _, ?_⟩, hs⟩
    · refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      nlinarith [mul_nonneg (sq_nonneg w.im) hsum, sq_nonneg (w.im ^ 2)]
    · show w.im ^ 2 ≤ depthSq _
      simp only [depthSq, le_sub_iff_add_le]
      exact Real.le_sqrt_of_sq_le h4
  let inv : band (coverSq (g := g)) coverSq → E4 := fun q =>
    !₂[(q.1.1.1.1.1.1 : ℝ), q.1.2, 2 * q.1.1.1.1.1.2 * q.1.1.1.2,
      q.1.1.1.1.1.2 ^ 2 - q.1.1.1.2 ^ 2 - height g q.1.1.1.1.1.1]
  have hinv : ∀ q, ‖inv q‖ = 1 := fun q => by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
      Real.sqrt_eq_one]
    have := le_antisymm q.2.2 q.2.1
    simp only [coverSq] at this
    simp [inv, sq_abs, mul_pow]
    linear_combination this
  let eY : {q : sphere (0 : E4) 1 × ℂ // cutFun g q.1 = q.2 ^ 2} ≃ₜ
      band (coverSq (g := g)) coverSq :=
    { toFun := fun q => ⟨(⟨_, (hkey q).2.2.1⟩, (q.1.1 : E4) 1),
        (hkey q).2.2.2.le, (hkey q).2.2.2.ge⟩
      invFun := fun q => ⟨(⟨inv q, mem_sphere_zero_iff_norm.2 (hinv q)⟩,
          ⟨q.1.1.1.1.1.2, q.1.1.1.2⟩), by
        apply Complex.ext <;> simp [cutFun, inv, pow_two]
        ring⟩
      left_inv := fun q => by
        refine Subtype.ext (Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) ?_)
        · have hw := q.2
          rw [cutFun, Complex.ext_iff] at hw
          simp [pow_two] at hw
          fin_cases i <;> simp [inv] <;> linarith [hw.1, hw.2]
        · rfl
      right_inv := fun q => by
        refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
          (Subtype.ext ?_) ?_)) ?_)) ?_) <;> simp [inv]
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
        · simp only [inv]; fun_prop
        · exact Complex.equivRealProdCLM.symm.continuous.comp
            (Continuous.prodMk (by fun_prop) (by fun_prop)) }
  exact ⟨eY.trans (Θ.trans eD)⟩

/-- **A doubled Heegaard diagram of the cover.**  For some link isotopic to the unlink of `g + 1`
components, `g ≥ 1`, a double branched cover has a Heegaard diagram of genus `g` with the same
circles on both sides. -/
theorem exists_isHeegaardDiagram (hg : 0 < g) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) (g + 1)) (Y : Type) (_ : TopologicalSpace Y)
      (_ : T2Space Y) (π : Y → sphere (0 : E4) 1) (H₁ H₂ : Set Y) (a : Fin g → Circle → Y),
      L.IsotopicB (Knot.unlink (g + 1)).toSphere ∧ IsDoubleBranchedCover π L.carrier ∧
        IsHeegaardDiagram g H₁ H₂ a a := by
  obtain ⟨L, hL, hπ⟩ := exists_link_isDoubleBranchedCover hg
  obtain ⟨e⟩ := nonempty_homeomorph_double hg
  obtain ⟨α, hα, -⟩ := exists_isHeegaardDiagram_double g
  exact ⟨L, {q : sphere (0 : E4) 1 × ℂ // cutFun g q.1 = q.2 ^ 2}, inferInstance, inferInstance,
    _, _, _, _, hL, hπ, hα.image e.symm⟩

end FloerAnalysis.BDC.UnlinkChord

end
