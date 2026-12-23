/-
Tests for braids and closures among the tangles of the square.
-/
import Canon.Homfly.SquareTangle
import Canon.Lemmas.Checks.Homfly.WiringClosure
import Canon.Lemmas.Homfly.CrossingClosure
import Canon.Lemmas.Homfly.OneStrand
import Canon.Lemmas.Homfly.TwoStrands

/-!
# Tests for braids and closures in the annulus

The straight strand is a braid, and its closure is the circle of radius `2` run clockwise, not the
same circle run the other way, nor with a parallel that turns once round it. A strand that turns back up, a strand with a twisted parallel and
a strand beside a circle are not braids. The crossing `σ₁` closes to a single closed
curve that passes over and under itself.
-/

noncomputable section

namespace Homfly.SquareTangleSanity

open Set Metric Knot.BallCurve OneStrand
open Braid Checks.WiringClosure
open CrossingClosure (differentiableAt_place fderiv_place_vertical)
open scoped ContDiff

lemma squareTop_one : squareTop 1 = {⟨1, 1⟩} := by
  ext w; simp [squareTop, eq_comm]

lemma squareBottom_one : squareBottom 1 = {⟨1, 0⟩} := by
  ext w; simp [squareBottom, eq_comm]

/-- The trivial braid on one string. -/
def straight : NTangle 1 :=
  ⟨straightCurves, by rw [squareTop_one, squareBottom_one]; exact straight_mem⟩

/-- The straight strand is a braid. -/
theorem straight_isBraid : straight.IsBraid := by
  refine ⟨rfl, fun _ => ⟨fun s _ t _ hst => ?_, fun t _ => ⟨1, 0, one_pos, ?_⟩⟩⟩
  · simpa [straight, straightCurves, down] using hst
  · show vertical = (1 : ℝ) • vertical + (0 : ℝ) • deriv down t
    simp

/-! ### Tangles that are not braids -/

/-- The strand that turns back, as a tangle of the square. -/
def backTangle : NTangle 1 :=
  ⟨backCurves, by rw [squareTop_one, squareBottom_one]; exact back_mem⟩

/-- The strand that turns back is not a braid. -/
theorem back_not_isBraid : ¬ backTangle.IsBraid := fun h => by
  have := (h.2 (0 : Fin 1)).1 (show (3 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (5 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) (by norm_num)
  change back (5 / 8) 1 < back (3 / 8) 1 at this
  norm_num [back, backHeight] at this

/-- The straight strand with a full turn of its parallel, as a tangle of the square. -/
def twisted : NTangle 1 :=
  ⟨twistedCurves, by rw [squareTop_one, squareBottom_one]; exact twisted_mem⟩

/-- The twisted strand is not a braid, as its parallel is not the blackboard one. -/
theorem twisted_not_isBraid : ¬ twisted.IsBraid := fun h => by
  obtain ⟨a, b, ha, e⟩ := (h.2 (0 : Fin 1)).2 (1 / 2) (by norm_num)
  have e2 := congrArg (fun p => p 2) e
  simp [twisted, twistedCurves, deriv_down, vertical, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring] at e2
  linarith

/-- The straight strand with a circle beside it, as a tangle of the square. -/
def withCircle : NTangle 1 :=
  ⟨withCircleCurves, by rw [squareTop_one, squareBottom_one]; exact withCircle_mem⟩

/-- A strand with a closed curve beside it is not a braid. -/
theorem withCircle_not_isBraid : ¬ withCircle.IsBraid := fun h => Nat.one_ne_zero h.1

/-! ### Closures -/

/-- Framed points with vertical parallel after an increasing affine change of parameter. -/
lemma framedPointsOn_affine {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ) {k : ℝ}
    (hk : 0 < k) (b : ℝ) (S : Set ℝ) :
    framedPointsOn (fun s => γ (k * s + b)) (fun _ => vertical) S =
      framedPointsOn γ (fun _ => vertical) ((fun s => k * s + b) '' S) := by
  have hd : ∀ s, deriv (fun u => γ (k * u + b)) s = k • deriv γ (k * s + b) := fun s =>
    ((hγ _).hasDerivAt.scomp s (by simpa using ((hasDerivAt_id' s).const_mul k).add_const b)).deriv
  ext q
  constructor
  · rintro ⟨s, hs, a, e, c, ha, he, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, a * k, e, c * k, mul_pos ha hk, he, by rw [hd, smul_smul, smul_smul]⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, a, e, c, ha, he, rfl⟩
    exact ⟨s, hs, a / k, e, c / k, div_pos ha hk, he, by
      rw [hd, smul_smul, smul_smul, div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ hk.ne']⟩

lemma closingArc_eq : closingArc 1 0 = fun s => clockwise (Real.pi * s + 0) := by
  funext s; ext k
  fin_cases k <;> norm_num [closingArc, clockwise, closureRadius] <;> simp [vec]

lemma place_down : (fun t => placeInAnnulus 1 (down t)) =
    fun t => clockwise (Real.pi * t + Real.pi) := by
  funext t; ext k
  fin_cases k <;>
    norm_num [placeInAnnulus, down, clockwise, closureRadius, mul_sub, Real.cos_pi_sub,
      Real.sin_pi_sub] <;> simp [vec]

/-- Bending the square carries a curve with vertical parallel to the bent curve with vertical
parallel. -/
lemma place_framedPointsOn (n : ℕ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (S : Set ℝ) :
    (fun q => (placeInAnnulus n q.1, fderiv ℝ (placeInAnnulus n) q.1 q.2.1,
      fderiv ℝ (placeInAnnulus n) q.1 q.2.2)) '' framedPointsOn γ (fun _ => vertical) S =
      framedPointsOn (fun t => placeInAnnulus n (γ t)) (fun _ => vertical) S := by
  have h1 : ∀ t, fderiv ℝ (placeInAnnulus n) (γ t) (deriv γ t) =
      deriv (fun u => placeInAnnulus n (γ u)) t := fun t =>
    (((differentiableAt_place n _).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).deriv).symm
  ext q
  constructor
  · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨t, ht, a, e, b, ha, he, by simp [h1, fderiv_place_vertical]⟩
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, by simp [h1, fderiv_place_vertical]⟩

/-- A closed curve of period `2 π` run once is its two halves. -/
lemma framedPointsOn_halves {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (hp : Function.Periodic γ (2 * Real.pi)) :
    framedPointsOn (fun s => γ (2 * Real.pi * s + 0)) (fun _ => vertical) univ =
      framedPointsOn (fun t => γ (Real.pi * t + Real.pi)) (fun _ => vertical) (Icc 0 1) ∪
        framedPointsOn (fun s => γ (Real.pi * s + 0)) (fun _ => vertical) (Icc 0 1) := by
  rw [framedPointsOn_affine hγ Real.two_pi_pos, framedPointsOn_affine hγ Real.pi_pos,
    framedPointsOn_affine hγ Real.pi_pos]
  have hdp : Function.Periodic (deriv γ) (2 * Real.pi) := fun θ => by
    rw [← deriv_comp_add_const γ (2 * Real.pi) θ, funext hp]
  ext q
  constructor
  · rintro ⟨_, ⟨s, -, rfl⟩, h⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * Real.pi * s + 0 + m * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) :=
      ⟨-⌊s⌋, by push_cast; nlinarith [Int.floor_le s, Real.pi_pos],
        by push_cast; nlinarith [Int.lt_floor_add_one s, Real.pi_pos]⟩
    obtain ⟨a, e, b, ha, he, rfl⟩ := h
    dsimp only
    generalize 2 * Real.pi * s + 0 = θ at hm ⊢
    rcases le_total (θ + m * (2 * Real.pi)) Real.pi with h | h
    · refine Or.inr ⟨θ + m * (2 * Real.pi), ⟨(θ + m * (2 * Real.pi)) / Real.pi,
        ⟨div_nonneg hm.1 Real.pi_pos.le, (div_le_one Real.pi_pos).2 h⟩, ?_⟩, a, e, b, ha, he, ?_⟩
      · field_simp; ring
      · rw [hp.int_mul m, hdp.int_mul m]
    · refine Or.inl ⟨θ + m * (2 * Real.pi), ⟨(θ + m * (2 * Real.pi) - Real.pi) / Real.pi,
        ⟨div_nonneg (by linarith) Real.pi_pos.le, (div_le_one Real.pi_pos).2 (by linarith [hm.2])⟩,
        ?_⟩, a, e, b, ha, he, ?_⟩
      · field_simp; ring
      · rw [hp.int_mul m, hdp.int_mul m]
  · rintro (⟨θ, -, h⟩ | ⟨θ, -, h⟩) <;>
      exact ⟨θ, ⟨θ / (2 * Real.pi), mem_univ _, by field_simp; ring⟩, h⟩

/-- The trivial braid closes to the clockwise circle of radius `2`. -/
theorem straight_closure : straight.IsClosure ⟨ringAt 1, ringAt_mem (Or.inl rfl)⟩ := by
  have hw : Differentiable ℝ clockwise :=
    (contDiff_vec (contDiff_const.mul Real.contDiff_cos)
      (contDiff_const.mul Real.contDiff_sin).neg contDiff_const).differentiable (by simp)
  have hd : Differentiable ℝ down := (contDiff_vec contDiff_const
    (contDiff_const.sub contDiff_id) contDiff_const).differentiable (by simp)
  refine ⟨straight, rfl, ?_⟩
  have hs : straight.1.points = framedPointsOn down (fun _ => vertical) (Icc 0 1) := by
    ext q; simp [FramedCurves.points, straight, straightCurves]
  have hr : (ringAt 1).points =
      framedPointsOn (fun s => clockwise (2 * Real.pi * s + 0)) (fun _ => vertical) univ := by
    ext q; simp [FramedCurves.points, ringAt]
  rw [hs, place_framedPointsOn 1 hd, place_down,
    show (⋃ j, framedPointsOn (closingArc 1 j) (fun _ => vertical) (Icc 0 1)) =
      framedPointsOn (closingArc 1 0) (fun _ => vertical) (Icc 0 1) by ext; simp, closingArc_eq, hr]
  exact framedPointsOn_halves hw fun θ => by
    simp [clockwise, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The identity braid on two strings. -/
def straightTwo : NTangle 2 :=
  ⟨TwoStrands.curves 0, TwoStrands.mem (Or.inl rfl)⟩

/-- The braid `σ₁` on two strings: the strands change places at different heights. -/
def sigmaOne : NTangle 2 :=
  ⟨TwoStrands.curves 1, TwoStrands.mem (Or.inr rfl)⟩

/-- Two-string braids need not be straight: `σ₁` is a braid, and so is the identity, while the
first string of `σ₁` ends under the second marked point and passes off height `0`. -/
theorem sigmaOne_isBraid :
    sigmaOne.IsBraid ∧ straightTwo.IsBraid ∧
      (sigmaOne.1.2.2.1 (0 : Fin 2)).1 1 0 = 2 ∧ (sigmaOne.1.2.2.1 (0 : Fin 2)).1 (1 / 2) 2 ≠ 0 := by
  have hb : ∀ a (ha : a = 0 ∨ a = 1),
      NTangle.IsBraid (n := 2) ⟨TwoStrands.curves a, TwoStrands.mem ha⟩ := fun a ha =>
    ⟨rfl, fun i => ⟨fun s _ t _ hst => by simpa [TwoStrands.curves, TwoStrands.strand] using hst,
      fun t _ => ⟨1, 0, one_pos, by
        show vertical = (1 : ℝ) • vertical + (0 : ℝ) • deriv (TwoStrands.strand a i) t
        simp⟩⟩⟩
  refine ⟨hb 1 (Or.inr rfl), hb 0 (Or.inl rfl), ?_, ?_⟩
  · change TwoStrands.strand 1 0 1 0 = 2
    norm_num [TwoStrands.strand]
  · change TwoStrands.strand 1 0 (1 / 2) 2 ≠ 0
    norm_num [TwoStrands.strand]

/-- The identity braid on two strings closes to two concentric clockwise circles, of radii `5/3`
and `7/3`, both inside the annulus. -/
theorem straightTwo_closure : straightTwo.IsClosure ⟨TwoStrands.rings, TwoStrands.rings_mem⟩ := by
  refine ⟨straightTwo, rfl, ?_⟩
  have hρ : ∀ i : Fin 2, closureRadius 2 ((i : ℝ) + 1) = TwoStrands.radius i := fun i => by
    simp [closureRadius, TwoStrands.radius]
    ring
  have hs : straightTwo.1.points =
      ⋃ i : Fin 2, framedPointsOn (TwoStrands.strand 0 i) (fun _ => vertical) (Icc 0 1) := by
    ext q; simp [FramedCurves.points, straightTwo, TwoStrands.curves]
  have hr : TwoStrands.rings.points = ⋃ i : Fin 2, framedPointsOn
      (fun s => TwoStrands.circleAt (TwoStrands.radius i) (2 * Real.pi * s + 0))
        (fun _ => vertical) univ := by
    ext q; simp [FramedCurves.points, TwoStrands.rings]
  rw [hs, hr, image_iUnion, ← iUnion_union_distrib]
  refine iUnion_congr fun i => ?_
  rw [place_framedPointsOn 2 ((TwoStrands.contDiff_strand 0 i).differentiable (by simp)),
    framedPointsOn_halves ((TwoStrands.contDiff_circleAt _).differentiable (by simp))
      fun θ => by simp [TwoStrands.circleAt, Real.cos_add_two_pi, Real.sin_add_two_pi]]
  have e1 : (fun t => placeInAnnulus 2 (TwoStrands.strand 0 i t)) =
      fun t => TwoStrands.circleAt (TwoStrands.radius i) (Real.pi * t + Real.pi) := by
    funext t
    simp only [placeInAnnulus, TwoStrands.strand, zero_mul, add_zero, vec_apply_zero,
      vec_apply_one, vec_apply_two, hρ]
    ext k
    fin_cases k <;> simp [TwoStrands.circleAt, mul_sub, Real.cos_pi_sub, Real.sin_pi_sub]
  have e2 : closingArc 2 i =
      fun s => TwoStrands.circleAt (TwoStrands.radius i) (Real.pi * s + 0) := by
    funext s
    simp only [closingArc, hρ]
    ext k
    fin_cases k <;> simp [TwoStrands.circleAt]
  rw [e1, e2]

/-- The same circle run counterclockwise is not a closure of any tangle on one strand. -/
theorem counterclockwise_not_closure (T : NTangle 1) :
    ¬ T.IsClosure ⟨ringAt (-1), ringAt_mem (Or.inr rfl)⟩ := by
  rintro ⟨T', -, h⟩
  have hd : deriv (fun s => clockwise (Real.pi * s + 0)) (1 / 2) = vec (-(2 * Real.pi)) 0 0 := by
    have hs : HasDerivAt (fun s : ℝ => Real.pi * s + 0) Real.pi (1 / 2) := by
      simpa using ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul Real.pi).add_const 0
    refine (hasDerivAt_vec ((hs.cos.const_mul 2).congr_deriv ?_)
      ((hs.sin.const_mul 2).neg.congr_deriv ?_) (hasDerivAt_const _ 0)).deriv
    all_goals simp [show Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 by ring]
  have hm : (closingArc 1 0 (1 / 2), (1 : ℝ) • deriv (closingArc 1 0) (1 / 2),
      (1 : ℝ) • vertical + (0 : ℝ) • deriv (closingArc 1 0) (1 / 2)) ∈ (ringAt (-1)).points := by
    rw [h]
    exact Or.inr (mem_iUnion.2 ⟨0, 1 / 2, by norm_num, 1, 1, 0, one_pos, one_pos, rfl⟩)
  rcases hm with hm | hm
  · exact (mem_iUnion.1 hm).choose.elim0
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    obtain ⟨s, _, a, e, b, ha, _, hq⟩ := hj
    have h1 := congrArg (fun q => q.1 1) hq
    have h2 := congrArg (fun q => q.2.1 0) hq
    have hr : deriv (fun u => clockwise (-1 * (2 * Real.pi * u))) s = _ :=
      (hasDerivAt_clockwise (-1) s).deriv
    simp only [one_smul, closingArc_eq, ringAt] at h1 h2
    rw [hd, hr] at h2
    simp [deriv_clockwise, clockwise,
      show Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 by ring] at h1 h2
    have hsin : Real.sin (2 * Real.pi * s) = -1 := by linarith
    rw [hsin] at h2
    nlinarith [Real.pi_pos]

/-- The clockwise circle whose parallel makes a full turn round it is not a closure of any tangle on
one strand: on the closing arc the parallel of a closure is the blackboard one. -/
theorem twistedRing_not_closure (T : NTangle 1) :
    ¬ T.IsClosure ⟨twistedRing, twistedRing_mem⟩ := by
  rintro ⟨T', -, h⟩
  have hd : deriv (fun s => clockwise (Real.pi * s + 0)) (1 / 2) 2 = 0 := by
    have hw : Differentiable ℝ clockwise :=
      (contDiff_vec (contDiff_const.mul Real.contDiff_cos)
        (contDiff_const.mul Real.contDiff_sin).neg contDiff_const).differentiable (by simp)
    have hs : HasDerivAt (fun s : ℝ => Real.pi * s + 0) Real.pi (1 / 2) := by
      simpa using ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul Real.pi).add_const 0
    have hd := ((hw _).hasDerivAt.scomp (1 / 2 : ℝ) hs).deriv
    show deriv (clockwise ∘ fun s : ℝ => Real.pi * s + 0) (1 / 2) 2 = 0
    rw [hd]
    simp [deriv_clockwise]
  have hm : (closingArc 1 0 (1 / 2), (1 : ℝ) • deriv (closingArc 1 0) (1 / 2),
      (1 : ℝ) • vertical + (0 : ℝ) • deriv (closingArc 1 0) (1 / 2)) ∈ twistedRing.points := by
    rw [h]
    exact Or.inr (mem_iUnion.2 ⟨0, 1 / 2, by norm_num, 1, 1, 0, one_pos, one_pos, rfl⟩)
  rcases hm with hm | hm
  · exact (mem_iUnion.1 hm).choose.elim0
  · obtain ⟨j, s, -, a, e, b, -, -, hq⟩ := mem_iUnion.1 hm
    have h1 := congrArg (fun q => q.1 1) hq
    have h2 := congrArg (fun q => q.2.2 2) hq
    have hr : deriv (fun u => clockwise (1 * (2 * Real.pi * u))) s = _ :=
      (hasDerivAt_clockwise 1 s).deriv
    simp only [closingArc_eq, twistedRing] at h1 h2
    rw [hr] at h2
    simp [deriv_clockwise, clockwise, vertical,
      show Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 by ring] at h1 h2
    have hsin : Real.sin (2 * Real.pi * s) = 1 := by linarith
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [hsin] at this
    simp at this
    simp [this] at h2

/-- The square is bent with its first point nearer to the core: the left string goes to the
radius `5/3` and the right one to `7/3`, the top to the left and the bottom to the right, and
heights are kept. -/
theorem placement_values :
    placeInAnnulus 2 (vec 1 1 4) = vec (-5 / 3) 0 4 ∧
      placeInAnnulus 2 (vec 2 0 4) = vec (7 / 3) 0 4 ∧
      closingArc 2 0 0 = vec (5 / 3) 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    norm_num [placeInAnnulus, closingArc, closureRadius] <;> simp [vec]

/-- The closure of a crossing: a braid whose string from the first upper point ends at the second
lower point closes to one curve without ends, which meets the vertical line over `2 i` at the
heights `1` and `-1`. So heights are kept and the closing arcs join equal numbers. -/
theorem crossing_closure :
    ∃ (T : NTangle 2) (L : {L // IsSurfaceTangle annulus ∅ ∅ L}), T.IsBraid ∧
      (∃ i, (T.1.2.2.1 i).1 0 = onPlane ⟨1, 1⟩ ∧ (T.1.2.2.1 i).1 1 = onPlane ⟨2, 0⟩) ∧
      T.IsClosure L ∧ L.1.1 = 0 ∧ L.1.2.1 = 1 ∧
      (∃ q ∈ L.1.points, q.1 = !₂[0, 2, 1]) ∧ ∃ q ∈ L.1.points, q.1 = !₂[0, 2, -1] :=
  CrossingClosure.crossing_closure

/-- Every braid has a closure: the strands of a word in the generators, drawn over the square, form a
braid, which the wiring closes to a link `L` of the annulus. Winding the same strands round the core
gives the same element of the skein of the annulus, once the annulus is turned over, so that its two
boundary circles change places. -/
theorem braid_closure {n : ℕ} (w : List (Fin (n - 1) × Bool)) {R : Type*} [CommRing R] (x v : Rˣ)
    (z : R) : (drawnBraid w).IsBraid ∧ ∃ L : ClosedLink annulus, (drawnBraid w).IsClosure L ∧
      ClosedSkein.pushMap isEmbeddingFamily_turnOver x v z
          (fun _ => Annulus.braidClosure x v z (BraidGroup.mk n (FreeGroup.mk w))) =
        ClosedSkein.mk x v z L :=
  ⟨isBraid_drawnBraid w, exists_isClosure w x v z⟩

/-- Closing by the wiring is linear on braids in the Hecke algebra: the linear map that winds the
strands of the Hecke algebra `H_n` round the core takes a braid to the class of its closure by the
wiring, turned over. -/
theorem braid_closure_linear {n : ℕ} (w : List (Fin (n - 1) × Bool)) {R : Type*} [CommRing R]
    (x v : Rˣ) (z : R) : ∃ L : ClosedLink annulus, (drawnBraid w).IsClosure L ∧
      ClosedSkein.pushMap isEmbeddingFamily_turnOver x v z (fun _ => Annulus.closure x v z n
          (SkeinAlgebra.ofBraid (↑x⁻¹ : R) z (BraidGroup.mk n (FreeGroup.mk w)))) =
        ClosedSkein.mk x v z L :=
  exists_isClosure_closure w x v z

/-- Being a closure depends only on the isotopy class of the tangle of the square. -/
theorem isClosure_congr {n : ℕ} {T S : NTangle n} (h : FramedCurves.Isotopic _ T S)
    (L : {L // IsSurfaceTangle annulus ∅ ∅ L}) : T.IsClosure L ↔ S.IsClosure L := by
  refine exists_congr fun T' => and_congr_left' ?_
  rw [Quot.sound h]

end Homfly.SquareTangleSanity

end
