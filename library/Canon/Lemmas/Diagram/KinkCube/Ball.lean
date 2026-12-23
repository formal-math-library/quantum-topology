/-
The three links at the crossing of the kink inside and outside the ball around the crossing.
-/
import Canon.Knot.UnorientedSkeinTriple
import Canon.Lemmas.Diagram.KinkCube.Diagrams
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Basic
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Tetrahedron
import Canon.Lemmas.Skein.OrientedBall
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The ball around the crossing of the kink

The ball is the unit ball, seen through the third of a turn `(x, y, z) ↦ (y, z, x)`.  In it each of
the three links is a pair of rounded edges of the tetrahedron, the image of the straight pair under
a homeomorphism that slides points along the first coordinate and fixes the outside of the ball.
Outside the ball the three links are the same set.

## Main results

* `Diagram.KinkCube.isBallIsotopic_roundedPicture`.
* `Diagram.KinkCube.carrier_crossKnot_inter` and its two companions.
* `Diagram.KinkCube.carrier_oneKnot_diff`, `Diagram.KinkCube.carrier_zeroLink_diff`.
-/

open Set Metric Real Knot

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

namespace KinkCube

/-! ### The slide -/

/-- The depth by which the edges are rounded off, as a function of the two last coordinates. -/
def slideDepth (y z : ℝ) : ℝ := (√3)⁻¹ - √(blend ((y ^ 2 + z ^ 2) / 2))

/-- Half the chord of the unit ball over the point `(y, z)`. -/
def chordRadius (y z : ℝ) : ℝ := √(max 0 (1 - (y ^ 2 + z ^ 2)))

/-- The bump on the positive half of the chord over `(y, z)`. -/
def slideBump (y z x : ℝ) : ℝ :=
  max 0 (min (slideDepth y z) (min (9 / 10 * x) (9 / 10 * (chordRadius y z - x))))

/-- The bump vanishes off the positive half of the chord. -/
theorem slideBump_eq_zero {y z x : ℝ} (h : x ≤ 0 ∨ chordRadius y z ≤ x) : slideBump y z x = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rcases h with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- The bump is at most nine tenths of its argument. -/
theorem slideBump_le {y z x : ℝ} (hx : 0 ≤ x) : slideBump y z x ≤ 9 / 10 * x :=
  max_le (by linarith) ((min_le_right _ _).trans (min_le_left _ _))

/-- The bump changes by at most nine tenths of the change of its argument. -/
theorem abs_slideBump_sub_le (y z a b : ℝ) :
    |slideBump y z a - slideBump y z b| ≤ 9 / 10 * |a - b| := by
  have hk : 0 ≤ 9 / 10 * |a - b| := by positivity
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
  · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10), sub_sub_sub_cancel_left,
      abs_sub_comm]

/-- The slide of a chord. -/
def slideLine (y z x : ℝ) : ℝ := x + slideBump y z (-x) - slideBump y z x

/-- On the positive half of a chord the slide subtracts the bump. -/
theorem slideLine_of_nonneg {y z x : ℝ} (h : 0 ≤ x) : slideLine y z x = x - slideBump y z x := by
  rw [slideLine, slideBump_eq_zero (x := -x) (Or.inl (neg_nonpos.2 h)), add_zero]

/-- On the negative half of a chord the slide adds the reflected bump. -/
theorem slideLine_of_nonpos {y z x : ℝ} (h : x ≤ 0) :
    slideLine y z x = x + slideBump y z (-x) := by
  rw [slideLine, slideBump_eq_zero (x := x) (Or.inl h), sub_zero]

/-- The slide of a chord is strictly increasing. -/
theorem strictMono_slideLine (y z : ℝ) : StrictMono (slideLine y z) := by
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · rw [slideLine_of_nonneg ha, slideLine_of_nonneg (ha.trans hab.le)]
    have h := abs_slideBump_sub_le y z b a
    rw [abs_of_pos (sub_pos.2 hab)] at h
    linarith [le_abs_self (slideBump y z b - slideBump y z a)]
  · rcases le_or_gt b 0 with hb | hb
    · rw [slideLine_of_nonpos ha.le, slideLine_of_nonpos hb]
      have h := abs_slideBump_sub_le y z (-a) (-b)
      rw [show -a - -b = b - a by ring, abs_of_pos (sub_pos.2 hab)] at h
      linarith [le_abs_self (slideBump y z (-a) - slideBump y z (-b))]
    · rw [slideLine_of_nonpos ha.le, slideLine_of_nonneg hb.le]
      have h1 := slideBump_le (y := y) (z := z) (neg_nonneg.2 ha.le)
      have h2 := slideBump_le (y := y) (z := z) hb.le
      linarith

/-- The slide is continuous in the point. -/
theorem continuous_slideLine :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) => slideLine (p 1) (p 2) (p 0) := by
  have hb : Continuous blend := contDiff_blend.continuous
  unfold slideLine slideBump slideDepth chordRadius
  fun_prop

/-- The slide of space along the first coordinate. -/
def slideMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[slideLine (p 1) (p 2) (p 0), p 1, p 2]

/-- The square of the norm of a point of space. -/
theorem norm_sq_fin_three (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The slide fixes the points outside the open unit ball. -/
theorem slideMap_of_one_le_norm {p : EuclideanSpace ℝ (Fin 3)} (h : 1 ≤ ‖p‖) :
    slideMap p = p := by
  have h2 : 1 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [← norm_sq_fin_three]
    nlinarith
  have hR : chordRadius (p 1) (p 2) ≤ |p 0| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (max_le (sq_nonneg _) (by linarith))
  have h1 : slideBump (p 1) (p 2) (p 0) = 0 := slideBump_eq_zero (by
    rcases le_total (p 0) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (hR.trans (abs_of_nonneg h0).le))
  have h3 : slideBump (p 1) (p 2) (-p 0) = 0 := slideBump_eq_zero (by
    rcases le_total (p 0) 0 with h0 | h0
    · exact Or.inr (hR.trans (abs_of_nonpos h0).le)
    · exact Or.inl (neg_nonpos.2 h0))
  ext k
  fin_cases k <;> simp [slideMap, slideLine, h1, h3]

/-- The slide is a continuous map of space. -/
theorem continuous_slideMap : Continuous slideMap := by
  have h := continuous_slideLine
  unfold slideMap
  fun_prop

/-- The slide is a bijection of space. -/
theorem bijective_slideMap : Function.Bijective slideMap := by
  constructor
  · intro p q h
    have h1 : p 1 = q 1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 : p 2 = q 2 := congrFun (congrArg WithLp.ofLp h) 2
    have h0 : slideLine (p 1) (p 2) (p 0) = slideLine (q 1) (q 2) (q 0) :=
      congrFun (congrArg WithLp.ofLp h) 0
    rw [h1, h2] at h0
    ext k
    fin_cases k
    · exact (strictMono_slideLine _ _).injective h0
    · exact h1
    · exact h2
  · intro q
    have hb : Continuous blend := contDiff_blend.continuous
    have hc : Continuous (slideLine (q 1) (q 2)) := by
      unfold slideLine slideBump slideDepth chordRadius
      fun_prop
    have hR0 : 0 ≤ chordRadius (q 1) (q 2) := Real.sqrt_nonneg _
    set M := |q 0| + chordRadius (q 1) (q 2) with hM
    have hhi : slideLine (q 1) (q 2) M = M := by
      rw [slideLine_of_nonneg (by positivity),
        slideBump_eq_zero (Or.inr (by linarith [abs_nonneg (q 0)])), sub_zero]
    have hlo : slideLine (q 1) (q 2) (-M) = -M := by
      rw [slideLine_of_nonpos (neg_nonpos.2 (by positivity)), neg_neg,
        slideBump_eq_zero (Or.inr (by linarith [abs_nonneg (q 0)])), add_zero]
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -M ≤ M by linarith [abs_nonneg (q 0)])
      hc.continuousOn (show q 0 ∈ Icc _ _ by
        rw [hlo, hhi]
        exact ⟨by linarith [neg_abs_le (q 0)], by linarith [le_abs_self (q 0)]⟩)
    refine ⟨!₂[x, q 1, q 2], ?_⟩
    ext k
    fin_cases k <;> simp [slideMap, hx]

/-- The slide as a homeomorphism of space. -/
def slide : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (Equiv.ofBijective slideMap bijective_slideMap).toHomeomorphOfContinuousClosed
    continuous_slideMap (isProperMap_iff_tendsto_cocompact.2 ⟨continuous_slideMap, by
      have h : slideMap =ᶠ[Filter.cocompact (EuclideanSpace ℝ (Fin 3))] id := by
        filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).compl_mem_cocompact]
          with p hp
        exact slideMap_of_one_le_norm (le_of_lt (by simpa using hp))
      exact Filter.Tendsto.congr' h.symm Filter.tendsto_id⟩).isClosedMap

/-- The square of half the side of the inscribed cube is `1/3`. -/
theorem inv_sqrt_three_sq : ((√3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- A square is at most `1/3` exactly when the absolute value is at most `1/√3`. -/
theorem sq_le_third_iff (s : ℝ) : s ^ 2 ≤ 1 / 3 ↔ |s| ≤ (√3)⁻¹ := by
  rw [← inv_sqrt_three_sq, sq_le_sq, abs_of_pos (by positivity : (0 : ℝ) < (√3)⁻¹)]

/-- On `[-1/√3, 1/√3]` the rounded absolute value is at most `1/√3`. -/
theorem roundAbs_le_of_sq_le {s : ℝ} (h : s ^ 2 ≤ 1 / 3) : roundAbs s ≤ (√3)⁻¹ := by
  have h1 := roundAbs_sq s
  have h2 : blend (s ^ 2) ≤ 1 / 3 := by
    rcases h.eq_or_lt with h' | h'
    · rw [h', blend_of_le (by norm_num)]
    · exact (blend_lt_third h').le
  refine le_of_abs_le ((sq_le_third_iff _).1 ?_)
  linarith

/-- The rounded absolute value is at least `1/3` everywhere. -/
theorem third_le_roundAbs' (s : ℝ) : 1 / 3 ≤ roundAbs s := by
  rcases le_total |s| (1 / 3) with h | h
  · exact third_le_roundAbs h
  · exact h.trans (abs_le_roundAbs s)

/-- The slide rounds off the edge with the first coordinate `1/√3`. -/
theorem slideLine_edge {y z s : ℝ} (hy : y ^ 2 = s ^ 2) (hz : z ^ 2 = s ^ 2) (hs : s ^ 2 ≤ 1 / 3) :
    slideLine y z (√3)⁻¹ = roundAbs s ∧ slideLine y z (-(√3)⁻¹) = -roundAbs s := by
  have hc : (0 : ℝ) < (√3)⁻¹ := by positivity
  have hd : slideDepth y z = (√3)⁻¹ - roundAbs s := by
    rw [slideDepth, hy, hz, roundAbs, show (s ^ 2 + s ^ 2) / 2 = s ^ 2 by ring]
  have hR : chordRadius y z ^ 2 = 1 - 2 * s ^ 2 := by
    rw [chordRadius, Real.sq_sqrt (le_max_left _ _), hy, hz, max_eq_right (by linarith)]
    ring
  have hR0 : 0 ≤ chordRadius y z := Real.sqrt_nonneg _
  have hg := roundAbs_le_of_sq_le hs
  have hg3 := third_le_roundAbs' s
  have hc2 := inv_sqrt_three_sq
  have hcl : (√3)⁻¹ ≤ (29 / 50 : ℝ) := by nlinarith
  have hcu : (57 / 100 : ℝ) ≤ (√3)⁻¹ := by nlinarith
  have hkey : (√3)⁻¹ - roundAbs s ≤ 9 / 10 * (chordRadius y z - (√3)⁻¹) := by
    rcases le_total (s ^ 2) (1 / 9) with h9 | h9
    · have : (22 / 25 : ℝ) ≤ chordRadius y z := by nlinarith
      linarith
    · have hsa : |s| ^ 2 = s ^ 2 := sq_abs s
      have hs3 : (1 / 3 : ℝ) ≤ |s| := by nlinarith [abs_nonneg s]
      have hsc : |s| ≤ (√3)⁻¹ := (sq_le_third_iff s).1 hs
      have hgs := abs_le_roundAbs s
      have hRu : chordRadius y z ≤ 89 / 100 := by nlinarith
      have hRl : (√3)⁻¹ ≤ chordRadius y z := by nlinarith
      have hprod : (chordRadius y z - (√3)⁻¹) * (chordRadius y z + (√3)⁻¹) =
          2 * ((√3)⁻¹ - |s|) * ((√3)⁻¹ + |s|) := by
        ring_nf
        linarith
      have h1 : (chordRadius y z - (√3)⁻¹) * (chordRadius y z + (√3)⁻¹) ≤
          (chordRadius y z - (√3)⁻¹) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : 2 * ((√3)⁻¹ - |s|) * (9 / 10) ≤
          2 * ((√3)⁻¹ - |s|) * ((√3)⁻¹ + |s|) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  have hb : slideBump y z (√3)⁻¹ = (√3)⁻¹ - roundAbs s := by
    rw [slideBump, hd, min_eq_left (le_min (by linarith) hkey), max_eq_right (by linarith)]
  constructor
  · rw [slideLine_of_nonneg hc.le, hb]
    ring
  · rw [slideLine_of_nonpos (by linarith), neg_neg, hb]
    ring

/-! ### The rounded pictures -/

/-- The rounded pair of edges `v₀v₁`, `v₂v₃`. -/
def roundedPair : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ s : ℝ, s ^ 2 ≤ 1 / 3 ∧ (p = !₂[roundAbs s, s, s] ∨ p = !₂[-roundAbs s, s, -s])}

/-- The three rounded pictures. -/
def roundedPicture (j : ZMod 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ![thirdTurn '' (thirdTurn '' roundedPair), thirdTurn '' roundedPair, roundedPair] j

/-- The two straight edges in coordinates. -/
theorem tetraEdgePair_eq : tetraEdgePair =
    {p : EuclideanSpace ℝ (Fin 3) | ∃ s : ℝ, s ^ 2 ≤ 1 / 3 ∧
      (p = !₂[(√3)⁻¹, s, s] ∨ p = !₂[-(√3)⁻¹, s, -s])} := by
  have hc : (0 : ℝ) < (√3)⁻¹ := by positivity
  have hne : (√3)⁻¹ ≠ (0 : ℝ) := hc.ne'
  ext p
  constructor
  · rintro (⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩)
    · refine ⟨(√3)⁻¹ * (a - b), (sq_le_third_iff _).2 ?_, Or.inl ?_⟩
      · rw [abs_mul, abs_of_pos hc]
        exact mul_le_of_le_one_right hc.le (abs_le.2 ⟨by linarith, by linarith⟩)
      · have hb' : b = 1 - a := by linarith
        subst hb'
        ext k
        fin_cases k <;> simp [tetraVertex] <;> ring
    · refine ⟨(√3)⁻¹ * (a - b), (sq_le_third_iff _).2 ?_, Or.inr ?_⟩
      · rw [abs_mul, abs_of_pos hc]
        exact mul_le_of_le_one_right hc.le (abs_le.2 ⟨by linarith, by linarith⟩)
      · have hb' : b = 1 - a := by linarith
        subst hb'
        ext k
        fin_cases k <;> simp [tetraVertex] <;> ring
  · rintro ⟨s, hs, h⟩
    obtain ⟨h1, h2⟩ := abs_le.1 ((sq_le_third_iff s).1 hs)
    obtain ⟨w, rfl⟩ : ∃ w, s = (√3)⁻¹ * w := ⟨s / (√3)⁻¹, by field_simp⟩
    have hw1 : -1 ≤ w := by nlinarith
    have hw2 : w ≤ 1 := by nlinarith
    rcases h with rfl | rfl
    · exact Or.inl ⟨(1 + w) / 2, (1 - w) / 2, by linarith, by linarith, by ring, by
        ext k
        fin_cases k <;> simp [tetraVertex] <;> ring⟩
    · exact Or.inr ⟨(1 + w) / 2, (1 - w) / 2, by linarith, by linarith, by ring, by
        ext k
        fin_cases k <;> simp [tetraVertex] <;> ring⟩

/-- The slide carries the straight edges onto the rounded ones. -/
theorem image_slide_tetraEdgePair : slide '' tetraEdgePair = roundedPair := by
  have e : ∀ s : ℝ, s ^ 2 ≤ 1 / 3 →
      slideMap !₂[(√3)⁻¹, s, s] = !₂[roundAbs s, s, s] ∧
        slideMap !₂[-(√3)⁻¹, s, -s] = !₂[-roundAbs s, s, -s] := fun s hs => by
    constructor
    · ext k
      fin_cases k <;> simp [slideMap, (slideLine_edge (s := s) rfl rfl hs).1]
    · ext k
      fin_cases k <;> simp [slideMap, (slideLine_edge (s := s) (y := s) rfl (neg_sq s) hs).2]
  rw [tetraEdgePair_eq]
  ext p
  constructor
  · rintro ⟨q, ⟨s, hs, rfl | rfl⟩, rfl⟩
    · exact ⟨s, hs, Or.inl (e s hs).1⟩
    · exact ⟨s, hs, Or.inr (e s hs).2⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact ⟨_, ⟨s, hs, Or.inl rfl⟩, (e s hs).1⟩
    · exact ⟨_, ⟨s, hs, Or.inr rfl⟩, (e s hs).2⟩

/-- Isotopy in the ball is carried along by the third of a turn. -/
theorem isBallIsotopic_thirdTurn {S T : Set (EuclideanSpace ℝ (Fin 3))} (h : IsBallIsotopic S T) :
    IsBallIsotopic (thirdTurn '' S) (thirdTurn '' T) := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨thirdTurn.toHomeomorph.symm.trans (f.trans thirdTurn.toHomeomorph), fun p hp => ?_, ?_⟩
  · show thirdTurn (f (thirdTurn.symm p)) = p
    rw [hf _ (by rw [LinearIsometryEquiv.norm_map]; exact hp), LinearIsometryEquiv.apply_symm_apply]
  · rw [image_image, image_image]
    refine image_congr fun p _ => ?_
    show thirdTurn (f (thirdTurn.symm (thirdTurn p))) = thirdTurn (f p)
    rw [LinearIsometryEquiv.symm_apply_apply]

/-- The rounded pictures are isotopic to the pictures of an unoriented skein triple. -/
theorem isBallIsotopic_roundedPicture (j : ZMod 3) :
    IsBallIsotopic (skeinPicture j) (roundedPicture j) := by
  have h : IsBallIsotopic tetraEdgePair roundedPair :=
    ⟨slide, fun p hp => slideMap_of_one_le_norm hp, image_slide_tetraEdgePair⟩
  fin_cases j
  · exact isBallIsotopic_thirdTurn (isBallIsotopic_thirdTurn h)
  · exact isBallIsotopic_thirdTurn h
  · exact h

/-- The rounded crossing seen in the ball, in coordinates. -/
theorem mem_image_roundedPicture_two {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thirdTurn '' roundedPicture 2 ↔
      ∃ s : ℝ, s ^ 2 ≤ 1 / 3 ∧ (p = !₂[s, s, roundAbs s] ∨ p = !₂[s, -s, -roundAbs s]) := by
  show p ∈ thirdTurn '' roundedPair ↔ _
  constructor
  · rintro ⟨q, ⟨s, hs, rfl | rfl⟩, rfl⟩
    · exact ⟨s, hs, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr rfl⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact ⟨_, ⟨s, hs, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨s, hs, Or.inr rfl⟩, rfl⟩

/-- The rounded 1-smoothing seen in the ball, in coordinates. -/
theorem mem_image_roundedPicture_one {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thirdTurn '' roundedPicture 1 ↔
      ∃ s : ℝ, s ^ 2 ≤ 1 / 3 ∧ (p = !₂[s, roundAbs s, s] ∨ p = !₂[-s, -roundAbs s, s]) := by
  show p ∈ thirdTurn '' (thirdTurn '' roundedPair) ↔ _
  constructor
  · rintro ⟨q, ⟨r, ⟨s, hs, rfl | rfl⟩, rfl⟩, rfl⟩
    · exact ⟨s, hs, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr rfl⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact ⟨_, ⟨_, ⟨s, hs, Or.inl rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, ⟨_, ⟨s, hs, Or.inr rfl⟩, rfl⟩, rfl⟩

/-- The rounded 0-smoothing seen in the ball, in coordinates. -/
theorem mem_image_roundedPicture_zero {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thirdTurn '' roundedPicture 0 ↔
      ∃ s : ℝ, s ^ 2 ≤ 1 / 3 ∧ (p = !₂[roundAbs s, s, s] ∨ p = !₂[-roundAbs s, s, -s]) := by
  show p ∈ thirdTurn '' (thirdTurn '' (thirdTurn '' roundedPair)) ↔ _
  rw [image_image, image_image]
  simp only [thirdTurn_thirdTurn_thirdTurn, image_id']
  rfl

/-! ### Inside and outside the ball -/

/-- The closed unit ball in coordinates. -/
theorem norm_le_one_iff_sq {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff, ← norm_sq_fin_three]
  constructor <;> intro h <;> nlinarith [norm_nonneg p]

/-- Inside the ball the coordinate `u` is at most `1/√3` and the rounded sign is `±1`. -/
theorem sum_sq_le_one_iff (τ : ℝ) :
    kinkU τ ^ 2 + kinkU τ ^ 2 * kinkQ τ ^ 2 + roundAbs (kinkU τ) ^ 2 * kinkQ τ ^ 2 ≤ 1 ↔
      kinkU τ ^ 2 ≤ 1 / 3 := by
  constructor
  · intro h
    by_contra hu
    rw [roundAbs_sq, blend_of_le (by linarith)] at h
    by_cases h2 : kinkU τ ^ 2 ≤ 28 / 9
    · rw [kinkQ_sq h2] at h
      linarith
    · nlinarith [sq_nonneg (kinkQ τ), sq_nonneg (kinkU τ)]
  · intro h
    rw [kinkQ_sq (by linarith)]
    have := roundAbs_le_of_sq_le h
    have := roundAbs_pos (kinkU τ)
    nlinarith [inv_sqrt_three_sq]

/-- A point of a lobe is in the ball exactly when `u ^ 2 ≤ 1/3`. -/
theorem sum_sq_zero_le_one_iff (τ : ℝ) :
    roundAbs (kinkU τ) ^ 2 + 2 * (kinkU τ ^ 2 * kinkQ τ ^ 2) ≤ 1 ↔ kinkU τ ^ 2 ≤ 1 / 3 := by
  constructor
  · intro h
    by_contra hu
    rw [roundAbs_sq, blend_of_le (by linarith)] at h
    by_cases h2 : kinkU τ ^ 2 ≤ 28 / 9
    · rw [kinkQ_sq h2] at h
      linarith
    · nlinarith [sq_nonneg (kinkQ τ), sq_nonneg (kinkU τ)]
  · intro h
    rw [kinkQ_sq (by linarith)]
    have := roundAbs_le_of_sq_le h
    have := roundAbs_pos (kinkU τ)
    nlinarith [inv_sqrt_three_sq]

/-- A point of the kink is in the ball exactly when `u ^ 2 ≤ 1/3`. -/
theorem crossCurve_mem_ball_iff (t : ℝ) :
    crossCurve t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ kinkU t ^ 2 ≤ 1 / 3 := by
  rw [norm_le_one_iff_sq, ← sum_sq_le_one_iff t]
  simp [crossCurve, mul_pow]

/-- A point of the band is in the ball exactly when `u ^ 2 ≤ 1/3`. -/
theorem oneCurve_mem_ball_iff (t : ℝ) :
    oneCurve t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ kinkU t ^ 2 ≤ 1 / 3 := by
  rw [norm_le_one_iff_sq, ← sum_sq_le_one_iff t]
  simp [oneCurve, mul_pow]
  constructor <;> intro h <;> linarith

/-- A point of the two lobes is in the ball exactly when `u ^ 2 ≤ 1/3`. -/
theorem zeroCurve_mem_ball_iff (j : Fin 2) (t : ℝ) :
    zeroCurve j t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      kinkU (t / 2) ^ 2 ≤ 1 / 3 := by
  rw [norm_le_one_iff_sq, ← sum_sq_zero_le_one_iff (t / 2)]
  simp [zeroCurve, mul_pow, lobeSign_sq]
  constructor <;> intro h <;> linarith

/-- Every coordinate `u` with `u ^ 2 ≤ 1/3` occurs on both branches. -/
theorem exists_kinkU_eq {s : ℝ} (hs : s ^ 2 ≤ 1 / 3) :
    (∃ τ, kinkU τ = s ∧ kinkQ τ = 1) ∧ ∃ τ, kinkU τ = s ∧ kinkQ τ = -1 := by
  have h1 : |s / 2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hsin : sin (arcsin (s / 2)) = s / 2 := sin_arcsin h2 h3
  have hu : kinkU (arcsin (s / 2)) = s := by rw [kinkU, hsin]; ring
  have hpos : 0 < cos (arcsin (s / 2)) := by
    rw [cos_arcsin]
    exact Real.sqrt_pos.2 (by nlinarith)
  have hq : kinkQ (arcsin (s / 2)) = 1 :=
    roundSign_of_pos (by rw [cos_sq_eq, hu]; linarith) hpos
  exact ⟨⟨_, hu, hq⟩, π - arcsin (s / 2), by rw [kinkU, sin_pi_sub, hsin]; ring,
    by rw [show π - arcsin (s / 2) = -(arcsin (s / 2)) + π by ring, kinkQ_add_pi, kinkQ_neg, hq]⟩

/-- In the ball the rounded sign of the cosine is `1` or `-1`. -/
theorem kinkQ_eq_one_or {τ : ℝ} (h : kinkU τ ^ 2 ≤ 1 / 3) : kinkQ τ = 1 ∨ kinkQ τ = -1 :=
  sq_eq_one_iff.1 (kinkQ_sq (by linarith))

/-- The points of the kink knot. -/
theorem mem_carrier_crossKnot {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ crossKnot.carrier ↔ ∃ t, crossCurve t = p := by
  simp [crossKnot, Knot.Link.carrier, Knot.Link.ofContDiff]

/-- The points of the band knot. -/
theorem mem_carrier_oneKnot {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ oneKnot.carrier ↔ ∃ t, oneCurve t = p := by
  simp [oneKnot, Knot.Link.carrier, Knot.Link.ofContDiff]

/-- The points of the link of the two lobes. -/
theorem mem_carrier_zeroLink {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ zeroLink.carrier ↔ ∃ j t, zeroCurve j t = p := by
  simp [zeroLink, Knot.Link.carrier, Knot.Link.ofContDiff]

/-- The knot meets the ball in the rounded crossing. -/
theorem carrier_crossKnot_inter :
    crossKnot.carrier ∩ thirdTurn '' closedBall 0 1 = thirdTurn '' roundedPicture 2 := by
  rw [image_thirdTurn_closedBall]
  ext p
  rw [mem_inter_iff, mem_carrier_crossKnot, mem_image_roundedPicture_two]
  constructor
  · rintro ⟨⟨t, rfl⟩, hp⟩
    rw [crossCurve_mem_ball_iff] at hp
    refine ⟨kinkU t, hp, ?_⟩
    rcases kinkQ_eq_one_or hp with hq | hq
    · exact Or.inl (by simp [crossCurve, hq])
    · exact Or.inr (by simp [crossCurve, hq])
  · rintro ⟨s, hs, h | h⟩
    · obtain ⟨τ, hu, hq⟩ := (exists_kinkU_eq hs).1
      have e : crossCurve τ = p := by rw [h, crossCurve, hu, hq]; simp
      exact ⟨⟨τ, e⟩, by rw [← e, crossCurve_mem_ball_iff, hu]; exact hs⟩
    · obtain ⟨τ, hu, hq⟩ := (exists_kinkU_eq hs).2
      have e : crossCurve τ = p := by rw [h, crossCurve, hu, hq]; simp
      exact ⟨⟨τ, e⟩, by rw [← e, crossCurve_mem_ball_iff, hu]; exact hs⟩

/-- The band knot meets the ball in the rounded 1-smoothing. -/
theorem carrier_oneKnot_inter :
    oneKnot.carrier ∩ thirdTurn '' closedBall 0 1 = thirdTurn '' roundedPicture 1 := by
  rw [image_thirdTurn_closedBall]
  ext p
  rw [mem_inter_iff, mem_carrier_oneKnot, mem_image_roundedPicture_one]
  constructor
  · rintro ⟨⟨t, rfl⟩, hp⟩
    rw [oneCurve_mem_ball_iff] at hp
    rcases kinkQ_eq_one_or hp with hq | hq
    · exact ⟨-kinkU t, by rwa [neg_sq], Or.inl (by simp [oneCurve, hq])⟩
    · exact ⟨kinkU t, hp, Or.inr (by simp [oneCurve, hq])⟩
  · rintro ⟨s, hs, h | h⟩
    · obtain ⟨τ, hu, hq⟩ := (exists_kinkU_eq (s := -s) (by rwa [neg_sq])).1
      have e : oneCurve τ = p := by rw [h, oneCurve, hu, hq]; simp
      exact ⟨⟨τ, e⟩, by rw [← e, oneCurve_mem_ball_iff, hu, neg_sq]; exact hs⟩
    · obtain ⟨τ, hu, hq⟩ := (exists_kinkU_eq hs).2
      have e : oneCurve τ = p := by rw [h, oneCurve, hu, hq]; simp
      exact ⟨⟨τ, e⟩, by rw [← e, oneCurve_mem_ball_iff, hu]; exact hs⟩

/-- The link of the lobes meets the ball in the rounded 0-smoothing. -/
theorem carrier_zeroLink_inter :
    zeroLink.carrier ∩ thirdTurn '' closedBall 0 1 = thirdTurn '' roundedPicture 0 := by
  rw [image_thirdTurn_closedBall]
  ext p
  rw [mem_inter_iff, mem_carrier_zeroLink, mem_image_roundedPicture_zero]
  constructor
  · rintro ⟨⟨j, t, rfl⟩, hp⟩
    rw [zeroCurve_mem_ball_iff] at hp
    have hw : (kinkU (t / 2) * kinkQ (t / 2)) ^ 2 = kinkU (t / 2) ^ 2 := by
      rw [mul_pow, kinkQ_sq (by linarith), mul_one]
    have hg : roundAbs (kinkU (t / 2) * kinkQ (t / 2)) = roundAbs (kinkU (t / 2)) := by
      rw [roundAbs, hw, ← roundAbs]
    fin_cases j
    · refine ⟨-(kinkU (t / 2) * kinkQ (t / 2)), by rwa [neg_sq, hw], Or.inl ?_⟩
      simp [zeroCurve, lobeSign, hg]
    · refine ⟨kinkU (t / 2) * kinkQ (t / 2), by rwa [hw], Or.inr ?_⟩
      simp [zeroCurve, lobeSign, hg]
  · rintro ⟨s, hs, h | h⟩
    · obtain ⟨τ, hu, hq⟩ := (exists_kinkU_eq (s := -s) (by rwa [neg_sq])).1
      have e : zeroCurve 0 (2 * τ) = p := by
        rw [h, zeroCurve, mul_div_cancel_left₀ τ two_ne_zero, hu, hq]
        simp [lobeSign]
      exact ⟨⟨0, _, e⟩, by
        rw [← e, zeroCurve_mem_ball_iff, mul_div_cancel_left₀ τ two_ne_zero, hu, neg_sq]; exact hs⟩
    · obtain ⟨τ, hu, hq⟩ := (exists_kinkU_eq hs).1
      have e : zeroCurve 1 (2 * τ) = p := by
        rw [h, zeroCurve, mul_div_cancel_left₀ τ two_ne_zero, hu, hq]
        simp [lobeSign]
      exact ⟨⟨1, _, e⟩, by
        rw [← e, zeroCurve_mem_ball_iff, mul_div_cancel_left₀ τ two_ne_zero, hu]; exact hs⟩

/-- Outside the ball the band knot runs along the kink, backwards or forwards. -/
theorem oneCurve_eq_crossCurve {t : ℝ} (h : 1 / 3 < kinkU t ^ 2) :
    (0 < kinkU t → oneCurve t = crossCurve (t + π)) ∧
      (kinkU t < 0 → oneCurve t = crossCurve (-t)) := by
  have hg : roundAbs (kinkU t) = |kinkU t| := roundAbs_of_le (by linarith)
  constructor <;> intro h0
  · simp [oneCurve, crossCurve, hg, abs_of_pos h0]
  · simp [oneCurve, crossCurve, hg, abs_of_neg h0]

/-- Outside the ball the lobes run along the kink. -/
theorem zeroCurve_eq_crossCurve {t : ℝ} (h : 1 / 3 < kinkU (t / 2) ^ 2) :
    (0 < kinkU (t / 2) → zeroCurve 0 t = crossCurve (-(t / 2) + π) ∧
        zeroCurve 1 t = crossCurve (t / 2 + π)) ∧
      (kinkU (t / 2) < 0 → zeroCurve 0 t = crossCurve (-(t / 2)) ∧
        zeroCurve 1 t = crossCurve (t / 2)) := by
  have hg : roundAbs (kinkU (t / 2)) = |kinkU (t / 2)| := roundAbs_of_le (by linarith)
  constructor <;> intro h0 <;> constructor
  · simp [zeroCurve, crossCurve, lobeSign, hg, abs_of_pos h0]
  · simp [zeroCurve, crossCurve, lobeSign, hg, abs_of_pos h0]
  · simp [zeroCurve, crossCurve, lobeSign, hg, abs_of_neg h0]
  · simp [zeroCurve, crossCurve, lobeSign, hg, abs_of_neg h0]

/-- Outside the ball the coordinate `u` is not zero. -/
theorem kinkU_ne_zero_of_lt {τ : ℝ} (h : 1 / 3 < kinkU τ ^ 2) : kinkU τ ≠ 0 := fun h0 => by
  rw [h0] at h
  norm_num at h

/-- Outside the ball the band knot is the kink. -/
theorem carrier_oneKnot_diff :
    oneKnot.carrier \ thirdTurn '' closedBall 0 1 =
      crossKnot.carrier \ thirdTurn '' closedBall 0 1 := by
  rw [image_thirdTurn_closedBall]
  ext p
  simp only [mem_sdiff, mem_carrier_oneKnot, mem_carrier_crossKnot]
  constructor
  · rintro ⟨⟨t, rfl⟩, hp⟩
    refine ⟨?_, hp⟩
    rw [oneCurve_mem_ball_iff, not_le] at hp
    rcases (kinkU_ne_zero_of_lt hp).lt_or_gt with h | h
    · exact ⟨_, ((oneCurve_eq_crossCurve hp).2 h).symm⟩
    · exact ⟨_, ((oneCurve_eq_crossCurve hp).1 h).symm⟩
  · rintro ⟨⟨t, rfl⟩, hp⟩
    refine ⟨?_, hp⟩
    rw [crossCurve_mem_ball_iff, not_le] at hp
    rcases (kinkU_ne_zero_of_lt hp).lt_or_gt with h | h
    · refine ⟨t + π, ?_⟩
      rw [(oneCurve_eq_crossCurve (by rwa [kinkU_add_pi, neg_sq])).1 (by
        rw [kinkU_add_pi]; linarith), show t + π + π = t + 2 * π by ring, periodic_crossCurve]
    · refine ⟨-t, ?_⟩
      rw [(oneCurve_eq_crossCurve (by rwa [kinkU_neg, neg_sq])).2 (by rw [kinkU_neg]; linarith),
        neg_neg]

/-- Outside the ball the lobes are the kink. -/
theorem carrier_zeroLink_diff :
    zeroLink.carrier \ thirdTurn '' closedBall 0 1 =
      crossKnot.carrier \ thirdTurn '' closedBall 0 1 := by
  rw [image_thirdTurn_closedBall]
  ext p
  simp only [mem_sdiff, mem_carrier_zeroLink, mem_carrier_crossKnot]
  constructor
  · rintro ⟨⟨j, t, rfl⟩, hp⟩
    refine ⟨?_, hp⟩
    rw [zeroCurve_mem_ball_iff, not_le] at hp
    obtain ⟨h1, h2⟩ := zeroCurve_eq_crossCurve hp
    rcases (kinkU_ne_zero_of_lt hp).lt_or_gt with h | h <;> fin_cases j
    · exact ⟨_, (h2 h).1.symm⟩
    · exact ⟨_, (h2 h).2.symm⟩
    · exact ⟨_, (h1 h).1.symm⟩
    · exact ⟨_, (h1 h).2.symm⟩
  · rintro ⟨⟨t, rfl⟩, hp⟩
    refine ⟨?_, hp⟩
    rw [crossCurve_mem_ball_iff, not_le] at hp
    rcases (kinkU_ne_zero_of_lt hp).lt_or_gt with h | h
    · refine ⟨1, 2 * t, ?_⟩
      have e : 2 * t / 2 = t := by ring
      rw [((zeroCurve_eq_crossCurve (t := 2 * t) (by rwa [e])).2 (by rwa [e])).2, e]
    · refine ⟨0, -(2 * t), ?_⟩
      have e : -(2 * t) / 2 = -t := by ring
      rw [((zeroCurve_eq_crossCurve (t := -(2 * t)) (by rwa [e, kinkU_neg, neg_sq])).2 (by
        rw [e, kinkU_neg]; linarith)).1, e, neg_neg]

/-- Over the square that is the shadow of the inscribed cube the kink lies in the ball. -/
theorem carrier_crossKnot_inter_column :
    crossKnot.carrier ∩
        vertProj ⁻¹' (vertProj '' (thirdTurn '' {p | ∀ k, |p k| ≤ (√3)⁻¹})) =
      crossKnot.carrier ∩ thirdTurn '' closedBall 0 1 := by
  rw [image_thirdTurn_closedBall]
  ext p
  simp only [mem_inter_iff, mem_carrier_crossKnot, mem_preimage]
  constructor
  · rintro ⟨⟨t, rfl⟩, q, ⟨r, hr, rfl⟩, hq⟩
    refine ⟨⟨t, rfl⟩, ?_⟩
    rw [crossCurve_mem_ball_iff, sq_le_third_iff]
    have h0 : r 1 = kinkU t := congrFun (congrArg WithLp.ofLp hq) 0
    rw [← h0]
    exact hr 1
  · rintro ⟨⟨t, rfl⟩, hp⟩
    rw [crossCurve_mem_ball_iff] at hp
    refine ⟨⟨t, rfl⟩, thirdTurn !₂[0, kinkU t, kinkU t * kinkQ t], ⟨_, fun k => ?_, rfl⟩, ?_⟩
    · have h1 := (sq_le_third_iff _).1 hp
      have h2 : |kinkU t * kinkQ t| ≤ (√3)⁻¹ := by
        rw [← sq_le_third_iff, mul_pow, kinkQ_sq (by linarith), mul_one]
        exact hp
      rw [abs_mul] at h2
      fin_cases k <;> simp [h1, h2]
    · ext k
      fin_cases k <;> simp [vertProj, thirdTurn_apply, crossCurve]

/-- The third of a turn is an oriented coordinate ball. -/
theorem isOrientedBall_thirdTurn :
    Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) thirdTurn :=
  Skein.isOrientedBall_id.comp_thirdTurn

end KinkCube

end Diagram
