/-
Concentric circles with a braid inserted: the link of circles around the vertical axis that
contains the geometric braid of a pure braid word, bent over half a turn.
-/
import Canon.Braid.Pure
import Canon.Knot.Standard
import Canon.Lemmas.Braid.BoxTopology
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Euclidean
import Mathlib.GroupTheory.Nilpotent

/-!
# Circles around an axis that contain a braid

For a word `w` of a pure braid on `n` strands, `Clasper.braidCircles w` is a link of `n` circles
around the vertical axis that contains the geometric braid of `w`, bent over half a turn by the
map `Clasper.sectorMap`; for the empty word the circles are concentric.

## Main definitions and results

* `Clasper.braidCircles w hw`: the link of `n` circles.
* `Clasper.sectorMap`: the map that bends the box of the braids over half a turn around the
  vertical axis; it is smooth (`Clasper.contDiff_sectorMap`), injective on the box
  (`Clasper.injOn_sectorMap`) and preserves the orientation (`Clasper.preserves_sectorMap`).
* `Clasper.braidCircles_carrier_inter`: the circles meet the bent box exactly in the bent
  geometric braid.
* `Clasper.braidCircles_eq_of_notMem`: outside the bent box the circles of a word are the
  concentric circles, parameter by parameter.
-/

open scoped Manifold ContDiff

namespace Clasper

section BraidInsertion

open Braid Braid.ClosedBraid
open scoped commutatorElement

variable {n : ℕ}

/-- The radius and the height, at the angle `θ` around the vertical axis, of the strand `k` of the
link that performs the geometric braid of the word `w` during the first half of every turn and
runs along horizontal circles during the second half: where the strand of the braid is at the
point `x + y i` of the picture plane, the link is at the distance `exp (-x)` from the axis, at
the height `-y`. -/
noncomputable def halfTurnStrand (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) : ℝ × ℝ :=
  (Real.exp (pathLoopR (strandPerm w) (strand w) (2 * w.length) k θ - n),
    pathLoopZ (strandPerm w) (strand w) (2 * w.length) k θ)

/-- The strands of the geometric braid of a word `w` are paths to their images under the permutation
of the strands, with the final depth `2 * w.length`. -/
theorem isBraidPath_two_mul_length (w : List (Fin (n - 1) × Bool)) :
    IsBraidPath (strandPerm w) (strand w) (2 * w.length) :=
  isBraidPath_strand w (by linarith [Nat.cast_nonneg (α := ℝ) w.length])

/-- During the first turn the strand follows the braid at twice the speed that would spread it
over the whole turn. -/
theorem halfTurnStrand_of_mem_Icc (w : List (Fin (n - 1) × Bool)) (k : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    halfTurnStrand w k θ = (Real.exp (-(strand w k (w.length * (θ / Real.pi))).re),
      -(strand w k (w.length * (θ / Real.pi))).im) := by
  have hpi := Real.pi_pos
  have h1 : (2 * (w.length : ℝ)) * (θ / (2 * Real.pi)) = w.length * (θ / Real.pi) := by
    field_simp
  unfold halfTurnStrand
  rw [pathLoopR_of_mem_Icc (isBraidPath_two_mul_length w) k hθ,
    pathLoopZ_of_mem_Icc (isBraidPath_two_mul_length w) k hθ, h1]
  congr 2
  ring

/-- The radius and the height of each strand are smooth functions of the angle. -/
theorem contDiff_halfTurnStrand (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    ContDiff ℝ ∞ (halfTurnStrand w k) :=
  (Real.contDiff_exp.comp ((contDiff_pathLoopR (isBraidPath_two_mul_length w) k).sub
    contDiff_const)).prodMk (contDiff_pathLoopZ (isBraidPath_two_mul_length w) k)

/-- The radius of each strand is positive. -/
theorem halfTurnStrand_fst_pos (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) :
    0 < (halfTurnStrand w k θ).1 := Real.exp_pos _

/-- For a pure braid word the radius and the height of each strand have the period `2 π` in the
angle. -/
theorem halfTurnStrand_add_two_pi {w : List (Fin (n - 1) × Bool)} (hw : strandPerm w = 1)
    (k : Fin n) (θ : ℝ) : halfTurnStrand w k (θ + 2 * Real.pi) = halfTurnStrand w k θ := by
  unfold halfTurnStrand
  rw [pathLoopR_add_two_pi, pathLoopZ_add_two_pi, hw]
  rfl

/-- At every angle different strands have different radius or height. -/
theorem halfTurnStrand_injective (w : List (Fin (n - 1) × Bool)) (θ : ℝ) :
    Function.Injective fun k => halfTurnStrand w k θ := by
  intro k k' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [halfTurnStrand] at h1 h2
  have h3 := Real.exp_injective h1
  exact (isConfLoop_pathLoop (isBraidPath_two_mul_length w) (strand_injective w)).inj θ k k'
    (by linarith) h2

/-- For a pure braid word the radius and the height of each strand do not change when an integer
multiple of `2 π` is added to the angle. -/
theorem halfTurnStrand_add_int_mul_two_pi {w : List (Fin (n - 1) × Bool)} (hw : strandPerm w = 1)
    (k : Fin n) (θ : ℝ) (m : ℤ) :
    halfTurnStrand w k (θ + m * (2 * Real.pi)) = halfTurnStrand w k θ :=
  (show Function.Periodic (halfTurnStrand w k) (2 * Real.pi) from
    halfTurnStrand_add_two_pi hw k).int_mul m θ

/-- The link of `n` circles around the vertical axis that contains the geometric braid of the
pure braid word `w`, bent over half a turn: the component `k` is at the angle `t` at the radius
and height `halfTurnStrand w k t`. For the empty word these are `n` concentric horizontal
circles. -/
noncomputable def braidCircles (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.Link.ofContDiff (fun k t => cyl (halfTurnStrand w k t) t)
    (fun k => contDiff_cyl (contDiff_halfTurnStrand w k) contDiff_id)
    (fun k t => by
      change cyl (halfTurnStrand w k (t + 2 * Real.pi)) (t + 2 * Real.pi) =
        cyl (halfTurnStrand w k t) t
      rw [halfTurnStrand_add_two_pi hw]
      simpa using cyl_add_int_mul_two_pi (halfTurnStrand w k t) t 1)
    (fun k t => by
      have h := deriv_cyl_ne_zero (contDiff_halfTurnStrand w k) (halfTurnStrand_fst_pos w k)
        one_pos t
      simpa using h)
    (fun k k' s t h => by
      obtain ⟨hp, m, hm⟩ :=
        cyl_eq_cyl (halfTurnStrand_fst_pos w k s) (halfTurnStrand_fst_pos w k' t) h
      refine ⟨?_, m, hm⟩
      have hs : s = t + m * (2 * Real.pi) := by linarith
      rw [hs, halfTurnStrand_add_int_mul_two_pi hw] at hp
      exact halfTurnStrand_injective w t hp)

/-- The point at the angle `t` of the component `k` of the link `braidCircles w`. -/
@[simp] theorem braidCircles_apply (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1)
    (k : Fin n) (t : ℝ) : braidCircles w hw k t = cyl (halfTurnStrand w k t) t := rfl

/-- The map of space that bends the box of the geometric braids around the vertical axis: the
point `(x, y, z)` goes to the point at the distance `exp (-x)` from the axis, at the height `-y`
and at the angle `π (1 - z)`, so that the box is wrapped over half a turn. -/
noncomputable def sectorMap (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cyl (Real.exp (-(x 0)), -(x 1)) (Real.pi * (1 - x 2))

/-- The bending map carries the point of the strand `k` of the geometric braid at the height
`1 - s` to the point of the circle `k` at the angle `π s`. -/
theorem sectorMap_strand (w : List (Fin (n - 1) × Bool)) (k : Fin n) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) :
    sectorMap !₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s] =
      cyl (halfTurnStrand w k (Real.pi * s)) (Real.pi * s) := by
  have hpi := Real.pi_pos
  have hθ : Real.pi * s ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by positivity, by nlinarith⟩
  have h2 : Real.pi * s / Real.pi = s := by field_simp
  rw [halfTurnStrand_of_mem_Icc w k hθ, h2]
  simp [sectorMap]

/-- The image of the geometric braid under the bending map: the points of the circles at the
angles between `0` and `π`. -/
theorem sectorMap_image_geometricBraid (w : List (Fin (n - 1) × Bool)) :
    sectorMap '' geometricBraid w =
      {x | ∃ (k : Fin n) (θ : ℝ), 0 ≤ θ ∧ θ ≤ Real.pi ∧ x = cyl (halfTurnStrand w k θ) θ} := by
  have hpi := Real.pi_pos
  ext x
  constructor
  · rintro ⟨p, ⟨k, s, h0, h1, rfl⟩, rfl⟩
    exact ⟨k, Real.pi * s, by positivity, by nlinarith, sectorMap_strand w k h0 h1⟩
  · rintro ⟨k, θ, h0, h1, rfl⟩
    have hs0 : 0 ≤ θ / Real.pi := by positivity
    have hs1 : θ / Real.pi ≤ 1 := (div_le_one hpi).2 h1
    refine ⟨_, strand_mem_geometricBraid w k hs0 hs1, ?_⟩
    rw [sectorMap_strand w k hs0 hs1]
    congr 2 <;> field_simp

/-- The circles of a pure braid word meet the bent box exactly in the bent geometric braid. -/
theorem braidCircles_carrier_inter (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1) :
    (braidCircles w hw).carrier ∩ sectorMap '' braidBox n = sectorMap '' geometricBraid w := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, q, hq, rfl⟩
    obtain ⟨k, t, hkt⟩ := Knot.Link.mem_carrier.1 hx
    rw [braidCircles_apply] at hkt
    obtain ⟨-, m, hm⟩ := cyl_eq_cyl (halfTurnStrand_fst_pos w k t) (Real.exp_pos _) hkt
    have hpi := Real.pi_pos
    rw [sectorMap_image_geometricBraid]
    refine ⟨k, Real.pi * (1 - q 2), ?_, ?_, ?_⟩
    · have := hq.2.2.2.2.2
      nlinarith
    · have := hq.2.2.2.2.1
      nlinarith
    · have ht : t = Real.pi * (1 - q 2) + m * (2 * Real.pi) := by linarith
      rw [← hkt, ht, halfTurnStrand_add_int_mul_two_pi hw, cyl_add_int_mul_two_pi]
  · intro x hx
    refine ⟨?_, Set.image_mono (geometricBraid_subset_braidBox w) hx⟩
    rw [sectorMap_image_geometricBraid] at hx
    obtain ⟨k, θ, -, -, rfl⟩ := hx
    exact Knot.Link.mem_carrier.2 ⟨k, θ, rfl⟩

/-- During the second half of the first turn the strands of a pure braid word rest at their
slots. -/
theorem halfTurnStrand_of_pi_le {w : List (Fin (n - 1) × Bool)} (hw : strandPerm w = 1)
    (k : Fin n) {θ : ℝ} (h1 : Real.pi ≤ θ) (h2 : θ ≤ 2 * Real.pi) :
    halfTurnStrand w k θ = (Real.exp (-(k.val : ℝ)), 0) := by
  have hpi := Real.pi_pos
  have hθ : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith, h2⟩
  have hle : (w.length : ℝ) ≤ w.length * (θ / Real.pi) := by
    have h3 : 1 ≤ θ / Real.pi := (one_le_div hpi).2 h1
    nlinarith [Nat.cast_nonneg (α := ℝ) w.length]
  rw [halfTurnStrand_of_mem_Icc w k hθ, strand_of_length_le w k hle, hw]
  simp

/-- Every angle differs by full turns from an angle of the first turn. -/
theorem exists_eq_add_int_mul_two_pi (t : ℝ) :
    ∃ (θ : ℝ) (m : ℤ), 0 ≤ θ ∧ θ < 2 * Real.pi ∧ t = θ + m * (2 * Real.pi) := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi), ⌊t / (2 * Real.pi)⌋, ?_, ?_, by ring⟩
  · have := Int.floor_le (t / (2 * Real.pi))
    rw [le_div_iff₀ hpos] at this
    linarith
  · have := Int.lt_floor_add_one (t / (2 * Real.pi))
    rw [div_lt_iff₀ hpos] at this
    linarith

/-- Outside the bent box the circles of a pure braid word are the concentric circles of the
empty word, parameter by parameter. -/
theorem braidCircles_eq_of_notMem (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1)
    (k : Fin n) (t : ℝ)
    (h : braidCircles ([] : List (Fin (n - 1) × Bool)) strandPerm_nil k t ∉
        sectorMap '' braidBox n ∨ braidCircles w hw k t ∉ sectorMap '' braidBox n) :
    braidCircles ([] : List (Fin (n - 1) × Bool)) strandPerm_nil k t = braidCircles w hw k t := by
  obtain ⟨θ, m, h0, h1, rfl⟩ := exists_eq_add_int_mul_two_pi t
  simp only [braidCircles_apply] at h ⊢
  rw [halfTurnStrand_add_int_mul_two_pi hw, halfTurnStrand_add_int_mul_two_pi strandPerm_nil,
    cyl_add_int_mul_two_pi, cyl_add_int_mul_two_pi] at *
  rcases le_or_gt θ Real.pi with hθ | hθ
  · exfalso
    have hmem : ∀ (w' : List (Fin (n - 1) × Bool)),
        cyl (halfTurnStrand w' k θ) θ ∈ sectorMap '' braidBox n := fun w' =>
      Set.image_mono (geometricBraid_subset_braidBox w')
        ((sectorMap_image_geometricBraid w').symm ▸ ⟨k, θ, h0, hθ, rfl⟩)
    rcases h with h | h
    · exact h (hmem _)
    · exact h (hmem _)
  · rw [halfTurnStrand_of_pi_le hw k hθ.le h1.le,
      halfTurnStrand_of_pi_le strandPerm_nil k hθ.le h1.le]

/-- The bending map is smooth. -/
theorem contDiff_sectorMap : ContDiff ℝ ∞ sectorMap := by
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_cyl ((Real.contDiff_exp.comp (hproj 0).neg).prodMk (hproj 1).neg)
    (contDiff_const.mul (contDiff_const.sub (hproj 2)))

/-- The bending map is injective on the box of the braids, which it wraps over half a turn. -/
theorem injOn_sectorMap (n : ℕ) : Set.InjOn sectorMap (braidBox n) := by
  intro x hx y hy h
  obtain ⟨hp, m, hm⟩ := cyl_eq_cyl (Real.exp_pos _) (Real.exp_pos _) h
  have hpi := Real.pi_pos
  have h0 : x 0 = y 0 := by
    have := Real.exp_injective (congrArg Prod.fst hp)
    linarith
  have h1 : x 1 = y 1 := by
    have := congrArg Prod.snd hp
    simp only at this
    linarith
  have hm' : y 2 - x 2 = 2 * m := by
    have h3 : Real.pi * (y 2 - x 2) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hpi.ne' h3
  have hx2 := hx.2.2.2.2
  have hy2 := hy.2.2.2.2
  have hm0 : m = 0 := by
    have h4 : (-1 : ℝ) ≤ 2 * m := by linarith [hx2.2, hy2.1]
    have h5 : (2 * m : ℝ) ≤ 1 := by linarith [hx2.1, hy2.2]
    have h6 : (-1 : ℤ) ≤ 2 * m := by exact_mod_cast h4
    have h7 : 2 * m ≤ 1 := by exact_mod_cast h5
    omega
  have h2 : x 2 = y 2 := by
    rw [hm0] at hm'
    simp at hm'
    linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The Jacobian determinant of the bending map is positive. -/
theorem det_fderiv_sectorMap_pos (x : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ sectorMap x).det := by
  set r := Real.exp (-(x 0)) with hr
  set φ := Real.pi * (1 - x 2) with hφ
  let P : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  have hP : ∀ i, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i) (P i) x := fun i =>
    (P i).hasFDerivAt
  have hrad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => Real.exp (-(y 0)))
      (r • (-(P 0))) x := (hP 0).neg.exp
  have hang : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => Real.pi * (1 - y 2))
      (Real.pi • (0 - P 2)) x := ((hasFDerivAt_const (1 : ℝ) x).sub (hP 2)).const_mul Real.pi
  have h0 := hrad.mul hang.cos
  have h1 := hrad.mul hang.sin
  have h2 := (hP 1).neg
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hG : HasFDerivAt (fun (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) =>
      (![fun y : EuclideanSpace ℝ (Fin 3) => Real.exp (-(y 0)) * Real.cos (Real.pi * (1 - y 2)),
        fun y : EuclideanSpace ℝ (Fin 3) => Real.exp (-(y 0)) * Real.sin (Real.pi * (1 - y 2)),
        fun y : EuclideanSpace ℝ (Fin 3) => -(y 1)] : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ) i y)
      (ContinuousLinearMap.pi
        ![r • (-Real.sin φ • (Real.pi • (0 - P 2))) + Real.cos φ • (r • (-(P 0))),
          r • (Real.cos φ • (Real.pi • (0 - P 2))) + Real.sin φ • (r • (-(P 0))), -(P 1)]) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hF : HasFDerivAt sectorMap ((e.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∘L
      (ContinuousLinearMap.pi
        ![r • (-Real.sin φ • (Real.pi • (0 - P 2))) + Real.cos φ • (r • (-(P 0))),
          r • (Real.cos φ • (Real.pi • (0 - P 2))) + Real.sin φ • (r • (-(P 0))), -(P 1)])) x := by
    have h3 := (e.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp x hG
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    ext i
    fin_cases i <;> simp [sectorMap, cyl, e]
  have hr0 : 0 < r := Real.exp_pos _
  have hcs := Real.cos_sq_add_sin_sq φ
  have hpos : 0 < Real.pi * r ^ 2 := by positivity
  rw [hF.fderiv]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  convert hpos using 1
  simp [LinearMap.toMatrix_apply, P, e]
  linear_combination (Real.pi * r ^ 2) * hcs

/-- The bending map preserves the standard orientation of space. -/
theorem preserves_sectorMap :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) sectorMap :=
  fun x => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_sectorMap_pos x)

/-- A word that represents a pure braid does not permute the strands. -/
theorem strandPerm_eq_one_of_mk_eq {w : List (Fin (n - 1) × Bool)} {b : PureBraidGroup n}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = b) : strandPerm w = 1 := by
  rw [strandPerm_eq_toPerm_inv, hw, inv_eq_one]
  exact b.2

/-- The circles of the empty word are concentric horizontal circles: the `k`-th one has radius
`exp (-k)`. -/
theorem braidCircles_nil_apply (k : Fin n) (t : ℝ) :
    braidCircles ([] : List (Fin (n - 1) × Bool)) strandPerm_nil k t =
      !₂[Real.exp (-(k.val : ℝ)) * Real.cos t, Real.exp (-(k.val : ℝ)) * Real.sin t, 0] := by
  obtain ⟨θ, m, h0, h1, rfl⟩ := exists_eq_add_int_mul_two_pi t
  rw [braidCircles_apply, halfTurnStrand_add_int_mul_two_pi strandPerm_nil,
    halfTurnStrand_of_mem_Icc _ k ⟨h0, h1.le⟩]
  simp [cyl]

/-- The circle of the empty word on one strand is the unknot. -/
theorem braidCircles_nil_one :
    braidCircles ([] : List (Fin (1 - 1) × Bool)) strandPerm_nil = Knot.unknot := by
  apply Knot.Link.ext
  intro k t
  rw [braidCircles_nil_apply]
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp [Knot.unknot, Knot.unknotCurve]

/-- A word that does not permute the strands represents a pure braid. -/
theorem mk_mem_pureBraidGroup {w : List (Fin (n - 1) × Bool)} (hw : strandPerm w = 1) :
    BraidGroup.mk n (FreeGroup.mk w) ∈ PureBraidGroup n := by
  rw [strandPerm_eq_toPerm_inv, inv_eq_one] at hw
  exact hw

/-- The braid of the commutator word of two pure braid words lies in the commutator subgroup of
the pure braid group. -/
theorem mk_commutatorWord_mem {u v : List (Fin (n - 1) × Bool)} (hu : strandPerm u = 1)
    (hv : strandPerm v = 1) :
    BraidGroup.mk n (FreeGroup.mk (u ++ v ++ FreeGroup.invRev u ++ FreeGroup.invRev v)) ∈
      (PureBraidGroup n).lowerCentralSeries 1 := by
  have h1 : (FreeGroup.mk (u ++ v ++ FreeGroup.invRev u ++ FreeGroup.invRev v) :
      FreeGroup (Fin (n - 1))) = ⁅FreeGroup.mk u, FreeGroup.mk v⁆ := by
    rw [commutatorElement_def, FreeGroup.inv_mk, FreeGroup.inv_mk, FreeGroup.mul_mk,
      FreeGroup.mul_mk, FreeGroup.mul_mk]
  rw [h1, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (mk_mem_pureBraidGroup hu) (mk_mem_pureBraidGroup hv)

/-- A word of two letters on the same generator, whatever their signs, does not permute the
strands. -/
theorem strandPerm_pair (i : Fin (n - 1)) (b b' : Bool) : strandPerm [(i, b), (i, b')] = 1 := by
  simp [strandPerm_cons, BraidGroup.adjSwap]

/-- The commutator word of two words that do not permute the strands does not permute them. -/
theorem strandPerm_commutatorWord {u v : List (Fin (n - 1) × Bool)} (hu : strandPerm u = 1)
    (hv : strandPerm v = 1) :
    strandPerm (u ++ v ++ FreeGroup.invRev u ++ FreeGroup.invRev v) = 1 := by
  have h := (PureBraidGroup n).lowerCentralSeries_antitone (Nat.zero_le 1)
    (mk_commutatorWord_mem hu hv)
  rw [strandPerm_eq_toPerm_inv, inv_eq_one]
  exact h

/-- During the first half turn the circle `k` of a word follows the strand `k` of the geometric
braid of the word. -/
theorem braidCircles_apply_of_le_pi (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1)
    (k : Fin n) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    braidCircles w hw k t =
      !₂[Real.exp (-(strand w k (w.length * (t / Real.pi))).re) * Real.cos t,
        Real.exp (-(strand w k (w.length * (t / Real.pi))).re) * Real.sin t,
        -(strand w k (w.length * (t / Real.pi))).im] := by
  have hpi := Real.pi_pos
  rw [braidCircles_apply, halfTurnStrand_of_mem_Icc w k ⟨h0, by linarith⟩]
  rfl

/-- During the second half turn the circle `k` of a pure braid word runs along the horizontal
circle of radius `exp (-k)`. -/
theorem braidCircles_apply_of_pi_le (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1)
    (k : Fin n) {t : ℝ} (h0 : Real.pi ≤ t) (h1 : t ≤ 2 * Real.pi) :
    braidCircles w hw k t =
      !₂[Real.exp (-(k.val : ℝ)) * Real.cos t, Real.exp (-(k.val : ℝ)) * Real.sin t, 0] := by
  rw [braidCircles_apply, halfTurnStrand_of_pi_le hw k h0 h1]
  rfl

end BraidInsertion

end Clasper
