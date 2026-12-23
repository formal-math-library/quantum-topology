/-
Tests for `Canon.Braid.Representative`: geometric braids that represent a braid.
-/
import Canon.Braid.Representative
import Canon.Lemmas.Braid.Representative
import Canon.Lemmas.Braid.RepresentativeKink

namespace Braid

namespace RepresentativeSanity

open scoped ContDiff Topology

/-! ### The geometric braids of words -/

/-- The geometric braid of a word represents the braid of the word. -/
theorem isGeometricBraidOf_geometricBraid {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsGeometricBraidOf (BraidGroup.mk n (FreeGroup.mk w)) (geometricBraid w) :=
  Braid.isGeometricBraidOf_geometricBraid w

/-- The class does not depend on the word: the geometric braid of every word of `b` represents
`b`. -/
theorem isGeometricBraidOf_of_mk_eq {n : ℕ} {w : List (Fin (n - 1) × Bool)} {b : BraidGroup n}
    (h : BraidGroup.mk n (FreeGroup.mk w) = b) : IsGeometricBraidOf b (geometricBraid w) :=
  Braid.isGeometricBraidOf_of_mk_eq h

/-- The trivial braid, `n` vertical segments, represents the unit of the braid group. -/
theorem isGeometricBraidOf_one_nil (n : ℕ) :
    IsGeometricBraidOf (1 : BraidGroup n) (geometricBraid ([] : List (Fin (n - 1) × Bool))) :=
  Braid.isGeometricBraidOf_of_mk_eq rfl

/-- The geometric braid of a generator followed by its inverse represents the unit of the braid
group, although it is not the trivial braid. -/
theorem isGeometricBraidOf_one_cancel (n : ℕ) (i : Fin (n - 1)) :
    IsGeometricBraidOf (1 : BraidGroup n) (geometricBraid [(i, true), (i, false)]) :=
  Braid.isGeometricBraidOf_of_mk_eq (Braid.mk_gen_inv i)

/-! ### The shape of a braid -/

/-- A braid lies in the standard box. -/
theorem isGeometricBraidOf_subset_braidBox {n : ℕ} {b : BraidGroup n}
    {β : Set (EuclideanSpace ℝ (Fin 3))} (h : IsGeometricBraidOf b β) : β ⊆ braidBox n :=
  h.subset_braidBox

/-- A braid meets the top of the box in the `n` points `(k, 0, 1)`. -/
theorem isGeometricBraidOf_top {n : ℕ} {b : BraidGroup n} {β : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsGeometricBraidOf b β) (p : EuclideanSpace ℝ (Fin 3)) :
    (p ∈ β ∧ p 2 = 1) ↔ ∃ k : Fin n, p = !₂[(k.val : ℝ), 0, 1] := h.mem_top_iff

/-- A braid meets the bottom of the box in the `n` points `(k, 0, 0)`. -/
theorem isGeometricBraidOf_bottom {n : ℕ} {b : BraidGroup n}
    {β : Set (EuclideanSpace ℝ (Fin 3))} (h : IsGeometricBraidOf b β)
    (p : EuclideanSpace ℝ (Fin 3)) :
    (p ∈ β ∧ p 2 = 0) ↔ ∃ k : Fin n, p = !₂[(k.val : ℝ), 0, 0] := h.mem_bottom_iff

/-- Every horizontal plane between the bottom and the top of the box meets a braid on `n`
strands in exactly `n` points. -/
theorem isGeometricBraidOf_ncard_level {n : ℕ} {b : BraidGroup n}
    {β : Set (EuclideanSpace ℝ (Fin 3))} (h : IsGeometricBraidOf b β) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) : {p | p ∈ β ∧ p 2 = z}.ncard = n := h.ncard_level hz0 hz1

/-- The strand of a geometric braid of `b` that starts at the top point `k` is a path in the
braid to the bottom point `σ⁻¹ k`, where `σ` is the permutation of `b`: the class of the braid
tells how its strands join the end points. -/
theorem isGeometricBraidOf_strand_path {n : ℕ} {b : BraidGroup n}
    {β : Set (EuclideanSpace ℝ (Fin 3))} (h : IsGeometricBraidOf b β) (k : Fin n) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin 3), Continuous f ∧ f 0 = !₂[(k.val : ℝ), 0, 1] ∧
      f 1 = !₂[((((BraidGroup.toPerm n b)⁻¹ k).val : ℕ) : ℝ), 0, 0] ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ∈ β :=
  h.exists_path k

/-- The only braid without strands is the empty set. -/
theorem isGeometricBraidOf_zero {b : BraidGroup 0} {β : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsGeometricBraidOf b β) : β = ∅ := h.eq_empty_of_zero

/-! ### Braids that are not drawn from a word -/

/-- The single strand that swings out to the side and out of the plane of the picture: at the
height `1 - s` it is over the point `a sin (π s) + c sin (π s) i` of the plane. -/
def swing (a c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
    p = !₂[a * Real.sin (Real.pi * s), c * Real.sin (Real.pi * s), 1 - s]}

/-- The swinging strand passes through the point `(a, c, 1/2)`. -/
theorem mid_mem_swing (a c : ℝ) : (!₂[a, c, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∈ swing a c :=
  Braid.mid_mem_swing a c

/-- The swinging strand represents the trivial braid on one strand exactly when it stays
strictly inside the box, that is, when `|a| < 1/2` and `|c| < 1`: a braid is any family of
descending strands in the box. -/
theorem isGeometricBraidOf_one_swing_iff (a c : ℝ) :
    IsGeometricBraidOf (1 : BraidGroup 1) (swing a c) ↔ |a| < 1 / 2 ∧ |c| < 1 :=
  Braid.isGeometricBraidOf_one_swing_iff a c

/-- A swinging strand that leaves the vertical line to the side is not the geometric braid of a
word. -/
theorem swing_ne_geometricBraid {a : ℝ} (ha : a ≠ 0) (c : ℝ) (w : List (Fin (1 - 1) × Bool)) :
    swing a c ≠ geometricBraid w :=
  Braid.swing_ne_geometricBraid ha c w

/-- The strand that swings to `2/5` on the left and to `4/5` behind the plane of the picture is
a braid that represents the trivial braid on one strand. -/
theorem isGeometricBraidOf_one_swing_left :
    IsGeometricBraidOf (1 : BraidGroup 1) (swing (-2 / 5) (4 / 5)) :=
  (Braid.isGeometricBraidOf_one_swing_iff _ _).2 ⟨by norm_num [abs_lt], by norm_num [abs_lt]⟩

/-- A strand that reaches a side face of the box is not a braid in the box. -/
theorem not_isGeometricBraidOf_one_swing_half :
    ¬ IsGeometricBraidOf (1 : BraidGroup 1) (swing (1 / 2) 0) := fun h =>
  absurd ((Braid.isGeometricBraidOf_one_swing_iff _ _).1 h).1 (by norm_num)

/-! ### The class of a braid -/

/-- On two strands the class of a braid is determined by the braid: a set represents at most one
element of the braid group. -/
theorem isGeometricBraidOf_two_unique {b b' : BraidGroup 2}
    {β : Set (EuclideanSpace ℝ (Fin 3))} (h : IsGeometricBraidOf b β)
    (h' : IsGeometricBraidOf b' β) : b = b' :=
  h.eq_of_two h'

/-- On two strands the geometric braid of a word represents the braid of the word and no other
element of the braid group. -/
theorem isGeometricBraidOf_two_iff {b : BraidGroup 2} {w : List (Fin (2 - 1) × Bool)} :
    IsGeometricBraidOf b (geometricBraid w) ↔ BraidGroup.mk 2 (FreeGroup.mk w) = b :=
  Braid.isGeometricBraidOf_two_iff

/-- On two strands a braid determines the exponent sum of its class: if the geometric braid of
a word `w` represents `b`, the exponent sum of `b` is that of `w`. -/
theorem isGeometricBraidOf_two_exponentSum {b : BraidGroup 2} {w : List (Fin (2 - 1) × Bool)}
    (h : IsGeometricBraidOf b (geometricBraid w)) :
    BraidGroup.exponentSum 2 b = BraidGroup.exponentSum 2 (BraidGroup.mk 2 (FreeGroup.mk w)) :=
  h.exponentSum_eq_of_two

/-- The full twist of two strands does not represent the trivial braid, although its strands end
under their starting points: in the deformation the strands stay apart and the end points are
fixed. -/
theorem not_isGeometricBraidOf_one_fullTwist :
    ¬ IsGeometricBraidOf (1 : BraidGroup 2)
      (geometricBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))) :=
  Braid.not_isGeometricBraidOf_one_fullTwist

/-- The geometric braid of the generator on two strands does not represent its inverse: the
two crossings are not exchanged by a deformation. -/
theorem not_isGeometricBraidOf_inv_gen :
    ¬ IsGeometricBraidOf (BraidGroup.mk 2 (FreeGroup.mk [(0, false)]))
      (geometricBraid ([(0, true)] : List (Fin (2 - 1) × Bool))) :=
  Braid.not_isGeometricBraidOf_inv_gen

/-- The strands of a braid are smooth: a strand with a corner represents no braid. -/
theorem not_isGeometricBraidOf_one_kink :
    ¬ IsGeometricBraidOf (1 : BraidGroup 1) {p : EuclideanSpace ℝ (Fin 3) | ∃ s : ℝ, 0 ≤ s ∧
      s ≤ 1 ∧ p = !₂[(1 / 4 : ℝ) * (1 - |2 * s - 1|), 0, 1 - s]} :=
  Braid.not_isGeometricBraidOf_one_kink (by norm_num) 1

/-- The derivative of `u ^ (m + 1) |u|` is `(m + 2) u ^ m |u|`. -/
theorem hasDerivAt_pow_succ_mul_abs (m : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ (m + 1) * |u|) ((m + 2) * (u ^ m * |u|)) u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [hasDerivAt_iff_tendsto_slope]
    have hc : Filter.Tendsto (fun u : ℝ => u ^ m * |u|) (𝓝[≠] 0) (𝓝 ((m + 2) * (0 ^ m * |0|))) := by
      have h : Continuous fun u : ℝ => u ^ m * |u| := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : u ≠ 0 := hu
    simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, abs_zero, mul_zero]
    field_simp
    ring
  · refine ((hasDerivAt_pow (m + 1) u).mul (hasDerivAt_abs hu)).congr_deriv ?_
    rw [pow_succ, mul_assoc (u ^ m), self_mul_sign]
    push_cast
    ring

/-- The function `u ^ m |u|` is not smooth at the origin. -/
theorem not_contDiffAt_pow_mul_abs (m : ℕ) : ¬ ContDiffAt ℝ ∞ (fun u : ℝ => u ^ m * |u|) 0 := by
  induction m with
  | zero =>
    exact fun h => not_differentiableAt_abs_zero (by simpa using h.differentiableAt (by simp))
  | succ m ih =>
    intro h
    have h1 : ContDiffAt ℝ ∞ (fun u => fderiv ℝ (fun u : ℝ => u ^ (m + 1) * |u|) u 1) 0 :=
      (h.fderiv_right (by simp)).clm_apply contDiffAt_const
    refine ih ((contDiffAt_const (c := ((m : ℝ) + 2)⁻¹)).mul h1 |>.congr_of_eventuallyEq
      (.of_forall fun u => ?_))
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    simp only [fderiv_apply_one_eq_deriv, (hasDerivAt_pow_succ_mul_abs m u).deriv]
    field_simp

/-- The strands of a braid are smooth to every order: a strand whose derivative of order `m + 1`
jumps at the height `1/2` represents no braid. -/
theorem not_isGeometricBraidOf_one_pow_mul_abs (m : ℕ) :
    ¬ IsGeometricBraidOf (1 : BraidGroup 1) {p : EuclideanSpace ℝ (Fin 3) | ∃ s : ℝ, 0 ≤ s ∧
      s ≤ 1 ∧ p = !₂[s * (1 - s) * (2 * s - 1) ^ m * |2 * s - 1| / 4, 0, 1 - s]} := by
  rintro ⟨w, Γ, -, hc, -, -, -, -, hβ⟩
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (Γ 1 0 s).re = s * (1 - s) * (2 * s - 1) ^ m * |2 * s - 1| / 4 := by
    intro s hs
    obtain ⟨k, t, -, -, hp⟩ := (Set.ext_iff.1 hβ _).1 ⟨s, hs.1, hs.2, rfl⟩
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hp
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hp
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at e0 e2
    obtain rfl : s = t := by linarith
    rw [Subsingleton.elim 0 k, e0]
  have hd : ContDiff ℝ ∞ fun u : ℝ => (Γ 1 0 ((u + 1) / 2)).re :=
    Complex.reCLM.contDiff.comp ((hc 0).comp (contDiff_const.prodMk (by fun_prop)))
  refine not_contDiffAt_pow_mul_abs m ?_
  have hq : ContDiffAt ℝ ∞ (fun u : ℝ => 16 * (Γ 1 0 ((u + 1) / 2)).re / (1 - u ^ 2)) 0 :=
    (contDiffAt_const.mul hd.contDiffAt).div (by fun_prop) (by norm_num)
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with u hu
  rw [hg _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  have h : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  rw [show 2 * ((u + 1) / 2) - 1 = u by ring]
  field_simp
  ring

end RepresentativeSanity

end Braid
