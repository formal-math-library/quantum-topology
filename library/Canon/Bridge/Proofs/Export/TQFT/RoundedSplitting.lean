/-
The splitting of the three-sphere by the rounded handlebody.
-/
import Canon.Bridge.Proofs.Waldhausen.OpenSides
import Canon.Bridge.Proofs.Waldhausen.RegularNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.CircleMaps
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Group
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.RoundedRegion

/-!
# The splitting of the sphere by the rounded handlebody

The rounded handlebody is a regular neighbourhood of the plane disc with `g` holes where its
profile is largest.  On the sphere the holes and the outside of that disc are caps of the
equator, so the complement of the disc maps to the plane with `g` punctures with a left inverse
up to homotopy, and the rounded handlebody is a side of a free splitting.

## Main results

* `Export.exists_isFreeSplitting_rounded`: the free splitting of genus `g`.
-/

noncomputable section

open Set Metric Topology Canon Canon.HandlebodyProfile WaldhausenSphere
open scoped Manifold ContDiff RealInnerProductSpace

namespace Export.RoundedSplitting

variable {g : ℕ}

/-- The amount by which the rounded handlebody falls short of its largest height. -/
def depth (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ := edge - HandlebodyProfile.rounded g q

/-- The depth is nonnegative. -/
theorem depth_nonneg (q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ depth g q := by
  have := profile_le_edge g q
  simp only [depth, HandlebodyProfile.rounded]
  nlinarith [sq_nonneg (q 2)]

/-- The depth vanishes on the plane disc with holes of profile `edge`. -/
theorem depth_eq_zero_iff {q : EuclideanSpace ℝ (Fin 3)} :
    depth g q = 0 ↔ q 2 = 0 ∧ ∀ k, 1 / 2 ≤ factor g k q := by
  constructor
  · intro h
    have hle := profile_le_edge g q
    simp only [depth, HandlebodyProfile.rounded] at h
    have h2 : q 2 = 0 := by nlinarith [sq_nonneg (q 2)]
    refine ⟨h2, fun k => le_of_not_gt fun hk => ?_⟩
    rw [h2, profile_eq_of_factor_lt hk] at h
    linarith [bump_pos (show 0 < 1 - 2 * factor g k q by linarith)]
  · rintro ⟨h2, h⟩
    simp [depth, HandlebodyProfile.rounded, h2, profile_eq_edge h]

/-- The depth is regular on the rounded handlebody off the disc. -/
theorem fderiv_depth_ne_zero {q : EuclideanSpace ℝ (Fin 3)} (hle : depth g q ≤ edge)
    (hpos : 0 < depth g q) : fderiv ℝ (depth g) q ≠ 0 := by
  intro h0
  have hdiff : ContDiff ℝ ∞ (depth g) := contDiff_const.sub (contDiff_rounded g)
  have hd : ∀ w : EuclideanSpace ℝ (Fin 3), deriv (fun t : ℝ => depth g (q + t • w)) 0 = 0 :=
    fun w => by
    have e : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have := (((hdiff.differentiable (by simp)) (q + (0 : ℝ) • w)).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) e
    simp only [zero_smul, add_zero, h0, zero_apply] at this
    exact this.deriv
  by_cases h2 : q 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, factor g k q < 1 / 2 := by
      by_contra! h
      exact hpos.ne' (depth_eq_zero_iff.2 ⟨h2, h⟩)
    have hp : 0 ≤ profile g q := by
      simp only [depth, HandlebodyProfile.rounded, h2] at hle
      linarith
    have hk0 := factor_nonneg hp k
    let w : EuclideanSpace ℝ (Fin 3) :=
      match k with
      | none => !₂[q 0, q 1, 0]
      | some i => !₂[q 0 - 3 * ((i : ℕ) + 1), q 1, 0]
    obtain ⟨c, hc, hfk⟩ : ∃ c ≠ 0, HasDerivAt (fun t : ℝ => factor g k (q + t • w)) c 0 := by
      cases k with
      | none =>
        refine ⟨-(2 * (q 0 ^ 2 + q 1 ^ 2)), ?_, ?_⟩
        · simp only [factor] at hk
          have : (4 : ℝ) ≤ (3 * (g : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) g]
          linarith
        · have e : HasDerivAt (fun t : ℝ => (3 * (g : ℝ) + 2) ^ 2 -
              ((1 + t) ^ 2 * (q 0 ^ 2 + q 1 ^ 2))) (-(2 * (q 0 ^ 2 + q 1 ^ 2))) 0 := by
            simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow 2).mul_const
              (q 0 ^ 2 + q 1 ^ 2)).const_sub ((3 * (g : ℝ) + 2) ^ 2)
          convert e using 1
          funext t
          simp [factor, w]
          ring
      | some i =>
        refine ⟨2 * ((q 0 - 3 * ((i : ℕ) + 1)) ^ 2 + q 1 ^ 2), ?_, ?_⟩
        · simp only [factor] at hk0
          linarith
        · have e : HasDerivAt (fun t : ℝ =>
              (1 + t) ^ 2 * ((q 0 - 3 * ((i : ℕ) + 1)) ^ 2 + q 1 ^ 2) - 1)
              (2 * ((q 0 - 3 * ((i : ℕ) + 1)) ^ 2 + q 1 ^ 2)) 0 := by
            simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow 2).mul_const
              ((q 0 - 3 * ((i : ℕ) + 1)) ^ 2 + q 1 ^ 2)).sub_const 1
          convert e using 1
          funext t
          simp [factor, w]
          ring
    have hcur : HasDerivAt (fun t : ℝ => depth g (q + t • w))
        (deriv bump (1 - 2 * factor g k q) * -(2 * c)) 0 := by
      have hw : w 2 = 0 := by cases k <;> simp [w]
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, factor g k (q + t • w) < 1 / 2 :=
        ((contDiff_factor g k).continuous.comp (by fun_prop)).continuousAt.eventually_lt
          continuousAt_const (by simpa using hk)
      have hb : HasDerivAt (fun t : ℝ => bump (1 - 2 * factor g k (q + t • w)))
          (deriv bump (1 - 2 * factor g k q) * -(2 * c)) 0 := by
        refine HasDerivAt.comp (h₂ := bump) (0 : ℝ) ?_ ((hfk.const_mul 2).const_sub 1)
        simpa using ((contDiff_bump.differentiable (by simp))
          (1 - 2 * factor g k q)).hasDerivAt
      refine hb.congr_of_eventuallyEq ?_
      filter_upwards [hnear] with t ht
      simp [depth, HandlebodyProfile.rounded, profile_eq_of_factor_lt ht, h2, hw]
    rcases mul_eq_zero.1 (hcur.deriv.symm.trans (hd w)) with h | h
    · exact (deriv_bump_pos (show 0 < 1 - 2 * factor g k q by linarith)).ne' h
    · exact hc (by linarith)
  · have e : (fun t : ℝ => depth g (q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
        fun t => edge - profile g q + (q 2 + t) ^ 2 := by
      funext t
      simp [depth, HandlebodyProfile.rounded, profile_congr (g := g)
        (q := q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (q' := q) (by simp) (by simp)]
      ring
    have := hd (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have hder : HasDerivAt (fun t : ℝ => edge - profile g q + (q 2 + t) ^ 2) (2 * q 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (q 2)).pow 2).const_add (edge - profile g q)
    rw [e, hder.deriv] at this
    exact h2 (by linarith)

/-- The centre of the cap of a hole or of the outside, not normalised. -/
def centre (g : ℕ) : Option (Fin g) → EuclideanSpace ℝ (Fin 4)
  | none => !₂[0, 0, 0, (3 * (g : ℝ) + 2) ^ 2 - 1 / 2 + 1]
  | some i => !₂[2 * (3 * ((i : ℕ) + 1)), 0, 0, (3 * ((i : ℕ) + 1)) ^ 2 - 3 / 2 - 1]

/-- The height of the plane that cuts off the cap. -/
def cut (g : ℕ) : Option (Fin g) → ℝ
  | none => (3 * (g : ℝ) + 2) ^ 2 - 1 / 2 - 1
  | some i => (3 * ((i : ℕ) + 1)) ^ 2 - 3 / 2 + 1

/-- The centre of a cap lies beyond its plane. -/
theorem cut_pos_and_lt_norm (k : Option (Fin g)) : 0 < cut g k ∧ cut g k < ‖centre g k‖ := by
  have h0 : 0 < cut g k := by
    cases k with
    | none => simp only [cut]; nlinarith [Nat.cast_nonneg (α := ℝ) g]
    | some i => simp only [cut]; nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  refine ⟨h0, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  cases k with
  | none =>
    simp [centre, cut, Fin.sum_univ_four]
    nlinarith [Nat.cast_nonneg (α := ℝ) g]
  | some i =>
    simp [centre, cut, Fin.sum_univ_four]
    nlinarith

/-- A point of the plane lies in a cap when the factor is less than one half. -/
theorem cap_stereoInv_iff {q : EuclideanSpace ℝ (Fin 3)} (h2 : q 2 = 0) (k : Option (Fin g)) :
    cut g k < ⟪centre g k, (Knot.stereoInv q).1⟫ ↔ factor g k q < 1 / 2 := by
  have hn : (0 : ℝ) < ‖q‖ ^ 2 + 1 := by positivity
  have hq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, h2]
  rw [Knot.stereoInv_coe, inner_smul_right, inv_mul_eq_div, lt_div_iff₀ hn, PiLp.inner_apply,
    hq]
  cases k with
  | none =>
    simp [centre, cut, factor, Knot.stereoVec, Fin.sum_univ_four, hq]
    constructor <;> intro h <;> nlinarith
  | some i =>
    simp [centre, cut, factor, Knot.stereoVec, Fin.sum_univ_four, hq]
    constructor <;> intro h <;> nlinarith

/-- The pole lies in the outer cap alone. -/
theorem cap_pole_iff (k : Option (Fin g)) :
    cut g k < ⟪centre g k, PlanarWedge.pole.1⟫ ↔ k = none := by
  cases k with
  | none =>
    simp [centre, cut, PlanarWedge.pole, PiLp.inner_apply]
    linarith
  | some i =>
    simp [centre, cut, PlanarWedge.pole, PiLp.inner_apply]
    linarith

/-- The complement in the sphere of the disc with holes. -/
def outside (g : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (Knot.stereoInv '' {q | depth g q = 0})ᶜ

/-- A point of the sphere is off the disc when it is off the equator or in a cap. -/
theorem mem_outside_iff {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    y ∈ outside g ↔ y.1 2 = 0 → ∃ k, cut g k < ⟪centre g k, y.1⟫ := by
  by_cases hy : y = PlanarWedge.pole
  · subst hy
    refine iff_of_true ?_ fun _ => ⟨none, (cap_pole_iff none).2 rfl⟩
    rintro ⟨q, -, hq⟩
    exact (PlanarWedge.range_stereoInv_eq ▸ mem_range_self q :
      Knot.stereoInv q ∈ ({PlanarWedge.pole}ᶜ : Set _)) hq
  · obtain ⟨q, rfl⟩ : y ∈ range Knot.stereoInv := by
      rw [PlanarWedge.range_stereoInv_eq]; exact hy
    have h2 : (Knot.stereoInv q).1 2 = 0 ↔ q 2 = 0 := by
      have : (‖q‖ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      simp [Knot.stereoInv_coe, Knot.stereoVec, this]
    simp only [outside, mem_compl_iff, Knot.stereoInv_injective.mem_set_image, mem_ofPred_eq,
      depth_eq_zero_iff, h2, not_and, not_forall, not_le]
    exact forall_congr' fun h => exists_congr fun k => (cap_stereoInv_iff h k).symm

/-- The caps of the equator are disjoint. -/
theorem cap_unique {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h2 : y.1 2 = 0)
    {k l : Option (Fin g)} (hk : cut g k < ⟪centre g k, y.1⟫)
    (hl : cut g l < ⟪centre g l, y.1⟫) : k = l := by
  by_cases hy : y = PlanarWedge.pole
  · subst hy
    rw [(cap_pole_iff k).1 hk, (cap_pole_iff l).1 hl]
  · obtain ⟨q, rfl⟩ : y ∈ range Knot.stereoInv := by
      rw [PlanarWedge.range_stereoInv_eq]; exact hy
    have hq : q 2 = 0 := by
      have : (‖q‖ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      simpa [Knot.stereoInv_coe, Knot.stereoVec, this] using h2
    by_contra hne
    exact ((cap_stereoInv_iff hq l).1 hl).not_ge
      (half_le_factor ((cap_stereoInv_iff hq k).1 hk) hne)

/-- The point of the axis that stands for a cap. -/
def mark (g : ℕ) : Option (Fin g) → ℝ
  | none => -(1 / 2)
  | some i => (i : ℕ) + 1 / 2

/-- The weight of a cap along the axis, supported on the interval of its mark. -/
def weight (g : ℕ) : Option (Fin g) → ℝ → ℝ
  | none => fun u => if g = 0 then 1 else max 0 (-u)
  | some i => fun u => max 0 (min (u - (i : ℕ))
      (if (i : ℕ) + 1 = g then 1 else (i : ℕ) + 1 - u))

/-- The weights are continuous and nonnegative. -/
theorem weight_basic (k : Option (Fin g)) : Continuous (weight g k) ∧ ∀ u, 0 ≤ weight g k u := by
  cases k with
  | none =>
    by_cases hg : g = 0
    · simp only [weight, if_pos hg]
      exact ⟨continuous_const, fun _ => zero_le_one⟩
    · simp only [weight, if_neg hg]
      exact ⟨by fun_prop, fun _ => le_max_left _ _⟩
  | some i =>
    refine ⟨?_, fun _ => le_max_left _ _⟩
    by_cases hi : (i : ℕ) + 1 = g
    · simp only [weight, if_pos hi]; fun_prop
    · simp only [weight, if_neg hi]; fun_prop

/-- The weight of a cap is positive at its mark. -/
theorem weight_mark (k : Option (Fin g)) : 0 < weight g k (mark g k) := by
  cases k with
  | none => simp only [weight, mark]; split_ifs <;> norm_num
  | some i => simp only [weight, mark]; split_ifs <;> norm_num

/-- At most one weight is positive. -/
theorem weight_unique {u : ℝ} {k l : Option (Fin g)} (hk : 0 < weight g k u)
    (hl : 0 < weight g l u) : k = l := by
  have key : ∀ (i : Fin g) (v : ℝ), 0 < weight g (some i) v →
      ((i : ℕ) : ℝ) < v ∧ ((i : ℕ) + 1 ≠ g → v < (i : ℕ) + 1) := fun i v h => by
    simp only [weight] at h
    rw [lt_max_iff, or_iff_right (lt_irrefl _), lt_min_iff] at h
    exact ⟨by linarith [h.1], fun hi => by rw [if_neg hi] at h; linarith [h.2]⟩
  have hout : ∀ (i : Fin g), 0 < weight g none u → 0 < weight g (some i) u → False :=
    fun i h h' => by
    have hg : g ≠ 0 := fun e => Nat.not_lt_zero _ (lt_of_lt_of_eq i.2 e)
    simp only [weight, if_neg hg] at h
    rw [lt_max_iff, or_iff_right (lt_irrefl _)] at h
    linarith [(key i u h').1, Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  cases k with
  | none => cases l with
    | none => rfl
    | some j => exact (hout j hk hl).elim
  | some i => cases l with
    | none => exact (hout i hl hk).elim
    | some j =>
      obtain ⟨hi, hi'⟩ := key i u hk
      obtain ⟨hj, hj'⟩ := key j u hl
      rcases lt_trichotomy (i : ℕ) j with h | h | h
      · have hu := hi' (by omega)
        have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        linarith
      · exact congrArg some (Fin.ext h)
      · have hu := hj' (by omega)
        have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        linarith

/-- Off the punctures some weight is positive. -/
theorem exists_weight_pos {u : ℝ} (hu : ∀ i : Fin g, u ≠ ((i : ℕ) : ℝ)) :
    ∃ k, 0 < weight g k u := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · exact ⟨none, by simp [weight, hg]⟩
  rcases lt_or_ge u 0 with h | h
  · exact ⟨none, by simp [weight, hg.ne', h]⟩
  set m := min (Nat.floor u) (g - 1)
  refine ⟨some ⟨m, by omega⟩, ?_⟩
  have h1 : (m : ℝ) ≤ u :=
    le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le h)
  have h2 : (m : ℝ) < u := lt_of_le_of_ne h1 fun e => hu ⟨m, by omega⟩ e.symm
  simp only [weight]
  refine lt_max_of_lt_right (lt_min (sub_pos.2 h2) ?_)
  split_ifs with hm
  · exact one_pos
  · have hfl : m = Nat.floor u := by omega
    rw [sub_pos, hfl]
    exact Nat.lt_floor_add_one u

/-- The vector over a point of the punctured plane. -/
def vec (g : ℕ) (u t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ∑ k, weight g k u • centre g k + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)

/-- The third coordinate of the vector. -/
theorem vec_two (u t : ℝ) : vec g u t 2 = t := by
  simp only [vec, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_zero fun k _ => by cases k <;> simp [centre]]
  simp

/-- On the axis the vector is a multiple of the centre of a cap. -/
theorem vec_zero {u : ℝ} {k : Option (Fin g)} (hk : 0 < weight g k u) :
    vec g u 0 = weight g k u • centre g k := by
  rw [vec, zero_smul, add_zero, Finset.sum_eq_single k (fun l _ hl => ?_) (by simp)]
  rcases ((weight_basic l).2 u).lt_or_eq with h | h
  · exact absurd (weight_unique h hk) hl
  · rw [← h, zero_smul]

/-- A convex combination of a point of a cap and its centre stays in the cap. -/
theorem cap_combination {k : Option (Fin g)} {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1)
    (hk : cut g k < ⟪centre g k, y⟫) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    cut g k * ‖a • y + b • centre g k‖ < ⟪centre g k, a • y + b • centre g k⟫ := by
  obtain ⟨hc, hcn⟩ := cut_pos_and_lt_norm k
  have hn : ‖a • y + b • centre g k‖ ≤ a + b * ‖centre g k‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, hy, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_one]
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn hc.le) ?_
  rcases ha.lt_or_eq with h | h
  · have h1 : a * cut g k < a * ⟪centre g k, y⟫ := mul_lt_mul_of_pos_left hk h
    have h2 : b * ‖centre g k‖ * cut g k ≤ b * ‖centre g k‖ * ‖centre g k‖ :=
      mul_le_mul_of_nonneg_left hcn.le (by positivity)
    nlinarith
  · subst h
    have hb' : 0 < b := by linarith
    have : b * ‖centre g k‖ * cut g k < b * ‖centre g k‖ * ‖centre g k‖ :=
      mul_lt_mul_of_pos_left hcn (mul_pos hb' (hc.trans hcn))
    nlinarith

/-- A vector off the equator plane or in the cone of a cap gives a point off the disc. -/
theorem normalise_mem_outside {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v 2 ≠ 0 ∨ ∃ k, cut g k * ‖v‖ < ⟪centre g k, v⟫) :
    ∃ hne : v ≠ 0, (⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hne)⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ outside g := by
  have hne : v ≠ 0 := by
    rintro rfl
    rcases hv with h | ⟨k, h⟩
    · simp at h
    · simp at h
  refine ⟨hne, mem_outside_iff.2 fun h2 => ?_⟩
  have hv2 : v 2 = 0 := by simpa [hne] using h2
  obtain ⟨k, hk⟩ := hv.resolve_left (not_not.2 hv2)
  refine ⟨k, ?_⟩
  rw [inner_smul_right, inv_mul_eq_div, lt_div_iff₀ (norm_pos_iff.2 hne)]
  exact hk

/-- The coordinate along the axis of a point off the disc. -/
def axial (g : ℕ) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (∑ k, mark g k * max 0 (⟪centre g k, y⟫ - cut g k)) /
    (∑ k, max 0 (⟪centre g k, y⟫ - cut g k) + y 2 ^ 2)

/-- The denominator of the coordinate is positive off the disc. -/
theorem axial_den_pos (y : outside g) :
    0 < ∑ k, max 0 (⟪centre g k, y.1.1⟫ - cut g k) + y.1.1 2 ^ 2 := by
  have hs : 0 ≤ ∑ k, max 0 (⟪centre g k, y.1.1⟫ - cut g k) :=
    Finset.sum_nonneg fun k _ => le_max_left _ _
  by_cases h2 : y.1.1 2 = 0
  · obtain ⟨k, hk⟩ := mem_outside_iff.1 y.2 h2
    exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun l _ => le_max_left _ _)
      ⟨k, Finset.mem_univ _, lt_max_of_lt_right (sub_pos.2 hk)⟩) (sq_nonneg _)
  · positivity

/-- In a cap of the equator the coordinate is the mark. -/
theorem axial_eq {y : outside g} (h2 : y.1.1 2 = 0) {k : Option (Fin g)}
    (hk : cut g k < ⟪centre g k, y.1.1⟫) : axial g y.1.1 = mark g k := by
  have hz : ∀ l, l ≠ k → max 0 (⟪centre g l, y.1.1⟫ - cut g l) = 0 := fun l hl =>
    max_eq_left (sub_nonpos.2 (le_of_not_gt fun h => hl (cap_unique h2 h hk)))
  rw [axial, h2, Finset.sum_eq_single k (fun l _ hl => by rw [hz l hl, mul_zero]) (by simp),
    Finset.sum_eq_single k (fun l _ hl => hz l hl) (by simp),
    max_eq_right (sub_pos.2 hk).le]
  field_simp [(sub_pos.2 hk).ne']
  simp

/-- The complement of the disc has a map to the punctured plane with a left inverse up to
homotopy. -/
theorem exists_homotopic_id (g : ℕ) :
    ∃ (f : C(outside g, AxisPunctures.complement g)) (G : C(AxisPunctures.complement g, outside g)),
      (G.comp f).Homotopic (ContinuousMap.id _) := by
  classical
  have hmark : ∀ (k : Option (Fin g)) (i : Fin g), mark g k ≠ ((i : ℕ) : ℝ) := fun k i h => by
    cases k with
    | none => simp only [mark] at h; linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    | some j =>
      simp only [mark] at h
      have h2 : ((2 * (j : ℕ) + 1 : ℕ) : ℝ) = ((2 * (i : ℕ) : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_injective h2
      omega
  have hF : ∀ y : outside g, (⟨axial g y.1.1, y.1.1 2⟩ : ℂ) ∈ AxisPunctures.complement g :=
    fun y i h => by
    have h2 : y.1.1 2 = 0 := by simpa using congrArg Complex.im h
    obtain ⟨k, hk⟩ := mem_outside_iff.1 y.2 h2
    exact hmark k i ((axial_eq h2 hk).symm.trans (by simpa using congrArg Complex.re h))
  have haxial : Continuous fun y : outside g => axial g y.1.1 := by
    unfold axial
    exact Continuous.div (by fun_prop) (by fun_prop) fun y => (axial_den_pos y).ne'
  let f : C(outside g, AxisPunctures.complement g) :=
    ⟨fun y => ⟨⟨axial g y.1.1, y.1.1 2⟩, hF y⟩, Continuous.subtype_mk
      (Complex.equivRealProdCLM.symm.continuous.comp (haxial.prodMk (by fun_prop))) _⟩
  have hG : ∀ z : AxisPunctures.complement g, vec g z.1.re z.1.im 2 ≠ 0 ∨
      ∃ k, cut g k * ‖vec g z.1.re z.1.im‖ < ⟪centre g k, vec g z.1.re z.1.im⟫ := fun z => by
    by_cases ht : z.1.im = 0
    · obtain ⟨k, hk⟩ := exists_weight_pos (u := z.1.re) fun i h => z.2 i (Complex.ext h ht)
      refine .inr ⟨k, ?_⟩
      rw [ht, vec_zero hk, norm_smul, Real.norm_of_nonneg hk.le, inner_smul_right,
        real_inner_self_eq_norm_sq]
      obtain ⟨hc, hcn⟩ := cut_pos_and_lt_norm k
      have := mul_lt_mul_of_pos_left hcn (mul_pos hk (hc.trans hcn))
      nlinarith
    · exact .inl (by rwa [vec_two])
  have hvec : Continuous fun z : AxisPunctures.complement g => vec g z.1.re z.1.im := by
    unfold vec
    exact (continuous_finsetSum _ fun k _ => ((weight_basic k).1.comp (by fun_prop)).smul
      continuous_const).add ((by fun_prop : Continuous fun z : AxisPunctures.complement g =>
        z.1.im).smul continuous_const)
  let G : C(AxisPunctures.complement g, outside g) :=
    ⟨fun z => ⟨_, (normalise_mem_outside (hG z)).2⟩, Continuous.subtype_mk (Continuous.subtype_mk
      ((hvec.norm.inv₀ fun z => norm_ne_zero_iff.2 (normalise_mem_outside (hG z)).1).smul hvec)
      _) _⟩
  refine ⟨f, G, ?_⟩
  let V : unitInterval × outside g → EuclideanSpace ℝ (Fin 4) := fun p =>
    (1 - (p.1 : ℝ)) • vec g (axial g p.2.1.1) (p.2.1.1 2) + (p.1 : ℝ) • p.2.1.1
  have hV : ∀ p, V p 2 ≠ 0 ∨ ∃ k, cut g k * ‖V p‖ < ⟪centre g k, V p⟫ := fun ⟨s, y⟩ => by
    by_cases h2 : y.1.1 2 = 0
    · obtain ⟨k, hk⟩ := mem_outside_iff.1 y.2 h2
      refine .inr ⟨k, ?_⟩
      simp only [V, h2]
      rw [axial_eq h2 hk, vec_zero (weight_mark k), smul_smul, add_comm]
      refine cap_combination (mem_sphere_zero_iff_norm.1 y.1.2) hk s.2.1
        (mul_nonneg (sub_nonneg.2 s.2.2) (weight_mark k).le) ?_
      rcases s.2.1.lt_or_eq with h | h
      · nlinarith [weight_mark k, s.2.2]
      · rw [← h]; simpa using weight_mark k
    · refine .inl ?_
      simp only [V, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec_two]
      rw [← add_mul]
      simpa using h2
  have hVc : Continuous V := by
    have h1 : Continuous fun p : unitInterval × outside g => (p.1 : ℝ) := by fun_prop
    have h2 : Continuous fun p : unitInterval × outside g => p.2.1.1 := by fun_prop
    refine ((continuous_const.sub h1).smul ?_).add (h1.smul h2)
    unfold vec
    exact (continuous_finsetSum _ fun k _ => ((weight_basic k).1.comp
      (haxial.comp continuous_snd)).smul continuous_const).add
        ((by fun_prop : Continuous fun p : unitInterval × outside g => p.2.1.1 2).smul
          continuous_const)
  refine ⟨⟨⟨fun p => ⟨_, (normalise_mem_outside (hV p)).2⟩, Continuous.subtype_mk
    (Continuous.subtype_mk ((hVc.norm.inv₀ fun p =>
      norm_ne_zero_iff.2 (normalise_mem_outside (hV p)).1).smul hVc) _) _⟩, ?_, ?_⟩⟩
  · intro y
    refine Subtype.ext (Subtype.ext ?_)
    show ‖V (0, y)‖⁻¹ • V (0, y) = _
    have : V (0, y) = vec g (axial g y.1.1) (y.1.1 2) := by simp [V]
    rw [this]
    rfl
  · intro y
    refine Subtype.ext (Subtype.ext ?_)
    show ‖V (1, y)‖⁻¹ • V (1, y) = y.1.1
    have : V (1, y) = y.1.1 := by simp [V]
    rw [this, mem_sphere_zero_iff_norm.1 y.1.2, inv_one, one_smul]

/-- The rounded handlebody is a side of a free splitting of genus `g` of the three-sphere. -/
theorem exists_isFreeSplitting_rounded (g : ℕ) :
    ∃ k : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ, WaldhausenSphere.IsFreeSplitting k ∧
      WaldhausenSphere.HasGenus k g ∧ {y | 0 ≤ k y} = Knot.stereoInv '' roundedRegion g ∧
      {y | k y ≤ 0} = closure (Knot.stereoInv '' roundedRegion g)ᶜ := by
  have hρ : ContDiff ℝ ∞ (depth g) := contDiff_const.sub (contDiff_rounded g)
  have hset : {q | depth g q ≤ edge} = roundedRegion g := by
    ext q
    simp [depth, HandlebodyProfile.roundedRegion]
  have hN : IsCompact {q | depth g q ≤ edge} := hset ▸ isCompact_roundedRegion g
  obtain ⟨h, hh, hregh, hneg, hpos, -, -, -⟩ := RegularSublevel.exists_sideFunction hρ hN
    (fun _ => fderiv_depth_ne_zero) edge_pos
  -- the outer side
  obtain ⟨eW⟩ := RegularSublevel.nonempty_homotopyEquiv_outer hρ depth_nonneg hN
    (fun _ => fderiv_depth_ne_zero) edge_pos
  obtain ⟨f, G, hfG⟩ := exists_homotopic_id g
  let e : ContinuousMap.HomotopyEquiv {y | 0 ≤ h y} (outside g) :=
    (Homeomorph.setCongr hpos).toHomotopyEquiv.trans eW
  have := pathConnectedSpace_complement g
  have : PathConnectedSpace (outside g) := pathConnectedSpace_of_homotopic_id hfG
  have hpc₂ : PathConnectedSpace {y | 0 ≤ h y} := pathConnectedSpace_of_homotopic_id e.left_inv
  have hfree₂ : ∀ y : {y | 0 ≤ h y}, IsFreeGroup (FundamentalGroup {y | 0 ≤ h y} y) :=
    fun y => by
    have := FundamentalGroup.isFreeGroup_of_homotopic_id hfG (fun z => by
      obtain ⟨a⟩ := nonempty_mulEquiv_freeGroup_complement g z
      exact IsFreeGroup.ofMulEquiv a) (e y)
    exact IsFreeGroup.ofMulEquiv (FundamentalGroup.mulEquivOfHomotopyEquiv e y).symm
  -- the inner side
  obtain ⟨b⟩ := nonempty_homeomorph_standardHandlebody g
  have hb : Canon.IsHandlebody g {y | h y ≤ 0} :=
    ⟨((Homeomorph.setCongr (hneg.trans (congrArg _ hset))).trans
      (Knot.isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage _).symm).trans b⟩
  have hpc₁ : PathConnectedSpace {y | h y ≤ 0} := hb.pathConnectedSpace
  have hnn : IsPathConnected {y | 0 ≤ h y} := isPathConnected_iff_pathConnectedSpace.2 hpc₂
  have hnp : IsPathConnected {y | h y ≤ 0} := isPathConnected_iff_pathConnectedSpace.2 hpc₁
  have hrk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Canon.simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have hzc : IsConnected {y | h y = 0} := by
    have hinter : {y | h y = 0} = {y | 0 ≤ h y} ∩ {y | h y ≤ 0} := by
      ext y; simp [le_antisymm_iff, and_comm]
    obtain ⟨a, ha⟩ := hnn.nonempty
    obtain ⟨c, hc⟩ := hnp.nonempty
    refine ⟨?_, hinter ▸ Canon.isPreconnected_inter_of_isClosed_of_union_eq_univ
      (isClosed_le continuous_const hh.continuous) (isClosed_le hh.continuous continuous_const)
      hnn.isConnected.isPreconnected hnp.isConnected.isPreconnected
      (eq_univ_of_forall fun y => le_total 0 (h y))⟩
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere hrk (0 : EuclideanSpace ℝ (Fin 4)) 1)
    exact (isPreconnected_univ.intermediate_value (mem_univ c) (mem_univ a)
      hh.continuous.continuousOn ⟨hc, ha⟩).imp fun y hy => hy.2
  have hfree₁ : ∀ y : {y | h y ≤ 0}, IsFreeGroup (FundamentalGroup {y | h y ≤ 0} y) :=
    fun y => by
    obtain ⟨a⟩ := hb.nonempty_mulEquiv_freeGroup y
    exact IsFreeGroup.ofMulEquiv a
  have hsplit : WaldhausenSphere.IsFreeSplitting h :=
    ⟨hh, hregh, hzc, hnn, hnp, hfree₂, hfree₁⟩
  have hpos' : {y | 0 ≤ -h y} = {y | h y ≤ 0} := by ext y; simp
  refine ⟨fun y => -h y, hsplit.neg, ?_, hpos'.trans (hneg.trans (congrArg _ hset)), ?_⟩
  · have hb' : Canon.IsHandlebody g {y | 0 ≤ -h y} := hpos'.symm ▸ hb
    obtain ⟨a, ha⟩ := hsplit.neg.isPathConnected_nonneg.nonempty
    obtain ⟨c⟩ := hb'.nonempty_mulEquiv_freeGroup ⟨a, ha⟩
    exact WaldhausenSphere.hasGenus_of_mulEquiv_freeGroup hsplit.neg ⟨a, ha⟩ c
  · rw [show {y | -h y ≤ 0} = {y | 0 ≤ h y} by ext y; simp, hpos, hset]

end Export.RoundedSplitting

end
