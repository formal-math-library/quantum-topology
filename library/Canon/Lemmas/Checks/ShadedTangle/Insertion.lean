import Canon.Lemmas.Checks.ShadedTangle.LeftCount
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Similar

/-!
# Small drawings in place of the vertices of a drawing

Every vertex of a drawing `S` is replaced by a copy of a drawing `K j`, made smaller by a factor
`l`.

* `IsSmall`: `l` is small enough for this, and `eventually_isSmall` says that all small `l` are;
* `insertion`: the resulting set;
* `mem_insertion_iff_mem_spread`, `mem_insertion_iff_mem`: what it is near the vertices and
  elsewhere;
* `leftCount_insertion`: the strings on the left of a point of a copy.
-/

open Set Filter Topology ShadedPlanar FurtherNotions FurtherNotions.PlanarIsotopy

noncomputable section

namespace Checks.ShadedTangle

variable {J : Type} {I : J → Type} {Y : J → Colour} {X : ∀ j, I j → Colour} {v : J → ℂ}
  {u : ∀ j, I j → ℂ} {s t r l : ℝ} {A B : Set ℝ} {w : List (Slice J)} {z : ∀ j, List (Slice (I j))}
  {S : Set ℂ} {K : J → Set ℂ} {e : List ℂ} {a b : ℂ} {p n : ℕ} {j : J}

/-- The length `l` is small against the discs and the differences of heights in a drawing. -/
structure IsSmall (Y : J → Colour) (v : J → ℂ) (s t r : ℝ) (w : List (Slice J)) (S : Set ℂ)
    (e : List ℂ) (l : ℝ) : Prop where
  pos : 0 < l
  mem_iff : ∀ j ∈ discs w, ∀ a, ‖a - v j‖ < 4 * l → (a ∈ S ↔ a - v j ∈ cone (2 * (Y j).2))
  height : ∀ j ∈ discs w, ∀ b ∈ e, b ≠ v j → 6 * l < |b.im - (v j).im|
  leftCount : ∀ j ∈ discs w, ∀ a, ‖a - v j‖ < 4 * l → |a.im - (v j).im| < (v j).re - a.re →
    PlanarIsotopy.leftCount S a = PlanarIsotopy.leftCount S (v j)
  inside : ∀ j ∈ discs w, |(v j).re| + 4 * l < r ∧ s + 4 * l < (v j).im ∧ (v j).im + 4 * l < t

/-- A name `j` is among the discs of a list exactly when one of its slices is the disc `j`, at some
position. -/
theorem mem_discs : j ∈ discs w ↔ ∃ p, Slice.disc p j ∈ w := by
  rw [discs, List.mem_filterMap]
  constructor
  · rintro ⟨g, hg, h⟩
    cases g with
    | min p => cases h
    | max p => cases h
    | disc p i =>
      cases h
      exact ⟨p, hg⟩
  · rintro ⟨p, hp⟩
    exact ⟨_, hp, rfl⟩

/-- What holds near a point holds on the discs of radius `4 l` about it, for all small `l`. -/
theorem eventually_ball {P : ℂ → Prop} (h : ∀ᶠ b in 𝓝 a, P b) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ b, ‖b - a‖ < 4 * l → P b := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < ε / 4 by linarith))] with l hl b hb
  refine h ?_
  rw [dist_eq_norm]
  have : l < ε / 4 := hl
  linarith

/-- All small lengths are small against the discs and the differences of heights in a drawing. -/
theorem eventually_isSmall (h : IsDrawing Y v s t r A w B S)
    (he : e.Pairwise fun a b => a.im < b.im) (hw : List.Forall₂ (IsEvent Y v S) w e)
    (hst : ∀ b ∈ e, s < b.im ∧ b.im < t) : ∀ᶠ l in 𝓝[>] (0 : ℝ), IsSmall Y v s t r w S e l := by
  have hlin {c d : ℝ} (k : ℝ) (hcd : c < d) : ∀ᶠ l in 𝓝[>] (0 : ℝ), c + k * l < d := by
    have h1 : Tendsto (fun l : ℝ => c + k * l) (𝓝 0) (𝓝 (c + k * 0)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [mul_zero, add_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually (gt_mem_nhds hcd))
  have hall : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ j ∈ {j | j ∈ discs w},
      (∀ a, ‖a - v j‖ < 4 * l → (a ∈ S ↔ a - v j ∈ cone (2 * (Y j).2))) ∧
      (∀ b ∈ {b | b ∈ e}, b ≠ v j → 0 + 6 * l < |b.im - (v j).im|) ∧
      (∀ a, ‖a - v j‖ < 4 * l → |a.im - (v j).im| < (v j).re - a.re →
        PlanarIsotopy.leftCount S a = PlanarIsotopy.leftCount S (v j)) ∧
      |(v j).re| + 4 * l < r ∧ s + 4 * l < (v j).im ∧ (v j).im + 4 * l < t := by
    refine (eventually_all_finite (discs w).finite_toSet).2 fun j hj => ?_
    obtain ⟨p, hp⟩ := mem_discs.1 hj
    obtain ⟨h1, h2⟩ := isEvent_disc hw hp
    refine (eventually_ball h2.2.2.2).and (.and ?_ (.and ?_
      ((hlin 4 (h.abs_re_lt _ h2.1)).and ((hlin 4 (hst _ h1).1).and (hlin 4 (hst _ h1).2)))))
    · refine (eventually_all_finite e.finite_toSet).2 fun b hb => ?_
      by_cases hbv : b = v j
      · exact .of_forall fun l h => absurd hbv h
      · refine (hlin 6 (abs_pos.2 (sub_ne_zero.2 fun h3 => hbv ?_))).mono fun l hl _ => hl
        exact eq_of_im_eq he hb h1 h3
    · rw [show PlanarIsotopy.leftCount S (v j) = p from h2.2.1]
      exact eventually_ball (eventually_leftCount_vertex h hp)
  filter_upwards [hall, self_mem_nhdsWithin] with l hl hpos
  exact ⟨hpos, fun j hj => (hl j hj).1, fun j hj b hb hne => by simpa using (hl j hj).2.1 b hb hne,
    fun j hj => (hl j hj).2.2.1, fun j hj => (hl j hj).2.2.2⟩

/-- The rays are invariant under scaling. -/
theorem inv_mul_mem_cone_iff (hl : 0 < l) : (l : ℂ)⁻¹ * a ∈ cone n ↔ a ∈ cone n := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  refine or_congr ?_ (exists_congr fun j => and_congr_right fun _ => ⟨?_, ?_⟩)
  · simp [hl']
  · rintro ⟨c, hc, h⟩
    refine ⟨l * c, by positivity, ?_⟩
    rw [Complex.ofReal_mul, mul_assoc, ← h, mul_inv_cancel_left₀ hl']
  · rintro ⟨c, hc, rfl⟩
    exact ⟨l⁻¹ * c, by positivity, by push_cast; ring⟩

/-- Small copies of the sets `K j` in place of the vertices of the drawing `S`. -/
def insertion (Y : J → Colour) (v : J → ℂ) (w : List (Slice J)) (S : Set ℂ) (K : J → Set ℂ)
    (l : ℝ) : Set ℂ :=
  {a | (∃ j ∈ discs w, ‖a - v j‖ ≤ 2 * l ∧ (l : ℂ)⁻¹ * (a - v j) ∈ spread (2 * (Y j).2) (K j)) ∨
    a ∈ S ∧ ∀ j ∈ discs w, 2 * l ≤ ‖a - v j‖}

section Insertion

variable (hw : List.Forall₂ (IsEvent Y v S) w e) (he : e.Pairwise fun a b => a.im < b.im)
  (hl : IsSmall Y v s t r w S e l)
  (hK : ∀ j, IsDrawing (X j) (u j) (-1 / 2) (1 / 2) (1 / 2) ∅ (z j) (ends (2 * (Y j).2)) (K j))
include hw he hl

/-- The discs of a drawing are far from each other. -/
theorem height_lt {i j : J} (hi : i ∈ discs w) (hj : j ∈ discs w) (hne : i ≠ j) :
    6 * l < |(v i).im - (v j).im| := by
  obtain ⟨p, hp⟩ := mem_discs.1 hi
  obtain ⟨q, hq⟩ := mem_discs.1 hj
  refine hl.height j hj _ (isEvent_disc hw hp).1 fun h => hne ?_
  clear hl hi hj
  induction hw with
  | nil => cases hp
  | cons h1 h2 ih =>
    obtain ⟨h3, h4⟩ := List.pairwise_cons.1 he
    rcases List.mem_cons.1 hp with h5 | h5 <;> rcases List.mem_cons.1 hq with h6 | h6
    · cases h5.trans h6.symm
      rfl
    · have h7 := h3 _ (isEvent_disc h2 h6).1
      subst h5
      rw [← h1.2.2.1, h] at h7
      exact absurd h7 (lt_irrefl _)
    · have h7 := h3 _ (isEvent_disc h2 h5).1
      subst h6
      rw [← h1.2.2.1, h] at h7
      exact absurd h7 (lt_irrefl _)
    · exact ih h4 h5 h6

include hK

omit hw he in
/-- At some distance from a vertex the copy and the drawing agree. -/
theorem mem_spread_iff_mem_drawing (hj : j ∈ discs w) (h2 : 2 * l ≤ ‖a - v j‖)
    (h4 : ‖a - v j‖ < 4 * l) :
    (l : ℂ)⁻¹ * (a - v j) ∈ spread (2 * (Y j).2) (K j) ↔ a ∈ S := by
  rw [mem_spread_iff_mem_cone (hK j), inv_mul_mem_cone_iff hl.pos, hl.mem_iff j hj a h4]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hl.pos.le, ← div_eq_inv_mul,
    le_div_iff₀ hl.pos]
  exact h2

/-- Near a vertex there is the copy. -/
theorem mem_insertion_iff_mem_spread (hj : j ∈ discs w) (ha : ‖a - v j‖ < 4 * l) :
    a ∈ insertion Y v w S K l ↔ (l : ℂ)⁻¹ * (a - v j) ∈ spread (2 * (Y j).2) (K j) := by
  have hne : ∀ i ∈ discs w, i ≠ j → 2 * l < ‖a - v i‖ := fun i hi hij => by
    have h1 := height_lt hw he hl hi hj hij
    have h2 := (Complex.abs_im_le_norm (a - v j)).trans_lt ha
    have h3 := Complex.abs_im_le_norm (a - v i)
    rw [Complex.sub_im] at h2 h3
    have h4 := abs_sub_le (v i).im a.im (v j).im
    rw [abs_sub_comm (v i).im a.im] at h4
    linarith
  constructor
  · rintro (⟨i, hi, h1, h2⟩ | ⟨h1, h2⟩)
    · by_cases hij : i = j
      · exact hij ▸ h2
      · exact absurd h1 (hne i hi hij).not_ge
    · exact (mem_spread_iff_mem_drawing hl hK hj (h2 j hj) ha).2 h1
  · intro h1
    rcases le_total ‖a - v j‖ (2 * l) with h2 | h2
    · exact Or.inl ⟨j, hj, h2, h1⟩
    · refine Or.inr ⟨(mem_spread_iff_mem_drawing hl hK hj h2 ha).1 h1, fun i hi => ?_⟩
      by_cases hij : i = j
      · exact hij ▸ h2
      · exact (hne i hi hij).le

omit hw he in
/-- Far from the vertices there is the drawing. -/
theorem mem_insertion_iff_mem (ha : ∀ j ∈ discs w, 2 * l ≤ ‖a - v j‖) :
    a ∈ insertion Y v w S K l ↔ a ∈ S := by
  refine ⟨?_, fun h => Or.inr ⟨h, ha⟩⟩
  rintro (⟨j, hj, h1, h2⟩ | h)
  · exact (mem_spread_iff_mem_drawing hl hK hj (ha j hj) (by linarith [hl.pos])).1 h2
  · exact h.1

/-- The strings on the left of a point of a copy are those on the left of the vertex and those of
the copy. -/
theorem leftCount_insertion (h : IsDrawing Y v s t r A w B S) (hj : j ∈ discs w) (ha : a ∈ K j)
    (ha' : |a.im| < 1 / 2) : leftCount (insertion Y v w S K l) (v j + l * a) =
      leftCount S (v j) + leftCount (K j) a := by
  have hl0 := hl.pos
  have hre : |a.re| < 1 / 2 := (hK j).abs_re_lt a ha
  rw [abs_lt] at ha' hre
  set y := (v j).im + l * a.im with hy
  have hc : leftCount S ⟨(v j).re - l, y⟩ = leftCount S (v j) := by
    refine hl.leftCount j hj _ ?_ ?_
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |l * a.im| ≤ l := by
        rw [abs_mul, abs_of_pos hl0]
        exact mul_le_of_le_one_right hl0.le (abs_le.2 ⟨by linarith, by linarith⟩)
      simp only [Complex.sub_re, Complex.sub_im, hy, add_sub_cancel_left, sub_sub_cancel_left,
        abs_neg, abs_of_pos hl0]
      linarith
    · simp only [hy, add_sub_cancel_left, sub_sub_cancel]
      rw [abs_mul, abs_of_pos hl0]
      exact mul_lt_of_lt_one_right hl0 (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [← hc, leftCount_eq, leftCount_eq, leftCount_eq]
  have him : (v j + l * a).im = y := by rw [Complex.add_im, Complex.im_ofReal_mul]
  have hre' : (v j + l * a).re = (v j).re + l * a.re := by
    rw [Complex.add_re, Complex.re_ofReal_mul]
  rw [him, hre']
  have hrow : row (insertion Y v w S K l) y ∩ Iio ((v j).re + l * a.re) =
      (row S y ∩ Iio ((v j).re - l)) ∪
        (fun x => (v j).re + l * x) '' (row (K j) a.im ∩ Iio a.re) := by
    ext x
    set b : ℂ := ⟨x, y⟩ with hb
    have him' : |b.im - (v j).im| < l / 2 := by
      rw [hb, hy, add_sub_cancel_left, abs_mul, abs_of_pos hl0]
      have : |a.im| < 1 / 2 := abs_lt.2 ha'
      nlinarith
    have hbl : (l : ℂ)⁻¹ * (b - v j) = ⟨l⁻¹ * (x - (v j).re), a.im⟩ := by
      refine Complex.ext ?_ ?_
      · rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.sub_re]
      · rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.sub_im, hb, hy,
          add_sub_cancel_left, inv_mul_cancel_left₀ hl0.ne']
    have hnear : ‖b - v j‖ < 4 * l → (b ∈ insertion Y v w S K l ↔
        (⟨l⁻¹ * (x - (v j).re), a.im⟩ : ℂ) ∈ K j) := fun h1 => by
      rw [mem_insertion_iff_mem_spread hw he hl hK hj h1, hbl]
      exact mem_spread_iff_mem (hK j) (show a.im ≤ 3 / 4 by linarith)
    have hnorm : |x - (v j).re| ≤ l → ‖b - v j‖ < 4 * l := fun h1 => by
      have h2 := Complex.norm_le_abs_re_add_abs_im (b - v j)
      rw [Complex.sub_re, Complex.sub_im] at h2
      linarith
    rcases lt_or_ge x ((v j).re - l) with hx | hx
    · have h0 : x ∉ (fun x => (v j).re + l * x) '' (row (K j) a.im ∩ Iio a.re) := by
        rintro ⟨x', ⟨h1, -⟩, rfl⟩
        have h2 : -(1 / 2) < x' := (abs_lt.1 ((hK j).abs_re_lt _ h1)).1
        have h3 : (v j).re + l * x' < (v j).re - l := hx
        nlinarith
      have h1 : b ∈ insertion Y v w S K l ↔ b ∈ S := by
        by_cases hfar : ∀ i ∈ discs w, 2 * l ≤ ‖b - v i‖
        · exact mem_insertion_iff_mem hl hK hfar
        · push Not at hfar
          obtain ⟨i, hi, h2⟩ := hfar
          obtain rfl : i = j := by
            by_contra hne
            have h3 := height_lt hw he hl hi hj hne
            have h4 := (Complex.abs_im_le_norm (b - v i)).trans_lt h2
            have h5 := abs_sub_le (v i).im b.im (v j).im
            rw [Complex.sub_im, abs_sub_comm] at h4
            linarith
          refine iff_of_false (fun h3 => ?_) fun h3 => ?_
          · have h4 := (abs_lt.1 ((hK i).abs_re_lt _ ((hnear (by linarith)).1 h3))).1
            have h5 : -(1 / 2) < l⁻¹ * (x - (v i).re) := h4
            rw [← div_eq_inv_mul, lt_div_iff₀ hl0] at h5
            linarith
          · have h4 := abs_re_le_of_mem_cone ((hl.mem_iff i hi b (by linarith)).1 h3)
            rw [Complex.sub_re, Complex.sub_im] at h4
            have h5 := h4.trans (le_abs_self _)
            have h6 := neg_le_abs (b.re - (v i).re)
            have h7 : b.re = x := rfl
            linarith
      exact ⟨fun h2 => Or.inl ⟨h1.1 h2.1, hx⟩, fun h2 => h2.elim (fun h2 => ⟨h1.2 h2.1,
        show x < (v j).re + l * a.re by nlinarith⟩) fun h2 => absurd h2 h0⟩
    · constructor
      · rintro ⟨h1, h2⟩
        have h2 : x < (v j).re + l * a.re := h2
        refine Or.inr ⟨l⁻¹ * (x - (v j).re), ⟨(hnear (hnorm (abs_le.2 ⟨by linarith, ?_⟩))).1 h1,
          ?_⟩, ?_⟩
        · nlinarith
        · show l⁻¹ * (x - (v j).re) < a.re
          rw [← div_eq_inv_mul, div_lt_iff₀ hl0]
          linarith
        · show (v j).re + l * (l⁻¹ * (x - (v j).re)) = x
          rw [mul_inv_cancel_left₀ hl0.ne', add_sub_cancel]
      · rintro (h1 | ⟨x', ⟨h1, h2⟩, h3⟩)
        · exact absurd h1.2 hx.not_gt
        · have h3 : (v j).re + l * x' = x := h3
          have h4 : l⁻¹ * (x - (v j).re) = x' := by
            rw [← h3, add_sub_cancel_left, inv_mul_cancel_left₀ hl0.ne']
          have h5 := abs_lt.1 ((hK j).abs_re_lt _ h1)
          have h6 : -(1 / 2) < x' := h5.1
          have h7 : x' < 1 / 2 := h5.2
          refine ⟨(hnear (hnorm (abs_le.2 ⟨by nlinarith, by nlinarith⟩))).2 (h4.symm ▸ h1), ?_⟩
          have h8 : x' < a.re := h2
          show x < (v j).re + l * a.re
          nlinarith
  have hf1 : (row S y ∩ Iio ((v j).re - l)).Finite := (h.finite_level y).subset inter_subset_left
  have hf2 : ((fun x => (v j).re + l * x) '' (row (K j) a.im ∩ Iio a.re)).Finite :=
    (((hK j).finite_level a.im).subset inter_subset_left).image _
  have hdisj : Disjoint (row S y ∩ Iio ((v j).re - l))
      ((fun x => (v j).re + l * x) '' (row (K j) a.im ∩ Iio a.re)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨-, h1⟩ ⟨x, ⟨h2, -⟩, rfl⟩
    have h3 : -(1 / 2) < x := (abs_lt.1 ((hK j).abs_re_lt _ h2)).1
    have h4 : (v j).re + l * x < (v j).re - l := h1
    nlinarith
  rw [hrow, ncard_union_eq hdisj hf1 hf2, ncard_image_of_injective]
  exact fun x x' hx => mul_left_cancel₀ hl0.ne' (add_left_cancel hx)

end Insertion

end Checks.ShadedTangle

end
