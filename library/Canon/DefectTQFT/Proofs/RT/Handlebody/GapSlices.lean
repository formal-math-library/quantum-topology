/-
The slices of the handlebody about a gap between two holes.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.ProfileRays
import Canon.DefectTQFT.Proofs.RT.Handlebody.SliceTurn
import Canon.Lemmas.Surface.AnnulusTwist

/-!
# The slices about a gap

The region about a gap is a slab across the plane of the first axis together with a thin tube
down to the feet at the two sides of the gap.  It is read as slices of constant ordinate about
the line through the middle of the gap.

## Main definitions

* `DefectTQFT.HandlebodyModel.gapSlices`: the slices.
* `DefectTQFT.HandlebodyModel.gapAngle`: the angle of the turn in them.
-/

open scoped ContDiff Topology
open Set Filter
open Canon.HandlebodyProfile (factor profile edge rounded)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

theorem turnRatio_pos : 0 < turnRatio := by
  have := layer_pos
  unfold turnRatio
  positivity

theorem sq_div_turnRatio (x : ℝ) : (x / turnRatio) ^ 2 = 4 * edge * x ^ 2 := by
  have := Real.sqrt_pos.2 Canon.HandlebodyProfile.edge_pos
  rw [turnRatio, layer, div_pow]
  field_simp
  rw [Real.sq_sqrt Canon.HandlebodyProfile.edge_pos.le]
  ring

/-- The middle level is at most half the edge. -/
theorem middle_le_half_edge (g : ℕ) :
    Canon.StandardCollar.level (g + 1) / 2 ≤ edge / 2 := by
  linarith [DGGPR.StateSpace.Complement.level_le_edge g]

/-- A point of space over a slice point about the gap after the hole `j`. -/
def gapPlace (j : ℕ) (p : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  (gapMiddle j - p.2.re, p.1, p.2.im / turnRatio)

/-- The slice coordinates about the gap after the hole `j`. -/
def gapCoord (j : ℕ) (q : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (q.2.1, ⟨gapMiddle j - q.1, turnRatio * q.2.2⟩)

/-- The slab and the tube. -/
def gapDomain : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 / 4 ∧ |p.2.re| < 3 / 2 ∧ |p.2.im| < 1} ∪
    {p | p.1 ∈ Ioo (-(19 / 10) : ℝ) (1 / 4) ∧ Complex.normSq p.2 < (49 / 200) ^ 2}

theorem gapPlace_gapCoord (j : ℕ) (q : ℝ × ℝ × ℝ) : gapPlace j (gapCoord j q) = q := by
  simp [gapPlace, gapCoord, turnRatio_pos.ne']

theorem gapCoord_gapPlace (j : ℕ) (p : ℝ × ℂ) : gapCoord j (gapPlace j p) = p := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;>
    simp [gapPlace, gapCoord, mul_div_cancel₀ _ turnRatio_pos.ne']

theorem contDiff_gapPlace (j : ℕ) : ContDiff ℝ ∞ (gapPlace j) :=
  (contDiff_const.sub (Complex.reCLM.contDiff.comp contDiff_snd)).prodMk
    (contDiff_fst.prodMk ((Complex.imCLM.contDiff.comp contDiff_snd).div_const _))

theorem contDiff_gapCoord (j : ℕ) : ContDiff ℝ ∞ (gapCoord j) := by
  have e : gapCoord j = fun q => (q.2.1,
      ((gapMiddle j - q.1 : ℝ) : ℂ) + ((turnRatio * q.2.2 : ℝ) : ℂ) * Complex.I) :=
    funext fun q => Prod.ext rfl (by simp [gapCoord, Complex.ext_iff])
  rw [e]
  exact (contDiff_fst.comp contDiff_snd).prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).add
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul contDiff_const))

theorem re_bound {p : ℝ × ℂ} (hp : p ∈ gapDomain) :
    |p.2.re| < 3 / 2 ∧ p.1 ^ 2 < 4 ∧ Complex.normSq p.2 < 4 := by
  have e : Complex.normSq p.2 = p.2.re ^ 2 + p.2.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  rcases hp with ⟨ht, hr, hi⟩ | ⟨ht, hn⟩
  · refine ⟨hr, ?_, ?_⟩
    · nlinarith [abs_lt.1 ht]
    · rw [e]
      nlinarith [abs_lt.1 hr, abs_lt.1 hi]
  · refine ⟨abs_lt.2 ?_, by nlinarith [ht.1, ht.2], by linarith⟩
    constructor <;> nlinarith [sq_nonneg p.2.im]

/-- The rates of the factors along a ray of a slice. -/
def gapRate (g j : ℕ) (p : ℝ × ℂ) : Option (Fin (g + 1)) → ℝ
  | none => 2 * (gapMiddle j - p.2.re) * p.2.re
  | some i => -(2 * p.2.re) * (gapMiddle j - p.2.re - 3 * ((i : ℕ) + 1))

theorem hasDerivAt_factor_gapPlace (g j : ℕ) (p : ℝ × ℂ) (k : Option (Fin (g + 1))) :
    HasDerivAt (fun s : ℝ => factor (g + 1) k (Skein.ofCoords3 (gapPlace j (p.1, s • p.2))))
      (gapRate g j p k) 1 := by
  have hx : HasDerivAt (fun s : ℝ => gapMiddle j - s * p.2.re) (-p.2.re) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const p.2.re).const_sub (gapMiddle j)
  cases k with
  | none =>
    have h := ((hx.pow 2).add_const (p.1 ^ 2)).const_sub ((3 * ((g : ℝ) + 1) + 2) ^ 2)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [gapRate]
    · simp [factor, gapPlace, Skein.ofCoords3_apply, Complex.real_smul]
  | some i =>
    have h := (((hx.sub_const (3 * (((i : ℕ) : ℝ) + 1))).pow 2).add_const (p.1 ^ 2)).sub_const 1
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [gapRate]; ring
    · simp [factor, gapPlace, Skein.ofCoords3_apply, Complex.real_smul]

/-- Only the two neighbouring holes are near, and their factors fall along the rays. -/
theorem gapRate_neg (j : Fin g) {p : ℝ × ℂ} (hp : p ∈ gapDomain) (k : Option (Fin (g + 1)))
    (hk : factor (g + 1) k (Skein.ofCoords3 (gapPlace j p)) < 1 / 2) : gapRate g j p k < 0 := by
  obtain ⟨hr, ht, -⟩ := re_bound hp
  obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
  have hj : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  cases k with
  | none =>
    exfalso
    simp [factor, gapPlace, Skein.ofCoords3_apply, gapMiddle] at hk
    nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  | some i =>
    simp [factor, gapPlace, Skein.ofCoords3_apply, gapMiddle] at hk
    simp [gapRate, gapMiddle]
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exfalso
      have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      nlinarith
    · rw [h] at hk ⊢
      have : 0 < p.2.re := by
        by_contra hn
        nlinarith
      nlinarith
    · rcases eq_or_ne (i : ℕ) ((j : ℕ) + 1) with h' | h'
      · rw [h'] at hk ⊢
        push_cast at hk ⊢
        have : p.2.re < 0 := by
          by_contra hn
          nlinarith
        nlinarith
      · exfalso
        have : ((j : ℕ) : ℝ) + 2 ≤ (i : ℕ) := by exact_mod_cast (by omega : (j : ℕ) + 2 ≤ i)
        nlinarith

/-- Near the line the profile is flat. -/
theorem half_lt_factor_gapPlace (j : Fin g) {p : ℝ × ℂ} (ht : p.1 ^ 2 < 4)
    (hr : |p.2.re| < 1 / 4) (k : Option (Fin (g + 1))) :
    1 / 2 < factor (g + 1) k (Skein.ofCoords3 (gapPlace j p)) := by
  obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
  have hj : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  cases k with
  | none =>
    simp [factor, gapPlace, Skein.ofCoords3_apply, gapMiddle]
    nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  | some i =>
    simp [factor, gapPlace, Skein.ofCoords3_apply, gapMiddle]
    rcases le_or_gt (i : ℕ) j with h | h
    · have : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast h
      nlinarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      nlinarith

/-- The rate of the rounded profile along a ray of a slice. -/
theorem fderiv_rounded_gapPlace (g j : ℕ) (p : ℝ × ℂ) :
    fderiv ℝ (fun p => rounded (g + 1) (Skein.ofCoords3 (gapPlace j p))) p (0, p.2) =
      (∑ k, deriv Canon.HandlebodyProfile.bump
        (1 - 2 * factor (g + 1) k (Skein.ofCoords3 (gapPlace j p))) * (2 * gapRate g j p k)) -
        2 * (p.2.im / turnRatio) ^ 2 := by
  have hγ : HasDerivAt (fun s : ℝ => ((p.1, s • p.2) : ℝ × ℂ)) ((0 : ℝ), p.2) 1 := by
    have h := (hasDerivAt_const (1 : ℝ) p.1).prodMk ((hasDerivAt_id (1 : ℝ)).smul_const p.2)
    simp only [one_smul, id] at h
    exact h
  have h2 : HasDerivAt (fun s : ℝ => (s * (p.2.im / turnRatio)) ^ 2)
      (2 * (p.2.im / turnRatio) ^ 2) 1 := by
    refine (((hasDerivAt_id (1 : ℝ)).mul_const (p.2.im / turnRatio)).pow 2).congr_deriv ?_
    simp; ring
  have h1 := (hasDerivAt_profile_comp
    (γ := fun s : ℝ => Skein.ofCoords3 (gapPlace j (p.1, s • p.2)))
    (hasDerivAt_factor_gapPlace g j p)).sub h2
  simp only [one_smul] at h1
  have hd : DifferentiableAt ℝ (fun p => rounded (g + 1) (Skein.ofCoords3 (gapPlace j p)))
      (p.1, (1 : ℝ) • p.2) :=
    (((Canon.HandlebodyProfile.contDiff_rounded (g + 1)).comp
      (Skein.ofCoords3.contDiff.comp (contDiff_gapPlace j))).differentiable (by simp)) _
  have h3 := hd.hasFDerivAt.comp_hasDerivAt 1 hγ
  simp only [one_smul, Prod.mk.eta] at h3
  refine h3.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp [rounded, gapPlace, Skein.ofCoords3_apply, Complex.real_smul, mul_div_assoc]

/-- The slices about the gap after the hole `j`, with the rounded profile. -/
def gapField (g : ℕ) (j : Fin g) : SliceField where
  domain := gapDomain
  field p := rounded (g + 1) (Skein.ofCoords3 (gapPlace j p))
  edge := edge
  top := 3 / 4 * edge
  low := (Canon.StandardCollar.level (g + 1) / 2 + 3 / 4 * edge) / 2
  coeff := edge / 16
  isOpen_domain := by
    have ht : Continuous fun p : ℝ × ℂ => |p.1| := by fun_prop
    refine IsOpen.union ((isOpen_lt ht continuous_const).inter
      ((isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℂ => |p.2.re|) continuous_const).inter
        (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℂ => |p.2.im|) continuous_const))) ?_
    exact (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt (Complex.continuous_normSq.comp continuous_snd) continuous_const)
  contDiffOn_field := ((Canon.HandlebodyProfile.contDiff_rounded (g + 1)).comp
    (Skein.ofCoords3.contDiff.comp (contDiff_gapPlace j))).contDiffOn
  star t z hp s hs := by
    have e : |(s • z).re| ≤ |z.re| ∧ |(s • z).im| ≤ |z.im| := by
      constructor <;>
      · simp [Complex.real_smul, abs_mul, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hs.2
    rcases hp with ⟨ht, hr, hi⟩ | ⟨ht, hn⟩
    · exact Or.inl ⟨ht, e.1.trans_lt hr, e.2.trans_lt hi⟩
    · refine Or.inr ⟨ht, lt_of_le_of_lt ?_ hn⟩
      simp only [Complex.real_smul, map_mul, Complex.normSq_ofReal]
      exact mul_le_of_le_one_left (Complex.normSq_nonneg _)
        (mul_le_one₀ hs.2 hs.1 hs.2)
  radial_nonpos p hp := by
    rw [fderiv_rounded_gapPlace]
    have := profile_rate_nonpos (n := g + 1) (q := Skein.ofCoords3 (gapPlace j p))
      (d := gapRate g j p) fun k hk => (gapRate_neg j hp k hk).le
    nlinarith [sq_nonneg (p.2.im / turnRatio)]
  radial_neg p hp hlt := by
    rw [fderiv_rounded_gapPlace]
    have h0 := profile_rate_nonpos (n := g + 1) (q := Skein.ofCoords3 (gapPlace j p))
      (d := gapRate g j p) fun k hk => (gapRate_neg j hp k hk).le
    rcases eq_or_ne (p.2.im / turnRatio) 0 with h | h
    · have h1 := profile_rate_neg (n := g + 1) (q := Skein.ofCoords3 (gapPlace j p))
        (d := gapRate g j p) (gapRate_neg j hp) (by
          have e : Skein.ofCoords3 (gapPlace j p) 2 = 0 := by
            simp [gapPlace, Skein.ofCoords3_apply, h]
          rw [rounded, e] at hlt
          linarith [Canon.HandlebodyProfile.edge_pos])
      rw [h]
      linarith
    · have : 0 < (p.2.im / turnRatio) ^ 2 := by positivity
      linarith
  low_lt_top := by
    linarith [middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos]
  top_lt_edge := by linarith [Canon.HandlebodyProfile.edge_pos]
  top_lt_axis t ht := by
    have h := Canon.HandlebodyProfile.profile_eq_edge fun k =>
      (half_lt_factor_gapPlace j (p := (t, 0)) (re_bound ht).2.1 (by simp) k).le
    simp [rounded, gapPlace, Skein.ofCoords3_apply] at h ⊢
    linarith [Canon.HandlebodyProfile.edge_pos]
  coeff_pos := by linarith [Canon.HandlebodyProfile.edge_pos]
  coeff_le p hp := by
    nlinarith [(re_bound hp).2.2, Canon.HandlebodyProfile.edge_pos]

/-- The squared radius of the boundary circles about a gap. -/
def gapRimSq (g : ℕ) : ℝ :=
  (edge - Canon.StandardCollar.level (g + 1) / 2) / (edge / 16)

theorem sq_tube_le_gapRimSq (g : ℕ) : (6 / 25 : ℝ) ^ 2 ≤ gapRimSq g := by
  rw [gapRimSq, le_div_iff₀ (by linarith [Canon.HandlebodyProfile.edge_pos])]
  linarith [middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos]

/-- The round coordinates turned about a gap. -/
def gapDiscs (g : ℕ) : Set (ℝ × ℂ) :=
  Icc (-(1 / 8) : ℝ) (1 / 8) ×ˢ {w : ℂ | Complex.normSq w ≤ gapRimSq g} ∪
    Icc (-(7 / 4) : ℝ) (1 / 8) ×ˢ {w : ℂ | Complex.normSq w ≤ (6 / 25) ^ 2}

/-- In the tube the round coordinates are the slice coordinates. -/
theorem top_le_gapField (j : Fin g) {p : ℝ × ℂ} (ht : p.1 ∈ Ioo (-(19 / 10) : ℝ) (1 / 4))
    (hn : Complex.normSq p.2 < (49 / 200) ^ 2) :
    p ∈ (gapField g j).domain ∧ (gapField g j).top ≤ (gapField g j).field p := by
  refine ⟨Or.inr ⟨ht, hn⟩, ?_⟩
  rw [Complex.normSq_apply] at hn
  have hr : |p.2.re| < 1 / 4 := abs_lt.2 (by constructor <;> nlinarith [mul_self_nonneg p.2.im])
  have hp : profile (g + 1) (Skein.ofCoords3 (gapPlace j p)) = edge :=
    Canon.HandlebodyProfile.profile_eq_edge fun k =>
      (half_lt_factor_gapPlace j (by nlinarith [ht.1, ht.2]) hr k).le
  show 3 / 4 * edge ≤ rounded (g + 1) (Skein.ofCoords3 (gapPlace j p))
  rw [rounded, hp]
  have e : Skein.ofCoords3 (gapPlace j p) 2 = p.2.im / turnRatio := by
    simp [gapPlace, Skein.ofCoords3_apply]
  rw [e, sq_div_turnRatio]
  have h4 : 4 * p.2.im ^ 2 ≤ 1 / 4 := by nlinarith [mul_self_nonneg p.2.re]
  nlinarith [mul_le_mul_of_nonneg_left h4 Canon.HandlebodyProfile.edge_pos.le]

/-- Every ray of the slab gets below the middle level. -/
theorem gapField_ray (j : Fin g) {t : ℝ} (ht : |t| < 1 / 4) {u : ℂ} (hu : u ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (t, s • u) ∈ (gapField g j).domain ∧
      (gapField g j).field (t, s • u) ≤ Canon.StandardCollar.level (g + 1) / 2 := by
  set M := max |u.re| (|u.im| / (9 / 10))
  have hM : 0 < M := by
    rcases eq_or_ne u.re 0 with h | h
    · have : u.im ≠ 0 := fun h' => hu (Complex.ext h h')
      exact lt_max_of_lt_right (by positivity)
    · exact lt_max_of_lt_left (abs_pos.2 h)
  refine ⟨M⁻¹, inv_pos.2 hM, ?_⟩
  have hr : |(M⁻¹ • u).re| ≤ 1 ∧ |(M⁻¹ • u).im| ≤ 9 / 10 := by
    simp [Complex.real_smul, abs_mul, abs_of_pos hM]
    rw [inv_mul_le_one₀ hM, inv_mul_le_iff₀ hM]
    exact ⟨le_max_left _ _, (div_le_iff₀ (by norm_num)).1 (le_max_right _ _)⟩
  refine ⟨Or.inl ⟨ht, by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
  show rounded (g + 1) (Skein.ofCoords3 (gapPlace j (t, M⁻¹ • u))) ≤ _
  have hl := (Canon.StandardCollar.level_spec (g + 1)).1
  have ez : Skein.ofCoords3 (gapPlace j (t, M⁻¹ • u)) 2 = (M⁻¹ • u).im / turnRatio := by
    simp [gapPlace, Skein.ofCoords3_apply]
  rw [rounded, ez, sq_div_turnRatio]
  rcases max_choice |u.re| (|u.im| / (9 / 10)) with h | h
  · -- the ray runs into a hole
    have h1 : |(M⁻¹ • u).re| = 1 := by
      simp [Complex.real_smul, abs_mul, abs_of_pos hM]
      rw [← h]
      exact inv_mul_cancel₀ hM.ne'
    have hne : ¬ 0 < profile (g + 1) (Skein.ofCoords3 (gapPlace j (t, M⁻¹ • u))) := fun hpos => by
      have hj : (j : ℕ) + 1 < g + 1 := by omega
      rcases (abs_eq zero_le_one).1 h1 with e | e
      · have hf := Canon.HandlebodyProfile.profile_pos_iff.1 hpos (some ⟨j, by omega⟩)
        simp [factor, gapPlace, gapMiddle, Skein.ofCoords3_apply] at hf e
        nlinarith [abs_lt.1 ht]
      · have hf := Canon.HandlebodyProfile.profile_pos_iff.1 hpos (some ⟨(j : ℕ) + 1, hj⟩)
        simp [factor, gapPlace, gapMiddle, Skein.ofCoords3_apply] at hf e
        nlinarith [abs_lt.1 ht]
    nlinarith [Canon.HandlebodyProfile.edge_pos, sq_nonneg (M⁻¹ • u).im]
  · have h1 : |(M⁻¹ • u).im| = 9 / 10 := by
      simp [Complex.real_smul, abs_mul, abs_of_pos hM]
      have h' : |u.im| = M * (9 / 10) := by
        have hMe : M = |u.im| / (9 / 10) := h
        rw [hMe]
        ring
      rw [h', ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
    have h2 : (M⁻¹ • u).im ^ 2 = (9 / 10) ^ 2 := by rw [← sq_abs, h1]
    rw [h2]
    linarith [Canon.HandlebodyProfile.profile_le_edge (g + 1)
      (Skein.ofCoords3 (gapPlace j (t, M⁻¹ • u))), Canon.HandlebodyProfile.edge_pos]

/-- **The slices about the gap after the hole `j`.** -/
def gapSlices (g : ℕ) (j : Fin g) : SliceTurn g where
  toSliceField := gapField g j
  place := gapPlace j
  coord := gapCoord j
  region := univ
  discs := gapDiscs g
  isOpen_region := isOpen_univ
  contDiffOn_place := (contDiff_gapPlace j).contDiffOn
  contDiffOn_coord := (contDiff_gapCoord j).contDiffOn
  place_mem _ _ := mem_univ _
  coord_place p _ := gapCoord_gapPlace j p
  place_coord q _ _ := gapPlace_gapCoord j q
  field_eq _ _ := rfl
  middle_lt_low := by
    show _ < (Canon.StandardCollar.level (g + 1) / 2 + 3 / 4 * edge) / 2
    linarith [middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos]
  isCompact_discs := by
    have hc : ∀ R : ℝ, IsCompact {w : ℂ | Complex.normSq w ≤ R} := fun R => by
      refine Metric.isCompact_of_isClosed_isBounded
        (isClosed_le Complex.continuous_normSq continuous_const) ?_
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := √R)).subset fun w hw => ?_
      rw [mem_closedBall_zero_iff, Complex.norm_def]
      exact Real.sqrt_le_sqrt hw
    exact (isCompact_Icc.prod (hc _)).union (isCompact_Icc.prod (hc _))
  discs_subset := by
    rintro ⟨t, w⟩ (⟨ht, hw⟩ | ⟨ht, hw⟩)
    · have ht' : |t| < 1 / 4 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (gapField g j).mem_image_roundCoord
        (show Canon.StandardCollar.level (g + 1) / 2 <
          (Canon.StandardCollar.level (g + 1) / 2 + 3 / 4 * edge) / 2 by
            linarith [middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos])
        (Or.inl ⟨ht', by simp, by simp⟩) hw fun u hu => gapField_ray j ht' hu
    · obtain ⟨hd, hf⟩ := top_le_gapField j (p := (t, w))
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (lt_of_le_of_lt hw (by norm_num))
      exact ⟨_, hd, SliceField.roundCoord_of_ge hf⟩
  discs_le := by
    rintro ⟨t, w⟩ (⟨-, hw⟩ | ⟨-, hw⟩)
    · exact hw
    · exact le_trans hw (sq_tube_le_gapRimSq g)
  discs_round := by
    rintro t w w' (⟨ht, hw⟩ | ⟨ht, hw⟩) e
    · exact Or.inl ⟨ht, show _ ≤ _ from e.le.trans hw⟩
    · exact Or.inr ⟨ht, show _ ≤ _ from e.le.trans hw⟩

/-- The angle of the turn about a gap: near the line it turns between the ordinates `-17/10`
and `-13/10`, at the boundary across the plane of the first axis. -/
def gapAngle (q : ℝ × ℝ) : ℝ :=
  2 * Real.pi *
    ((1 - RibbonGraphB.smoothStep ((17 / 100) ^ 2) ((6 / 25) ^ 2) q.2) *
        RibbonGraphB.smoothStep (-(17 / 10)) (-(13 / 10)) q.1 +
      RibbonGraphB.smoothStep ((17 / 100) ^ 2) ((6 / 25) ^ 2) q.2 *
        Surface.AnnulusTwist.profile ((q.1 - -(1 / 8)) / (1 / 8 - -(1 / 8))))

theorem contDiff_gapAngle : ContDiff ℝ ∞ gapAngle := by
  have h1 := RibbonGraphB.contDiff_smoothStep ((17 / 100) ^ 2) ((6 / 25) ^ 2)
  have h2 := RibbonGraphB.contDiff_smoothStep (-(17 / 10)) (-(13 / 10))
  have h3 := Surface.AnnulusTwist.contDiff_profile
  unfold gapAngle
  fun_prop

/-- Off the turned round coordinates the angle is a whole number of turns. -/
theorem gapAngle_int {p : ℝ × ℂ} (hp : p ∉ gapDiscs g)
    (hl : Complex.normSq p.2 ≤ gapRimSq g) :
    ∃ n : ℤ, gapAngle (p.1, Complex.normSq p.2) = n * (2 * Real.pi) := by
  unfold gapAngle
  dsimp only
  rcases le_or_gt (Complex.normSq p.2) ((6 / 25) ^ 2) with hr | hr
  · rcases lt_or_ge p.1 (-(7 / 4)) with ht | ht
    · refine ⟨0, ?_⟩
      rw [RibbonGraphB.smoothStep_of_le (a := -(17 / 10)) (by norm_num) (by linarith),
        Surface.AnnulusTwist.profile_of_le]
      · simp
      · rw [div_le_iff₀ (by norm_num)]; linarith
    · have ht' : 1 / 8 < p.1 := by
        by_contra hn
        exact hp (Or.inr ⟨⟨ht, not_lt.1 hn⟩, hr⟩)
      refine ⟨1, ?_⟩
      rw [RibbonGraphB.smoothStep_of_ge (a := -(17 / 10)) (by norm_num) (by linarith),
        Surface.AnnulusTwist.profile_of_ge]
      · push_cast; ring
      · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [RibbonGraphB.smoothStep_of_ge (a := (17 / 100) ^ 2) (by norm_num) hr.le]
    rcases lt_or_ge p.1 (-(1 / 8)) with ht | ht
    · refine ⟨0, ?_⟩
      rw [Surface.AnnulusTwist.profile_of_le]
      · simp
      · rw [div_le_iff₀ (by norm_num)]; linarith
    · have ht' : 1 / 8 < p.1 := by
        by_contra hn
        exact hp (Or.inl ⟨⟨ht, not_lt.1 hn⟩, hl⟩)
      refine ⟨1, ?_⟩
      rw [Surface.AnnulusTwist.profile_of_ge]
      · push_cast; ring
      · rw [le_div_iff₀ (by norm_num)]; linarith

/-- On the boundary the angle is the profile of the twist of the annulus. -/
theorem gapAngle_rim (g : ℕ) (t : ℝ) :
    gapAngle (t, gapRimSq g) =
      2 * Real.pi * Surface.AnnulusTwist.profile ((t - -(1 / 8)) / (1 / 8 - -(1 / 8))) := by
  rw [gapAngle, RibbonGraphB.smoothStep_of_ge (a := (17 / 100) ^ 2) (by norm_num)
    (sq_tube_le_gapRimSq g)]
  ring

end DefectTQFT.HandlebodyModel

end
