/-
Tubes and handles lower the Euler characteristic by two.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Arch
import Canon.Lemmas.BarNatan.EmbeddedLocal.Degree
import Canon.Lemmas.BarNatan.EmbeddedLocal.FourTubeWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.Implants
import Canon.Lemmas.BarNatan.EmbeddedLocal.LinePart
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SphereWindow

/-!
# The Euler characteristic of a surface with a tube or a handle

A line that crosses a surface has a window in which the surface consists of parallel planes.  Two
planes are contractible, and a tube is a circle times a line; they agree outside a compact set.  So
a tube that joins two of the planes lowers the Euler characteristic by two, and so does a small
handle, which is a tube about an arch.

## Main results

* `RefinedNotions.EmbeddedLocal.eulerCharacteristic_implant_tubedPlanes`: the tube.
* `RefinedNotions.EmbeddedLocal.eulerCharacteristic_implant_handledPlanes`: the handle.
-/

open Set Function Filter Topology AlgebraicTopology FurtherNotions FurtherNotions.AnnularCobordism

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- The radius of the model of the tube at the distance `u` from its middle. -/
def tubeRadius (u : ℝ) : ℝ := √(1 + (Real.log (1 / 4 - u ^ 2))⁻¹)

/-- The logarithm in the formula for the radius. -/
theorem log_quarter_sub_sq_lt {u : ℝ} (hu : u ^ 2 < 1 / 4) : Real.log (1 / 4 - u ^ 2) < -1 := by
  rw [Real.log_lt_iff_lt_exp (by linarith), Real.exp_neg]
  have h := Real.exp_one_lt_d9
  have h1 : 1 / 4 < (Real.exp 1)⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith)
  nlinarith [sq_nonneg u]

/-- The number under the root is positive. -/
theorem neg_one_lt_inv_log {u : ℝ} (hu : u ^ 2 < 1 / 4) :
    -1 < (Real.log (1 / 4 - u ^ 2))⁻¹ := by
  have h1 := log_quarter_sub_sq_lt hu
  rw [lt_inv_of_neg (by norm_num) (by linarith)]
  simpa using h1

/-- At its ends the tube has the radius one. -/
theorem tubeRadius_of_sq_eq {u : ℝ} (hu : u ^ 2 = 1 / 4) : tubeRadius u = 1 := by
  simp [tubeRadius, hu]

theorem tubeRadius_pos {u : ℝ} (hu : u ^ 2 ≤ 1 / 4) : 0 < tubeRadius u := by
  rcases hu.eq_or_lt with h | h
  · simp [tubeRadius_of_sq_eq h]
  · exact Real.sqrt_pos.2 (by linarith [neg_one_lt_inv_log h])

theorem continuousAt_tubeRadius {u : ℝ} (hu : u ^ 2 ≤ 1 / 4) : ContinuousAt tubeRadius u := by
  have h1 : ContinuousAt (fun v : ℝ => (Real.log v)⁻¹) (1 / 4 - u ^ 2) := by
    rcases hu.eq_or_lt with h | h
    · rw [h, sub_self, continuousAt_iff_punctured_nhds, Real.log_zero, inv_zero]
      exact tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsNE_zero
    · exact (Real.continuousAt_log (by linarith)).inv₀ (by linarith [log_quarter_sub_sq_lt h])
  exact Real.continuous_sqrt.continuousAt.comp
    (continuousAt_const.add (h1.comp (f := fun u : ℝ => 1 / 4 - u ^ 2) (by fun_prop)))

/-- A tube with an explicit profile. -/
def modelTube : Set (ℂ × ℝ) :=
  {q | (q.1.re - 1) * (q.1.re - 2) + expNegInvGlue (1 - (q.1.im ^ 2 + q.2 ^ 2)) = 0}

/-- The points of the tube are those at the distance of the radius from the axis, and those of the
flat parts. -/
theorem mem_modelTube_iff {q : ℂ × ℝ} : q ∈ modelTube ↔
    (q.1.re - 3 / 2) ^ 2 < 1 / 4 ∧ ‖(⟨q.1.im, q.2⟩ : ℂ)‖ = tubeRadius (q.1.re - 3 / 2) ∨
      (q.1.re - 3 / 2) ^ 2 = 1 / 4 ∧ 1 ≤ ‖(⟨q.1.im, q.2⟩ : ℂ)‖ := by
  have hw : ‖(⟨q.1.im, q.2⟩ : ℂ)‖ ^ 2 = q.1.im ^ 2 + q.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [modelTube, mem_ofPred_eq, ← hw]
  have hn := norm_nonneg (⟨q.1.im, q.2⟩ : ℂ)
  generalize ‖(⟨q.1.im, q.2⟩ : ℂ)‖ = r at hn
  generalize hu : q.1.re - 3 / 2 = u
  have h1 : (q.1.re - 1) * (q.1.re - 2) = u ^ 2 - 1 / 4 := by
    rw [← hu]
    ring
  rw [h1]
  rcases lt_trichotomy (u ^ 2) (1 / 4) with h | h | h
  · have h2 := log_quarter_sub_sq_lt h
    have h3 := neg_one_lt_inv_log h
    rw [and_iff_right h, or_iff_left (fun h' => h.ne h'.1), tubeRadius, eq_comm (a := r),
      Real.sqrt_eq_iff_mul_self_eq (by linarith) hn]
    constructor
    · intro h4
      have h5 : 0 < 1 - r ^ 2 := by
        by_contra! h5
        rw [expNegInvGlue.zero_of_nonpos h5] at h4
        linarith
      rw [expNegInvGlue, if_neg h5.not_ge] at h4
      have h6 : 1 / 4 - u ^ 2 = Real.exp (-(1 - r ^ 2)⁻¹) := by linarith
      rw [h6, Real.log_exp, inv_neg, inv_inv]
      ring
    · intro h4
      have h5 : 1 - r ^ 2 = -(Real.log (1 / 4 - u ^ 2))⁻¹ := by linarith
      have h6 : (Real.log (1 / 4 - u ^ 2))⁻¹ < 0 := inv_lt_zero.2 (by linarith)
      rw [h5, expNegInvGlue, if_neg (by linarith), inv_neg, inv_inv, neg_neg,
        Real.exp_log (by linarith)]
      ring
  · rw [h, or_iff_right (fun h' => lt_irrefl _ h'.1), and_iff_right rfl, sub_self, zero_add]
    constructor
    · intro h4
      by_contra! h5
      exact (expNegInvGlue.pos_of_pos (by nlinarith : 0 < 1 - r ^ 2)).ne' h4
    · intro h4
      exact expNegInvGlue.zero_of_nonpos (by nlinarith)
  · refine iff_of_false (fun h4 => ?_) fun h4 => ?_
    · linarith [expNegInvGlue.nonneg (1 - r ^ 2)]
    · rcases h4 with h4 | h4 <;> linarith [h4.1]

/-- The nearest point of the interval from `-1 / 2` to `1 / 2`. -/
def clampHalf (s : ℝ) : ℝ := max (-(1 / 2)) (min (1 / 2) s)

theorem clampHalf_cases (s : ℝ) : clampHalf s ^ 2 < 1 / 4 ∧ clampHalf s = s ∨
    clampHalf s = 1 / 2 ∧ 1 / 2 ≤ s ∨ clampHalf s = -(1 / 2) ∧ s ≤ -(1 / 2) := by
  rcases le_or_gt (1 / 2) s with h | h
  · exact Or.inr (Or.inl ⟨by rw [clampHalf, min_eq_left h, max_eq_right (by norm_num)], h⟩)
  rcases le_or_gt s (-(1 / 2)) with h' | h'
  · exact Or.inr (Or.inr ⟨by rw [clampHalf, min_eq_right h.le, max_eq_left h'], h'⟩)
  · have h1 : clampHalf s = s := by rw [clampHalf, min_eq_right h.le, max_eq_right h'.le]
    exact Or.inl ⟨by rw [h1]; nlinarith, h1⟩

theorem sq_clampHalf_le (s : ℝ) : clampHalf s ^ 2 ≤ 1 / 4 := by
  rcases clampHalf_cases s with h | h | h
  · exact h.1.le
  · rw [h.1]
    norm_num
  · rw [h.1]
    norm_num

/-- The distance from the axis at the place `s` of the profile of the tube. -/
def tubeProfile (s : ℝ) : ℝ := tubeRadius (clampHalf s) + |s - clampHalf s|

theorem tubeProfile_pos (s : ℝ) : 0 < tubeProfile s :=
  add_pos_of_pos_of_nonneg (tubeRadius_pos (sq_clampHalf_le s)) (abs_nonneg _)

theorem continuous_clampHalf : Continuous clampHalf := by
  unfold clampHalf
  fun_prop

theorem continuous_tubeProfile : Continuous tubeProfile := by
  have h1 : Continuous fun s => tubeRadius (clampHalf s) := continuous_iff_continuousAt.2 fun s =>
    (continuousAt_tubeRadius (sq_clampHalf_le s)).comp continuous_clampHalf.continuousAt
  exact h1.add (continuous_id.sub continuous_clampHalf).abs

theorem norm_pos_of_mem_modelTube {q : ℂ × ℝ} (hq : q ∈ modelTube) :
    0 < ‖(⟨q.1.im, q.2⟩ : ℂ)‖ := by
  rcases mem_modelTube_iff.1 hq with ⟨h1, h2⟩ | ⟨-, h2⟩
  · exact h2 ▸ tubeRadius_pos h1.le
  · linarith

/-- The place of a point on the profile of the tube. -/
def tubePlace (q : ℂ × ℝ) : ℝ := (q.1.re - 3 / 2) +
  2 * (q.1.re - 3 / 2) * (‖(⟨q.1.im, q.2⟩ : ℂ)‖ - tubeRadius (q.1.re - 3 / 2))

theorem clampHalf_tubePlace {q : ℂ × ℝ} (hq : q ∈ modelTube) :
    clampHalf (tubePlace q) = q.1.re - 3 / 2 ∧
      tubeProfile (tubePlace q) = ‖(⟨q.1.im, q.2⟩ : ℂ)‖ := by
  have key : clampHalf (tubePlace q) = q.1.re - 3 / 2 → |tubePlace q - (q.1.re - 3 / 2)| =
      ‖(⟨q.1.im, q.2⟩ : ℂ)‖ - tubeRadius (q.1.re - 3 / 2) →
      clampHalf (tubePlace q) = q.1.re - 3 / 2 ∧
      tubeProfile (tubePlace q) = ‖(⟨q.1.im, q.2⟩ : ℂ)‖ := fun h1 h2 => by
    refine ⟨h1, ?_⟩
    rw [tubeProfile, h1, h2]
    ring
  rcases mem_modelTube_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : tubePlace q = q.1.re - 3 / 2 := by
      rw [tubePlace, h2]
      ring
    have h4 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := q.1.re - 3 / 2) (b := 1 / 2) (by linarith)
      (by norm_num))
    refine key ?_ ?_
    · rw [h3, clampHalf, min_eq_right h4.2.le, max_eq_right h4.1.le]
    · rw [h3, h2]
      simp
  · have h3 := tubeRadius_of_sq_eq h1
    have h4 : q.1.re - 3 / 2 = 1 / 2 ∨ q.1.re - 3 / 2 = -(1 / 2) :=
      sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (by norm_num))
    rcases h4 with h4 | h4
    · have h5 : tubePlace q = 1 / 2 + (‖(⟨q.1.im, q.2⟩ : ℂ)‖ - 1) := by
        rw [tubePlace, h3, h4]
        ring
      refine key ?_ ?_
      · rw [h4, clampHalf, min_eq_left (by linarith), max_eq_right (by norm_num)]
      · rw [h3, h5, h4, add_sub_cancel_left, abs_of_nonneg (by linarith)]
    · have h5 : tubePlace q = -(1 / 2) - (‖(⟨q.1.im, q.2⟩ : ℂ)‖ - 1) := by
        rw [tubePlace, h3, h4]
        ring
      refine key ?_ ?_
      · rw [h4, clampHalf, min_eq_right (by linarith), max_eq_left (by linarith)]
      · rw [h3, h5, h4, abs_of_nonpos (by linarith)]
        ring

/-- The tube is a circle times a line. -/
def modelTubeHomeomorph : modelTube ≃ₜ neck where
  toFun q := ⟨(‖(⟨q.1.1.im, q.1.2⟩ : ℂ)‖⁻¹ • (⟨q.1.1.im, q.1.2⟩ : ℂ), tubePlace q.1), by
    have h := norm_pos_of_mem_modelTube q.2
    rw [neck, mem_ofPred_eq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']⟩
  invFun p := ⟨(⟨3 / 2 + clampHalf p.1.2, tubeProfile p.1.2 * p.1.1.re⟩,
    tubeProfile p.1.2 * p.1.1.im), by
      have h1 : ‖(⟨tubeProfile p.1.2 * p.1.1.re, tubeProfile p.1.2 * p.1.1.im⟩ : ℂ)‖ =
          tubeProfile p.1.2 := by
        have h2 : (⟨tubeProfile p.1.2 * p.1.1.re, tubeProfile p.1.2 * p.1.1.im⟩ : ℂ) =
            tubeProfile p.1.2 • p.1.1 := by
          apply Complex.ext <;> simp
        have h3 : ‖p.1.1‖ = 1 := p.2
        rw [h2, norm_smul, h3, mul_one, Real.norm_of_nonneg (tubeProfile_pos _).le]
      rw [mem_modelTube_iff]
      dsimp only
      rw [h1, add_sub_cancel_left, tubeProfile]
      rcases clampHalf_cases p.1.2 with h | h | h
      · exact Or.inl ⟨h.1, by rw [h.2]; simp⟩
      · exact Or.inr ⟨by rw [h.1]; norm_num, by
          rw [h.1, tubeRadius_of_sq_eq (by norm_num)]
          linarith [abs_nonneg (p.1.2 - 1 / 2)]⟩
      · exact Or.inr ⟨by rw [h.1]; norm_num, by
          rw [h.1, tubeRadius_of_sq_eq (by norm_num)]
          linarith [abs_nonneg (p.1.2 - -(1 / 2))]⟩⟩
  left_inv := by
    rintro ⟨q, hq⟩
    obtain ⟨h1, h2⟩ := clampHalf_tubePlace hq
    have h := (norm_pos_of_mem_modelTube hq).ne'
    refine Subtype.ext (Prod.ext (Complex.ext ?_ ?_) ?_)
    · dsimp only
      rw [h1, add_sub_cancel]
    · dsimp only
      rw [h2, Complex.real_smul, Complex.re_ofReal_mul, mul_inv_cancel_left₀ h]
    · dsimp only
      rw [h2, Complex.real_smul, Complex.im_ofReal_mul, mul_inv_cancel_left₀ h]
  right_inv := by
    rintro ⟨⟨z, s⟩, hz⟩
    have h1 : (⟨tubeProfile s * z.re, tubeProfile s * z.im⟩ : ℂ) = tubeProfile s • z := by
      apply Complex.ext <;> simp
    have hz' : ‖z‖ = 1 := hz
    have h2 : ‖tubeProfile s • z‖ = tubeProfile s := by
      rw [norm_smul, hz', mul_one, Real.norm_of_nonneg (tubeProfile_pos s).le]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · dsimp only
      rw [h1, h2, inv_smul_smul₀ (tubeProfile_pos s).ne']
    · dsimp only
      rw [tubePlace]
      dsimp only
      rw [h1, h2, add_sub_cancel_left, tubeProfile, add_sub_cancel_left]
      rcases clampHalf_cases s with h | h | h
      · rw [h.2]
        simp
      · rw [h.1, abs_of_nonneg (by linarith)]
        ring
      · rw [h.1, abs_of_nonpos (by linarith)]
        ring
  continuous_toFun := by
    have h1 : Continuous fun q : modelTube => (⟨q.1.1.im, q.1.2⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun q : modelTube => (q.1.1.im, q.1.2))
    have h2 : Continuous fun q : modelTube => tubeRadius (q.1.1.re - 3 / 2) :=
      continuous_iff_continuousAt.2 fun q => by
        have h3 : (q.1.1.re - 3 / 2) ^ 2 ≤ 1 / 4 :=
          (mem_modelTube_iff.1 q.2).elim (fun h => h.1.le) fun h => h.1.le
        exact (continuousAt_tubeRadius h3).comp
          (f := fun q : modelTube => q.1.1.re - 3 / 2) (by fun_prop)
    have h3 : Continuous fun q : modelTube => tubePlace q := by
      unfold tubePlace
      fun_prop
    exact (((h1.norm.inv₀ fun q => (norm_pos_of_mem_modelTube q.2).ne').smul h1).prodMk
      h3).subtype_mk _
  continuous_invFun := by
    have h1 := continuous_clampHalf
    have h2 := continuous_tubeProfile
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun p : neck => (3 / 2 + clampHalf p.1.2, tubeProfile p.1.2 * p.1.1.re))

theorem tubeRadius_le_one {u : ℝ} (hu : u ^ 2 < 1 / 4) : tubeRadius u ≤ 1 := by
  have h : (Real.log (1 / 4 - u ^ 2))⁻¹ < 0 :=
    inv_lt_zero.2 (by linarith [log_quarter_sub_sq_lt hu])
  exact Real.sqrt_le_one.2 (by linarith)

/-- The part of the profile where the tube is flat. -/
theorem one_lt_tubeProfile_iff {s : ℝ} : 1 < tubeProfile s ↔ 1 / 2 < |s| := by
  rw [tubeProfile]
  rcases clampHalf_cases s with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h'] at h ⊢
    rw [sub_self, abs_zero, add_zero]
    refine iff_of_false (tubeRadius_le_one h).not_gt (not_lt.2 ?_)
    exact (abs_lt_of_sq_lt_sq (by linarith) (by norm_num)).le
  · rw [h, tubeRadius_of_sq_eq (by norm_num), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    constructor <;> intro h1 <;> linarith
  · rw [h, tubeRadius_of_sq_eq (by norm_num), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    constructor <;> intro h1 <;> linarith

/-- The Euler characteristic of two planes. -/
theorem isHomologyFinite_planes_two :
    IsHomologyFinite (planes 2) 2 ∧ eulerCharacteristic (planes 2) = 2 := by
  have hre : Continuous fun q : ℂ × ℝ => q.1.re := Complex.continuous_re.comp continuous_fst
  have hmem : ∀ q, q ∈ planes 2 ↔ q.1.re = 1 ∨ q.1.re = 2 := fun q => by
    rw [planes, mem_ofPred_eq, Fin.exists_fin_two]
    norm_num
  have hc : ∀ c : ℝ, ContractibleSpace {q : ℂ × ℝ | q.1.re = c} := fun c =>
    (convex_hyperplane (𝕜 := ℝ) (f := fun q : ℂ × ℝ => q.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).isLinear c).contractibleSpace
      ⟨(c, 0), by simp⟩
  have h1 : planes 2 ∩ {q | q.1.re < 3 / 2} = {q | q.1.re = 1} := by
    ext q
    simp only [mem_inter_iff, hmem, mem_ofPred_eq]
    constructor
    · rintro ⟨h | h, h'⟩ <;> linarith
    · intro h
      exact ⟨Or.inl h, by linarith⟩
  have h2 : planes 2 ∩ {q | 3 / 2 < q.1.re} = {q | q.1.re = 2} := by
    ext q
    simp only [mem_inter_iff, hmem, mem_ofPred_eq]
    constructor
    · rintro ⟨h | h, h'⟩ <;> linarith
    · intro h
      exact ⟨Or.inr h, by linarith⟩
  have h3 : planes 2 ∩ {q | q.1.re < 3 / 2} ∩ {q | 3 / 2 < q.1.re} = ∅ :=
    eq_empty_of_forall_notMem fun q hq =>
    lt_asymm (show q.1.re < 3 / 2 from hq.1.2) hq.2
  have := hc 1
  have := hc 2
  obtain ⟨h4, h5⟩ := isHomologyFinite_of_isOpen (K := planes 2) (N := 1)
    (isOpen_lt hre continuous_const) (isOpen_lt continuous_const hre)
    (fun q hq => ((hmem q).1 hq).imp (fun h => show q.1.re < 3 / 2 by rw [h]; norm_num)
      fun h => show 3 / 2 < q.1.re by rw [h]; norm_num)
    (by rw [h1]; exact isHomologyFinite_of_contractibleSpace)
    (by rw [h2]; exact isHomologyFinite_of_contractibleSpace)
    (by rw [h3]; exact isHomologyFinite_of_isEmpty.mono zero_le_one)
  refine ⟨h4, ?_⟩
  rw [h5, h3, h1, h2, eulerCharacteristic_of_isEmpty (X := ↥(∅ : Set (ℂ × ℝ))),
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace {q : ℂ × ℝ | q.1.re = 1},
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace {q : ℂ × ℝ | q.1.re = 2}]
  norm_num

variable {Ω U : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℂ × ℝ}

/-- If the model of the tube takes the place of two planes in a window, then the surface stays the
same outside a compact set, and in the window the Euler characteristic drops by two. -/
theorem exists_core_modelTube (hf : IsWindow Ω f) (h : f ⁻¹' U = planes 2) :
    ∃ B, IsCompact B ∧ B ⊆ range f ∧ implant f U modelTube \ B = U \ B ∧
      IsHomologyFinite ↥(implant f U modelTube ∩ range f) 4 ∧ IsHomologyFinite ↥(U ∩ range f) 4 ∧
      IsHomologyFinite ↥(implant f U modelTube ∩ Bᶜ ∩ range f) 4 ∧
      eulerCharacteristic ↥(U ∩ range f) =
        eulerCharacteristic ↥(implant f U modelTube ∩ range f) + 2 := by
  have hfo := hf.isOpenEmbedding
  have hi : ∀ {V M}, f ⁻¹' V = M → V ∩ range f = f '' M := fun h => by
    rw [← h, image_preimage_eq_inter_range]
  have hi' : f ⁻¹' implant f U modelTube = modelTube := Set.ext fun q => mem_implant hf.injective
  have hom : ∀ A : Set (ℂ × ℝ), A ≃ₜ ↥(f '' A) := hfo.isEmbedding.homeomorphImage
  -- the tube is flat outside a compact set
  let B₀ : Set (ℂ × ℝ) := {q | q.1.re ∈ Icc 1 2 ∧ ‖(⟨q.1.im, q.2⟩ : ℂ)‖ ≤ 1}
  have hw : Continuous fun q : ℂ × ℝ => ‖(⟨q.1.im, q.2⟩ : ℂ)‖ :=
    (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun q : ℂ × ℝ => (q.1.im, q.2))).norm
  have hB₀ : IsCompact B₀ := by
    refine (isCompact_closedBall (0 : ℂ × ℝ) 3).of_isClosed_subset ((isClosed_Icc.preimage
      (Complex.continuous_re.comp continuous_fst)).inter (isClosed_le hw continuous_const)) ?_
    rintro q ⟨⟨h1, h2⟩, h3⟩
    have h4 : |q.1.im| ≤ 1 := (Complex.abs_re_le_norm _).trans h3
    have h5 : |q.2| ≤ 1 := (Complex.abs_im_le_norm _).trans h3
    rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs]
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, by linarith⟩
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h1 : ∀ q ∉ B₀, q ∈ modelTube ↔ q ∈ planes 2 := fun q hq => by
    have h3 : (q.1.re - 3 / 2) ^ 2 = 1 / 4 ↔ q ∈ planes 2 := by
      rw [planes, mem_ofPred_eq, Fin.exists_fin_two, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        sq_eq_sq_iff_eq_or_eq_neg, or_comm]
      refine or_congr ?_ ?_ <;> rw [sub_eq_iff_eq_add] <;> norm_num
    rw [mem_modelTube_iff, h3]
    constructor
    · rintro (⟨h4, h5⟩ | h4)
      · have h6 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := q.1.re - 3 / 2) (b := 1 / 2) (by linarith)
          (by norm_num))
        exact absurd ⟨⟨by linarith, by linarith⟩, h5.trans_le (tubeRadius_le_one h4)⟩ hq
      · exact h4.1
    · intro h4
      refine Or.inr ⟨h4, ?_⟩
      by_contra! h5
      have h6 := abs_le.1 (abs_le_of_sq_le_sq (a := q.1.re - 3 / 2) (b := 1 / 2)
        ((h3.2 h4).trans_le (by norm_num)) (by norm_num))
      exact hq ⟨⟨by linarith, by linarith⟩, h5.le⟩
  have h2 : ↥(modelTube \ B₀) ≃ₜ ↥(neck ∩ Prod.snd ⁻¹' {t | 1 / 2 < |t|}) := by
    refine (SingularHomology.subspaceHomeomorph {q : modelTube | q.1 ∉ B₀} sdiff_subset fun q =>
      ⟨fun h => ⟨q.2, h⟩, fun h => h.2⟩).symm.trans ((modelTubeHomeomorph.subtype fun q => ?_).trans
      (SingularHomology.subspaceHomeomorph {q : neck | 1 / 2 < |q.1.2|} inter_subset_left fun q =>
        ⟨fun h => ⟨q.2, h⟩, fun h => h.2⟩))
    change q.1 ∉ B₀ ↔ 1 / 2 < |tubePlace q.1|
    rw [← one_lt_tubeProfile_iff, (clampHalf_tubePlace q.2).2, ← not_le, not_iff_not]
    have h3 : (q.1.1.re - 3 / 2) ^ 2 ≤ 1 / 4 :=
      (mem_modelTube_iff.1 q.2).elim (fun h => h.1.le) fun h => h.1.le
    have h4 := abs_le.1 (abs_le_of_sq_le_sq (a := q.1.1.re - 3 / 2) (b := 1 / 2)
      (h3.trans (by norm_num)) (by norm_num))
    exact and_iff_right ⟨by linarith, by linarith⟩
  obtain ⟨f₁, -⟩ := exists_isHomologyFinite_neck isHomologyFinite_ends
  obtain ⟨f₂, χ₂⟩ := exists_isHomologyFinite_neck (T := univ)
    ((isHomologyFinite_of_contractibleSpace (X := ℝ)).of_homeomorph (Homeomorph.Set.univ ℝ).symm)
  obtain ⟨f₃, χ₃⟩ := isHomologyFinite_planes_two
  rw [preimage_univ, inter_univ] at f₂ χ₂
  refine ⟨f '' B₀, hB₀.image hf.contDiff.continuous, image_subset_range f B₀, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    refine and_congr_left fun hp => ?_
    by_cases hpf : p ∈ range f
    · obtain ⟨q, rfl⟩ := hpf
      rw [mem_implant hf.injective, h1 q fun hq => hp (mem_image_of_mem f hq), ← h, mem_preimage]
    · exact mem_implant_of_notMem hpf
  · rw [hi hi']
    exact ((f₂.of_homeomorph modelTubeHomeomorph.symm).of_homeomorph (hom _)).mono (by omega)
  · rw [hi h]
    exact (f₃.of_homeomorph (hom _)).mono (by omega)
  · rw [inter_right_comm, hi hi', ← Set.sdiff_eq, ← image_sdiff hf.injective]
    exact ((f₁.of_homeomorph h2.symm).of_homeomorph (hom _)).mono (by omega)
  · rw [hi h, hi hi', ← eulerCharacteristic_eq_of_homeomorph (hom _),
      ← eulerCharacteristic_eq_of_homeomorph (hom _), χ₃,
      eulerCharacteristic_eq_of_homeomorph modelTubeHomeomorph, χ₂, zero_add]

/-- **A tube** lowers the Euler characteristic by two. -/
theorem eulerCharacteristic_implant_tube {N : ℕ} (hf : IsWindow Ω f) (h : f ⁻¹' U = planes 2)
    (hN : IsHomologyFinite ↥(implant f U tube) N) :
    eulerCharacteristic U = eulerCharacteristic ↥(implant f U tube) + 2 := by
  obtain ⟨e⟩ := (isotopicIn_tube.implant hf (U := U)).nonempty_homeomorph
  change _ ≃ₜ ↥(implant f U modelTube) at e
  obtain ⟨B, hB, hBf, hout, fA, fD, fI, hχ⟩ := exists_core_modelTube hf h
  rw [eulerCharacteristic_eq_of_homeomorph e]
  exact eulerCharacteristic_eq_add_two hf.isOpenEmbedding.isOpen_range hB.isClosed hBf hout
    (hN.of_homeomorph e) fA fD fI hχ

/-- **A tube** between two planes of the window of a line lowers the Euler characteristic by two. -/
theorem eulerCharacteristic_implant_tubedPlanes {N m i : ℕ} (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes (m + 1)) (hi : i < m)
    (hN : IsHomologyFinite ↥(implant f U (tubedPlanes (m + 1) i)) N) :
    eulerCharacteristic U = eulerCharacteristic ↥(implant f U (tubedPlanes (m + 1) i)) + 2 := by
  obtain ⟨g, hg, hgU, -, hgt, -⟩ := exists_partWindow hf h (j := i) (n := 1) hi
  have h1 := hgt 0 zero_lt_one
  rw [one_add_one_eq_two, tubedPlanes_two_zero, add_zero] at h1
  rw [← h1] at hN ⊢
  exact eulerCharacteristic_implant_tube hg hgU hN

/-- **A small handle** lowers the Euler characteristic by two. -/
theorem eulerCharacteristic_implant_handle {N : ℕ} (hf : IsWindow Ω f)
    (h : ∀ q, f q ∈ U ↔ q.2 = 0) (hN : IsHomologyFinite ↥(implant f U handle) N) :
    eulerCharacteristic U = eulerCharacteristic ↥(implant f U handle) + 2 := by
  obtain ⟨F, hF, hF2, -, hFi⟩ := exists_arch
  obtain ⟨e⟩ := (hFi.implant hf (U := U)).nonempty_homeomorph
  have h1 : f ⁻¹' U = {q | q.2 = 0} := Set.ext h
  rw [← h1, ← implant_comp hf.injective hF.injective] at e
  rw [← eulerCharacteristic_eq_of_homeomorph e]
  refine eulerCharacteristic_implant_tube (hF.comp hf.contDiff hf.injective hf.bijective_fderiv
    fun q _ => hf.range_subset ⟨q, rfl⟩) ?_ (hN.of_homeomorph e.symm)
  ext q
  rw [mem_preimage, comp_apply, h, hF2, planes, mem_ofPred_eq, Fin.exists_fin_two]
  norm_num

/-- **A small handle** on a plane of the window of a line lowers the Euler characteristic by two. -/
theorem eulerCharacteristic_implant_handledPlanes {N m i : ℕ} (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes m) (hi : i < m)
    (hN : IsHomologyFinite ↥(implant f U (handledPlanes m i)) N) :
    eulerCharacteristic U = eulerCharacteristic ↥(implant f U (handledPlanes m i)) + 2 := by
  obtain ⟨e, he, -, heU, hef⟩ := exists_planeWindow_handledPlanes hf h hi
  rw [← hef] at hN ⊢
  exact eulerCharacteristic_implant_handle he heU hN

end RefinedNotions.EmbeddedLocal
