/-
Charts carried to a sewn surface induce one orientation of it.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.DiscPaths
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.Seam

/-!
# The orientation of a sewn surface

The two surfaces are sewn so that the orientations given by their distinguished charts agree: a
small disc next to the centre of the first chart moves across the band to one next to the centre
of the second.  Hence charts that are joined to the distinguished chart of their own surface by
families of discs stay coherently oriented on the sewn surface.

## Main definitions

* `BorderedFloer.CodeGluing.lineDir`: the direction through a point of the vertical line `re = 1`.

## Main results

* `BorderedFloer.CodeGluing.IsSeam.discsJoinedIn_neck`: a disc crosses the band.
* `BorderedFloer.CodeGluing.IsSeam.areCoherentlyOriented`: the carried charts are coherently
  oriented.
-/

noncomputable section

open Set Metric Topology ComplexConjugate

namespace BorderedFloer.CodeGluing

/-- The point `1 + x i` of a vertical line is not the origin. -/
theorem one_add_mul_I_ne_zero (x : ℝ) : (1 + x * Complex.I : ℂ) ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

/-- The norm of `1 + x i`. -/
theorem norm_one_add_mul_I (x : ℝ) : ‖(1 + x * Complex.I : ℂ)‖ = √(1 + x ^ 2) := by
  simpa using Complex.norm_add_mul_I 1 x

/-- The direction of the point `1 + x i`. -/
def lineDir (x : ℝ) : Circle :=
  ⟨(1 + x * Complex.I) / ‖(1 + x * Complex.I : ℂ)‖,
    mem_sphere_zero_iff_norm.2 (by simp [one_add_mul_I_ne_zero x])⟩

/-- It depends continuously on the point. -/
theorem continuous_lineDir : Continuous lineDir := by
  refine Continuous.subtype_mk ?_ _
  exact Continuous.div (by fun_prop) (by fun_prop)
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (one_add_mul_I_ne_zero x))

/-- It determines the point. -/
theorem lineDir_injective : Function.Injective lineDir := fun x y h => by
  have e : (1 + x * Complex.I : ℂ) / ‖(1 + x * Complex.I : ℂ)‖ =
      (1 + y * Complex.I) / ‖(1 + y * Complex.I : ℂ)‖ := congrArg Subtype.val h
  have hn : ∀ v : ℝ, ‖(1 + v * Complex.I : ℂ)‖ ≠ 0 := fun v =>
    norm_ne_zero_iff.2 (one_add_mul_I_ne_zero v)
  have he := congrArg (fun w : ℂ => w.im / w.re) e
  simpa [Complex.div_ofReal_re, Complex.div_ofReal_im, div_mul_cancel₀ _ (hn _)] using he

/-- The disc beside the point `1 / 4` that the band gives. -/
def bentDisc (z : ℂ) : ℂ :=
  ((1 / 4 - z.im / 8 : ℝ) : ℂ) * (lineDir (z.re / 4) : ℂ)

/-- The coordinates of a point of the disc are small. -/
theorem abs_lt_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : |z.re| < 1 ∧ |z.im| < 1 :=
  ⟨(Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz),
    (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)⟩

/-- **The bent disc is a round one, up to a family of discs missing the origin.** -/
theorem discsJoinedIn_bentDisc :
    DiscsJoinedIn (ball (0 : ℂ) 1 \ {0}) bentDisc fun z => 1 / 4 + z / 16 := by
  -- a disc with the two coordinates `u`, `v` lies in the punctured disc
  have hW : ∀ u v : ℝ, u ∈ Ioo (0 : ℝ) (1 / 2) → |v| < 1 / 2 →
      (u + v * Complex.I : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := fun u v hu hv => by
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), fun h => ?_⟩
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hu.1.le, Real.norm_eq_abs]
      linarith [hu.2]
    · have := congrArg Complex.re (mem_singleton_iff.1 h)
      simp at this
      linarith [hu.1]
  have hco : ∀ u v : ℝ, (u + v * Complex.I : ℂ).re = u ∧ (u + v * Complex.I : ℂ).im = v :=
    fun u v => by simp
  -- the radius is straightened
  have hden : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, 1 ≤ 1 + s * (√(1 + x ^ 2) - 1) := fun s hs x => by
    nlinarith [hs.1, Real.one_le_sqrt.2 (by nlinarith : (1 : ℝ) ≤ 1 + x ^ 2)]
  let A : ℝ → ℂ → ℂ := fun s z =>
    ((1 / 4 - z.im / 8) / (1 + s * (√(1 + (z.re / 4) ^ 2) - 1)) : ℝ) +
      ((1 / 4 - z.im / 8) * (z.re / 4) / (1 + s * (√(1 + (z.re / 4) ^ 2) - 1)) : ℝ) * Complex.I
  have hA : DiscsJoinedIn (ball (0 : ℂ) 1 \ {0}) (A 0) (A 1) := by
    refine DiscsJoinedIn.of_family ?_ fun s hs => ⟨?_, ?_⟩
    · refine ContinuousOn.add ?_ (ContinuousOn.mul ?_ continuousOn_const) <;>
        refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop)
          (by fun_prop) fun p hp => ?_) <;>
        linarith [hden p.1 hp.1 (p.2.re / 4)]
    · intro z hz w hw e
      have hre := congrArg Complex.re e
      have him := congrArg Complex.im e
      simp only [A, (hco _ _).1] at hre
      simp only [A, (hco _ _).2] at him
      have hz' := abs_lt.1 (abs_lt_of_mem_ball hz).2
      have hdz := hden s hs (z.re / 4)
      rw [mul_div_right_comm, mul_div_right_comm _ (w.re / 4), ← hre] at him
      have h1 : z.re = w.re := by
        have := mul_left_cancel₀ (div_ne_zero (by linarith) (by linarith)) him
        linarith
      refine Complex.ext h1 ?_
      rw [h1] at hre hdz
      rw [div_left_inj' (by linarith)] at hre
      linarith
    · intro z hz
      obtain ⟨hx, hy⟩ := abs_lt_of_mem_ball hz
      rw [abs_lt] at hy
      have hd := hden s hs (z.re / 4)
      refine hW _ _ ⟨div_pos (by linarith) (by linarith), ?_⟩ ?_
      · rw [div_lt_iff₀ (by linarith)]
        nlinarith
      · rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 - z.im / 8 by linarith),
          abs_of_pos (show (0 : ℝ) < 1 + s * (√(1 + (z.re / 4) ^ 2) - 1) by linarith), abs_div,
          div_lt_iff₀ (by linarith)]
        norm_num
        nlinarith [abs_nonneg z.re]
  -- then it is made linear and round
  let B : ℝ → ℂ → ℂ := fun t z =>
    (1 / 4 - (1 + t) * z.im / 16 : ℝ) + (z.re / 4 * (1 / 4 - t * z.im / 8) : ℝ) * Complex.I
  have hB : DiscsJoinedIn (ball (0 : ℂ) 1 \ {0}) (B 0) (B 1) := by
    refine DiscsJoinedIn.of_family ?_ fun t ht => ⟨?_, ?_⟩
    · exact (show Continuous fun p : ℝ × ℂ => B p.1 p.2 by fun_prop).continuousOn
    · intro z hz w _ e
      have hre := congrArg Complex.re e
      have him := congrArg Complex.im e
      simp only [B, (hco _ _).1] at hre
      simp only [B, (hco _ _).2] at him
      have h1 : z.im = w.im :=
        mul_left_cancel₀ (by linarith [ht.1] : (1 + t) ≠ 0) (by linarith)
      refine Complex.ext ?_ h1
      rw [h1] at him
      have := abs_lt.1 (abs_lt_of_mem_ball hz).2
      rw [h1] at this
      have := mul_right_cancel₀ (show (1 / 4 - t * w.im / 8) ≠ 0 by nlinarith [ht.1, ht.2]) him
      linarith
    · intro z hz
      obtain ⟨hx, hy⟩ := abs_lt_of_mem_ball hz
      rw [abs_lt] at hy
      refine hW _ _ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩ ?_
      have hq : |1 / 4 - t * z.im / 8| ≤ 1 / 2 :=
        abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      nlinarith [abs_nonneg z.re, abs_nonneg (1 / 4 - t * z.im / 8)]
  have hbent : EqOn (A 1) bentDisc (ball 0 1) := fun z _ => by
    simp only [A, bentDisc, lineDir, norm_one_add_mul_I, one_mul, add_sub_cancel]
    push_cast
    field_simp
  have hAB : EqOn (A 0) (B 1) (ball 0 1) := fun z _ => by
    simp only [A, B]
    push_cast
    ring
  have hround : DiscsJoinedIn (ball (0 : ℂ) 1 \ {0}) (fun z => 1 / 4 + z / 16)
      fun z => 1 / 4 +
        ((⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩ : Circle) : ℂ) * z / 16 := by
    refine discsJoinedIn_turn (d := fun z : ℂ => 1 / 4 + z / 16) (by fun_prop)
      (fun z _ w _ e => by simpa using e) (fun z hz => ?_) _
    obtain ⟨hx, hy⟩ := abs_lt_of_mem_ball hz
    rw [abs_lt] at hx hy
    have := hW (1 / 4 + z.re / 16) (z.im / 16) ⟨by linarith, by linarith⟩
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    convert this using 1
    apply Complex.ext <;> simp
  refine (hA.symm.congr hbent hAB).trans (hB.symm.trans (hround.symm.congr ?_ fun _ _ => rfl))
  intro z _
  apply Complex.ext <;> simp [B] <;> ring

variable {M₁ M₂ Y : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace Y]

namespace IsSeam

variable {S₁ : Set M₁} {c₁ : OpenPartialHomeomorph S₁ ℂ} {S₂ : Set M₂}
  {c₂ : OpenPartialHomeomorph S₂ ℂ} {σ₁ : M₁ → Y} {σ₂ : M₂ → Y} {N : Circle × ℝ → Y}
  (h : IsSeam S₁ c₁ S₂ c₂ σ₁ σ₂ N)

include h

/-- The punctured disc of the first chart, carried to the sewn surface. -/
theorem map_radial {f g : ℂ → ℂ} (H : DiscsJoinedIn (ball (0 : ℂ) 1 \ {0}) f g) :
    DiscsJoinedIn (sewn c₁ c₂ σ₁ σ₂ N) (fun z => σ₁ (radial c₁ (2 * f z)))
      (fun z => σ₁ (radial c₁ (2 * g z))) := by
  have hlt : ∀ w ∈ ball (0 : ℂ) 1 \ {0}, 2 * w ∈ ball (0 : ℂ) 2 ∧
      radial c₁ (2 * w) ∈ S₁ \ {centre c₁} := fun w hw => by
    have h2 : ‖2 * w‖ < 2 := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.1 hw.1]
    exact ⟨mem_ball_zero_iff.2 h2, radial_mem_diff h.target_left h2
      (mul_ne_zero two_ne_zero hw.2)⟩
  refine H.map (σ := fun w => σ₁ (radial c₁ (2 * w)))
    (h.continuousOn_left.comp ((continuousOn_radial h.target_left).comp
      (continuous_const.mul continuous_id).continuousOn fun w hw => (hlt w hw).1)
        fun w hw => (hlt w hw).2) (fun v hv w hw e => ?_)
    fun w hw => .inl (.inl (mem_image_of_mem _ (hlt w hw).2))
  exact mul_left_cancel₀ two_ne_zero (injOn_radial h.target_left (hlt v hv).1 (hlt w hw).1
    (h.injOn_left (hlt v hv).2 (hlt w hw).2 e))

/-- **A disc crosses the band**: the reference discs of the two sides are joined. -/
theorem discsJoinedIn_neck : DiscsJoinedIn (sewn c₁ c₂ σ₁ σ₂ N)
    (fun z => σ₁ (radial c₁ (1 / 2 + z / 8)))
    (fun z => σ₂ (radial c₂ (Complex.I / 2 + z / 8))) := by
  -- the disc moving along the band
  let D : ℝ → ℂ → Y := fun s z => N (lineDir (z.re / 4), (2 * s - 1) / 2 + z.im / 4)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      (2 * s - 1) / 2 + z.im / 4 ∈ Icc (-1 : ℝ) 1 := fun s hs z hz => by
    have := abs_lt.1 (abs_lt_of_mem_ball hz).2
    constructor <;> linarith [hs.1, hs.2]
  have hD : DiscsJoinedIn (sewn c₁ c₂ σ₁ σ₂ N) (D 0) (D 1) := by
    refine DiscsJoinedIn.of_family ?_ fun s hs => ⟨fun z hz w hw e => ?_, fun z hz => ?_⟩
    · exact h.continuousOn_neck.comp (f := fun p : ℝ × ℂ =>
        (lineDir (p.2.re / 4), (2 * p.1 - 1) / 2 + p.2.im / 4))
        ((continuous_lineDir.comp (by fun_prop)).prodMk (by fun_prop)).continuousOn
        fun p hp => ⟨mem_univ _, hmem p.1 hp.1 p.2 hp.2⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1
        (h.injOn_neck ⟨mem_univ _, hmem s hs z hz⟩ ⟨mem_univ _, hmem s hs w hw⟩ e)
      exact Complex.ext (by linarith [lineDir_injective e1]) (by linarith)
    · exact h.neck_mem_sewn (hmem s hs z hz)
  have h0 : EqOn (D 0) (fun z => σ₁ (radial c₁ (2 * bentDisc z))) (ball 0 1) := fun z hz => by
    have := abs_lt.1 (abs_lt_of_mem_ball hz).2
    show N (_, _) = _
    rw [h.neck_neg _ _ ⟨by linarith, by linarith⟩]
    simp only [bentDisc]
    congr 2
    push_cast
    ring
  have h1 : EqOn (D 1) (fun z => σ₂ (radial c₂ (2 * (Complex.I * bentDisc (-z)))))
      (ball 0 1) := fun z hz => by
    have := abs_lt.1 (abs_lt_of_mem_ball hz).2
    show N (_, _) = _
    rw [h.neck_pos _ _ ⟨by linarith, by linarith⟩]
    simp only [bentDisc, turnSide, lineDir]
    congr 2
    simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.neg_re, Complex.neg_im, neg_div, norm_one_add_mul_I, neg_sq]
    push_cast
    ring
  have hm : DiscsJoinedIn (ball (0 : ℂ) 1 \ {0}) (fun z => Complex.I * bentDisc (-z))
      (fun z => Complex.I * (1 / 4 + -z / 16)) := by
    let q : Circle := ⟨-1, mem_sphere_zero_iff_norm.2 (by norm_num)⟩
    have hneg : (q : ℂ) = -1 := rfl
    refine ((discsJoinedIn_bentDisc.comp_turn q).map
      (T' := ball (0 : ℂ) 1 \ {0}) (σ := fun w => Complex.I * w)
      (continuous_const.mul continuous_id).continuousOn
      (mul_right_injective₀ Complex.I_ne_zero).injOn fun w hw =>
        ⟨by simpa [mem_ball_zero_iff] using hw.1, by simpa using hw.2⟩).congr ?_ ?_
    all_goals intro z _; simp [hneg]
  have hmt : MapsTo (fun z : ℂ => Complex.I / 4 + z / 16) (ball 0 1) (ball 0 1 \ {0}) := by
    intro z hz
    have hz1 := mem_ball_zero_iff.1 hz
    have h4 : ‖Complex.I / 4‖ = 1 / 4 := by simp
    have h16 : ‖z / 16‖ = ‖z‖ / 16 := by simp
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt (by rw [h4, h16]; linarith)),
      fun e => ?_⟩
    have e' := congrArg norm (eq_neg_of_add_eq_zero_left (mem_singleton_iff.1 e))
    rw [norm_neg, h4, h16] at e'
    linarith
  have ht : DiscsJoinedIn (ball (0 : ℂ) 1 \ {0}) (fun z => Complex.I / 4 + z / 16)
      (fun z => Complex.I * (1 / 4 + -z / 16)) :=
    (discsJoinedIn_turn (d := fun z : ℂ => Complex.I / 4 + z / 16) (by fun_prop)
      (fun z _ w _ e => by simpa using e) hmt
        ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩).congr (fun _ _ => rfl)
        fun z _ => by show _ + -Complex.I * z / 16 = _; ring
  have h2 := h.symm.map_radial (hm.trans ht.symm)
  rw [IsSeam.sewn_symm] at h2
  refine ((h.map_radial discsJoinedIn_bentDisc).symm.congr (fun z _ => ?_) fun z hz =>
    (h0 hz).symm).trans (hD.trans (h2.congr (fun z hz => (h1 hz).symm) fun z _ => ?_))
  all_goals exact congrArg _ (congrArg _ (by ring))

variable [T1Space M₁]

/-- A chart of the first surface joined to the distinguished one is joined, once shrunk off the
centre and carried over, to the reference disc in any direction. -/
theorem discsJoinedIn_left {c : OpenPartialHomeomorph S₁ ℂ}
    (hc : ∃ f : ℝ → ℂ → M₁, ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, InjOn (f t) (ball 0 1) ∧ MapsTo (f t) (ball 0 1) S₁) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f 0 z = ((c.symm z : S₁) : M₁) ∧ f 1 z = ((c₁.symm z : S₁) : M₁))
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hmiss : ∀ z ∈ ball (0 : ℂ) 1, ((c.symm ((ε : ℂ) * z) : S₁) : M₁) ≠ centre c₁) (u : Circle) :
    DiscsJoinedIn (sewn c₁ c₂ σ₁ σ₂ N) (fun z => σ₁ ((c.symm ((ε : ℂ) * z) : S₁) : M₁))
      (fun z => σ₁ (radial c₁ ((u : ℂ) / 2 + z / 8))) := by
  obtain ⟨f, hf, hi, he⟩ := hc
  have hm0 : ∀ z ∈ ball (0 : ℂ) 1, (ε : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    simpa using add_mul_mem_ball hε.1 (a := 0) (by simpa using hε.2) hz
  have hb : ‖(u : ℂ) / 4‖ = 1 / 4 := by simp [Circle.norm_coe]
  have hmb : ∀ z ∈ ball (0 : ℂ) 1,
      (u : ℂ) / 4 + ((1 / 16 : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 ∧
        (u : ℂ) / 4 + ((1 / 16 : ℝ) : ℂ) * z ≠ 0 := fun z hz => by
    refine ⟨add_mul_mem_ball (by norm_num) (by rw [hb]; norm_num) hz, fun e => ?_⟩
    have e' := congrArg norm (eq_neg_of_add_eq_zero_left e)
    rw [norm_neg, norm_mul, Complex.norm_real, hb, Real.norm_of_nonneg (by norm_num)] at e'
    linarith [mem_ball_zero_iff.1 hz]
  have hrad : ∀ z, (u : ℂ) / 4 + ((1 / 16 : ℝ) : ℂ) * z = ((u : ℂ) / 2 + z / 8) / 2 := fun z => by
    push_cast
    ring
  have H := discsJoinedIn_diff_singleton (x₀ := centre c₁) hf hi hε.1 (a := 0)
    (by simpa using hε.2) (fun z hz => by rw [zero_add, (he _ (hm0 z hz)).1]; exact hmiss z hz)
    (b := (u : ℂ) / 4) (τ := 1 / 16) (by norm_num) (by rw [hb]; norm_num)
    fun z hz => by
      rw [(he _ (hmb z hz).1).2]
      exact fun e => (hmb z hz).2 (c₁.symm.injOn (show _ ∈ c₁.target by
        rw [h.target_left]; exact (hmb z hz).1) (show (0 : ℂ) ∈ c₁.target by
        rw [h.target_left]; exact mem_ball_self one_pos) (Subtype.ext e))
  refine (H.map h.continuousOn_left h.injOn_left fun x hx =>
    Or.inl (Or.inl (mem_image_of_mem σ₁ hx))).congr (fun z hz => ?_) fun z hz => ?_
  · show σ₁ (f 0 (0 + _)) = _
    rw [zero_add, (he _ (hm0 z hz)).1]
  · show σ₁ (f 1 _) = _
    rw [(he _ (hmb z hz).1).2, hrad z]
    rfl

variable [T1Space M₂]

/-- **Carried charts are coherently oriented**: it is enough that each is joined to the
distinguished chart of its own surface. -/
theorem areCoherentlyOriented {n : ℕ}
    {cc : Fin n → OpenPartialHomeomorph (sewn c₁ c₂ σ₁ σ₂ N) ℂ}
    (hcc : ∀ p,
      (∃ (c : OpenPartialHomeomorph S₁ ℂ) (ε : ℝ), ε ∈ Ioc (0 : ℝ) 1 ∧
        (∀ z ∈ ball (0 : ℂ) 1, ((c.symm ((ε : ℂ) * z) : S₁) : M₁) ≠ centre c₁ ∧
          (((cc p).symm z : sewn c₁ c₂ σ₁ σ₂ N) : Y) =
            σ₁ ((c.symm ((ε : ℂ) * z) : S₁) : M₁)) ∧
        ∃ f : ℝ → ℂ → M₁,
          ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, InjOn (f t) (ball 0 1) ∧ MapsTo (f t) (ball 0 1) S₁) ∧
          ∀ z ∈ ball (0 : ℂ) 1, f 0 z = ((c.symm z : S₁) : M₁) ∧
            f 1 z = ((c₁.symm z : S₁) : M₁)) ∨
      (∃ (c : OpenPartialHomeomorph S₂ ℂ) (ε : ℝ), ε ∈ Ioc (0 : ℝ) 1 ∧
        (∀ z ∈ ball (0 : ℂ) 1, ((c.symm ((ε : ℂ) * z) : S₂) : M₂) ≠ centre c₂ ∧
          (((cc p).symm z : sewn c₁ c₂ σ₁ σ₂ N) : Y) =
            σ₂ ((c.symm ((ε : ℂ) * z) : S₂) : M₂)) ∧
        ∃ f : ℝ → ℂ → M₂,
          ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, InjOn (f t) (ball 0 1) ∧ MapsTo (f t) (ball 0 1) S₂) ∧
          ∀ z ∈ ball (0 : ℂ) 1, f 0 z = ((c.symm z : S₂) : M₂) ∧
            f 1 z = ((c₂.symm z : S₂) : M₂))) :
    HeegaardFloer.AreCoherentlyOriented cc := by
  have key : ∀ p, DiscsJoinedIn (sewn c₁ c₂ σ₁ σ₂ N)
      (fun z => (((cc p).symm z : sewn c₁ c₂ σ₁ σ₂ N) : Y))
      (fun z => σ₁ (radial c₁ (1 / 2 + z / 8))) := fun p => by
    rcases hcc p with ⟨c, ε, hε, hc, hf⟩ | ⟨c, ε, hε, hc, hf⟩
    · refine (h.discsJoinedIn_left hf hε (fun z hz => (hc z hz).1) 1).congr
        (fun z hz => (hc z hz).2.symm) fun z _ => ?_
      simp
    · have H := h.symm.discsJoinedIn_left hf hε (fun z hz => (hc z hz).1)
        ⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩
      rw [IsSeam.sewn_symm] at H
      exact (H.congr (fun z hz => (hc z hz).2.symm) fun _ _ => rfl).trans
        h.discsJoinedIn_neck.symm
  exact fun p q => ((key p).trans (key q).symm).exists_family

end IsSeam

end BorderedFloer.CodeGluing
