import Canon.Lemmas.DecompositionSpace.BingWhitehead.Band
import Canon.Lemmas.DecompositionSpace.BingWhitehead.Shrink

/-!
# Models of the Bing double and of the Whitehead double

In the solid torus over the closed unit disc we give the two components of a Bing double and the
two Whitehead doubles (one for each sign of the clasp) by explicit maps, and their ramified forms
by parallel copies. They are embeddings into the interior, with open interiors and disjoint
images, and of the shapes for which Bing–Whitehead towers shrink.
-/

open Set Function Metric Topology
open scoped Real ComplexConjugate

namespace BingWhitehead

noncomputable section

/-- The radius in the band at a point of the disc. -/
def bandRadius (x : ℂ) : ℝ := 1 / 4 + x.re / 16

theorem bandRadius_mem {x : ℂ} (hx : ‖x‖ ≤ 1) : bandRadius x ∈ Icc (3 / 16 : ℝ) (5 / 16) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((Complex.abs_re_le_norm x).trans hx)
  exact ⟨by unfold bandRadius; linarith, by unfold bandRadius; linarith⟩

/-- The rotation of the discs at height `θ`. -/
def bandTurn (ω : Circle) (s θ : ℝ) : ℂ := ω * Circle.exp (s * θ)

theorem norm_bandTurn (ω : Circle) (s θ : ℝ) : ‖bandTurn ω s θ‖ = 1 := by
  rw [bandTurn, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one]

theorem bandTurn_ne_zero (ω : Circle) (s θ : ℝ) : bandTurn ω s θ ≠ 0 := by
  intro h
  simpa [h] using norm_bandTurn ω s θ

theorem continuous_bandTurn (ω : Circle) (s : ℝ) : Continuous (bandTurn ω s) := by
  unfold bandTurn
  fun_prop

/-- The band over `[u, v]` before its periodic extension: a point of the plane of the band with
its height. -/
def bandLift (u v : ℝ) (x : ℂ) (t : ℝ) : ℂ × ℝ :=
  (⟨(Band.plane u v (bandRadius x) t).1, x.im / 16⟩, (Band.plane u v (bandRadius x) t).2)

variable {u v : ℝ}

theorem continuous_bandLift : Continuous fun p : ℂ × ℝ => bandLift u v p.1 p.2 := by
  have h : Continuous fun p : ℂ × ℝ => Band.plane u v (bandRadius p.1) p.2 :=
    Band.continuous_plane.comp (Continuous.prodMk (f := fun p : ℂ × ℝ => bandRadius p.1)
      (by unfold bandRadius; fun_prop) continuous_snd)
  exact ((Complex.equivRealProdCLM.symm.continuous.comp
    (h.fst.prodMk (by fun_prop : Continuous fun p : ℂ × ℝ => p.1.im / 16))).prodMk h.snd)

theorem bandLift_zero_eq_one (x : ℂ) : bandLift u v x 0 = bandLift u v x 1 := by
  simp only [bandLift, Band.plane_zero_eq_one]

theorem norm_bandLift_fst_lt {x : ℂ} (hx : ‖x‖ ≤ 1) (t : ℝ) :
    ‖(bandLift u v x t).1‖ < 1 := by
  obtain ⟨h1, h2⟩ := bandRadius_mem hx
  have h3 : |x.im| ≤ 1 := (Complex.abs_im_le_norm x).trans hx
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  show |Band.across u v (bandRadius x) t| + |x.im / 16| < 1
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
  linarith [Band.abs_across_le (u := u) (v := v) (r := bandRadius x) (by linarith) t]

variable (u v)

/-- The band over `[u, v]` as a map of the solid torus, with turning rate `s`. -/
def band (ω : Circle) (s : ℝ) : C(SolidTorus ℂ, SolidTorus ℂ) where
  toFun p :=
    let L := Periodic.lift (f := fun t => bandLift u v p.1 (Int.fract t))
      (fun t => by simp only [Int.fract_add_one]) p.2
    (⟨bandTurn ω s L.2 * L.1, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, norm_bandTurn, one_mul]
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective p.2
      simp only [L]
      rw [← ht]
      exact (norm_bandLift_fst_lt (norm_fst_le p) (Int.fract t)).le)⟩, (L.2 : UnitAddCircle))
  continuous_toFun := by
    let G : closedBall (0 : ℂ) 1 × ℝ → ℂ × ℝ := fun p => bandLift u v p.1 (Int.fract p.2)
    have hG : Continuous G := ContinuousOn.comp_fract'
      (f := fun (x : closedBall (0 : ℂ) 1) t => bandLift u v x t)
      (continuous_bandLift.comp (continuous_subtype_val.prodMap continuous_id)).continuousOn
      (fun x => bandLift_zero_eq_one _)
    rw [← (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff]
    exact Continuous.prodMk (Continuous.subtype_mk
      (((continuous_bandTurn ω s).comp hG.snd).mul hG.fst) _)
        ((AddCircle.continuous_mk' 1).comp hG.snd)

variable {u v}

theorem band_apply (ω : Circle) (s : ℝ) (x : closedBall (0 : ℂ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((band u v ω s (x, t)).1 : ℂ) = bandTurn ω s (bandLift u v x t).2 * (bandLift u v x t).1 ∧
      (band u v ω s (x, t)).2 = ((bandLift u v x t).2 : UnitAddCircle) := by
  have h : bandLift u v x (Int.fract t) = bandLift u v x t := by
    rcases ht.2.lt_or_eq with h | rfl
    · rw [Int.fract_eq_self.2 ⟨ht.1, h⟩]
    · rw [Int.fract_one, bandLift_zero_eq_one]
  rw [← h]
  exact ⟨rfl, rfl⟩

/-- Every point of the solid torus has a parameter in `[0, 1)`. -/
theorem exists_param (p : SolidTorus ℂ) : ∃ t ∈ Ico (0 : ℝ) 1, p = (p.1, (t : UnitAddCircle)) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective p.2
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, Prod.ext rfl ?_⟩
  have h0 : (((⌊t⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊t⌋, zsmul_one _⟩
  show p.2 = ((Int.fract t : ℝ) : UnitAddCircle)
  rw [Int.fract, AddCircle.coe_sub, h0, sub_zero]
  exact ht.symm

theorem band_mem_interior (ω : Circle) (s : ℝ) (p : SolidTorus ℂ) :
    band u v ω s p ∈ torusInterior ℂ := by
  obtain ⟨t, ht, hp⟩ := exists_param p
  rw [hp]
  show ‖((band u v ω s (p.1, t)).1 : ℂ)‖ < 1
  rw [(band_apply ω s p.1 (Ico_subset_Icc_self ht)).1, norm_mul, norm_bandTurn, one_mul]
  exact norm_bandLift_fst_lt (norm_fst_le p) t

theorem isFolded_band (hL : 1 / 2 ≤ v - u) (ω : Circle) (s : ℝ) :
    IsFolded (band u v ω s) u v (1 / 8) := by
  refine ⟨fun x t => (bandLift u v x t).2, fun x t ht => ⟨(band_apply ω s x ht).2, ?_, ?_⟩⟩
  all_goals obtain ⟨h1, h2⟩ := bandRadius_mem (mem_closedBall_zero_iff.1 x.2)
  · obtain ⟨h3, h4⟩ := Band.stretch_mem_Icc hL (r := bandRadius x) (by linarith) (tent u v t)
    exact ⟨le_trans (by linarith) h3, le_trans h4 (by linarith)⟩
  · intro q hq
    have hfix := Band.stretch_mid (r := bandRadius x) (by linarith) hq
    exact ⟨fun h => (Band.stretch_mono (by linarith) h).trans_eq hfix,
      fun h => hfix.symm.trans_le (Band.stretch_mono (by linarith) h)⟩

theorem isOpen_image_band (hL : 1 / 2 ≤ v - u) (ω : Circle) (s : ℝ) :
    IsOpen (band u v ω s '' torusInterior ℂ) := by
  let G : Set (ℂ × ℝ) := {w | ‖(⟨16 * (Band.gauge u v (w.1.re, w.2) - 1 / 4),
    16 * w.1.im⟩ : ℂ)‖ < 1}
  have hG : IsOpen G := by
    refine isOpen_lt (continuous_norm.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk ?_ (by fun_prop : Continuous fun w : ℂ × ℝ => 16 * w.1.im))))
      continuous_const
    exact continuous_const.mul ((Band.continuous_gauge.comp (by fun_prop)).sub continuous_const)
  let twist : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun w => (bandTurn ω s w.2 * w.1, w.2)
      invFun := fun w => ((bandTurn ω s w.2)⁻¹ * w.1, w.2)
      left_inv := fun w => Prod.ext (inv_mul_cancel_left₀ (bandTurn_ne_zero ω s w.2) w.1) rfl
      right_inv := fun w => Prod.ext (mul_inv_cancel_left₀ (bandTurn_ne_zero ω s w.2) w.1) rfl
      continuous_toFun :=
        ((continuous_bandTurn ω s).comp continuous_snd).mul continuous_fst |>.prodMk continuous_snd
      continuous_invFun :=
        (((continuous_bandTurn ω s).comp continuous_snd).inv₀ fun w => bandTurn_ne_zero ω s w.2).mul
          continuous_fst |>.prodMk continuous_snd }
  have hq : IsOpenMap (fun w : ℂ × ℝ => (w.1, (w.2 : UnitAddCircle))) :=
    IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe
  have hO := (hq _ (twist.isOpenMap _ hG)).preimage
    (continuous_subtype_val.prodMap continuous_id :
      Continuous fun p : SolidTorus ℂ => ((p.1 : ℂ), p.2))
  refine (congrArg IsOpen ?_).mpr hO
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, hyt⟩ := exists_param y
    obtain ⟨ha, hb⟩ := band_apply (u := u) (v := v) ω s y.1 (Ico_subset_Icc_self ht)
    refine ⟨twist (bandLift u v y.1 t), mem_image_of_mem _ ?_, ?_⟩
    · show ‖(⟨16 * (Band.gauge u v (Band.plane u v (bandRadius y.1) t) - 1 / 4),
        16 * ((y.1 : ℂ).im / 16)⟩ : ℂ)‖ < 1
      rw [Band.gauge_plane hL (by linarith [(bandRadius_mem (norm_fst_le y)).1])]
      have he : (⟨16 * (bandRadius y.1 - 1 / 4), 16 * ((y.1 : ℂ).im / 16)⟩ : ℂ) = y.1 := by
        apply Complex.ext <;> simp [bandRadius] <;> ring
      rw [he]
      exact hy
    · rw [hyt]
      exact Prod.ext ha.symm hb.symm
  · rintro ⟨w, ⟨z, hz, rfl⟩, hzp⟩
    set g := Band.gauge u v (z.1.re, z.2)
    set x : ℂ := ⟨16 * (g - 1 / 4), 16 * z.1.im⟩
    have hx : ‖x‖ < 1 := hz
    have hgp : bandRadius x = g := by
      show 1 / 4 + 16 * (g - 1 / 4) / 16 = g
      ring
    have hgpos : 0 < g := by
      have := (bandRadius_mem hx.le).1
      rw [hgp] at this
      linarith
    obtain ⟨t, ht, htp⟩ := Band.exists_plane_eq hL (z.1.re, z.2) hgpos
    have hl : bandLift u v x t = z := by
      simp only [bandLift, hgp]
      rw [htp]
      refine Prod.ext (Complex.ext rfl ?_) rfl
      show 16 * z.1.im / 16 = z.1.im
      ring
    obtain ⟨h1, h2⟩ :=
      band_apply (u := u) (v := v) ω s ⟨x, mem_closedBall_zero_iff.2 hx.le⟩ ht
    refine ⟨(⟨x, mem_closedBall_zero_iff.2 hx.le⟩, t), hx, ?_⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hzp
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [h1, hl]; exact e1
    · rw [h2, hl]; exact e2

/-- Two points of bands with the same image: their heights differ by an integer and their rotated
plane coordinates agree. -/
theorem band_eq_band {u' v' : ℝ} {ω ω' : Circle} {s s' : ℝ} {x x' : closedBall (0 : ℂ) 1}
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : band u v ω s (x, t) = band u' v' ω' s' (x', t')) :
    (∃ n : ℤ, (bandLift u' v' x' t').2 = (bandLift u v x t).2 + n) ∧
      bandTurn ω s (bandLift u v x t).2 * (bandLift u v x t).1 =
        bandTurn ω' s' (bandLift u' v' x' t').2 * (bandLift u' v' x' t').1 := by
  obtain ⟨a1, a2⟩ := band_apply (u := u) (v := v) ω s x ht
  obtain ⟨b1, b2⟩ := band_apply (u := u') (v := v') ω' s' x' ht'
  refine ⟨DegreeOne.exists_int_of_coe_eq ?_, ?_⟩
  · rw [← a2, ← b2, h]
  · rw [← a1, ← b1, h]

/-- If two sheets meet at a right angle then both points lie on the turns. -/
theorem height_of_quarter {u' v' : ℝ} (hL : 1 / 2 ≤ v - u) (hL' : 1 / 2 ≤ v' - u')
    {x x' : ℂ} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (t t' : ℝ)
    (h : (bandLift u v x t).1 = Complex.I * (bandLift u' v' x' t').1) :
    ((bandLift u v x t).2 = v + bandRadius x / 4 ∨ (bandLift u v x t).2 = u - bandRadius x / 4) ∧
      ((bandLift u' v' x' t').2 = v' + bandRadius x' / 4 ∨
        (bandLift u' v' x' t').2 = u' - bandRadius x' / 4) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [bandLift, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hre him
  have key : ∀ {a b : ℝ} {y : ℂ}, 1 / 2 ≤ b - a → ‖y‖ ≤ 1 → ∀ τ : ℝ,
      |(Band.plane a b (bandRadius y) τ).1| ≤ 1 / 16 →
      (bandLift a b y τ).2 = b + bandRadius y / 4 ∨
        (bandLift a b y τ).2 = a - bandRadius y / 4 := by
    intro a b y hab hy τ hP
    have hr := (bandRadius_mem hy).1
    have hg := Band.gauge_plane (t := τ) hab (r := bandRadius y) (by linarith)
    simp only [bandLift]
    unfold Band.gauge at hg
    rcases max_choice |(Band.plane a b (bandRadius y) τ).1|
      (max (4 * ((Band.plane a b (bandRadius y) τ).2 - b))
        (4 * (a - (Band.plane a b (bandRadius y) τ).2))) with h1 | h1
    · rw [h1] at hg; linarith
    · rw [h1] at hg
      rcases max_choice (4 * ((Band.plane a b (bandRadius y) τ).2 - b))
        (4 * (a - (Band.plane a b (bandRadius y) τ).2)) with h2 | h2 <;> rw [h2] at hg
      · left; linarith
      · right; linarith
  have hsmall : ∀ {y : ℂ}, ‖y‖ ≤ 1 → |y.im / 16| ≤ 1 / 16 := by
    intro y hy
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
    linarith [(Complex.abs_im_le_norm y).trans hy]
  refine ⟨key hL hx t ?_, key hL' hx' t' ?_⟩
  · rw [hre, show 0 * (Band.plane u' v' (bandRadius x') t').1 - 1 * (x'.im / 16) = -(x'.im / 16)
      by ring, abs_neg]
    exact hsmall hx'
  · rw [show (Band.plane u' v' (bandRadius x') t').1 = x.im / 16 by rw [him]; ring]
    exact hsmall hx

/-- A band over at most a full turn is injective as soon as it does not meet its translates. -/
theorem band_injective (hL : 1 / 2 ≤ v - u) (ω : Circle) (s : ℝ)
    (h0 : ∀ (x x' : closedBall (0 : ℂ) 1) (t t' : ℝ) (n : ℤ),
      (bandLift u v x' t').2 = (bandLift u v x t).2 + n →
      bandTurn ω s (bandLift u v x t).2 * (bandLift u v x t).1 =
        bandTurn ω s (bandLift u v x' t').2 * (bandLift u v x' t').1 → n = 0) :
    Injective (band u v ω s) := by
  intro p p' h
  obtain ⟨t, ht, hp⟩ := exists_param p
  obtain ⟨t', ht', hp'⟩ := exists_param p'
  rw [hp, hp'] at h
  obtain ⟨⟨n, hn⟩, he⟩ := band_eq_band (Ico_subset_Icc_self ht) (Ico_subset_Icc_self ht') h
  have hn0 := h0 _ _ _ _ n hn he
  subst hn0
  rw [Int.cast_zero, add_zero] at hn
  rw [hn] at he
  have h1 := mul_left_cancel₀ (bandTurn_ne_zero _ _ _) he
  obtain ⟨hP, hI⟩ := Complex.ext_iff.1 h1
  have hplane : Band.plane u v (bandRadius p.1) t = Band.plane u v (bandRadius p'.1) t' :=
    Prod.ext hP hn.symm
  have hr : bandRadius p.1 = bandRadius p'.1 := by
    have a := Band.gauge_plane (t := t) hL (r := bandRadius p.1)
      (by linarith [(bandRadius_mem (norm_fst_le p)).1])
    have b := Band.gauge_plane (t := t') hL (r := bandRadius p'.1)
      (by linarith [(bandRadius_mem (norm_fst_le p')).1])
    rw [← a, hplane, b]
  have hx : p.1 = p'.1 := by
    refine Subtype.ext (Complex.ext ?_ ?_)
    · simp only [bandRadius] at hr; linarith
    · simp only [bandLift] at hI; linarith
  rw [← hr] at hplane
  have htt := Band.plane_injective hL (by linarith [(bandRadius_mem (norm_fst_le p)).1]) ht ht'
    hplane
  rw [hp, hp', hx, htt]

/-! ### Bing doubles -/

/-- The multiplication by `i` as an element of the circle. -/
def quarter : Circle := Circle.exp (π / 2)

theorem coe_quarter : (quarter : ℂ) = Complex.I := by
  rw [quarter, Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- The two components of the Bing double. -/
def bingComponent : Bool → C(SolidTorus ℂ, SolidTorus ℂ)
  | false => band 0 (1 / 2) 1 0
  | true => band (1 / 2) 1 quarter 0

theorem bingComponent_injective (b : Bool) : Injective (bingComponent b) := by
  have key : ∀ {a c : ℝ}, c - a = 1 / 2 → ∀ (ω : Circle), Injective (band a c ω 0) := by
    intro a c hac ω
    refine band_injective hac.ge ω 0 fun x x' t t' n hn _ => ?_
    have hb : ∀ (y : closedBall (0 : ℂ) 1) (τ : ℝ),
        (bandLift a c y τ).2 ∈ Icc (a - 1 / 8) (c + 1 / 8) := by
      intro y τ
      obtain ⟨h1, h2⟩ := bandRadius_mem (mem_closedBall_zero_iff.1 y.2)
      obtain ⟨h3, h4⟩ := Band.stretch_mem_Icc (u := a) (v := c) hac.ge (r := bandRadius y)
        (by linarith) (tent a c τ)
      exact ⟨le_trans (by linarith) h3, le_trans h4 (by linarith)⟩
    obtain ⟨a1, a2⟩ := hb x t
    obtain ⟨b1, b2⟩ := hb x' t'
    have h1 : (n : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < n := by linarith
    norm_cast at h1 h2
    omega
  cases b <;> exact key (by norm_num) _

theorem disjoint_bingComponent :
    Disjoint (range (bingComponent false)) (range (bingComponent true)) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
  obtain ⟨t, ht, hp⟩ := exists_param p
  obtain ⟨t', ht', hpp⟩ := exists_param p'
  rw [hp, hpp] at hp'
  obtain ⟨⟨n, hn⟩, he⟩ :=
    band_eq_band (Ico_subset_Icc_self ht) (Ico_subset_Icc_self ht') hp'.symm
  simp only [bandTurn, zero_mul, Circle.exp_zero, Circle.coe_one, mul_one, one_mul,
    coe_quarter] at he
  obtain ⟨h1, h2⟩ := height_of_quarter (by norm_num) (by norm_num) (norm_fst_le p)
    (norm_fst_le p') t t' he
  obtain ⟨r1, r2⟩ := bandRadius_mem (norm_fst_le p)
  obtain ⟨s1, s2⟩ := bandRadius_mem (norm_fst_le p')
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hn
  all_goals
    have hlo : (-1 : ℝ) < n := by linarith
    have hhi : (n : ℝ) < 2 := by linarith
    norm_cast at hlo hhi
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals norm_num at hn
    all_goals linarith

theorem allows_bingComponent (b : Bool) : StageKind.bing.Allows (bingComponent b) := by
  refine ⟨1 / 8, by norm_num, by norm_num, ?_⟩
  cases b
  · exact Or.inl (isFolded_band (by norm_num) _ _)
  · exact Or.inr (isFolded_band (by norm_num) _ _)

theorem isOpen_bingComponent (b : Bool) : IsOpen (bingComponent b '' torusInterior ℂ) := by
  cases b <;> exact isOpen_image_band (by norm_num) _ _

theorem bingComponent_mem_interior (b : Bool) (p : SolidTorus ℂ) :
    bingComponent b p ∈ torusInterior ℂ := by
  cases b <;> exact band_mem_interior _ _ p

/-! ### Whitehead doubles -/

/-- The two Whitehead doubles: the plane of the band makes a quarter turn one way or the other
while the band goes once around. -/
def whiteheadComponent : Bool → C(SolidTorus ℂ, SolidTorus ℂ)
  | false => band 0 1 1 (π / 2)
  | true => band 0 1 1 (-(π / 2))

theorem whiteheadComponent_injective (b : Bool) : Injective (whiteheadComponent b) := by
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → Injective (band 0 1 1 (σ * (π / 2))) := by
    intro σ hσ
    refine band_injective (by norm_num) 1 _ fun x x' t t' n hn he => ?_
    have hb : ∀ (y : closedBall (0 : ℂ) 1) (τ : ℝ),
        (bandLift 0 1 y τ).2 ∈ Icc (-(1 / 8) : ℝ) (1 + 1 / 8) := by
      intro y τ
      obtain ⟨h1, h2⟩ := bandRadius_mem (mem_closedBall_zero_iff.1 y.2)
      obtain ⟨h3, h4⟩ := Band.stretch_mem_Icc (u := 0) (v := 1) (by norm_num) (r := bandRadius y)
        (by linarith) (tent 0 1 τ)
      exact ⟨le_trans (by linarith) h3, le_trans h4 (by linarith)⟩
    obtain ⟨a1, a2⟩ := hb x t
    obtain ⟨b1, b2⟩ := hb x' t'
    have hlo : (-2 : ℝ) < n := by linarith
    have hhi : (n : ℝ) < 2 := by linarith
    norm_cast at hlo hhi
    by_contra hne
    -- a point and its translate by one turn
    obtain ⟨y, y', τ, τ', hup, heq⟩ : ∃ (y y' : closedBall (0 : ℂ) 1) (τ τ' : ℝ),
        (bandLift 0 1 y' τ').2 = (bandLift 0 1 y τ).2 + 1 ∧
        bandTurn 1 (σ * (π / 2)) (bandLift 0 1 y τ).2 * (bandLift 0 1 y τ).1 =
          bandTurn 1 (σ * (π / 2)) (bandLift 0 1 y' τ').2 * (bandLift 0 1 y' τ').1 := by
      obtain rfl | rfl : n = 1 ∨ n = -1 := by omega
      · exact ⟨x, x', t, t', by simpa using hn, he⟩
      · exact ⟨x', x, t', t, by push_cast at hn; linarith, he.symm⟩
    rw [hup] at heq
    have hturn : bandTurn 1 (σ * (π / 2)) ((bandLift 0 1 y τ).2 + 1) =
        bandTurn 1 (σ * (π / 2)) (bandLift 0 1 y τ).2 * Circle.exp (σ * (π / 2)) := by
      simp only [bandTurn, Circle.coe_one, one_mul, mul_add, mul_one, Circle.exp_add,
        Circle.coe_mul]
    rw [hturn, mul_assoc] at heq
    have h1 := mul_left_cancel₀ (bandTurn_ne_zero _ _ _) heq
    obtain ⟨r1, r2⟩ := bandRadius_mem (mem_closedBall_zero_iff.1 y.2)
    obtain ⟨s1, s2⟩ := bandRadius_mem (mem_closedBall_zero_iff.1 y'.2)
    rcases hσ with rfl | rfl
    · rw [one_mul, show Circle.exp (π / 2) = quarter from rfl, coe_quarter] at h1
      obtain ⟨g1, g2⟩ := height_of_quarter (by norm_num) (by norm_num)
        (mem_closedBall_zero_iff.1 y.2) (mem_closedBall_zero_iff.1 y'.2) τ τ' h1
      rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> rw [g1, g2] at hup <;> linarith
    · rw [neg_one_mul, Circle.exp_neg, Circle.coe_inv, show Circle.exp (π / 2) = quarter from rfl,
        coe_quarter, eq_inv_mul_iff_mul_eq₀ Complex.I_ne_zero] at h1
      obtain ⟨g1, g2⟩ := height_of_quarter (by norm_num) (by norm_num)
        (mem_closedBall_zero_iff.1 y'.2) (mem_closedBall_zero_iff.1 y.2) τ' τ h1.symm
      rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> rw [g1, g2] at hup <;> linarith
  cases b
  · show Injective (band 0 1 1 (π / 2))
    simpa using key 1 (Or.inl rfl)
  · show Injective (band 0 1 1 (-(π / 2)))
    simpa using key (-1) (Or.inr rfl)

theorem allows_whiteheadComponent (b : Bool) :
    StageKind.whitehead.Allows (whiteheadComponent b) := by
  refine ⟨1 / 8, by norm_num, by norm_num, ?_⟩
  cases b <;> exact (isFolded_band (by norm_num) _ _).foldedTwice

theorem isOpen_whiteheadComponent (b : Bool) :
    IsOpen (whiteheadComponent b '' torusInterior ℂ) := by
  cases b <;> exact isOpen_image_band (by norm_num) _ _

theorem whiteheadComponent_mem_interior (b : Bool) (p : SolidTorus ℂ) :
    whiteheadComponent b p ∈ torusInterior ℂ := by
  cases b <;> exact band_mem_interior _ _ p

/-! ### Ramification -/

/-- The `j`-th of `n` parallel copies of the solid torus. -/
def parallel (n : ℕ) (j : Fin n) : C(SolidTorus ℂ, SolidTorus ℂ) where
  toFun p := (⟨((2 * (j : ℝ) + 1) / n - 1 : ℝ) + (p.1 : ℂ) / (2 * n : ℝ),
    mem_closedBall_zero_iff.2 (by
      have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
      have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_div, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
      have h1 : ‖(p.1 : ℂ)‖ / (2 * (n : ℝ)) ≤ 1 / (2 * n) := by
        gcongr
        exact norm_fst_le p
      have h2 : |(2 * (j : ℝ) + 1) / n - 1| ≤ 1 - 1 / n := by
        rw [abs_le, div_sub_one hn.ne', le_div_iff₀ hn, div_le_iff₀ hn]
        constructor <;> field_simp <;> linarith [(j : ℕ).cast_nonneg (α := ℝ)]
      have h3 : 1 / (2 * (n : ℝ)) ≤ 1 / n := by
        gcongr
        linarith
      linarith)⟩, p.2)
  continuous_toFun := by fun_prop

/-- A parallel copy of an interior point is interior. -/
theorem parallel_mem_interior {n : ℕ} (j : Fin n) {p : SolidTorus ℂ}
    (hp : p ∈ torusInterior ℂ) : parallel n j p ∈ torusInterior ℂ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  show ‖(((2 * (j : ℝ) + 1) / n - 1 : ℝ) : ℂ) + (p.1 : ℂ) / ((2 * n : ℝ) : ℂ)‖ < 1
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real, norm_div, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
  have h1 : ‖(p.1 : ℂ)‖ / (2 * (n : ℝ)) < 1 / (2 * n) := div_lt_div_of_pos_right hp (by linarith)
  have h2 : |(2 * (j : ℝ) + 1) / n - 1| ≤ 1 - 1 / n := by
    rw [abs_le, div_sub_one hn.ne', le_div_iff₀ hn, div_le_iff₀ hn]
    constructor <;> field_simp <;> linarith [(j : ℕ).cast_nonneg (α := ℝ)]
  have h3 : 1 / (2 * (n : ℝ)) ≤ 1 / n := by
    gcongr
    linarith
  linarith

theorem parallel_injective {n : ℕ} (j : Fin n) : Injective (parallel n j) := by
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1' := congrArg Subtype.val h1
  simp only [parallel, ContinuousMap.coe_mk, add_right_inj] at h1'
  have hn : ((2 * n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by
    exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 j.pos.ne'))
  exact Prod.ext (Subtype.ext ((div_left_inj' hn).1 h1')) h2

theorem disjoint_parallel {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (range (parallel n i)) (range (parallel n j)) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h := congrArg (fun z : SolidTorus ℂ => (z.1 : ℂ).re) hq
  simp only [parallel, ContinuousMap.coe_mk, Complex.add_re, Complex.ofReal_re,
    Complex.div_ofReal_re] at h
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  field_simp at h
  obtain ⟨p1, p2⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_fst_le p))
  obtain ⟨q1, q2⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_fst_le q))
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    nlinarith
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    nlinarith

theorem isOpen_image_parallel {n : ℕ} (j : Fin n) {S : Set (SolidTorus ℂ)} (hS : IsOpen S)
    (hSi : S ⊆ torusInterior ℂ) : IsOpen (parallel n j '' S) := by
  have hval : IsOpenEmbedding fun p : torusInterior ℂ => ((p.1.1 : ℂ), p.1.2) := by
    refine ⟨(IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal, ?_⟩
    have heq : (range fun p : torusInterior ℂ => ((p.1.1 : ℂ), p.1.2)) = ball 0 1 ×ˢ univ := by
      ext ⟨z, θ⟩
      simp only [mem_range, mem_prod, mem_ball_zero_iff, mem_univ, and_true]
      constructor
      · rintro ⟨⟨p, hp⟩, h⟩
        have hz : (p.1 : ℂ) = z := congrArg Prod.fst h
        rw [← hz]
        exact hp
      · intro hz
        exact ⟨⟨(⟨z, mem_closedBall_zero_iff.2 hz.le⟩, θ), hz⟩, rfl⟩
    rw [heq]
    exact isOpen_ball.prod isOpen_univ
  have hn : ((2 * n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by
    exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 j.pos.ne'))
  let A : ℂ × UnitAddCircle ≃ₜ ℂ × UnitAddCircle :=
    ((Homeomorph.mulRight₀ ((2 * n : ℝ) : ℂ)⁻¹ (inv_ne_zero hn)).trans
      (Homeomorph.addLeft (((2 * (j : ℝ) + 1) / n - 1 : ℝ) : ℂ))).prodCongr (Homeomorph.refl _)
  have hO := (A.isOpenMap _ (hval.isOpenMap _ (hS.preimage continuous_subtype_val))).preimage
    (continuous_subtype_val.prodMap continuous_id :
      Continuous fun p : SolidTorus ℂ => ((p.1 : ℂ), p.2))
  refine (congrArg IsOpen ?_).mpr hO
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨((q.1 : ℂ), q.2), ⟨⟨q, hSi hq⟩, hq, rfl⟩, Prod.ext ?_ rfl⟩
    simp only [A, Homeomorph.coe_prodCongr, Prod.map_fst, Homeomorph.trans_apply,
      Homeomorph.coe_mulRight₀, Homeomorph.coe_addLeft]
    rfl
  · rintro ⟨_, ⟨q, hq, rfl⟩, hp⟩
    refine ⟨q.1, hq, Prod.ext (Subtype.ext ?_) (Prod.ext_iff.1 hp).2⟩
    refine Eq.trans ?_ (Prod.ext_iff.1 hp).1
    simp only [A, Homeomorph.coe_prodCongr, Prod.map_fst, Homeomorph.trans_apply,
      Homeomorph.coe_mulRight₀, Homeomorph.coe_addLeft]
    rfl

/-- Parallel displacement keeps the allowed shapes. -/
theorem StageKind.Allows.parallel {K : StageKind} {b : C(SolidTorus ℂ, SolidTorus ℂ)}
    (h : K.Allows b) {n : ℕ} (j : Fin n) :
    K.Allows ((BingWhitehead.parallel n j).comp b) := by
  have key : ∀ {a c d : ℝ}, IsFolded b a c d →
      IsFolded ((BingWhitehead.parallel n j).comp b) a c d :=
    fun ⟨Θ, hΘ⟩ => ⟨Θ, fun x t ht => hΘ x t ht⟩
  cases K with
  | bing => exact h.imp fun c hc => hc.imp_right fun hc' => hc'.imp_right fun h' => h'.imp key key
  | whitehead =>
    exact h.imp fun c hc => hc.imp_right fun hc' => hc'.imp_right fun ⟨Θ, hΘ⟩ =>
      ⟨Θ, fun x t ht => hΘ x t ht⟩

/-- The components of the `n`-fold ramified Bing double. -/
def ramifiedBing (n : ℕ) (i : Fin n × Bool) : C(SolidTorus ℂ, SolidTorus ℂ) :=
  (parallel n i.1).comp (bingComponent i.2)

/-- The ramified Whitehead double with the clasps of the given signs. -/
def ramifiedWhitehead {n : ℕ} (σ : Fin n → Bool) (j : Fin n) : C(SolidTorus ℂ, SolidTorus ℂ) :=
  (parallel n j).comp (whiteheadComponent (σ j))

/-- The components of a ramified Bing double may be used in a Bing stage of a tower. -/
theorem ramifiedBing_spec (n : ℕ) :
    (∀ i, StageKind.bing.Allows (ramifiedBing n i) ∧ Injective (ramifiedBing n i) ∧
      IsOpen (ramifiedBing n i '' torusInterior ℂ) ∧
      ∀ p, ramifiedBing n i p ∈ torusInterior ℂ) ∧
    Pairwise fun i i' => Disjoint (range (ramifiedBing n i)) (range (ramifiedBing n i')) := by
  refine ⟨fun i => ⟨(allows_bingComponent i.2).parallel i.1,
    (parallel_injective i.1).comp (bingComponent_injective i.2), ?_, fun p => ?_⟩, ?_⟩
  · rw [ramifiedBing, ContinuousMap.coe_comp, image_comp]
    refine isOpen_image_parallel i.1 (isOpen_bingComponent i.2) ?_
    rintro _ ⟨p, -, rfl⟩
    exact bingComponent_mem_interior i.2 p
  · exact parallel_mem_interior i.1 (bingComponent_mem_interior i.2 p)
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [ramifiedBing, ContinuousMap.coe_comp, range_comp]
    rcases eq_or_ne a a' with rfl | ha
    · refine disjoint_image_of_injective (parallel_injective a) ?_
      cases b <;> cases b'
      exacts [absurd rfl h, disjoint_bingComponent, disjoint_bingComponent.symm, absurd rfl h]
    · exact (disjoint_parallel ha).mono (image_subset_range _ _) (image_subset_range _ _)

/-- The components of a ramified Whitehead double may be used in a Whitehead stage of a tower. -/
theorem ramifiedWhitehead_spec {n : ℕ} (σ : Fin n → Bool) :
    (∀ j, StageKind.whitehead.Allows (ramifiedWhitehead σ j) ∧
      Injective (ramifiedWhitehead σ j) ∧
      IsOpen (ramifiedWhitehead σ j '' torusInterior ℂ) ∧
      ∀ p, ramifiedWhitehead σ j p ∈ torusInterior ℂ) ∧
    Pairwise fun i j =>
      Disjoint (range (ramifiedWhitehead σ i)) (range (ramifiedWhitehead σ j)) := by
  refine ⟨fun j => ⟨(allows_whiteheadComponent _).parallel j,
    (parallel_injective j).comp (whiteheadComponent_injective _), ?_, fun p => ?_⟩, ?_⟩
  · rw [ramifiedWhitehead, ContinuousMap.coe_comp, image_comp]
    refine isOpen_image_parallel j (isOpen_whiteheadComponent _) ?_
    rintro _ ⟨p, -, rfl⟩
    exact whiteheadComponent_mem_interior _ p
  · exact parallel_mem_interior j (whiteheadComponent_mem_interior _ p)
  · intro i j h
    refine Disjoint.mono ?_ ?_ (disjoint_parallel h) <;> rintro _ ⟨p, rfl⟩
    exacts [⟨whiteheadComponent (σ i) p, rfl⟩, ⟨whiteheadComponent (σ j) p, rfl⟩]

end

end BingWhitehead
