/-
The capped square as a cut cylinder.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.CappedSquare
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The cut cylinder

The capped square maps onto the cylinder `Circle × [0, 1]`, its two sides going to the fibre over
a direction `ζ₁`; off that fibre the map has a continuous inverse.  An increasing homeomorphism of
the interval slides the top of the square along itself and keeps the bottom and the sides.

## Main definitions

* `FloerLinks.RoundMoves.unroll`, `FloerLinks.RoundMoves.rollBack`: the map onto
  the cylinder and its inverse.
* `FloerLinks.RoundMoves.warp`: the slide.

## Main results

* `FloerLinks.RoundMoves.IsArcSystem.warp`: the slide moves systems of arcs.
* `FloerLinks.RoundMoves.exists_descend`: maps with the same fibres differ by a map of
  the images.
-/

noncomputable section

open Set Metric Jordan
open scoped Real

namespace FloerLinks.RoundMoves

/-- The cylinder point of a point of the capped square. -/
def unroll (ζ₁ : Circle) (z : ℂ) : Circle × ℝ :=
  (Circle.exp (2 * π * z.re) * ζ₁, z.im / cap z.re)

/-- The abscissa of a direction. -/
def angleTurn (ζ₁ ζ : Circle) : ℝ :=
  (Complex.arg (-((ζ / ζ₁ : Circle) : ℂ)) + π) / (2 * π)

/-- The point of the capped square over a cylinder point off the cut. -/
def rollBack (ζ₁ : Circle) (p : Circle × ℝ) : ℂ :=
  ⟨angleTurn ζ₁ p.1, p.2 * cap (angleTurn ζ₁ p.1)⟩

/-- The part of the cylinder off the cut. -/
def offCut (ζ₁ : Circle) : Set (Circle × ℝ) := {p | p.1 ≠ ζ₁ ∧ p.2 ∈ Icc (0 : ℝ) 1}

variable {ζ₁ : Circle} {z : ℂ}

theorem cap_pos_of_mem (hz : z ∈ cappedSquare) : 0 < cap z.re :=
  zero_lt_one.trans_le (one_le_cap hz.1)

theorem height_mem (hz : z ∈ cappedSquare) : z.im / cap z.re ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hz.2.1 (cap_pos_of_mem hz).le, (div_le_one (cap_pos_of_mem hz)).2 hz.2.2⟩

theorem height_mem_Ioo (hz : z ∈ openCapped) : z.im / cap z.re ∈ Ioo (0 : ℝ) 1 :=
  have h := cap_pos_of_mem (openCapped_subset hz)
  ⟨div_pos hz.2.1 h, (div_lt_one h).2 hz.2.2⟩

theorem mk_mul_cap {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (⟨x, s * cap x⟩ : ℂ) ∈ cappedSquare ∧ s * cap x / cap x = s :=
  have h := zero_lt_one.trans_le (one_le_cap hx)
  ⟨⟨hx, mul_nonneg hs.1 h.le, mul_le_of_le_one_left h.le hs.2⟩, mul_div_cancel_right₀ _ h.ne'⟩

theorem mk_mul_cap_open {x s : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (⟨x, s * cap x⟩ : ℂ) ∈ openCapped :=
  have h := zero_lt_one.trans_le (one_le_cap (Ioo_subset_Icc_self hx))
  ⟨hx, mul_pos hs.1 h, mul_lt_of_lt_one_left h hs.2⟩

theorem unroll_mem (hz : z ∈ cappedSquare) : unroll ζ₁ z ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
  ⟨mem_univ _, height_mem hz⟩

theorem continuousOn_unroll : ContinuousOn (unroll ζ₁) cappedSquare := by
  refine ((Continuous.continuousOn ?_).prodMk ((Complex.continuous_im.continuousOn).div
    (continuous_cap.comp Complex.continuous_re).continuousOn fun z hz => (cap_pos_of_mem hz).ne'))
  fun_prop

theorem exp_two_pi_mul_eq_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h : Circle.exp (2 * π * x) = 1) : x = 0 ∨ x = 1 := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have hxn : x = n := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by linarith [hn])
  have h0 : (0 : ℤ) ≤ n := by exact_mod_cast hxn ▸ hx.1
  have h1 : n ≤ 1 := by exact_mod_cast hxn ▸ hx.2
  interval_cases n <;> simp_all

theorem unroll_fst_eq_iff (hz : z ∈ cappedSquare) :
    (unroll ζ₁ z).1 = ζ₁ ↔ z.re = 0 ∨ z.re = 1 := by
  show Circle.exp (2 * π * z.re) * ζ₁ = ζ₁ ↔ _
  rw [mul_eq_right]
  refine ⟨exp_two_pi_mul_eq_one hz.1, fun h => ?_⟩
  rcases h with h | h <;> simp [h]

/-- The sides are the only points that the map onto the cylinder identifies. -/
theorem eq_or_sides_of_unroll_eq {a b : ℂ} (ha : a ∈ cappedSquare) (hb : b ∈ cappedSquare)
    (h : unroll ζ₁ a = unroll ζ₁ b) :
    a = b ∨ (a.re = 0 ∨ a.re = 1) ∧ (b.re = 0 ∨ b.re = 1) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [unroll] at h1 h2
  have he := mul_right_cancel h1
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
  have hd : a.re - b.re = n := by
    refine mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) ?_
    linarith
  have h0 : (-1 : ℤ) ≤ n := by
    exact_mod_cast (by linarith [ha.1.1, hb.1.2] : (-1 : ℝ) ≤ n)
  have h1' : n ≤ 1 := by
    exact_mod_cast (by linarith [ha.1.2, hb.1.1] : (n : ℝ) ≤ 1)
  have := ha.1.1; have := ha.1.2; have := hb.1.1; have := hb.1.2
  interval_cases n <;> push_cast at hd
  · exact Or.inr ⟨Or.inl (by linarith), Or.inr (by linarith)⟩
  · have hre : a.re = b.re := by linarith
    exact Or.inl (Complex.ext hre
      ((div_left_inj' (cap_pos_of_mem hb).ne').1 (by rwa [hre] at h2)))
  · exact Or.inr ⟨Or.inr (by linarith), Or.inl (by linarith)⟩

theorem neg_div_mem_slitPlane {ζ : Circle} (h : ζ ≠ ζ₁) :
    -((ζ / ζ₁ : Circle) : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun hπ => h (div_eq_one.1 (Subtype.ext ?_)), neg_ne_zero.2 (Circle.coe_ne_zero _)⟩
  have := Complex.norm_mul_exp_arg_mul_I (-((ζ / ζ₁ : Circle) : ℂ))
  rw [hπ, norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I] at this
  exact (neg_injective this).symm

theorem angleTurn_mem {ζ : Circle} (h : ζ ≠ ζ₁) : angleTurn ζ₁ ζ ∈ Ioo (0 : ℝ) 1 := by
  have h₁ := Complex.neg_pi_lt_arg (-((ζ / ζ₁ : Circle) : ℂ))
  have h₂ := lt_of_le_of_ne (Complex.arg_le_pi (-((ζ / ζ₁ : Circle) : ℂ)))
    (Complex.mem_slitPlane_iff_arg.1 (neg_div_mem_slitPlane h)).1
  have := Real.pi_pos
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩

theorem exp_angleTurn {ζ : Circle} : Circle.exp (2 * π * angleTurn ζ₁ ζ) * ζ₁ = ζ := by
  rw [angleTurn, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), ← eq_div_iff_mul_eq']
  refine Subtype.ext ?_
  rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    mul_neg_one]
  have := Complex.norm_mul_exp_arg_mul_I (-((ζ / ζ₁ : Circle) : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at this
  rw [this, neg_neg]

theorem rollBack_mem {p : Circle × ℝ} (hp : p ∈ offCut ζ₁) : rollBack ζ₁ p ∈ cappedSquare :=
  (mk_mul_cap (Ioo_subset_Icc_self (angleTurn_mem hp.1)) hp.2).1

theorem rollBack_mem_open {p : Circle × ℝ} (hp : p.1 ≠ ζ₁) (hp' : p.2 ∈ Ioo (0 : ℝ) 1) :
    rollBack ζ₁ p ∈ openCapped :=
  mk_mul_cap_open (angleTurn_mem hp) hp'

theorem unroll_rollBack {p : Circle × ℝ} (hp : p ∈ offCut ζ₁) :
    unroll ζ₁ (rollBack ζ₁ p) = p :=
  Prod.ext exp_angleTurn (mk_mul_cap (Ioo_subset_Icc_self (angleTurn_mem hp.1)) hp.2).2

theorem injOn_rollBack : InjOn (rollBack ζ₁) (offCut ζ₁) :=
  LeftInvOn.injOn (f₁' := unroll ζ₁) fun _ hp => unroll_rollBack hp

theorem continuousOn_rollBack : ContinuousOn (rollBack ζ₁) (offCut ζ₁) := by
  have ha : ContinuousOn (fun p : Circle × ℝ => angleTurn ζ₁ p.1) (offCut ζ₁) := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have hc : Continuous fun q : Circle × ℝ => -((q.1 / ζ₁ : Circle) : ℂ) :=
      by fun_prop
    exact ((ContinuousAt.comp (g := Complex.arg) (x := p)
      (Complex.continuousAt_arg (neg_div_mem_slitPlane hp.1)) hc.continuousAt).add
        continuousAt_const).div_const _
  have h : ContinuousOn (fun p : Circle × ℝ => ((angleTurn ζ₁ p.1 : ℂ)) +
      ((p.2 * cap (angleTurn ζ₁ p.1) : ℝ) : ℂ) * Complex.I) (offCut ζ₁) :=
    (Complex.continuous_ofReal.comp_continuousOn ha).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuous_snd.continuousOn.mul (continuous_cap.comp_continuousOn ha))).mul
          continuousOn_const)
  exact h.congr fun p _ => Complex.mk_eq_add_mul_I _ _

theorem rollBack_unroll (hz : z ∈ cappedSquare) (hre : z.re ∈ Ioo (0 : ℝ) 1) :
    rollBack ζ₁ (unroll ζ₁ z) = z := by
  have hp : unroll ζ₁ z ∈ offCut ζ₁ := ⟨fun h => by
    rcases (unroll_fst_eq_iff hz).1 h with h' | h' <;> linarith [hre.1, hre.2], height_mem hz⟩
  rcases eq_or_sides_of_unroll_eq (rollBack_mem hp) hz (unroll_rollBack hp) with h | ⟨h, -⟩
  · exact h
  · rcases h with h | h <;> linarith [(angleTurn_mem hp.1).1, (angleTurn_mem hp.1).2,
      show angleTurn ζ₁ (unroll ζ₁ z).1 = (rollBack ζ₁ (unroll ζ₁ z)).re from rfl]

theorem unroll_lowPt (x : ℝ) : unroll ζ₁ (lowPt x) = (Circle.exp (2 * π * x) * ζ₁, 0) := by
  simp [unroll, lowPt]

theorem unroll_highPt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unroll ζ₁ (highPt x) = (Circle.exp (2 * π * x) * ζ₁, 1) :=
  Prod.ext rfl (div_self (zero_lt_one.trans_le (one_le_cap hx)).ne')

theorem rollBack_low {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    rollBack ζ₁ (Circle.exp (2 * π * x) * ζ₁, 0) = lowPt x := by
  rw [← unroll_lowPt, rollBack_unroll (lowPt_mem (Ioo_subset_Icc_self hx)) (by exact hx)]

theorem rollBack_high {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    rollBack ζ₁ (Circle.exp (2 * π * x) * ζ₁, 1) = highPt x := by
  rw [← unroll_highPt (Ioo_subset_Icc_self hx),
    rollBack_unroll (highPt_mem (Ioo_subset_Icc_self hx)) (by exact hx)]

/-- Every point of the cylinder comes from the capped square. -/
theorem exists_unroll_eq {p : Circle × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ cappedSquare, unroll ζ₁ z = p := by
  by_cases h : p.1 = ζ₁
  · obtain ⟨hm, hh⟩ := mk_mul_cap (x := 0) (left_mem_Icc.2 zero_le_one) hp
    exact ⟨_, hm, Prod.ext (by simp [unroll, h]) hh⟩
  · exact ⟨_, rollBack_mem ⟨h, hp⟩, unroll_rollBack ⟨h, hp⟩⟩

/-- The slide of the top along itself by `h`. -/
def warp (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨(1 - z.im / cap z.re) * z.re + z.im / cap z.re * h z.re,
    z.im / cap z.re * cap ((1 - z.im / cap z.re) * z.re + z.im / cap z.re * h z.re)⟩

section Warp

variable {h : ℝ → ℝ} (hm : StrictMono h) (h₀ : h 0 = 0) (h₁ : h 1 = 1)

theorem warp_lowPt (x : ℝ) : warp h (lowPt x) = lowPt x := by simp [warp, lowPt]

theorem warp_highPt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : warp h (highPt x) = highPt (h x) := by
  simp [warp, highPt, div_self (zero_lt_one.trans_le (one_le_cap hx)).ne']

include h₀ h₁ in
theorem warp_side (hz : z.re = 0 ∨ z.re = 1) : warp h z = z := by
  rcases hz with hz | hz <;> refine Complex.ext ?_ ?_ <;> simp [warp, hz, h₀, h₁, cap]

include hm h₀ h₁

theorem warp_abscissa {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - s) * x + s * h x ∈ Icc (0 : ℝ) 1 := by
  have hh₀ : 0 ≤ h x := h₀ ▸ hm.monotone hx.1
  have hh₁ : h x ≤ 1 := h₁ ▸ hm.monotone hx.2
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hx.1) (mul_nonneg hs.1 hh₀), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hs.2),
    mul_le_mul_of_nonneg_left hh₁ hs.1]

theorem warp_height (hz : z ∈ cappedSquare) :
    (warp h z).im / cap (warp h z).re = z.im / cap z.re :=
  (mk_mul_cap (warp_abscissa hm h₀ h₁ (height_mem hz) hz.1) (height_mem hz)).2

theorem warp_mem (hz : z ∈ cappedSquare) : warp h z ∈ cappedSquare :=
  (mk_mul_cap (warp_abscissa hm h₀ h₁ (height_mem hz) hz.1) (height_mem hz)).1

theorem warp_mem_open (hz : z ∈ openCapped) : warp h z ∈ openCapped := by
  have hh₀ : 0 < h z.re := h₀ ▸ hm hz.1.1
  have hh₁ : h z.re < 1 := h₁ ▸ hm hz.1.2
  have hs := height_mem_Ioo hz
  refine mk_mul_cap_open ⟨add_pos (mul_pos (sub_pos.2 hs.2) hz.1.1) (mul_pos hs.1 hh₀), ?_⟩ hs
  nlinarith [mul_lt_mul_of_pos_left hz.1.2 (sub_pos.2 hs.2), mul_lt_mul_of_pos_left hh₁ hs.1]

theorem injOn_warp : InjOn (warp h) cappedSquare := fun a ha b hb e => by
  have hs : a.im / cap a.re = b.im / cap b.re := by
    rw [← warp_height hm h₀ h₁ ha, ← warp_height hm h₀ h₁ hb, e]
  set s := b.im / cap b.re
  have hs' : s ∈ Icc (0 : ℝ) 1 := height_mem hb
  have hx : (1 - s) * a.re + s * h a.re = (1 - s) * b.re + s * h b.re := by
    have he : (warp h a).re = (warp h b).re := congrArg Complex.re e
    simp only [warp, hs] at he
    exact he
  have hmono : StrictMono fun x => (1 - s) * x + s * h x := fun x y hxy => by
    rcases hs'.1.eq_or_lt with h0 | h0
    · simpa [← h0] using hxy
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 hs'.2))
        (mul_lt_mul_of_pos_left (hm hxy) h0)
  have hre := hmono.injective hx
  exact Complex.ext hre ((div_left_inj' (cap_pos_of_mem hb).ne').1 (by rwa [hre] at hs))

omit hm h₀ h₁ in
theorem continuousOn_warp (hc : Continuous h) : ContinuousOn (warp h) cappedSquare := by
  have hs : ContinuousOn (fun z : ℂ => z.im / cap z.re) cappedSquare :=
    Complex.continuous_im.continuousOn.div
      (continuous_cap.comp Complex.continuous_re).continuousOn fun z hz => (cap_pos_of_mem hz).ne'
  have hx : ContinuousOn (fun z : ℂ => (1 - z.im / cap z.re) * z.re + z.im / cap z.re * h z.re)
      cappedSquare :=
    ((continuousOn_const.sub hs).mul Complex.continuous_re.continuousOn).add
      (hs.mul (hc.comp Complex.continuous_re).continuousOn)
  have hk := (Complex.continuous_ofReal.comp_continuousOn hx).add
    ((Complex.continuous_ofReal.comp_continuousOn
      (hs.mul (continuous_cap.comp_continuousOn hx))).mul (continuousOn_const (c := Complex.I)))
  exact hk.congr fun z _ => Complex.mk_eq_add_mul_I _ _

omit hm in
theorem exists_warp_eq (hc : Continuous h) {w : ℂ} (hw : w ∈ cappedSquare) :
    ∃ z ∈ cappedSquare, warp h z = w := by
  set s := w.im / cap w.re
  have hs : s ∈ Icc (0 : ℝ) 1 := height_mem hw
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (f := fun x => (1 - s) * x + s * h x) zero_le_one
    (by fun_prop) (show w.re ∈ Icc _ _ by simpa [h₀, h₁] using hw.1)
  obtain ⟨hmem, hh⟩ := mk_mul_cap hx hs
  refine ⟨_, hmem, ?_⟩
  simp only [warp, hh]
  refine Complex.ext hxe ?_
  show s * cap ((1 - s) * x + s * h x) = w.im
  rw [show (1 - s) * x + s * h x = w.re from hxe]
  exact div_mul_cancel₀ _ (cap_pos_of_mem hw).ne'

/-- The slide moves systems of arcs, their ends at the top by `h`. -/
theorem IsArcSystem.warp (hc : Continuous h) {ι : Type*} {x y : ι → ℝ} {S : ι → Set ℂ}
    (H : IsArcSystem x y S) :
    IsArcSystem x (h ∘ y) fun i => RoundMoves.warp h '' S i where
  low_mem := H.low_mem
  high_mem i := ⟨h₀ ▸ hm (H.high_mem i).1, h₁ ▸ hm (H.high_mem i).2⟩
  high_inj := hm.injective.comp H.high_inj
  stub i := by
    have hy := Ioo_subset_Icc_self (H.high_mem i)
    have hsub : S i ⊆ cappedSquare := (H.stub i).2.trans (union_subset openCapped_subset
      (insert_subset (lowPt_mem (Ioo_subset_Icc_self (H.low_mem i)))
        (singleton_subset_iff.2 (highPt_mem hy))))
    have ha := (H.stub i).1.image ((continuousOn_warp hc).mono hsub)
      ((injOn_warp hm h₀ h₁).mono hsub)
    rw [warp_lowPt, warp_highPt hy] at ha
    refine ⟨ha, image_subset_iff.2 fun z hz => ?_⟩
    rcases (H.stub i).2 hz with hz' | rfl | rfl
    · exact Or.inl (warp_mem_open hm h₀ h₁ hz')
    · exact Or.inr (Or.inl (warp_lowPt _))
    · exact Or.inr (Or.inr (warp_highPt hy))
  apart i j hne w hw hi hj := by
    have hopen : ∀ k, ∀ z ∈ S k, RoundMoves.warp h z ∈ openCapped → z ∈ openCapped := by
      intro k z hz hzo
      rcases (H.stub k).2 hz with hz' | rfl | rfl
      · exact hz'
      · exact absurd (warp_lowPt (h := h) _ ▸ hzo) (lowPt_notMem _)
      · exact absurd (warp_highPt (Ioo_subset_Icc_self (H.high_mem k)) ▸ hzo) (highPt_notMem _)
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, he⟩ := hj
    have hao := hopen i a ha hw
    obtain rfl : b = a := injOn_warp hm h₀ h₁ (openCapped_subset (hopen j b hb (he ▸ hw)))
      (openCapped_subset hao) he
    exact H.apart i j hne _ hao ha hb

end Warp

/-- **Maps with the same fibres.**  Two maps of a compact set with the same fibres differ by a
continuous injective map of the image of the first. -/
theorem exists_descend {K X Y : Type*} [TopologicalSpace K] [Nonempty K] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] {s : Set K} (hs : IsCompact s) {f : K → X} {g : K → Y}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hfib : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    ∃ F : X → Y, ContinuousOn F (f '' s) ∧ InjOn F (f '' s) ∧ ∀ a ∈ s, F (f a) = g a := by
  refine ⟨g ∘ Function.invFunOn f s, ?_, ?_, ?_⟩
  rotate_left
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    obtain ⟨ha', hfa⟩ := Function.invFunOn_pos (f := f) (b := f a) ⟨a, ha, rfl⟩
    obtain ⟨hb', hfb⟩ := Function.invFunOn_pos (f := f) (b := f b) ⟨b, hb, rfl⟩
    rw [← hfa, ← hfb]
    exact (hfib _ ha' _ hb').2 h
  · intro a ha
    obtain ⟨ha', hfa⟩ := Function.invFunOn_pos (f := f) (b := f a) ⟨a, ha, rfl⟩
    exact (hfib _ ha' _ ha).1 hfa
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨u, hu, hgu⟩ := continuousOn_iff_isClosed.1 hg t ht
  refine ⟨f '' (s ∩ g ⁻¹' t), ?_, ?_⟩
  · rw [inter_comm, hgu]
    exact ((hs.inter_left hu).image_of_continuousOn (hf.mono inter_subset_right)).isClosed
  · ext w
    constructor
    · rintro ⟨hw, a, ha, rfl⟩
      obtain ⟨ha', hfa⟩ := Function.invFunOn_pos (f := f) (b := f a) ⟨a, ha, rfl⟩
      refine ⟨⟨a, ⟨ha, ?_⟩, rfl⟩, a, ha, rfl⟩
      show g a ∈ t
      rw [← (hfib _ ha' _ ha).1 hfa]
      exact hw
    · rintro ⟨⟨a, ⟨ha, hat⟩, rfl⟩, -⟩
      obtain ⟨ha', hfa⟩ := Function.invFunOn_pos (f := f) (b := f a) ⟨a, ha, rfl⟩
      refine ⟨?_, a, ha, rfl⟩
      show g _ ∈ t
      rw [(hfib _ ha' _ ha).1 hfa]
      exact hat

end FloerLinks.RoundMoves
