/-
Tests for intervals, bicoloured intervals and their embeddings.
-/
import Canon.ConformalNet.Interval
import Canon.Lemmas.Analysis.MorseModel
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Order.Interval.Basic
import Mathlib.Topology.UnitInterval

/-!
# Tests for intervals and their embeddings

* The intervals are Mathlib's order intervals of the real line that are no point. Every interval is
  homeomorphic to `[0, 1]`, has more than one point, and is isomorphic to every other interval by an
  embedding that keeps the orientation and by one that reverses it.
* An embedding is a smooth injective map of manifolds with boundary; it need not be affine, need
  not send the ends to the ends, and can not be critical at a point, as `x ↦ x ^ 2` is on `[0, 1]`,
  nor only once differentiable, as `x ↦ x + x|x|` is.
* Intervals with their embeddings form a category, and so do bicoloured intervals with theirs.
* Reversing the orientations keeps an embedding preserving, or reversing, and commutes with flips.
* White and black points form two closed connected sets which cover a bicoloured interval. Every
  such colouring of an interval arises, with any coordinate where the colours meet.
* The embeddings of bicoloured intervals are those which keep the colours, and the coordinate near
  the colour change. Away from it they may bend the coordinate; they can not be a scaling, nor bend
  the coordinate on one side up to the colour change.
* White intervals embed into one another in every way, and into an interval of both colours as white
  subintervals; so do black ones. No interval embeds into one that lacks a colour of its own.
* White and black subintervals are on their own sides and do not reach the colour change.
-/

noncomputable section

namespace ConformalNet.IntervalTests

open scoped ContDiff Manifold Topology

/-- The interval `[0, 1]`. -/
def unit : Interval := ⟨0, 1, one_pos⟩

/-- The positively oriented bicoloured interval `[-1, 1]`. -/
def biUnit : BiInterval := ⟨⟨-1, 1, by norm_num⟩, by norm_num, one_pos, true⟩

/-- The positively oriented bicoloured interval `[-2, 2]`. -/
def biTwo : BiInterval := ⟨⟨-2, 2, by norm_num⟩, by norm_num, two_pos, true⟩

/-- The unit interval of Mathlib is an interval. -/
theorem carrier_unit : unit.carrier = unitInterval := rfl

/-- The intervals are Mathlib's nonempty order intervals of the real line that are no point, with
the same points. -/
theorem exists_equiv_nonemptyInterval :
    ∃ e : Interval ≃ {J : NonemptyInterval ℝ // J.fst < J.snd},
      ∀ I, ((e I).1 : Set ℝ) = I.carrier :=
  ⟨⟨fun I => ⟨⟨(I.lo, I.hi), I.lt.le⟩, I.lt⟩, fun J => ⟨J.1.fst, J.1.snd, J.2⟩, fun _ => rfl,
    fun _ => rfl⟩, fun _ => rfl⟩

/-- Every interval is homeomorphic to `[0, 1]`. -/
theorem nonempty_homeomorph_unitInterval (I : Interval) :
    Nonempty (I.carrier ≃ₜ unitInterval) :=
  ⟨iccHomeoI I.lo I.hi I.lt⟩

/-- No interval is a point. -/
theorem nontrivial_carrier (I : Interval) : ∃ x y : I.carrier, x ≠ y :=
  ⟨⟨I.lo, I.lo_mem⟩, ⟨I.hi, I.hi_mem⟩, (Interval.Emb.lo_lt_hi I).ne⟩

/-- An embedding is injective. -/
theorem injective_emb {I J : Interval} (f : Interval.Emb I J) : Function.Injective f.toFun :=
  f.isPreserving_or_strictAnti.elim (fun h => h.injective) fun h => h.injective

/-- An embedding is a smooth map of manifolds with boundary. -/
theorem contMDiff_emb (I J : Interval) [Fact (I.lo < I.hi)] [Fact (J.lo < J.hi)]
    (f : Interval.Emb I J) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun x : Set.Icc I.lo I.hi => (⟨f.toFun x, (f.toFun x).2⟩ : Set.Icc J.lo J.hi)) := by
  obtain ⟨F, hF, hf⟩ := f.exists_extension
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun x : Set.Icc I.lo I.hi => F x) :=
    hF.contMDiff.comp contMDiff_subtypeVal_Icc
  have hp := (contMDiffOn_projIcc (x := J.lo) (y := J.hi) (n := ∞)).comp_contMDiff h
    fun x => by rw [(hf x).1]; exact (f.toFun x).2
  refine hp.congr fun x => ?_
  show _ = Set.projIcc J.lo J.hi _ (F x)
  rw [(hf x).1]
  exact (Set.projIcc_of_mem _ (f.toFun x).2).symm

/-- Two intervals are isomorphic by increasing embeddings. -/
theorem exists_preserving_iso (I J : Interval) :
    ∃ (f : Interval.Emb I J) (g : Interval.Emb J I),
      f.IsPreserving ∧ (∀ x, g.toFun (f.toFun x) = x) ∧ ∀ y, f.toFun (g.toFun y) = y := by
  have key : ∀ A B : Interval, ∀ x ∈ A.carrier,
      B.lo + (x - A.lo) * ((B.hi - B.lo) / (A.hi - A.lo)) ∈ B.carrier := fun A B x hx => by
    have hA := sub_pos.2 A.lt
    have hB := sub_pos.2 B.lt
    have h1 : 0 ≤ (x - A.lo) * ((B.hi - B.lo) / (A.hi - A.lo)) :=
      mul_nonneg (sub_nonneg.2 hx.1) (div_pos hB hA).le
    have h2 : (x - A.lo) * ((B.hi - B.lo) / (A.hi - A.lo)) ≤ B.hi - B.lo := by
      rw [mul_div_assoc', div_le_iff₀ hA, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) hB.le
    exact ⟨by linarith, by linarith⟩
  have hd : ∀ A B : Interval, ∀ x ∈ A.carrier,
      deriv (fun t => B.lo + (t - A.lo) * ((B.hi - B.lo) / (A.hi - A.lo))) x ≠ 0 := fun A B x _ => by
    simp [div_eq_zero_iff, sub_eq_zero, A.lt.ne', B.lt.ne']
  have hc : ∀ A B : Interval,
      ContDiff ℝ ∞ fun t => B.lo + (t - A.lo) * ((B.hi - B.lo) / (A.hi - A.lo)) := fun A B =>
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const)
  refine ⟨.ofFun _ (hc I J) (hd I J) (key I J), .ofFun _ (hc J I) (hd J I) (key J I),
    fun a b hab => ?_, fun x => ?_, fun y => ?_⟩
  · have h : (0 : ℝ) < (J.hi - J.lo) / (I.hi - I.lo) := div_pos (sub_pos.2 J.lt) (sub_pos.2 I.lt)
    exact show J.lo + (a - I.lo) * _ < J.lo + (b - I.lo) * _ by
      nlinarith [show (a : ℝ) < b from hab]
  · apply Subtype.ext
    show I.lo + (J.lo + (x - I.lo) * ((J.hi - J.lo) / (I.hi - I.lo)) - J.lo) * _ = x
    field_simp [(sub_pos.2 I.lt).ne', (sub_pos.2 J.lt).ne']
    ring
  · apply Subtype.ext
    show J.lo + (I.lo + (y - J.lo) * ((I.hi - I.lo) / (J.hi - J.lo)) - I.lo) * _ = y
    field_simp [(sub_pos.2 I.lt).ne', (sub_pos.2 J.lt).ne']
    ring

/-- Some embedding reverses the orientation. -/
theorem exists_reversing :
    ∃ f : Interval.Emb (⟨0, 1, zero_lt_one⟩ : Interval) (⟨0, 1, zero_lt_one⟩ : Interval),
      ¬ f.IsPreserving :=
  ⟨.reflect 1 (by norm_num [unit]) (by norm_num [unit]),
    Interval.Emb.not_isPreserving_reflect _ _ _⟩

/-- An embedding need not send the ends to the ends. -/
theorem exists_not_surjective : ∃ f : Interval.Emb unit biTwo.toInterval,
    ¬ Function.Surjective f.toFun := by
  refine ⟨.incl (by norm_num [unit, biTwo]) (by norm_num [unit, biTwo]), fun h => ?_⟩
  obtain ⟨⟨x, hx⟩, he⟩ := h ⟨-1, by norm_num [Interval.carrier, biTwo]⟩
  have : x = -1 := congrArg Subtype.val he
  linarith [show (0 : ℝ) ≤ x from hx.1]

/-- The square map of `[0, 1]`, critical at `0`, is not an embedding. -/
theorem not_emb_sq : ¬ ∃ f : Interval.Emb (⟨0, 1, zero_lt_one⟩ : Interval)
    (⟨0, 1, zero_lt_one⟩ : Interval), ∀ x, (f.toFun x : ℝ) = (x : ℝ) ^ 2 := by
  rintro ⟨f, hf⟩
  obtain ⟨F, hF, h⟩ := f.exists_extension
  have hz := h ⟨0, le_rfl, zero_le_one⟩
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc one_pos _ ⟨le_rfl, zero_le_one⟩
  have h1 : HasDerivWithinAt F (deriv F 0) (Set.Icc 0 1) 0 :=
    ((hF.differentiable (by simp)) 0).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt F 0 (Set.Icc 0 1) 0 := by
    have h3 : HasDerivWithinAt (fun t : ℝ => t ^ 2) 0 (Set.Icc 0 1) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt)
    refine h3.congr (fun t ht => ?_) ?_
    · rw [(h ⟨t, ht⟩).1, hf]
    · rw [show F 0 = _ from hz.1, hf]
  exact hz.2 (hu.eq_deriv _ h1 h2)

/-- The derivative of `t ↦ t|t|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun t : ℝ => t * |t|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ((hasDerivAt_pow 2 x).fun_neg.congr_of_eventuallyEq ?_).congr_deriv
      (by simp [abs_of_neg hx])
    filter_upwards [Iio_mem_nhds hx] with t ht
    rw [abs_of_neg (Set.mem_Iio.1 ht)]
    ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope, show t ≠ 0 from ht]
  · refine ((hasDerivAt_pow 2 x).congr_of_eventuallyEq ?_).congr_deriv (by simp [abs_of_pos hx])
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [abs_of_pos (Set.mem_Ioi.1 ht)]
    ring

/-- The map `x ↦ x + x|x|`, once but not twice differentiable at `0`, is not an embedding. -/
theorem not_emb_kink : ¬ ∃ f : Interval.Emb (⟨-1, 1, neg_one_lt_zero.trans zero_lt_one⟩ : Interval)
    (⟨-2, 2, (neg_neg_of_pos two_pos).trans two_pos⟩ : Interval), ∀ x, (f.toFun x : ℝ) = (x : ℝ) + (x : ℝ) * |(x : ℝ)| := by
  rintro ⟨f, hf⟩
  obtain ⟨F, hF, h⟩ := f.exists_extension
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds 0 := Ioo_mem_nhds (by norm_num) one_pos
  have hd : deriv F =ᶠ[nhds 0] fun x => 1 + 2 * |x| := by
    filter_upwards [hmem] with x hx
    have e : F =ᶠ[nhds x] fun t => t + t * |t| := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      rw [(h ⟨t, ht.1.le, ht.2.le⟩).1, hf]
    rw [e.deriv_eq]
    exact ((hasDerivAt_id x).fun_add (hasDerivAt_mul_abs x)).deriv
  have h1 : DifferentiableAt ℝ (deriv F) 0 :=
    ((contDiff_infty_iff_deriv.1 hF).2.differentiable (by simp)) 0
  have h2 : DifferentiableAt ℝ (fun x : ℝ => ((deriv F x) - 1) / 2) 0 := (h1.sub_const 1).div_const 2
  refine not_differentiableAt_abs_zero (h2.congr_of_eventuallyEq ?_)
  filter_upwards [hd] with x hx
  rw [hx]
  ring

/-- An embedding need not be affine. -/
theorem exists_not_affine : ∃ f : Interval.Emb biUnit.toInterval biTwo.toInterval,
    ¬ ∃ a b : ℝ, ∀ x, (f.toFun x : ℝ) = a * x + b := by
  refine ⟨.ofFun (fun t => t + (t + 2) ^ 2 / 10)
    (contDiff_id.add (((contDiff_id.add contDiff_const).pow 2).div_const 10)) (fun x hx => ?_)
    (fun x hx => ?_), ?_⟩
  · have h : HasDerivAt (fun t : ℝ => t + (t + 2) ^ 2 / 10) (1 + 2 * (x + 2) / 10) x := by
      simpa using (hasDerivAt_id x).fun_add ((((hasDerivAt_id x).add_const 2).fun_pow 2).div_const 10)
    rw [h.deriv]
    have := hx.1
    simp only [biUnit] at this
    linarith
  · have h1 := hx.1
    have h2 := hx.2
    simp only [biUnit] at h1 h2
    constructor <;> simp only [biTwo] <;> nlinarith
  · rintro ⟨a, b, h⟩
    have e1 := h ⟨-1, by norm_num [Interval.carrier, biUnit]⟩
    have e2 := h ⟨0, by norm_num [Interval.carrier, biUnit]⟩
    have e3 := h ⟨1, by norm_num [Interval.carrier, biUnit]⟩
    simp only [Interval.Emb.ofFun] at e1 e2 e3
    linarith

/-- **Intervals and embeddings form a category**: identities are units, composition is
associative, and the composite is that of the maps of points. -/
theorem emb_category :
    ∀ (I J K L : Interval) (f : Interval.Emb I J) (g : Interval.Emb J K) (h : Interval.Emb K L),
      (Interval.Emb.id J).comp f = f ∧ f.comp (Interval.Emb.id I) = f ∧
        (h.comp g).comp f = h.comp (g.comp f) ∧
          ∀ x, (g.comp f).toFun x = g.toFun (f.toFun x) :=
  fun _ _ _ _ _ _ _ =>
    ⟨Interval.Emb.ext rfl, Interval.Emb.ext rfl, Interval.Emb.ext rfl, fun _ => rfl⟩

/-- **Bicoloured intervals and embeddings form a category**: identities are units, composition is
associative, and forgetting the colours keeps identities and composites. -/
theorem biEmb_category :
    ∀ (I J K L : BiInterval) (f : BiInterval.Emb I J) (g : BiInterval.Emb J K)
      (h : BiInterval.Emb K L),
      (BiInterval.Emb.id J).comp f = f ∧ f.comp (BiInterval.Emb.id I) = f ∧
        (h.comp g).comp f = h.comp (g.comp f) ∧
          (g.comp f).toEmb = g.toEmb.comp f.toEmb ∧
            ∀ x, ((BiInterval.Emb.id I).toFun x : ℝ) = x :=
  fun _ _ _ _ _ _ _ =>
    ⟨BiInterval.Emb.ext rfl, BiInterval.Emb.ext rfl, BiInterval.Emb.ext rfl, rfl, fun _ => rfl⟩

/-- Reading an embedding between the reversed intervals keeps it preserving or reversing. -/
theorem isPreserving_reverse {I J : Interval} (f : Interval.Emb I J) :
    f.reverse.IsPreserving ↔ f.IsPreserving := by
  constructor
  · intro h a b hab
    have h' := h (a := ⟨-b, Interval.neg_mem_reverse b.2⟩) (b := ⟨-a, Interval.neg_mem_reverse a.2⟩)
      (show -(b : ℝ) < -a from neg_lt_neg hab)
    change (f.toFun a : ℝ) < f.toFun b
    simpa [Interval.Emb.reverse] using h'
  · intro h a b hab
    change (-(f.toFun ⟨-a, Interval.neg_mem_of_reverse a.2⟩ : ℝ)) <
      -(f.toFun ⟨-b, Interval.neg_mem_of_reverse b.2⟩ : ℝ)
    exact neg_lt_neg (h (show -(b : ℝ) < -a from neg_lt_neg hab))

/-- Reversal commutes with the flips. -/
theorem reverse_flip {I J : Interval} (f : Interval.Emb I J) (x : I.carrier) :
    f.reverse.toFun (I.flip.toFun x) = J.flip.toFun (f.toFun x) := by
  apply Subtype.ext
  simp [Interval.Emb.reverse, Interval.flip]

/-- The flip of an interval reverses the orientation. -/
theorem not_isPreserving_flip (I : Interval) : ¬ I.flip.IsPreserving := fun h =>
  lt_asymm (neg_lt_neg I.lt) (h (Interval.Emb.lo_lt_hi I))

/-- Both colours of a bicoloured interval have more than one point. -/
theorem two_points_each_colour (I : BiInterval) :
    (∃ x y : I.toInterval.carrier, (x : ℝ) < y ∧ (y : ℝ) < 0) ∧
      ∃ x y : I.toInterval.carrier, 0 < (x : ℝ) ∧ (x : ℝ) < y := by
  have := I.lo_neg
  have := I.hi_pos
  exact ⟨⟨⟨I.lo, I.toInterval.lo_mem⟩, ⟨I.lo / 2, ⟨by linarith, by linarith⟩⟩,
    by show I.lo < I.lo / 2; linarith, by show I.lo / 2 < 0; linarith⟩,
    ⟨⟨I.hi / 2, ⟨by linarith, by linarith⟩⟩, ⟨I.hi, I.toInterval.hi_mem⟩,
    by show 0 < I.hi / 2; linarith, by show I.hi / 2 < I.hi; linarith⟩⟩

/-- The two orientations occur. -/
theorem biUnit_reverse_ne : biUnit.reverse ≠ biUnit := fun h =>
  absurd (congrArg BiInterval.positive h) (by simp [BiInterval.reverse, biUnit])

/-- The white points of a bicoloured interval. -/
def whitePoints {white black : Bool} (I : BiInterval white black) : Set ℝ :=
  I.toInterval.carrier ∩ Set.Iic 0

/-- The black points of a bicoloured interval. -/
def blackPoints {white black : Bool} (I : BiInterval white black) : Set ℝ :=
  I.toInterval.carrier ∩ Set.Ici 0

/-- **The white and the black points are two closed connected sets which cover a bicoloured interval
and have disjoint interiors.** -/
theorem colours_cover {white black : Bool} (I : BiInterval white black) :
    (IsClosed (whitePoints I) ∧ IsPreconnected (whitePoints I)) ∧
      (IsClosed (blackPoints I) ∧ IsPreconnected (blackPoints I)) ∧
        whitePoints I ∪ blackPoints I = I.toInterval.carrier ∧
          Disjoint (interior (whitePoints I)) (interior (blackPoints I)) := by
  refine ⟨⟨isClosed_Icc.inter isClosed_Iic, ?_⟩, ⟨isClosed_Icc.inter isClosed_Ici, ?_⟩, ?_, ?_⟩
  · exact (Set.ordConnected_Icc.inter Set.ordConnected_Iic).isPreconnected
  · exact (Set.ordConnected_Icc.inter Set.ordConnected_Ici).isPreconnected
  · rw [whitePoints, blackPoints, ← Set.inter_union_distrib_left, Set.Iic_union_Ici, Set.inter_univ]
  · refine Set.disjoint_of_subset (interior_mono Set.inter_subset_right)
      (interior_mono Set.inter_subset_right) ?_
    rw [interior_Iic, interior_Ici]
    exact Set.disjoint_left.2 fun x h h' => lt_asymm (Set.mem_Iio.1 h) (Set.mem_Ioi.1 h')

/-- A colour occurs exactly if its argument says so, and then has more than one point. -/
theorem colours_occur {white black : Bool} (I : BiInterval white black) :
    ((whitePoints I).Nonempty ↔ white = true) ∧ ((blackPoints I).Nonempty ↔ black = true) ∧
      (white = true → (whitePoints I).Nontrivial) ∧
        (black = true → (blackPoints I).Nontrivial) := by
  have hlt := I.lt
  have h1 : white = true → (whitePoints I).Nontrivial := by
    rintro rfl
    have h : I.lo < min I.hi 0 := lt_min hlt I.white_part
    exact ⟨I.lo, ⟨I.lo_mem, I.white_part.le⟩, min I.hi 0,
      ⟨⟨h.le, min_le_left _ _⟩, Set.mem_Iic.2 (min_le_right _ _)⟩, h.ne⟩
  have h2 : black = true → (blackPoints I).Nontrivial := by
    rintro rfl
    have h : max I.lo 0 < I.hi := max_lt hlt I.black_part
    exact ⟨max I.lo 0, ⟨⟨le_max_left _ _, h.le⟩, Set.mem_Ici.2 (le_max_right _ _)⟩, I.hi,
      ⟨I.hi_mem, I.black_part.le⟩, h.ne⟩
  refine ⟨⟨?_, fun h => (h1 h).nonempty⟩, ⟨?_, fun h => (h2 h).nonempty⟩, h1, h2⟩
  · rintro ⟨x, hx, h0⟩
    cases white
    · exact absurd (hx.1.trans h0) (not_le.2 I.white_part)
    · rfl
  · rintro ⟨x, hx, h0⟩
    cases black
    · exact absurd (le_trans h0 hx.2) (not_le.2 I.black_part)
    · rfl

/-- Without white, all points are positive. -/
theorem pos_of_not_white {black : Bool} (I : BiInterval false black) (x : I.toInterval.carrier) :
    0 < (x : ℝ) :=
  I.white_part.trans_le x.2.1

/-- Without black, all points are negative. -/
theorem neg_of_not_black {white : Bool} (I : BiInterval white false) (x : I.toInterval.carrier) :
    (x : ℝ) < 0 :=
  x.2.2.trans_lt I.black_part

/-- No interval is without colour. -/
theorem isEmpty_colourless : IsEmpty (BiInterval false false) :=
  ⟨fun I => lt_asymm I.white_part (neg_of_not_black I ⟨I.lo, I.lo_mem⟩)⟩

/-- The image of a segment under a function without critical points is a bicoloured interval if `0`
is not one of its ends. -/
theorem exists_image (J : Interval) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hd : (∀ t, 0 < deriv F t) ∨ ∀ t, deriv F t < 0) (h0 : F J.lo ≠ 0) (h1 : F J.hi ≠ 0) :
    ∃ (white black : Bool) (I : BiInterval white black) (f : Interval.Emb J I.toInterval),
      Function.Surjective f.toFun ∧ (f.IsPreserving ↔ I.positive = true) ∧
        ∀ x : J.carrier, (f x : ℝ) = F x := by
  have key : ∀ (K : Interval), K.lo ≠ 0 → K.hi ≠ 0 → ∀ p : Bool,
      ∃ (white black : Bool) (I : BiInterval white black), I.toInterval = K ∧ I.positive = p := by
    intro K hl hh p
    rcases lt_or_gt_of_ne hl with hl | hl <;> rcases lt_or_gt_of_ne hh with hh | hh
    exacts [⟨true, false, ⟨K, hl, hh, p⟩, rfl, rfl⟩, ⟨true, true, ⟨K, hl, hh, p⟩, rfl, rfl⟩,
      ⟨false, false, ⟨K, hl, hh, p⟩, rfl, rfl⟩, ⟨false, true, ⟨K, hl, hh, p⟩, rfl, rfl⟩]
  rcases hd with hd | hd
  · have hm := strictMono_of_deriv_pos hd
    obtain ⟨w, b, I, hI, hp⟩ := key ⟨F J.lo, F J.hi, hm J.lt⟩ h0 h1 true
    have hI' : ∀ x, x ∈ I.toInterval.carrier ↔ F J.lo ≤ x ∧ x ≤ F J.hi := fun x => by
      rw [hI]
      rfl
    refine ⟨w, b, I, .ofFun F hF (fun x _ => (hd x).ne') fun x hx =>
      (hI' _).2 ⟨hm.monotone hx.1, hm.monotone hx.2⟩, fun y => ?_,
      iff_of_true (fun _ _ h => hm h) hp, fun _ => rfl⟩
    obtain ⟨x, hx, hy⟩ := intermediate_value_Icc J.lt.le hF.continuous.continuousOn ((hI' _).1 y.2)
    exact ⟨⟨x, hx⟩, Subtype.ext hy⟩
  · have hm := strictAnti_of_deriv_neg hd
    obtain ⟨w, b, I, hI, hp⟩ := key ⟨F J.hi, F J.lo, hm J.lt⟩ h1 h0 false
    have hI' : ∀ x, x ∈ I.toInterval.carrier ↔ F J.hi ≤ x ∧ x ≤ F J.lo := fun x => by
      rw [hI]
      rfl
    refine ⟨w, b, I, .ofFun F hF (fun x _ => (hd x).ne) fun x hx =>
      (hI' _).2 ⟨hm.antitone hx.2, hm.antitone hx.1⟩, fun y => ?_,
      iff_of_false (fun h => ?_) (by simp [hp]), fun _ => rfl⟩
    · obtain ⟨x, hx, hy⟩ :=
        intermediate_value_Icc' J.lt.le hF.continuous.continuousOn ((hI' _).1 y.2)
      exact ⟨⟨x, hx⟩, Subtype.ext hy⟩
    · exact lt_asymm (hm J.lt) (h (Interval.Emb.lo_lt_hi J))

/-- A coordinate which is negative on the left of a point and positive on its right extends to an
increasing function of the line. -/
theorem exists_extension {a b c : ℝ} (hac : a < c) (hcb : c < b) {u : ℝ → ℝ} (hd : deriv u c ≠ 0)
    (hu : ∀ᶠ t in 𝓝 c, ContDiffAt ℝ ∞ u t ∧ (t ∈ Set.Icc a c → u t ≤ 0) ∧
      (t ∈ Set.Icc c b → 0 ≤ u t)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t, 0 < deriv F t) ∧ F =ᶠ[𝓝 c] u ∧ F c = 0 := by
  have h0 : u c = 0 := le_antisymm (hu.self_of_nhds.2.1 ⟨hac.le, le_rfl⟩)
    (hu.self_of_nhds.2.2 ⟨le_rfl, hcb.le⟩)
  have hpos : 0 < deriv u c := by
    refine hd.lt_or_gt.resolve_left fun h => ?_
    obtain ⟨t, ⟨h1, -, -, h2⟩, ht⟩ :=
      ((((eventually_nhdsWithin_sign_eq_of_deriv_neg h h0).and hu).filter_mono
        nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hcb)).exists
    rw [sign_neg (sub_neg.2 ht.1), sign_eq_neg_one_iff] at h1
    exact h1.not_ge (h2 ⟨ht.1.le, ht.2.le⟩)
  have hc : ContinuousAt (deriv u) c :=
    (hu.self_of_nhds.1.derivWithin (m := 0) (by simp)).continuousAt
  obtain ⟨F, hF, hF', hFu, -⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq (κ₁ := u)
    (κ₂ := fun t => t - c) (lt_add_one c)
    ((hu.and (hc.eventually_const_lt hpos)).mono fun t h => ⟨h.1.1, h.2⟩)
    (.of_forall fun t => ⟨contDiffAt_id.sub contDiffAt_const, by simp⟩) (by simp [h0])
  exact ⟨F, hF, hF', hFu, hFu.self_of_nhds.trans h0⟩

/-- Two closed connected sets of more than one point which cover a segment and have disjoint
interiors are its two parts on the sides of an inner point. -/
theorem exists_cut (J : Interval) {W B : Set ℝ} (hW : IsClosed W) (hB : IsClosed B)
    (hW' : IsPreconnected W) (hB' : IsPreconnected B) (hJ : W ∪ B = J.carrier)
    (hi : Disjoint (interior W) (interior B)) (hWn : W.Nontrivial) (hBn : B.Nontrivial) :
    ∃ c, J.lo < c ∧ c < J.hi ∧ (W = Set.Icc J.lo c ∧ B = Set.Icc c J.hi ∨
      B = Set.Icc J.lo c ∧ W = Set.Icc c J.hi) := by
  have hWc : IsCompact W := (isCompact_Icc (a := J.lo) (b := J.hi)).of_isClosed_subset hW
    (Set.subset_union_left.trans hJ.subset)
  have hBc : IsCompact B := (isCompact_Icc (a := J.lo) (b := J.hi)).of_isClosed_subset hB
    (Set.subset_union_right.trans hJ.subset)
  obtain ⟨p, q, rfl⟩ : ∃ p q, W = Set.Icc p q :=
    ⟨_, _, eq_Icc_of_connected_compact ⟨hWn.nonempty, hW'⟩ hWc⟩
  obtain ⟨r, s, rfl⟩ : ∃ r s, B = Set.Icc r s :=
    ⟨_, _, eq_Icc_of_connected_compact ⟨hBn.nonempty, hB'⟩ hBc⟩
  have hpq : p < q := lt_of_not_ge fun h => hWn.not_subsingleton (Set.subsingleton_Icc_of_ge h)
  have hrs : r < s := lt_of_not_ge fun h => hBn.not_subsingleton (Set.subsingleton_Icc_of_ge h)
  have hm : ∀ x, (p ≤ x ∧ x ≤ q ∨ r ≤ x ∧ x ≤ s) ↔ J.lo ≤ x ∧ x ≤ J.hi := fun x =>
    Set.ext_iff.1 hJ x
  rw [interior_Icc, interior_Icc, Set.Ioo_disjoint_Ioo] at hi
  have h1 := (hm p).1 (.inl ⟨le_rfl, hpq.le⟩)
  have h2 := (hm q).1 (.inl ⟨hpq.le, le_rfl⟩)
  have h3 := (hm r).1 (.inr ⟨le_rfl, hrs.le⟩)
  have h4 := (hm s).1 (.inr ⟨hrs.le, le_rfl⟩)
  have h5 := (hm J.lo).2 ⟨le_rfl, J.lt.le⟩
  have h6 := (hm J.hi).2 ⟨J.lt.le, le_rfl⟩
  rcases le_or_gt q r with h | h
  · have h7 := (hm ((q + r) / 2)).2 ⟨by linarith, by linarith⟩
    have e : q = r := by rcases h7 with h7 | h7 <;> linarith
    have e1 : p = J.lo := by rcases h5 with h5 | h5 <;> linarith
    have e2 : s = J.hi := by rcases h6 with h6 | h6 <;> linarith
    subst e e1 e2
    exact ⟨q, hpq, hrs, .inl ⟨rfl, rfl⟩⟩
  · have hsp : s ≤ p := by
      rcases min_le_iff.1 hi with h' | h' <;> rcases le_max_iff.1 h' with h' | h' <;> linarith
    have h7 := (hm ((s + p) / 2)).2 ⟨by linarith, by linarith⟩
    have e : s = p := by rcases h7 with h7 | h7 <;> linarith
    have e1 : r = J.lo := by rcases h5 with h5 | h5 <;> linarith
    have e2 : q = J.hi := by rcases h6 with h6 | h6 <;> linarith
    subst e e1 e2
    exact ⟨s, hrs, hpq, .inr ⟨rfl, rfl⟩⟩

/-- **Every colouring arises.** Let two closed connected sets `W` and `B`, neither of them a single
point, cover a segment and have disjoint interiors, and let `u` be a coordinate where they meet,
negative in `W` and positive in `B`. Then the segment is isomorphic to a bicoloured interval by a
map that makes `W` white and `B` black and is `u` where they meet. It keeps the orientation: it is
increasing exactly when `positive` holds. -/
theorem exists_biInterval (J : Interval) {W B : Set ℝ} (hW : IsClosed W) (hB : IsClosed B)
    (hW' : IsPreconnected W) (hB' : IsPreconnected B) (hJ : W ∪ B = J.carrier)
    (hi : Disjoint (interior W) (interior B)) (hp : ∀ x, W ≠ {x} ∧ B ≠ {x}) {u : ℝ → ℝ}
    (hu : ∀ c ∈ W ∩ B, deriv u c ≠ 0 ∧
      ∀ᶠ t in 𝓝 c, ContDiffAt ℝ ∞ u t ∧ (t ∈ W → u t ≤ 0) ∧ (t ∈ B → 0 ≤ u t)) :
    ∃ (white black : Bool) (I : BiInterval white black) (f : Interval.Emb J I.toInterval),
      Function.Surjective f.toFun ∧ (f.IsPreserving ↔ I.positive = true) ∧
        (∀ x : J.carrier, ((x : ℝ) ∈ W ↔ (f x : ℝ) ≤ 0) ∧ ((x : ℝ) ∈ B ↔ 0 ≤ (f x : ℝ))) ∧
          ∀ c ∈ W ∩ B, ∀ᶠ t in 𝓝 c, ∀ ht : t ∈ J.carrier, (f ⟨t, ht⟩ : ℝ) = u t := by
  have hnon : ∀ S : Set ℝ, S.Nonempty → (∀ x, S ≠ {x}) → S.Nontrivial := fun S hS h =>
    Set.not_subsingleton_iff.1 fun h' =>
      h'.eq_empty_or_singleton.elim hS.ne_empty fun ⟨x, hx⟩ => h x hx
  obtain ⟨F, hF, hd, h0, h1, hc, hFu⟩ : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      ((∀ t, 0 < deriv F t) ∨ ∀ t, deriv F t < 0) ∧ F J.lo ≠ 0 ∧ F J.hi ≠ 0 ∧
        (∀ x ∈ J.carrier, (x ∈ W ↔ F x ≤ 0) ∧ (x ∈ B ↔ 0 ≤ F x)) ∧ ∀ c ∈ W ∩ B, F =ᶠ[𝓝 c] u := by
    have hlt := J.lt
    have htr : ∀ a : ℝ, ContDiff ℝ ∞ (fun t => t - a) ∧ ∀ t, 0 < deriv (fun t => t - a) t :=
      fun a => ⟨contDiff_id.sub contDiff_const, fun t => by simp⟩
    rcases W.eq_empty_or_nonempty with rfl | hWn
    · rw [Set.empty_union] at hJ
      subst hJ
      refine ⟨fun t => t - (J.lo - 1), (htr _).1, .inl (htr _).2, by simp, ne_of_gt (by linarith),
        fun x hx => ⟨iff_of_false id (not_le.2 ?_), iff_of_true hx ?_⟩, fun c h => h.1.elim⟩ <;>
      linarith [hx.1]
    rcases B.eq_empty_or_nonempty with rfl | hBn
    · rw [Set.union_empty] at hJ
      subst hJ
      refine ⟨fun t => t - (J.hi + 1), (htr _).1, .inl (htr _).2, ne_of_lt (by linarith), by simp,
        fun x hx => ⟨iff_of_true hx ?_, iff_of_false id (not_le.2 ?_)⟩, fun c h => h.2.elim⟩ <;>
      linarith [hx.2]
    obtain ⟨c, hlo, hhi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_cut J hW hB hW' hB' hJ hi
      (hnon W hWn fun x => (hp x).1) (hnon B hBn fun x => (hp x).2)
    · have h := hu c ⟨⟨hlo.le, le_rfl⟩, le_rfl, hhi.le⟩
      obtain ⟨F, hF, hd, hFu, h0⟩ := exists_extension hlo hhi h.1 h.2
      have hm := strictMono_of_deriv_pos hd
      refine ⟨F, hF, .inl hd, h0 ▸ (hm hlo).ne, h0 ▸ (hm hhi).ne', fun x hx => ?_, fun d hd => ?_⟩
      · rw [← h0, hm.le_iff_le, hm.le_iff_le]
        exact ⟨⟨fun h => h.2, fun h => ⟨hx.1, h⟩⟩, fun h => h.1, fun h => ⟨h, hx.2⟩⟩
      · rwa [le_antisymm hd.1.2 hd.2.1]
    · have h := hu c ⟨⟨le_rfl, hhi.le⟩, hlo.le, le_rfl⟩
      obtain ⟨F, hF, hd, hFu, h0⟩ := exists_extension (u := fun t => -u t) hlo hhi
        (by rw [deriv.fun_neg]; exact neg_ne_zero.2 h.1) (h.2.mono fun t ht =>
          ⟨ht.1.neg, fun h' => neg_nonpos.2 (ht.2.2 h'), fun h' => neg_nonneg.2 (ht.2.1 h')⟩)
      have hm := strictMono_of_deriv_pos hd
      refine ⟨fun t => -F t, hF.neg, .inr fun t => ?_, neg_ne_zero.2 (h0 ▸ (hm hlo).ne),
        neg_ne_zero.2 (h0 ▸ (hm hhi).ne'), fun x hx => ?_, fun d hd => ?_⟩
      · rw [deriv.fun_neg]
        exact neg_neg_of_pos (hd t)
      · rw [neg_nonpos, neg_nonneg, ← h0, hm.le_iff_le, hm.le_iff_le]
        exact ⟨⟨fun h => h.1, fun h => ⟨h, hx.2⟩⟩, fun h => h.2, fun h => ⟨hx.1, h⟩⟩
      · rw [le_antisymm hd.2.2 hd.1.1]
        filter_upwards [hFu] with t ht
        rw [ht, neg_neg]
  obtain ⟨w, b, I, f, hs, hor, hf⟩ := exists_image J hF hd h0 h1
  exact ⟨w, b, I, f, hs, hor, fun x => by rw [hf]; exact hc x x.2, fun c h => by
    filter_upwards [hFu c h] with t ht ht'
    exact (hf _).trans ht⟩

/-- An embedding of a bicoloured interval pulls each colour back to that colour. -/
theorem emb_colours {white black white' black' : Bool} {I : BiInterval white black}
    {J : BiInterval white' black'} (f : BiInterval.Emb I J) (x : I.toInterval.carrier) :
    ((f.toFun x : ℝ) ≤ 0 ↔ (x : ℝ) ≤ 0) ∧ (0 ≤ (f.toFun x : ℝ) ↔ 0 ≤ (x : ℝ)) := by
  have hpos : 0 < (x : ℝ) → 0 < (f.toFun x : ℝ) →
      ((f.toFun x : ℝ) ≤ 0 ↔ (x : ℝ) ≤ 0) ∧ (0 ≤ (f.toFun x : ℝ) ↔ 0 ≤ (x : ℝ)) := fun h h' =>
    ⟨iff_of_false h'.not_ge h.not_ge, iff_of_true h'.le h.le⟩
  have hneg : (x : ℝ) < 0 → (f.toFun x : ℝ) < 0 →
      ((f.toFun x : ℝ) ≤ 0 ↔ (x : ℝ) ≤ 0) ∧ (0 ≤ (f.toFun x : ℝ) ↔ 0 ≤ (x : ℝ)) := fun h h' =>
    ⟨iff_of_true h'.le h.le, iff_of_false h'.not_ge h.not_ge⟩
  cases white
  · exact hpos (pos_of_not_white I x) (f.colours x)
  cases black
  · exact hneg (neg_of_not_black I x) (f.colours x)
  rcases lt_trichotomy (x : ℝ) 0 with h | h | h
  · exact hneg h (f.apply_neg h)
  · obtain ⟨ε, hε, hf⟩ := f.eq_self_near
    rw [hf x (by rw [h]; simpa using hε)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · exact hpos h (f.apply_pos h)

/-- **The embeddings of bicoloured intervals are the embeddings of intervals which pull each colour
back to that colour and keep the local coordinate near the colour change.** -/
theorem exists_emb_iff {white black white' black' : Bool} {I : BiInterval white black}
    {J : BiInterval white' black'} (f : Interval.Emb I.toInterval J.toInterval) :
    (∃ g : BiInterval.Emb I J, g.toEmb = f) ↔
      (∀ x : I.toInterval.carrier, ((f x : ℝ) ≤ 0 ↔ (x : ℝ) ≤ 0) ∧ (0 ≤ (f x : ℝ) ↔ 0 ≤ (x : ℝ))) ∧
        ∃ ε > (0 : ℝ), ∀ x : I.toInterval.carrier, |(x : ℝ)| < ε → (f x : ℝ) = x := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨emb_colours g, ?_⟩
    cases white
    · exact ⟨I.lo, I.white_part, fun x hx => absurd ((le_abs_self _).trans_lt hx) x.2.1.not_gt⟩
    cases black
    · exact ⟨-I.hi, neg_pos.2 I.black_part,
        fun x hx => absurd ((neg_le_abs _).trans_lt hx) (neg_le_neg x.2.2).not_gt⟩
    · exact g.eq_self_near
  · rintro ⟨h, h'⟩
    cases white
    · exact ⟨⟨f, fun x => not_le.1 fun h0 => (pos_of_not_white I x).not_ge ((h x).1.1 h0)⟩, rfl⟩
    cases black
    · exact ⟨⟨f, fun x => not_le.1 fun h0 => (neg_of_not_black I x).not_ge ((h x).2.1 h0)⟩, rfl⟩
    · exact ⟨⟨f, h'⟩, rfl⟩

/-- Identities and composites of embeddings of bicoloured intervals are such. -/
theorem exists_id_comp {white black white' black' white'' black'' : Bool}
    {I : BiInterval white black} {J : BiInterval white' black'} {K : BiInterval white'' black''}
    (g : BiInterval.Emb J K) (f : BiInterval.Emb I J) :
    (∃ h : BiInterval.Emb I I, h.toEmb = .id I.toInterval) ∧
      ∃ h : BiInterval.Emb I K, h.toEmb = g.toEmb.comp f.toEmb := by
  obtain ⟨hf, ε, hε, hf'⟩ := (exists_emb_iff f.toEmb).1 ⟨f, rfl⟩
  obtain ⟨hg, δ, hδ, hg'⟩ := (exists_emb_iff g.toEmb).1 ⟨g, rfl⟩
  refine ⟨(exists_emb_iff _).2 ⟨fun x => ⟨Iff.rfl, Iff.rfl⟩, 1, one_pos, fun _ _ => rfl⟩,
    (exists_emb_iff _).2 ⟨fun x => ⟨(hg _).1.trans (hf x).1, (hg _).2.trans (hf x).2⟩,
      min ε δ, lt_min hε hδ, fun x hx => ?_⟩⟩
  have h := hf' x (hx.trans_le (min_le_left _ _))
  exact (hg' _ (by rw [h]; exact hx.trans_le (min_le_right _ _))).trans h

/-- Between white intervals all embeddings of intervals are allowed, those which reverse the
orientation or move the coordinate included, and between black ones. -/
theorem exists_emb_of_oneColour {I J : BiInterval true false} {I' J' : BiInterval false true}
    (f : Interval.Emb I.toInterval J.toInterval) (f' : Interval.Emb I'.toInterval J'.toInterval) :
    (∃ g : BiInterval.Emb I J, g.toEmb = f) ∧ ∃ g : BiInterval.Emb I' J', g.toEmb = f' :=
  ⟨⟨⟨f, fun x => neg_of_not_black J (f x)⟩, rfl⟩, ⟨⟨f', fun x => pos_of_not_white J' (f' x)⟩, rfl⟩⟩

/-- A white interval embeds into a genuinely bicoloured one as a white subinterval, and a black
interval as a black one. -/
theorem exists_emb_iff_subinterval {I : BiInterval true false} {I' : BiInterval false true}
    {J : BiInterval} (f : Interval.Emb I.toInterval J.toInterval)
    (f' : Interval.Emb I'.toInterval J.toInterval) :
    ((∃ g : BiInterval.Emb I J, g.toEmb = f) ↔
        ∃ g : BiInterval.WhiteEmb I.toInterval J, g.toEmb = f) ∧
      ((∃ g : BiInterval.Emb I' J, g.toEmb = f') ↔
        ∃ g : BiInterval.BlackEmb I'.toInterval J, g.toEmb = f') := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rintro ⟨g, rfl⟩
  exacts [⟨⟨g.toEmb, g.colours⟩, rfl⟩, ⟨⟨g.toEmb, g.neg⟩, rfl⟩, ⟨⟨g.toEmb, g.colours⟩, rfl⟩,
    ⟨⟨g.toEmb, g.pos⟩, rfl⟩]

/-- An interval embeds only into one in which all its colours occur. -/
theorem colours_le_of_emb {white black white' black' : Bool} {I : BiInterval white black}
    {J : BiInterval white' black'} (f : BiInterval.Emb I J) : white ≤ white' ∧ black ≤ black' := by
  constructor
  · rintro rfl
    obtain ⟨x, hx, h0⟩ := (colours_occur I).1.2 rfl
    exact (colours_occur J).1.1
      ⟨f.toFun ⟨x, hx⟩, (f.toFun ⟨x, hx⟩).2, (emb_colours f ⟨x, hx⟩).1.2 h0⟩
  · rintro rfl
    obtain ⟨x, hx, h0⟩ := (colours_occur I).2.1.2 rfl
    exact (colours_occur J).2.1.1
      ⟨f.toFun ⟨x, hx⟩, (f.toFun ⟨x, hx⟩).2, (emb_colours f ⟨x, hx⟩).2.2 h0⟩

/-- Away from the colour change the coordinate may be bent. -/
theorem exists_biEmb_ne_id :
    ∃ (f : BiInterval.Emb (⟨⟨-1, 1, neg_one_lt_zero.trans zero_lt_one⟩, neg_one_lt_zero, zero_lt_one, true⟩ : BiInterval)
      (⟨⟨-2, 2, (neg_neg_of_pos two_pos).trans two_pos⟩, neg_neg_of_pos two_pos, two_pos, true⟩ : BiInterval)),
      ∃ x, (f.toFun x : ℝ) ≠ x := by
  have hd : ∀ x : ℝ, 0 < deriv (fun t => t + expNegInvGlue (t - 1 / 2)) x := fun x => by
    have hg : DifferentiableAt ℝ (fun t => expNegInvGlue (t - 1 / 2)) x :=
      ((expNegInvGlue.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)).differentiable
        one_ne_zero x
    rw [deriv_fun_add differentiableAt_fun_id hg, deriv_id'']
    have hm : Monotone fun t => expNegInvGlue (t - 1 / 2) :=
      fun a b h => expNegInvGlue.monotone (by linarith)
    linarith [hm.deriv_nonneg (x := x)]
  have hle : ∀ y : ℝ, y ≤ 1 → expNegInvGlue y ≤ 1 := fun y _ => by
    by_cases hy : y ≤ 0
    · simp [expNegInvGlue.zero_of_nonpos hy]
    · simp only [expNegInvGlue, if_neg hy]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 hy).le))
  refine ⟨⟨.ofFun (fun t => t + expNegInvGlue (t - 1 / 2))
    (contDiff_id.add (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)))
    (fun x _ => (hd x).ne') (fun x hx => ?_), 1 / 2, by norm_num, fun x hx => ?_⟩,
    ⟨1, by norm_num [Interval.carrier, biUnit]⟩, ?_⟩
  · have h1 : (-1 : ℝ) ≤ x := hx.1
    have h2 : x ≤ (1 : ℝ) := hx.2
    have := expNegInvGlue.nonneg (x - 1 / 2)
    have := hle (x - 1 / 2) (by linarith)
    exact ⟨show (-2 : ℝ) ≤ _ by linarith, show _ ≤ (2 : ℝ) by linarith⟩
  · have := (abs_lt.1 hx).2
    show (x : ℝ) + expNegInvGlue ((x : ℝ) - 1 / 2) = x
    rw [expNegInvGlue.zero_of_nonpos (by linarith), add_zero]
  · have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 - 1 / 2 by norm_num)
    simp only [Interval.Emb.ofFun]
    linarith

/-- A scaling is no embedding of bicoloured intervals. -/
theorem not_biEmb_double :
    ¬ ∃ f : BiInterval.Emb (⟨⟨-1, 1, neg_one_lt_zero.trans zero_lt_one⟩, neg_one_lt_zero, zero_lt_one, true⟩ : BiInterval)
      (⟨⟨-2, 2, (neg_neg_of_pos two_pos).trans two_pos⟩, neg_neg_of_pos two_pos, two_pos, true⟩ : BiInterval),
      ∀ x, (f.toFun x : ℝ) = 2 * x := by
  rintro ⟨f, hf⟩
  obtain ⟨ε, hε, h⟩ := f.eq_self_near
  let d := min (ε / 2) 1
  have hd : 0 < d := lt_min (half_pos hε) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hm : d ∈ biUnit.toInterval.carrier := ⟨by show (-1 : ℝ) ≤ d; linarith, hd1⟩
  have := h ⟨d, hm⟩ (by rw [abs_of_pos hd]; linarith [min_le_left (ε / 2) 1])
  rw [hf] at this
  linarith

/-- Bending the coordinate on the black side up to the colour change gives no embedding. -/
theorem not_biEmb_bendBlack :
    ¬ ∃ f : BiInterval.Emb (⟨⟨-1, 1, neg_one_lt_zero.trans zero_lt_one⟩, neg_one_lt_zero, zero_lt_one, true⟩ : BiInterval)
      (⟨⟨-2, 2, (neg_neg_of_pos two_pos).trans two_pos⟩, neg_neg_of_pos two_pos, two_pos, true⟩ : BiInterval),
      ∀ x, (f.toFun x : ℝ) = x + expNegInvGlue x := by
  rintro ⟨f, hf⟩
  obtain ⟨ε, hε, h⟩ := f.eq_self_near
  let d := min (ε / 2) 1
  have hd : 0 < d := lt_min (half_pos hε) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hm : d ∈ biUnit.toInterval.carrier := ⟨by show (-1 : ℝ) ≤ d; linarith, hd1⟩
  have := h ⟨d, hm⟩ (by rw [abs_of_pos hd]; linarith [min_le_left (ε / 2) 1])
  rw [hf] at this
  linarith [expNegInvGlue.pos_of_pos hd]

/-- The identity of the coordinate preserves or reverses the orientation as the two bits say. -/
theorem isPreserving_incl_iff :
    (BiInterval.Emb.incl (I := biUnit) (J := biTwo) (by norm_num [biUnit, biTwo])
        (by norm_num [biUnit, biTwo])).IsPreserving ∧
      ¬ (BiInterval.flip biUnit).IsPreserving :=
  ⟨rfl, BiInterval.not_isPreserving_flip _⟩

/-- The interval `[-1, -1/2]` is a white subinterval of `[-1, 1]`. -/
theorem exists_whiteEmb : ∃ g : BiInterval.WhiteEmb ⟨-1, -1 / 2, by norm_num⟩ biUnit,
    ∀ x, (g.toFun x : ℝ) = x :=
  ⟨⟨.incl (by norm_num [biUnit]) (by norm_num [biUnit]),
    fun x => lt_of_le_of_lt x.2.2 (by norm_num)⟩, fun _ => rfl⟩

/-- The interval `[1/2, 1]` is a black subinterval of `[-1, 1]`. -/
theorem exists_blackEmb : ∃ g : BiInterval.BlackEmb ⟨1 / 2, 1, by norm_num⟩ biUnit,
    ∀ x, (g.toFun x : ℝ) = x :=
  ⟨⟨.incl (by norm_num [biUnit]) (by norm_num [biUnit]),
    fun x => lt_of_lt_of_le (by norm_num) x.2.1⟩, fun _ => rfl⟩

/-- The whole white part, which reaches the colour change, is no white subinterval. -/
theorem not_whiteEmb_whole : ¬ ∃ g : BiInterval.WhiteEmb ⟨-1, 0, neg_one_lt_zero⟩
    (⟨⟨-1, 1, neg_one_lt_zero.trans zero_lt_one⟩, neg_one_lt_zero, zero_lt_one, true⟩ : BiInterval),
    ∀ x, (g.toFun x : ℝ) = x := by
  rintro ⟨g, hg⟩
  have h := g.neg ⟨0, by norm_num [Interval.carrier]⟩
  rw [hg] at h
  exact lt_irrefl _ h

/-- The whole black part, which reaches the colour change, is no black subinterval. -/
theorem not_blackEmb_whole : ¬ ∃ g : BiInterval.BlackEmb ⟨0, 1, zero_lt_one⟩
    (⟨⟨-1, 1, neg_one_lt_zero.trans zero_lt_one⟩, neg_one_lt_zero, zero_lt_one, true⟩ : BiInterval),
    ∀ x, (g.toFun x : ℝ) = x := by
  rintro ⟨g, hg⟩
  have h := g.pos ⟨0, by norm_num [Interval.carrier]⟩
  rw [hg] at h
  exact lt_irrefl _ h

/-- A white and a black subinterval have no point in common. -/
theorem white_ne_black {K L : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
    (g' : BiInterval.BlackEmb L I) (x : K.carrier) (y : L.carrier) : g.toFun x ≠ g'.toFun y :=
  fun h => lt_asymm (g.neg x) (h ▸ g'.pos y)

/-- An increasing white subinterval of a positive interval keeps the orientation, and of a
negative one reverses it. -/
theorem isPreserving_whiteEmb {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
    (h : g.toEmb.IsPreserving) : g.IsPreserving ↔ I.positive = true :=
  ⟨fun h' => h'.1 h, fun h' => iff_of_true h h'⟩

/-- A white subinterval keeps the orientation if it is increasing in a positive interval or
decreasing in a negative one, and not otherwise. -/
theorem isPreserving_whiteEmb_iff {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) :
    g.IsPreserving ↔ StrictMono g.toFun ∧ I.positive = true ∨
      StrictAnti g.toFun ∧ I.positive = false := by
  rw [← g.toEmb.not_isPreserving_iff, ← Bool.not_eq_true]
  exact iff_iff_and_or_not_and_not

/-- A black subinterval keeps the orientation if it is increasing in a positive interval or
decreasing in a negative one, and not otherwise. -/
theorem isPreserving_blackEmb_iff {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) :
    g.IsPreserving ↔ StrictMono g.toFun ∧ I.positive = true ∨
      StrictAnti g.toFun ∧ I.positive = false := by
  rw [← g.toEmb.not_isPreserving_iff, ← Bool.not_eq_true]
  exact iff_iff_and_or_not_and_not

end ConformalNet.IntervalTests

end
