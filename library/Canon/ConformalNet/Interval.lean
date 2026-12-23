/-
Intervals, bicoloured intervals and their embeddings, for conformal nets and defects.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Intervals and bicoloured intervals

Conformal nets take values on intervals: oriented one-manifolds diffeomorphic to `[0, 1]`. Every
such interval has an orientation preserving diffeomorphism to a segment of the real line with its
usual orientation, so the segments, with all smooth embeddings among them, form an equivalent
category; that is the category used here.

A bicoloured interval has a white part and a black part, either of which may be empty. If both
occur they meet in one point, and a coordinate near that point is negative on the white side. The
coordinate extends to a diffeomorphism with a segment `[a, b]`, `a < 0 < b`, the white part going to
`[a, 0]`. It need not respect the orientation, so a bit records whether it does. An interval of one
colour goes to a segment on one side of `0`.

## Main definitions

* `ConformalNet.Interval`, `ConformalNet.Interval.Emb`: intervals and their embeddings.
* `ConformalNet.Interval.reverse`, `ConformalNet.Interval.Emb.reverse`: reversal of orientation.
* `ConformalNet.BiInterval`, `ConformalNet.BiInterval.Emb`: bicoloured intervals, by default those
  in which both colours occur, and their embeddings.
* `ConformalNet.BiInterval.WhiteEmb`, `ConformalNet.BiInterval.BlackEmb`: intervals embedded in
  the white part or in the black part of a bicoloured interval.
-/

open scoped ContDiff

namespace ConformalNet

/-- An interval: a segment `[lo, hi]` of the real line, `lo < hi`, oriented as the line is.

See more: bdh-conformal-nets-iv p.7
Convention: an interval is given by a segment of the real line with the usual orientation; every smooth oriented one-manifold diffeomorphic to the closed unit interval is isomorphic to one, orientation preserved, so this is an equivalent category. -/
@[ext]
structure Interval where
  /-- The left end. -/
  lo : ℝ
  /-- The right end. -/
  hi : ℝ
  /-- An interval is not a point. -/
  lt : lo < hi

namespace Interval

/-- The points of an interval. -/
def carrier (I : Interval) : Set ℝ := Set.Icc I.lo I.hi

theorem lo_mem (I : Interval) : I.lo ∈ I.carrier := ⟨le_rfl, I.lt.le⟩

theorem hi_mem (I : Interval) : I.hi ∈ I.carrier := ⟨I.lt.le, le_rfl⟩

/-- An embedding of intervals: a map of the segments that is the restriction of a smooth function
of the line whose derivative vanishes nowhere on the segment. It may reverse the orientation and
need not send boundary to boundary.

See more: bdh-conformal-nets-iv p.7
Convention: smoothness up to the ends is asked as the existence of a smooth extension to the line, which is the same by Seeley's extension theorem. -/
@[ext]
structure Emb (I J : Interval) where
  /-- The map of points. -/
  toFun : I.carrier → J.carrier
  /-- It is smooth and immersive. -/
  exists_extension : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
    ∀ x : I.carrier, F x = toFun x ∧ deriv F x ≠ 0

namespace Emb

variable {I J K : Interval}

instance : CoeFun (Emb I J) fun _ => I.carrier → J.carrier := ⟨Emb.toFun⟩

/-- An embedding preserves the orientation when it is strictly increasing. -/
def IsPreserving (f : Emb I J) : Prop := StrictMono f.toFun

/-- The identity embedding. -/
def id (I : Interval) : Emb I I :=
  ⟨fun x => x, fun x => x, contDiff_id, fun x => ⟨rfl, by simp⟩⟩

/-- The composite `g ∘ f`. -/
def comp (g : Emb J K) (f : Emb I J) : Emb I K :=
  ⟨fun x => g (f x), by
    obtain ⟨F, hF, hf⟩ := f.exists_extension
    obtain ⟨G, hG, hg⟩ := g.exists_extension
    refine ⟨G ∘ F, hG.comp hF, fun x => ⟨?_, ?_⟩⟩
    · simp [(hf x).1, (hg (f x)).1]
    · rw [deriv_comp _ ((hG.differentiable (by simp)).differentiableAt)
        ((hF.differentiable (by simp)).differentiableAt), (hf x).1]
      exact mul_ne_zero (hg (f x)).2 (hf x).2⟩

/-- The points in the image of an embedding. -/
def range (f : Emb I J) : Set ℝ := Set.range fun x : I.carrier => (f x : ℝ)

/-- The embedding given by a smooth function of the line that maps the first segment into the
second and whose derivative vanishes nowhere on it. -/
def ofFun (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hd : ∀ x ∈ I.carrier, deriv F x ≠ 0)
    (hm : ∀ x ∈ I.carrier, F x ∈ J.carrier) : Emb I J :=
  ⟨fun x => ⟨F x, hm x x.2⟩, F, hF, fun x => ⟨rfl, hd x x.2⟩⟩

/-- The reflection `x ↦ c - x`, as an embedding. -/
def reflect (c : ℝ) (h₁ : J.lo ≤ c - I.hi) (h₂ : c - I.lo ≤ J.hi) : Emb I J :=
  ofFun (fun x => c - x) (contDiff_const.sub contDiff_id) (fun x _ => by simp)
    fun _ hx => ⟨h₁.trans (sub_le_sub_left hx.2 c), (sub_le_sub_left hx.1 c).trans h₂⟩

/-- The translation `x ↦ x + c`, as an embedding. -/
def shift (c : ℝ) (h₁ : J.lo ≤ I.lo + c) (h₂ : I.hi + c ≤ J.hi) : Emb I J :=
  ofFun (fun x => x + c) (contDiff_id.add contDiff_const) (fun x _ => by simp)
    fun x hx => ⟨h₁.trans (by linarith [hx.1]), le_trans (by linarith [hx.2]) h₂⟩

/-- The inclusion of a subinterval. -/
def incl (h₁ : J.lo ≤ I.lo) (h₂ : I.hi ≤ J.hi) : Emb I J :=
  ⟨fun x => ⟨x, h₁.trans x.2.1, x.2.2.trans h₂⟩, fun x => x, contDiff_id,
    fun x => ⟨rfl, by simp⟩⟩

/-- The image avoids the ends of the target: the embedding is into the interior. -/
def IntoInterior (f : Emb I J) : Prop := f.range ⊆ Set.Ioo J.lo J.hi

/-- The points `lo` and `hi` of an interval, in this order. -/
theorem lo_lt_hi (I : Interval) : (⟨I.lo, I.lo_mem⟩ : I.carrier) < ⟨I.hi, I.hi_mem⟩ := I.lt

/-- An embedding is increasing or decreasing. -/
theorem isPreserving_or_strictAnti (f : Emb I J) : f.IsPreserving ∨ StrictAnti f.toFun := by
  obtain ⟨F, hF, hf⟩ := f.exists_extension
  have hd : ContinuousOn (deriv F) (Set.Icc I.lo I.hi) :=
    (hF.continuous_deriv (by simp)).continuousOn
  have hne : ∀ t ∈ Set.Icc I.lo I.hi, deriv F t ≠ 0 := fun t ht => (hf ⟨t, ht⟩).2
  have hc : ContinuousOn F (Set.Icc I.lo I.hi) := hF.continuous.continuousOn
  by_cases hneg : ∃ t ∈ Set.Icc I.lo I.hi, deriv F t < 0
  · obtain ⟨t, ht, hlt⟩ := hneg
    have hall : ∀ s ∈ interior (Set.Icc I.lo I.hi), deriv F s < 0 := fun s hs => by
      rcases lt_or_gt_of_ne (hne s (interior_subset hs)) with h | h
      · exact h
      · obtain ⟨c, hc', h0⟩ := isPreconnected_Icc.intermediate_value ht (interior_subset hs) hd
          ⟨hlt.le, h.le⟩
        exact absurd h0 (hne c hc')
    refine Or.inr fun a b hab => Subtype.coe_lt_coe.1 ?_
    rw [← (hf a).1, ← (hf b).1]
    exact strictAntiOn_of_deriv_neg (convex_Icc _ _) hc hall a.2 b.2 hab
  · push Not at hneg
    have hall : ∀ s ∈ interior (Set.Icc I.lo I.hi), 0 < deriv F s := fun s hs =>
      (hneg s (interior_subset hs)).lt_of_ne (hne s (interior_subset hs)).symm
    refine Or.inl fun a b hab => Subtype.coe_lt_coe.1 ?_
    rw [← (hf a).1, ← (hf b).1]
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _) hc hall a.2 b.2 hab

/-- A reflection reverses the orientation. -/
theorem not_isPreserving_reflect (c : ℝ) (h₁ : J.lo ≤ c - I.hi) (h₂ : c - I.lo ≤ J.hi) :
    ¬ (reflect c h₁ h₂).IsPreserving := fun h =>
  lt_asymm (sub_lt_sub_left I.lt c) (h (lo_lt_hi I))

/-- A translation preserves the orientation. -/
theorem isPreserving_shift (c : ℝ) (h₁ : J.lo ≤ I.lo + c) (h₂ : I.hi + c ≤ J.hi) :
    (shift c h₁ h₂).IsPreserving := fun a b h =>
  show (a : ℝ) + c < b + c by linarith [show (a : ℝ) < b from h]

/-- An embedding is not both increasing and decreasing. -/
theorem not_isPreserving_iff (f : Emb I J) : ¬ f.IsPreserving ↔ StrictAnti f.toFun :=
  ⟨f.isPreserving_or_strictAnti.resolve_left,
    fun h h' => lt_asymm (h (lo_lt_hi I)) (h' (lo_lt_hi I))⟩

/-- The identity preserves the orientation. -/
theorem isPreserving_id : (Emb.id I).IsPreserving := fun _ _ h => h

/-- A composite preserves the orientation when both factors or neither of them does. -/
theorem isPreserving_comp (g : Emb J K) (f : Emb I J) :
    (g.comp f).IsPreserving ↔ (g.IsPreserving ↔ f.IsPreserving) := by
  by_cases hg : g.IsPreserving <;> by_cases hf : f.IsPreserving
  · exact iff_of_true (hg.comp hf) (iff_of_true hg hf)
  · refine iff_of_false ((not_isPreserving_iff _).2 ?_) (by tauto)
    exact hg.comp_strictAnti ((not_isPreserving_iff _).1 hf)
  · refine iff_of_false ((not_isPreserving_iff _).2 ?_) (by tauto)
    exact ((not_isPreserving_iff _).1 hg).comp_strictMono hf
  · exact iff_of_true
      (((not_isPreserving_iff _).1 hg).comp ((not_isPreserving_iff _).1 hf)) (iff_of_false hg hf)

end Emb

/-- The interval with the opposite orientation, written again as a segment with the usual one:
its image under `t ↦ -t`. -/
def reverse (I : Interval) : Interval := ⟨-I.hi, -I.lo, neg_lt_neg I.lt⟩

theorem neg_mem_reverse {I : Interval} {x : ℝ} (h : x ∈ I.carrier) : -x ∈ I.reverse.carrier :=
  ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem neg_mem_of_reverse {I : Interval} {x : ℝ} (h : x ∈ I.reverse.carrier) : -x ∈ I.carrier :=
  ⟨by simpa [reverse] using neg_le_neg h.2, by simpa [reverse] using neg_le_neg h.1⟩

theorem reverse_reverse (I : Interval) : I.reverse.reverse = I := by
  ext <;> simp [reverse]

/-- An embedding, read between the intervals with the opposite orientations. -/
def Emb.reverse {I J : Interval} (f : Emb I J) : Emb I.reverse J.reverse :=
  ⟨fun x => ⟨-(f ⟨-x, neg_mem_of_reverse x.2⟩ : ℝ), neg_mem_reverse (f _).2⟩, by
    obtain ⟨F, hF, hf⟩ := f.exists_extension
    refine ⟨fun t => -F (-t), (hF.comp contDiff_neg).neg, fun x => ⟨?_, ?_⟩⟩
    · simp [(hf ⟨-x, neg_mem_of_reverse x.2⟩).1]
    · have hd := ((hF.differentiable (by simp)) (-(x : ℝ))).hasDerivAt
      have h : HasDerivAt (fun t => -F (-t)) (deriv F (-(x : ℝ))) (x : ℝ) := by
        simpa using (hd.comp (x : ℝ) (hasDerivAt_neg (x : ℝ))).fun_neg
      rw [h.deriv]
      exact (hf ⟨-x, neg_mem_of_reverse x.2⟩).2⟩

/-- The orientation reversing identification of an interval with the reversed one. -/
def flip (I : Interval) : Emb I I.reverse :=
  ⟨fun x => ⟨-x, neg_mem_reverse x.2⟩, fun x => -x, contDiff_neg, fun x => ⟨rfl, by simp⟩⟩

end Interval

/-- A bicoloured interval: a segment of the real line that neither begins nor ends at `0`, white
where `t ≤ 0` and black where `0 ≤ t`. The two arguments say which colours occur. By default both
do, `lo < 0 < hi`, and the real coordinate is the local coordinate at the colour change.
`positive` says that the orientation is the usual one of the line.

See more: bdh-conformal-nets-iv p.8
Convention: by default both colours occur; defects take the intervals of one colour from the nets. White is `t ≤ 0` and black `0 ≤ t` in a coordinate of the whole interval, an equivalent category; embeddings of an interval of one colour ignore it. `positive` says whether it preserves the orientation. -/
@[ext]
structure BiInterval (white black : Bool := true) extends Interval where
  /-- The white part is not a point, and is empty without `white`. -/
  white_part : match white with
    | true => lo < 0
    | false => 0 < lo
  /-- The black part is not a point, and is empty without `black`. -/
  black_part : match black with
    | true => 0 < hi
    | false => hi < 0
  /-- Whether the orientation is that of the line. -/
  positive : Bool

namespace BiInterval

/-- With both colours, the left end is white. -/
theorem lo_neg (I : BiInterval) : I.lo < 0 := I.white_part

/-- With both colours, the right end is black. -/
theorem hi_pos (I : BiInterval) : 0 < I.hi := I.black_part

/-- An embedding of bicoloured intervals: an embedding of intervals that keeps the colours and the
local coordinate. If both colours occur it is the identity of the coordinate near the colour
change, from which it follows that the colours are kept and that the orientation is preserved
exactly when the two bits agree. If one colour occurs, its values have that colour and no other.

See more: bdh-conformal-nets-iv p.8 -/
@[ext]
structure Emb {white black white' black' : Bool} (I : BiInterval white black)
    (J : BiInterval white' black') extends Interval.Emb I.toInterval J.toInterval where
  /-- It preserves the local coordinate and the colours. -/
  colours : match (generalizing := false) white, black with
    | true, true => ∃ ε > (0 : ℝ), ∀ x : I.toInterval.carrier, |(x : ℝ)| < ε → (toFun x : ℝ) = x
    | true, false => ∀ x, (toFun x : ℝ) < 0
    | false, _ => ∀ x, 0 < (toFun x : ℝ)

namespace Emb

variable {white black : Bool} {I J K : BiInterval} {L : BiInterval white black}

/-- If both colours occur, an embedding preserves the local coordinate. -/
theorem eq_self_near (f : Emb I L) :
    ∃ ε > (0 : ℝ), ∀ x : I.toInterval.carrier, |(x : ℝ)| < ε → (f.toFun x : ℝ) = x :=
  f.colours

/-- The colour change is a point of a bicoloured interval. -/
theorem zero_mem_carrier (I : BiInterval) : (0 : ℝ) ∈ I.toInterval.carrier :=
  ⟨I.lo_neg.le, I.hi_pos.le⟩

/-- An embedding of bicoloured intervals is increasing in the coordinate. -/
theorem strictMono (f : Emb I L) : StrictMono f.toFun := by
  refine f.toEmb.isPreserving_or_strictAnti.resolve_right fun h => ?_
  obtain ⟨ε, hε, hf⟩ := f.eq_self_near
  obtain ⟨δ, h0, hδ⟩ := exists_between (lt_min hε I.hi_pos)
  have hmem : δ ∈ I.toInterval.carrier :=
    ⟨I.lo_neg.le.trans h0.le, (hδ.trans_le (min_le_right _ _)).le⟩
  have h1 : (f.toFun ⟨δ, hmem⟩ : ℝ) < f.toFun ⟨0, zero_mem_carrier I⟩ :=
    h (a := ⟨0, zero_mem_carrier I⟩) (b := ⟨δ, hmem⟩) (Subtype.mk_lt_mk.2 h0)
  rw [hf _ (by simpa [abs_of_pos h0] using hδ.trans_le (min_le_left _ _)),
    hf _ (by simpa using hε)] at h1
  exact absurd h1 (not_lt.2 h0.le)

/-- An embedding of bicoloured intervals sends white points to white points. -/
theorem apply_neg (f : Emb I L) {x : I.toInterval.carrier} (hx : (x : ℝ) < 0) :
    (f.toFun x : ℝ) < 0 := by
  obtain ⟨ε, hε, hf⟩ := f.eq_self_near
  have h : (f.toFun x : ℝ) < f.toFun ⟨0, zero_mem_carrier I⟩ :=
    f.strictMono (show x < ⟨0, zero_mem_carrier I⟩ from hx)
  rwa [hf ⟨0, zero_mem_carrier I⟩ (by simpa using hε)] at h

/-- An embedding of bicoloured intervals sends black points to black points. -/
theorem apply_pos (f : Emb I L) {x : I.toInterval.carrier} (hx : 0 < (x : ℝ)) :
    0 < (f.toFun x : ℝ) := by
  obtain ⟨ε, hε, hf⟩ := f.eq_self_near
  have h : (f.toFun ⟨0, zero_mem_carrier I⟩ : ℝ) < f.toFun x :=
    f.strictMono (show (⟨0, zero_mem_carrier I⟩ : I.toInterval.carrier) < x from hx)
  rwa [hf ⟨0, zero_mem_carrier I⟩ (by simpa using hε)] at h

/-- An embedding of bicoloured intervals preserves the orientation when the two bits agree. -/
def IsPreserving (_f : Emb I J) : Prop := I.positive = J.positive

/-- The identity embedding. -/
def id (I : BiInterval) : Emb I I :=
  ⟨Interval.Emb.id I.toInterval, 1, one_pos, fun _ _ => rfl⟩

/-- The composite `g ∘ f`. -/
def comp (g : Emb J K) (f : Emb I J) : Emb I K :=
  ⟨g.toEmb.comp f.toEmb, by
    obtain ⟨ε, hε, hf⟩ := f.eq_self_near
    obtain ⟨δ, hδ, hg⟩ := g.eq_self_near
    refine ⟨min ε δ, lt_min hε hδ, fun x hx => ?_⟩
    have h := hf x (hx.trans_le (min_le_left _ _))
    show (g.toEmb (f.toEmb x) : ℝ) = x
    rw [hg _ (by rw [h]; exact hx.trans_le (min_le_right _ _)), h]⟩

/-- The inclusion of a bicoloured subinterval. -/
def incl (h₁ : J.lo ≤ I.lo) (h₂ : I.hi ≤ J.hi) : Emb I J :=
  ⟨Interval.Emb.incl h₁ h₂, 1, one_pos, fun _ _ => rfl⟩

end Emb

/-- The bicoloured interval with the same coordinate and the opposite orientation. -/
def reverse (I : BiInterval) : BiInterval := { I with positive := !I.positive }

/-- The identity of the coordinate, from a bicoloured interval to the oppositely oriented one. -/
def flip (I : BiInterval) : Emb I I.reverse :=
  ⟨Interval.Emb.id I.toInterval, 1, one_pos, fun _ _ => rfl⟩

/-- The identity of the coordinate reverses the orientation. -/
theorem not_isPreserving_flip (I : BiInterval) : ¬ I.flip.IsPreserving := by
  show ¬ I.positive = (!I.positive)
  cases I.positive <;> simp

/-- An interval embedded in the white part of a bicoloured interval, away from the colour change. Of
the source's colour preserving embeddings these are those of a white interval into one of both
colours: no point goes to a black one or to the colour change. `BiInterval.Emb` has them all.

See more: bdh-conformal-nets-iv p.8 -/
@[ext]
structure WhiteEmb (K : Interval) (I : BiInterval) extends Interval.Emb K I.toInterval where
  /-- The image is white. -/
  neg : ∀ x, (toFun x : ℝ) < 0

/-- An interval embedded in the black part of a bicoloured interval, away from the colour change. Of
the source's colour preserving embeddings these are those of a black interval into one of both
colours: no point goes to a white one or to the colour change. `BiInterval.Emb` has them all.

See more: bdh-conformal-nets-iv p.8 -/
@[ext]
structure BlackEmb (K : Interval) (I : BiInterval) extends Interval.Emb K I.toInterval where
  /-- The image is black. -/
  pos : ∀ x, 0 < (toFun x : ℝ)

/-- An embedding into the white part preserves the orientation when it is increasing exactly if
the bicoloured interval is positive. -/
def WhiteEmb.IsPreserving {K : Interval} {I : BiInterval} (f : WhiteEmb K I) : Prop :=
  f.toEmb.IsPreserving ↔ I.positive

/-- An embedding into the black part preserves the orientation when it is increasing exactly if
the bicoloured interval is positive. -/
def BlackEmb.IsPreserving {K : Interval} {I : BiInterval} (f : BlackEmb K I) : Prop :=
  f.toEmb.IsPreserving ↔ I.positive

/-- A white subinterval followed by an embedding of the intervals inside it. -/
def WhiteEmb.comp {K L : Interval} {I : BiInterval} (g : WhiteEmb L I) (f : Interval.Emb K L) :
    WhiteEmb K I :=
  ⟨g.toEmb.comp f, fun x => g.neg (f x)⟩

/-- A black subinterval followed by an embedding of the intervals inside it. -/
def BlackEmb.comp {K L : Interval} {I : BiInterval} (g : BlackEmb L I) (f : Interval.Emb K L) :
    BlackEmb K I :=
  ⟨g.toEmb.comp f, fun x => g.pos (f x)⟩

/-- A white subinterval, carried along an embedding of bicoloured intervals. -/
def Emb.compWhite {I J : BiInterval} {K : Interval} (f : Emb I J) (g : WhiteEmb K I) :
    WhiteEmb K J :=
  ⟨f.toEmb.comp g.toEmb, fun x => f.apply_neg (g.neg x)⟩

/-- A black subinterval, carried along an embedding of bicoloured intervals. -/
def Emb.compBlack {I J : BiInterval} {K : Interval} (f : Emb I J) (g : BlackEmb K I) :
    BlackEmb K J :=
  ⟨f.toEmb.comp g.toEmb, fun x => f.apply_pos (g.pos x)⟩

end BiInterval

end ConformalNet
