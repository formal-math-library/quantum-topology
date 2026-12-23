import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Basic

/-!
# Agreement of two pictures along a change of heights

Two pictures in space agree along an increasing change `g` of the heights when their points
correspond by a compact relation that respects `g` and, at every height, the order from left to
right and, of two points one behind the other, from front to back, when corresponding points have
one colour and, away from finitely many heights, run in the same vertical direction, and when their
coupons correspond as rectangles with the same label, on the same sides of the corresponding
points. All these conditions survive the straight segment between corresponding points.

## Main definitions

* `Canon.Skein.OneWord.SameSide`, `Canon.Skein.OneWord.CouponPair`,
  `Canon.Skein.OneWord.Agrees`

## Main results

* `Canon.Skein.OneWord.agrees_of_strands`: pictures made of strands over corresponding ranges of
  heights, in the same order at every height, agree.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.Skein.OneWord

open RibbonTangle (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The point `w` lies on the same side of `z` as `w'` of `z'`, to the left or to the right or,
over the same place of the plane, in front or behind. -/
def SameSide (z z' w w' : Space) : Prop :=
  0 < (w 0 - z 0) * (w' 0 - z' 0) ∨ w 0 = z 0 ∧ w' 0 = z' 0 ∧ 0 < (w 2 - z 2) * (w' 2 - z' 2)

lemma SameSide.symm {z z' w w' : Space} (h : SameSide z z' w w') : SameSide w w' z z' := by
  rcases h with h | ⟨h0, h0', h⟩
  · exact .inl (by nlinarith [h])
  · exact .inr ⟨h0.symm, h0'.symm, by nlinarith [h]⟩

/-- Two points that are both to the left of two others are on the same side of them. -/
lemma SameSide.of_lt {z z' w w' : Space} (h : z 0 < w 0) (h' : z' 0 < w' 0) :
    SameSide z z' w w' :=
  .inl (mul_pos (sub_pos.2 h) (sub_pos.2 h'))

lemma SameSide.ne_left {z z' w w' : Space} (h : SameSide z z' w w') : z ≠ w := by
  rintro rfl
  rcases h with h | ⟨-, -, h⟩ <;> simp at h

lemma SameSide.ne_right {z z' w w' : Space} (h : SameSide z z' w w') : z' ≠ w' := by
  rintro rfl
  rcases h with h | ⟨-, -, h⟩ <;> simp at h

variable (κ Coupon) in
/-- A flat coupon in each of two pictures, with one label. -/
structure CouponPair where
  /-- The lower left corner in the first picture. -/
  corner : Space
  /-- The lower left corner in the second picture. -/
  corner' : Space
  /-- The width in the first picture. -/
  width : ℝ
  /-- The height in the first picture. -/
  height : ℝ
  /-- The width in the second picture. -/
  width' : ℝ
  /-- The height in the second picture. -/
  height' : ℝ
  /-- The label of both. -/
  label : CouponLabel κ Coupon

namespace CouponPair

/-- A point of the first coupon. -/
abbrev point (c : CouponPair κ Coupon) : ℝ × ℝ → Space := flatCoupon c.corner c.width c.height

/-- A point of the second coupon. -/
abbrev point' (c : CouponPair κ Coupon) : ℝ × ℝ → Space := flatCoupon c.corner' c.width' c.height'

/-- The first coupon, as a coupon of a picture. -/
def src (c : CouponPair κ Coupon) : (Icc (0 : ℝ × ℝ) 1 → Space) × CouponLabel κ Coupon :=
  (fun p => c.point p, c.label)

/-- The second coupon, as a coupon of a picture. -/
def tgt (c : CouponPair κ Coupon) : (Icc (0 : ℝ × ℝ) 1 → Space) × CouponLabel κ Coupon :=
  (fun p => c.point' p, c.label)

/-- The heights of the first coupon. -/
def band (c : CouponPair κ Coupon) : Set ℝ := Icc (c.corner 1) (c.corner 1 + c.height)

/-- The two coupons lie in the given heights, which the change `g` maps affinely onto one another,
their places correspond, and other corresponding points at their heights are on the same side of
both. -/
structure Fits (c : CouponPair κ Coupon) (g : ℝ → ℝ) (R : Set (Space × Space)) (a b : ℝ) :
    Prop where
  width_pos : 0 < c.width
  height_pos : 0 < c.height
  width'_pos : 0 < c.width'
  height'_pos : 0 < c.height'
  lt_left : a < c.corner 1
  lt_right : c.corner 1 + c.height < b
  map_height : ∀ u ∈ Icc (0 : ℝ) 1, g (c.corner 1 + c.height * u) = c.corner' 1 + c.height' * u
  port : ∀ j, (c.point (c.label.portPoint j), c.point' (c.label.portPoint j)) ∈ R
  side : ∀ p ∈ R, p.1 1 ∈ c.band →
    (p.1 0 < c.corner 0 ∧ p.2 0 < c.corner' 0) ∨
    (c.corner 0 + c.width < p.1 0 ∧ c.corner' 0 + c.width' < p.2 0) ∨
    ∃ j, p.1 = c.point (c.label.portPoint j) ∧ p.2 = c.point' (c.label.portPoint j)

end CouponPair

/-- The pictures `P`, in the heights from `a` to `b`, and `P'` agree along the change `g` of the
heights by the correspondence `R` of points and `C` of coupons. -/
structure Agrees (P P' : SpacePicture κ Coupon) (g : ℝ → ℝ) (a b a' b' : ℝ)
    (R : Set (Space × Space)) (C : Set (CouponPair κ Coupon)) : Prop where
  lt : a < b
  continuousOn : ContinuousOn g (Icc a b)
  strictMonoOn : StrictMonoOn g (Icc a b)
  map_left : g a = a'
  map_right : g b = b'
  isCompact : IsCompact R
  mem : ∀ p ∈ R, p.1 ∈ P.ribbonSet ∧ p.2 ∈ P'.ribbonSet ∧ p.1 1 ∈ Icc a b ∧ p.2 1 = g (p.1 1)
  covered : ∀ z ∈ P.ribbonSet, ∃ w, (z, w) ∈ R
  covered' : ∀ w ∈ P'.ribbonSet, ∃ z, (z, w) ∈ R
  order : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → p.1 1 = q.1 1 → SameSide p.1 p.2 q.1 q.2
  finite_level : ∀ y, {p ∈ R | p.1 1 = y}.Finite
  apart : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → p.1 1 = q.1 1 → p.1 1 = a ∨ p.1 1 = b → p.1 0 ≠ q.1 0
  framed : ∀ d ∈ P.ribbons, IsFramedLeft d
  framed' : ∀ d ∈ P'.ribbons, IsFramedLeft d
  directed : ∃ E : Set ℝ, E.Finite ∧ ∀ p ∈ R, p.1 1 ∉ E →
    ∀ d ∈ P.ribbons, d.framed.proj = p.1 → ∀ d' ∈ P'.ribbons, d'.framed.proj = p.2 →
      d.colour = d'.colour ∧ 0 < coord 1 d.direction * coord 1 d'.direction
  coupons : P.coupons = CouponPair.src '' C
  coupons' : P'.coupons = CouponPair.tgt '' C
  fits : ∀ c ∈ C, c.Fits g R a b
  disjoint : C.Pairwise fun c c' => Disjoint c.band c'.band

/-- The points that correspond along strands over ranges of heights. -/
def strandPairs {n : ℕ} (g : ℝ → ℝ) (lo hi : Fin n → ℝ) (γ γ' : Fin n → ℝ → Space) :
    Set (Space × Space) :=
  ⋃ i, (fun y => (γ i y, γ' i (g y))) '' Icc (lo i) (hi i)

variable {P P' : SpacePicture κ Coupon} {a b a' b' : ℝ} {g : ℝ → ℝ} {n : ℕ}
  {e : Fin n → TangleEnd κ} {lo hi lo' hi' : Fin n → ℝ} {γ γ' : Fin n → ℝ → Space}
  {C : Set (CouponPair κ Coupon)}

/-- Pictures made of strands over corresponding ranges of heights agree when the strands are in
the same order at every height. -/
theorem agrees_of_strands (hP : IsStrands P e lo hi γ) (hP' : IsStrands P' e lo' hi' γ')
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) (hmono : StrictMonoOn g (Icc a b))
    (ha : g a = a') (hb : g b = b')
    (hrange : ∀ i, a ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ b)
    (hlo : ∀ i, g (lo i) = lo' i) (hhi : ∀ i, g (hi i) = hi' i)
    (horder : ∀ i j, i < j → ∀ y, y ∈ Icc (lo i) (hi i) → y ∈ Icc (lo j) (hi j) →
      (γ i y = γ j y ∧ γ' i (g y) = γ' j (g y) ∧ y ≠ a ∧ y ≠ b) ∨
        SameSide (γ i y) (γ' i (g y)) (γ j y) (γ' j (g y)) ∧
          (y = a ∨ y = b → γ i y 0 ≠ γ j y 0))
    (hC : P.coupons = CouponPair.src '' C) (hC' : P'.coupons = CouponPair.tgt '' C)
    (hfit : ∀ c ∈ C, c.Fits g (strandPairs g lo hi γ γ') a b)
    (hdisj : C.Pairwise fun c c' => Disjoint c.band c'.band) :
    Agrees P P' g a b a' b' (strandPairs g lo hi γ γ') C := by
  have hsub : ∀ i, Icc (lo i) (hi i) ⊆ Icc a b := fun i =>
    Icc_subset_Icc (hrange i).1 (hrange i).2.2
  have hmaps : ∀ i, MapsTo g (Icc (lo i) (hi i)) (Icc (lo' i) (hi' i)) := fun i y hy => by
    rw [← hlo, ← hhi]
    exact ⟨hmono.monotoneOn (hsub i (left_mem_Icc.2 (hrange i).2.1)) (hsub i hy) hy.1,
      hmono.monotoneOn (hsub i hy) (hsub i (right_mem_Icc.2 (hrange i).2.1)) hy.2⟩
  have hone : ∀ i, ∀ y ∈ Icc (lo i) (hi i), γ i y 1 = y ∧ γ' i (g y) 1 = g y := fun i y hy =>
    ⟨hP.2.1 i y hy, hP'.2.1 i _ (hmaps i hy)⟩
  refine
    { lt := hab, continuousOn := hg, strictMonoOn := hmono, map_left := ha, map_right := hb
      isCompact := isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
        ((hP.1 i).prodMk ((hP'.1 i).comp (hg.mono (hsub i)) (hmaps i)))
      mem := fun p hp => ?_
      covered := fun z hz => ?_
      covered' := fun w hw => ?_
      order := fun p hp q hq hne he => ?_
      finite_level := fun y => (finite_range fun i => (γ i y, γ' i (g y))).subset fun p hp => by
        obtain ⟨i, y', hy', rfl⟩ := mem_iUnion.1 hp.1
        obtain rfl : y' = y := (hone i y' hy').1.symm.trans hp.2
        exact ⟨i, rfl⟩
      apart := fun p hp q hq hne he hyab => ?_
      framed := fun d hd => (hP.2.2.2 d hd).1
      framed' := fun d hd => (hP'.2.2.2 d hd).1
      directed := ⟨range lo ∪ range hi, (finite_range lo).union (finite_range hi),
        fun p hp hpE d hd hdp d' hd' hdp' => ?_⟩
      coupons := hC, coupons' := hC', fits := hfit, disjoint := hdisj }
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨h1, h2⟩ := hone i y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP.2.2.1]
      exact mem_iUnion.2 ⟨i, y, hy, rfl⟩
    · rw [hP'.2.2.1]
      exact mem_iUnion.2 ⟨i, g y, hmaps i hy, rfl⟩
    · show γ i y 1 ∈ _
      rw [h1]
      exact hsub i hy
    · show γ' i (g y) 1 = g (γ i y 1)
      rw [h1, h2]
  · rw [hP.2.2.1] at hz
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
    exact ⟨_, mem_iUnion.2 ⟨i, y, hy, rfl⟩⟩
  · rw [hP'.2.2.1] at hw
    obtain ⟨i, y', hy', rfl⟩ := mem_iUnion.1 hw
    rw [← hlo, ← hhi] at hy'
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (hrange i).2.1 (hg.mono (hsub i)) hy'
    exact ⟨_, mem_iUnion.2 ⟨i, y, hy, rfl⟩⟩
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨j, y', hy', rfl⟩ := mem_iUnion.1 hq
    obtain rfl : y = y' := by simpa [(hone i y hy).1, (hone j y' hy').1] using he
    rcases lt_trichotomy i j with hij | rfl | hij
    · rcases horder i j hij y hy hy' with ⟨h1, h2, -, -⟩ | h
      exacts [absurd (Prod.ext h1 h2) hne, h.1]
    · exact absurd rfl hne
    · rcases horder j i hij y hy' hy with ⟨h1, h2, -, -⟩ | h
      exacts [absurd (Prod.ext h1.symm h2.symm) hne, h.1.symm]
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨j, y', hy', rfl⟩ := mem_iUnion.1 hq
    obtain rfl : y = y' := by simpa [(hone i y hy).1, (hone j y' hy').1] using he
    simp only [(hone i y hy).1] at hyab
    rcases lt_trichotomy i j with hij | rfl | hij
    · rcases horder i j hij y hy hy' with ⟨-, -, ha', hb'⟩ | h
      exacts [(hyab.elim ha' hb').elim, h.2 hyab]
    · exact absurd rfl hne
    · rcases horder j i hij y hy' hy with ⟨-, -, ha', hb'⟩ | h
      exacts [(hyab.elim ha' hb').elim, (h.2 hyab).symm]
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hp
    change γ i y 1 ∉ _ at hpE
    rw [(hone i y hy).1] at hpE
    have hyo : y ∈ Ioo (lo i) (hi i) :=
      ⟨hy.1.lt_of_ne fun h => hpE (.inl ⟨i, h⟩), hy.2.lt_of_ne fun h => hpE (.inr ⟨i, h.symm⟩)⟩
    have hyo' : g y ∈ Ioo (lo' i) (hi' i) := by
      rw [← hlo, ← hhi]
      exact ⟨hmono (hsub i (left_mem_Icc.2 (hrange i).2.1)) (hsub i hy) hyo.1,
        hmono (hsub i hy) (hsub i (right_mem_Icc.2 (hrange i).2.1)) hyo.2⟩
    obtain ⟨hc, hd1⟩ := (hP.2.2.2 d hd).2 i y hyo hdp
    obtain ⟨hc', hd1'⟩ := (hP'.2.2.2 d' hd').2 i (g y) hyo' hdp'
    refine ⟨hc.trans hc'.symm, ?_⟩
    cases h2 : (e i).2 <;> rw [h2] at hd1 hd1' <;> simp only [cond_true, cond_false] at hd1 hd1'
    · exact mul_pos_of_neg_of_neg hd1 hd1'
    · exact mul_pos hd1 hd1'

end Canon.Skein.OneWord

end
