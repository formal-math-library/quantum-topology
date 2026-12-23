/-
Defects pulled back along the stretching of bicoloured intervals.
-/
import Canon.Lemmas.ConformalNet.Dual.Double
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect
import Canon.ConformalNet.Sector
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Stretched defects

A bicoloured interval is stretched by a segment of length `2` put in at the colour change, and an
embedding by the identity of that segment. A defect pulled back along this is again a defect. The
zigzag of the evaluation with the coevaluation of a net is the identity defect stretched in this
way: the segment holds the two folds.

## Main definitions

* `ConformalNet.BiInterval.stretch`, `ConformalNet.BiInterval.Emb.stretch`: the stretching.
* `ConformalNet.BicolouredNet.stretched`: the pulled back defect.

## Main results

* `ConformalNet.BicolouredNet.IsDefect.stretched`: it is a defect.
* `ConformalNet.Net.IsConformal.isDefect_stretched`: the stretched identity defect of a conformal
  net is one.
-/

open VonNeumannAlgebra Set
open scoped ContDiff Topology

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BiInterval

variable {I J K : BiInterval} {L : Interval}

/-- The interval with a segment of length `2` put in at the colour change. -/
def stretch (I : BiInterval) : BiInterval :=
  ⟨⟨I.lo, I.hi + 2, by linarith [I.lt]⟩, I.lo_neg, by linarith [I.hi_pos], I.positive⟩

/-- The point of an interval that a point of the stretched one comes from. -/
def unstretch (x : ℝ) : ℝ := if x ≤ 0 then x else if x ≤ 2 then 0 else x - 2

theorem unstretch_mem {x : ℝ} (hx : x ∈ I.stretch.toInterval.carrier) :
    unstretch x ∈ I.toInterval.carrier := by
  obtain ⟨h₁, h₂⟩ : I.lo ≤ x ∧ x ≤ I.hi + 2 := hx
  unfold unstretch
  split_ifs with h h'
  · exact ⟨h₁, h.trans I.hi_pos.le⟩
  · exact ⟨I.lo_neg.le, I.hi_pos.le⟩
  · exact ⟨by linarith [I.lo_neg], by linarith⟩

namespace Emb

/-- The embedding with the identity of the segment put in. -/
def stretch (f : Emb I J) : Emb I.stretch J.stretch where
  toFun x :=
    ⟨if (x : ℝ) ≤ 0 then (f.toFun ⟨unstretch x, unstretch_mem x.2⟩ : ℝ)
      else if (x : ℝ) ≤ 2 then (x : ℝ)
      else (f.toFun ⟨unstretch x, unstretch_mem x.2⟩ : ℝ) + 2, by
      have h := (f.toFun ⟨unstretch x, unstretch_mem x.2⟩).2
      show _ ∈ Icc J.lo (J.hi + 2)
      split_ifs with h0 h2
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨by linarith [J.lo_neg, not_le.1 h0], by linarith [J.hi_pos]⟩
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  exists_extension := by
    obtain ⟨F, hF, hf⟩ := f.toEmb.exists_extension
    obtain ⟨ε, hε, hε'⟩ := f.eq_self_near
    have h0 : ∀ᶠ x in 𝓝 (0 : ℝ), F x = x := by
      filter_upwards [Icc_mem_nhds I.lo_neg I.hi_pos, Metric.ball_mem_nhds (0 : ℝ) hε] with x hx hb
      exact ((hf ⟨x, hx⟩).1).trans (hε' ⟨x, hx⟩ (by simpa [Metric.mem_ball, Real.dist_eq] using hb))
    let G : ℝ → ℝ := fun x => if x ≤ 0 then F x else if x ≤ 2 then x else F (x - 2) + 2
    have hlo : ∀ t : ℝ, t < 0 → G =ᶠ[𝓝 t] F := fun t ht => by
      filter_upwards [eventually_lt_nhds ht] with x hx
      simp [G, hx.le]
    have hhi : ∀ t : ℝ, 2 < t → G =ᶠ[𝓝 t] fun x => F (x - 2) + 2 := fun t ht => by
      filter_upwards [eventually_gt_nhds ht] with x hx
      simp [G, not_le.2 hx, show ¬ x ≤ 0 by linarith]
    have hmid : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → G =ᶠ[𝓝 t] fun x => x := fun t ht ht' => by
      have h0' : ∀ᶠ x in 𝓝 (2 : ℝ), F (x - 2) = x - 2 :=
        ((continuous_id.sub continuous_const).tendsto' 2 0 (sub_self 2)).eventually h0
      have ha : ∀ᶠ x in 𝓝 t, x ≤ 0 → F x = x := by
        rcases ht.lt_or_eq with h | h
        · filter_upwards [eventually_gt_nhds h] with x hx hx0
          exact absurd hx0 (not_le.2 hx)
        · subst h
          filter_upwards [h0] with x hx _
          exact hx
      have hb : ∀ᶠ x in 𝓝 t, 2 < x → F (x - 2) = x - 2 := by
        rcases ht'.lt_or_eq with h | h
        · filter_upwards [eventually_lt_nhds h] with x hx hx2
          exact absurd hx2 (not_lt.2 hx.le)
        · subst h
          filter_upwards [h0'] with x hx _
          exact hx
      filter_upwards [ha, hb] with x hx hx'
      simp only [G]
      split_ifs with h₁ h₂
      · exact hx h₁
      · rfl
      · rw [hx' (not_le.1 h₂)]; ring
    have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun t => by
      rcases lt_or_ge t 0 with ht | ht
      · exact hF.contDiffAt.congr_of_eventuallyEq (hlo t ht)
      rcases le_or_gt t 2 with ht' | ht'
      · exact contDiff_id.contDiffAt.congr_of_eventuallyEq (hmid t ht ht')
      · exact ((hF.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
          |>.congr_of_eventuallyEq (hhi t ht')
    refine ⟨G, hG, fun x => ⟨?_, ?_⟩⟩
    · show G x = ite _ _ _
      rw [← (hf ⟨unstretch x, unstretch_mem x.2⟩).1]
      simp only [G, unstretch]
      split_ifs <;> rfl
    · have hd := (hf ⟨unstretch x, unstretch_mem x.2⟩).2
      rcases lt_or_ge (x : ℝ) 0 with ht | ht
      · rw [(hlo _ ht).deriv_eq]
        simpa [unstretch, ht.le] using hd
      rcases le_or_gt (x : ℝ) 2 with ht' | ht'
      · rw [(hmid _ ht ht').deriv_eq, deriv_id'']
        exact one_ne_zero
      · rw [(hhi _ ht').deriv_eq, deriv_add_const, deriv_comp_sub_const]
        simpa [unstretch, not_le.2 ht', show ¬ (x : ℝ) ≤ 0 by linarith] using hd
  colours := by
    obtain ⟨ε, hε, hf⟩ := f.eq_self_near
    refine ⟨min ε 2, lt_min hε two_pos, fun x hx => ?_⟩
    have h2 : (x : ℝ) ≤ 2 := ((le_abs_self _).trans_lt (hx.trans_le (min_le_right _ _))).le
    show ite _ _ _ = (x : ℝ)
    split_ifs with h0
    · rw [hf _ (by simpa [unstretch, h0] using hx.trans_le (min_le_left _ _))]
      simp [unstretch, h0]
    · rfl

variable (f : Emb I J)

/-- On the white part the stretched embedding is the embedding. -/
theorem stretch_apply_nonpos (x : I.stretch.toInterval.carrier) (u : I.toInterval.carrier)
    (hu : (u : ℝ) ≤ 0) (hxu : (x : ℝ) = u) : (f.stretch.toFun x : ℝ) = f.toFun u := by
  show ite _ _ _ = _
  rw [if_pos (hxu ▸ hu), show (⟨unstretch x, unstretch_mem x.2⟩ : I.toInterval.carrier) = u from
    Subtype.ext (by simp [unstretch, hxu, hu])]

/-- On the segment put in the stretched embedding is the identity. -/
theorem stretch_apply_mid (x : I.stretch.toInterval.carrier) (h₀ : 0 ≤ (x : ℝ))
    (h₂ : (x : ℝ) ≤ 2) : (f.stretch.toFun x : ℝ) = x := by
  show ite _ _ _ = _
  split_ifs with h
  · rw [show (⟨unstretch x, unstretch_mem x.2⟩ : I.toInterval.carrier) = ⟨0, zero_mem_carrier I⟩
      from Subtype.ext (by simp [unstretch, le_antisymm h h₀]), f.apply_zero, le_antisymm h h₀]
  · rfl

/-- On the black part the stretched embedding is the embedding, translated by `2`. -/
theorem stretch_apply_nonneg (x : I.stretch.toInterval.carrier) (u : I.toInterval.carrier)
    (hu : 0 ≤ (u : ℝ)) (hxu : (x : ℝ) = u + 2) :
    (f.stretch.toFun x : ℝ) = f.toFun u + 2 := by
  rcases hu.lt_or_eq with h | h
  · show ite _ _ _ = _
    rw [if_neg (by linarith), if_neg (by linarith),
      show (⟨unstretch x, unstretch_mem x.2⟩ : I.toInterval.carrier) = u from
        Subtype.ext (by simp [unstretch, hxu, show ¬ ((u : ℝ) + 2 ≤ 0) by linarith,
          show ¬ ((u : ℝ) + 2 ≤ 2) by linarith])]
  · rw [stretch_apply_mid f x (by linarith) (by linarith),
      show u = ⟨0, zero_mem_carrier I⟩ from Subtype.ext h.symm, f.apply_zero, hxu, ← h]

/-- The stretched identity. -/
theorem stretch_id : (Emb.id I).stretch = Emb.id I.stretch := by
  refine Emb.ext (funext fun x => Subtype.ext ?_)
  show ite _ _ _ = (x : ℝ)
  change (if (x : ℝ) ≤ 0 then unstretch x else if (x : ℝ) ≤ 2 then (x : ℝ) else unstretch x + 2) = x
  unfold unstretch
  split_ifs <;> ring

/-- The stretched composite. -/
theorem stretch_comp (g : Emb J K) (f : Emb I J) :
    (g.comp f).stretch = g.stretch.comp f.stretch := by
  refine Emb.ext (funext fun x => Subtype.ext ?_)
  show ((g.comp f).stretch.toFun x : ℝ) = g.stretch.toFun (f.stretch.toFun x)
  obtain ⟨h₁, h₂⟩ : I.lo ≤ (x : ℝ) ∧ (x : ℝ) ≤ I.hi + 2 := x.2
  rcases le_or_gt (x : ℝ) 0 with hx | hx
  · let u : I.toInterval.carrier := ⟨x, h₁, hx.trans I.hi_pos.le⟩
    rw [stretch_apply_nonpos _ x u hx rfl, stretch_apply_nonpos g _ (f.toFun u)
      (f.apply_nonpos (x := u) hx) (stretch_apply_nonpos f x u hx rfl)]
    rfl
  rcases le_or_gt (x : ℝ) 2 with hx' | hx'
  · rw [stretch_apply_mid _ x hx.le hx', stretch_apply_mid g _
      (by rw [stretch_apply_mid f x hx.le hx']; exact hx.le)
      (by rw [stretch_apply_mid f x hx.le hx']; exact hx'), stretch_apply_mid f x hx.le hx']
  · let u : I.toInterval.carrier :=
      ⟨(x : ℝ) - 2, by linarith [I.lo_neg], by linarith⟩
    have hu : 0 ≤ (u : ℝ) := show (0 : ℝ) ≤ (x : ℝ) - 2 by linarith
    have hxu : (x : ℝ) = (u : ℝ) + 2 := show (x : ℝ) = (x : ℝ) - 2 + 2 by ring
    rw [stretch_apply_nonneg _ x u hu hxu, stretch_apply_nonneg g _ (f.toFun u)
      (f.apply_nonneg (x := u) hu) (stretch_apply_nonneg f x u hu hxu)]
    rfl

/-- The image of a stretched embedding. -/
theorem range_stretch :
    f.stretch.toEmb.range = (f.toEmb.range ∩ Iic 0 ∪ Icc 0 2) ∪
      (fun t => t + 2) '' (f.toEmb.range ∩ Ici 0) := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨h₁, h₂⟩ : I.lo ≤ (x : ℝ) ∧ (x : ℝ) ≤ I.hi + 2 := x.2
    rcases le_or_gt (x : ℝ) 0 with hx | hx
    · let u : I.toInterval.carrier := ⟨x, h₁, hx.trans I.hi_pos.le⟩
      have e := stretch_apply_nonpos f x u hx rfl
      exact Or.inl (Or.inl ⟨⟨u, e.symm⟩, e.trans_le (f.apply_nonpos (x := u) hx)⟩)
    rcases le_or_gt (x : ℝ) 2 with hx' | hx'
    · have e := stretch_apply_mid f x hx.le hx'
      exact Or.inl (Or.inr ⟨hx.le.trans_eq e.symm, e.trans_le hx'⟩)
    · let u : I.toInterval.carrier := ⟨(x : ℝ) - 2, by linarith [I.lo_neg], by linarith⟩
      have hu : 0 ≤ (u : ℝ) := show (0 : ℝ) ≤ (x : ℝ) - 2 by linarith
      exact Or.inr ⟨_, ⟨⟨u, rfl⟩, f.apply_nonneg (x := u) hu⟩,
        (stretch_apply_nonneg f x u hu (show (x : ℝ) = (x : ℝ) - 2 + 2 by ring)).symm⟩
  · rintro ((⟨⟨u, rfl⟩, hu⟩ | ⟨h₀, h₂⟩) | ⟨_, ⟨⟨u, rfl⟩, hu⟩, rfl⟩)
    · have hu' : (u : ℝ) ≤ 0 := le_of_not_gt fun h => not_le.2 (f.apply_pos h) hu
      refine ⟨⟨(u : ℝ), u.2.1, ?_⟩, stretch_apply_nonpos f _ u hu' rfl⟩
      show (u : ℝ) ≤ I.hi + 2
      linarith [u.2.2]
    · refine ⟨⟨t, ?_, ?_⟩, stretch_apply_mid f _ h₀ h₂⟩
      · show I.lo ≤ t
        linarith [I.lo_neg]
      · show t ≤ I.hi + 2
        linarith [I.hi_pos]
    · have hu' : 0 ≤ (u : ℝ) := le_of_not_gt fun h => not_le.2 (f.apply_neg h) hu
      refine ⟨⟨(u : ℝ) + 2, ?_, ?_⟩, stretch_apply_nonneg f _ u hu' rfl⟩
      · show I.lo ≤ (u : ℝ) + 2
        linarith [u.2.1]
      · show (u : ℝ) + 2 ≤ I.hi + 2
        linarith [u.2.2]

/-- An image that contains no white point meets a stretched image as it meets the image, read
after the translation by `2`. -/
theorem disjoint_interior_stretch_of_pos {s : Set ℝ} (hs : ∀ t ∈ s, 0 < t)
    (h : Disjoint (interior f.toEmb.range) (interior s)) :
    Disjoint (interior f.stretch.toEmb.range) (interior ((fun t => t + 2) '' s)) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.addRight 2
  have hsub : f.stretch.toEmb.range ∩ Ioi 2 ⊆ e '' f.toEmb.range := by
    rw [range_stretch]
    rintro t ⟨(⟨-, h0⟩ | ⟨-, h2⟩) | ⟨u, ⟨hu, -⟩, rfl⟩, ht⟩
    · exact absurd (show (2 : ℝ) < t from ht) (not_lt.2 ((show t ≤ 0 from h0).trans two_pos.le))
    · exact absurd (show (2 : ℝ) < t from ht) (not_lt.2 h2)
    · exact ⟨u, hu, rfl⟩
  refine disjoint_left.2 fun t ht ht' => ?_
  have h2 : (2 : ℝ) < t := by
    obtain ⟨u, hu, rfl⟩ := interior_subset ht'
    show (2 : ℝ) < u + 2
    linarith [hs u hu]
  have ht₁ : t ∈ interior (f.stretch.toEmb.range ∩ Ioi 2) := by
    rw [interior_inter, isOpen_Ioi.interior_eq]
    exact ⟨ht, h2⟩
  have ht₂ := interior_mono hsub ht₁
  rw [← e.image_interior] at ht₂
  rw [show (fun u : ℝ => u + 2) = e from rfl, ← e.image_interior] at ht'
  exact disjoint_left.1 ((disjoint_image_iff e.injective).2 h) ht₂ ht'

/-- An image of white points meets a stretched image as it meets the image. -/
theorem disjoint_interior_stretch_of_neg {s : Set ℝ} (hs : ∀ t ∈ s, t < 0)
    (h : Disjoint (interior f.toEmb.range) (interior s)) :
    Disjoint (interior f.stretch.toEmb.range) (interior s) := by
  have hsub : f.stretch.toEmb.range ∩ Iio 0 ⊆ f.toEmb.range := by
    rw [range_stretch]
    rintro t ⟨(⟨ht, -⟩ | ⟨h0, -⟩) | ⟨u, ⟨-, hu⟩, rfl⟩, ht'⟩
    · exact ht
    · exact absurd (show t < 0 from ht') (not_lt.2 h0)
    · exact absurd (show u + 2 < 0 from ht') (not_lt.2 (add_nonneg hu two_pos.le))
  refine disjoint_left.2 fun t ht ht' => disjoint_left.1 h (interior_mono hsub ?_) ht'
  rw [interior_inter, isOpen_Iio.interior_eq]
  exact ⟨ht, hs t (interior_subset ht')⟩

end Emb

/-- A white interval inside the stretched interval, in its place. -/
def WhiteEmb.stretch (g : WhiteEmb L I) : WhiteEmb L I.stretch :=
  ⟨⟨fun u => ⟨g.toFun u, (g.toFun u).2.1,
      show (g.toFun u : ℝ) ≤ I.hi + 2 by linarith [(g.toFun u).2.2]⟩,
    g.toEmb.exists_extension⟩, g.neg⟩

/-- A black interval inside the stretched interval, translated by `2`. -/
def BlackEmb.stretch (g : BlackEmb L I) : BlackEmb L I.stretch :=
  ⟨⟨fun u => ⟨(g.toFun u : ℝ) + 2, show I.lo ≤ (g.toFun u : ℝ) + 2 by linarith [(g.toFun u).2.1],
      show (g.toFun u : ℝ) + 2 ≤ I.hi + 2 by linarith [(g.toFun u).2.2]⟩, by
    obtain ⟨F, hF, hf⟩ := g.toEmb.exists_extension
    refine ⟨fun t => F t + 2, hF.add contDiff_const, fun u => ⟨?_, ?_⟩⟩
    · show F u + 2 = _
      rw [(hf u).1]
    · rw [deriv_add_const]
      exact (hf u).2⟩, fun u => add_pos (g.pos u) two_pos⟩

/-- A stretched white interval keeps its orientation. -/
theorem WhiteEmb.isPreserving_stretch {g : WhiteEmb L I} :
    g.stretch.IsPreserving ↔ g.IsPreserving :=
  iff_congr ⟨fun h _ _ hab => h hab, fun h _ _ hab => h hab⟩ Iff.rfl

/-- A stretched black interval keeps its orientation. -/
theorem BlackEmb.isPreserving_stretch {g : BlackEmb L I} :
    g.stretch.IsPreserving ↔ g.IsPreserving :=
  iff_congr
    ⟨fun h a b hab => show (g.toFun a : ℝ) < g.toFun b from
        lt_of_add_lt_add_right (show (g.toFun a : ℝ) + 2 < g.toFun b + 2 from h hab),
      fun h a b hab => show (g.toFun a : ℝ) + 2 < g.toFun b + 2 from
        (add_lt_add_iff_right 2).2 (h hab)⟩ Iff.rfl

/-- The image of a stretched black interval. -/
theorem BlackEmb.range_stretch (g : BlackEmb L I) :
    g.stretch.toEmb.range = (fun t => t + 2) '' g.toEmb.range := by
  rw [Interval.Emb.range, Interval.Emb.range, ← range_comp]
  rfl

/-- A white interval carried along a stretched embedding. -/
theorem Emb.compWhite_stretch (f : Emb I J) (g : WhiteEmb L I) :
    (f.compWhite g).stretch = f.stretch.compWhite g.stretch :=
  WhiteEmb.ext (funext fun u => Subtype.ext
    (Emb.stretch_apply_nonpos f (g.stretch.toFun u) (g.toFun u) (g.neg u).le rfl).symm)

/-- A black interval carried along a stretched embedding. -/
theorem Emb.compBlack_stretch (f : Emb I J) (g : BlackEmb L I) :
    (f.compBlack g).stretch = f.stretch.compBlack g.stretch :=
  BlackEmb.ext (funext fun u => Subtype.ext
    (Emb.stretch_apply_nonneg f (g.stretch.toFun u) (g.toFun u) (g.pos u).le rfl).symm)

end BiInterval

namespace BicolouredNet

variable {A B : Net}

open BiInterval

/-- The defect whose value is that of `D` on the stretched interval. -/
def stretched (D : BicolouredNet A B) : BicolouredNet A B where
  alg I := D.alg I.stretch
  map f := D.map f.stretch
  white g := D.white g.stretch
  black g := D.black g.stretch
  map_oriented f := D.map_oriented f.stretch
  white_oriented g := by
    rw [← WhiteEmb.isPreserving_stretch]
    exact D.white_oriented g.stretch
  black_oriented g := by
    rw [← BlackEmb.isPreserving_stretch]
    exact D.black_oriented g.stretch
  map_injective f := D.map_injective f.stretch
  map_id I x := by rw [Emb.stretch_id]; exact D.map_id _ x
  map_comp g f x := by rw [Emb.stretch_comp]; exact D.map_comp _ _ x
  white_comp g f x := D.white_comp g.stretch f x
  black_comp g f x := D.black_comp g.stretch f x
  map_white f g x := by rw [Emb.compWhite_stretch]; exact D.map_white _ _ x
  map_black f g x := by rw [Emb.compBlack_stretch]; exact D.map_black _ _ x

variable {D : BicolouredNet A B}

/-- **A stretched defect is a defect.** -/
theorem IsDefect.stretched (hD : D.IsDefect) : D.stretched.IsDefect where
  locality_white f g h :=
    hD.locality_white f.stretch g.stretch
      (f.disjoint_interior_stretch_of_neg (by rintro _ ⟨u, rfl⟩; exact g.neg u) h)
  locality_black f g h :=
    hD.locality_black f.stretch g.stretch <| by
      rw [g.range_stretch]
      exact f.disjoint_interior_stretch_of_pos (by rintro _ ⟨u, rfl⟩; exact g.pos u) h
  locality_white_white f g h := hD.locality_white_white f.stretch g.stretch h
  locality_black_black f g h :=
    hD.locality_black_black f.stretch g.stretch <| by
      rw [f.range_stretch, g.range_stretch,
        show (fun t : ℝ => t + 2) = Homeomorph.addRight 2 from rfl,
        ← (Homeomorph.addRight (2 : ℝ)).image_interior,
        ← (Homeomorph.addRight (2 : ℝ)).image_interior]
      exact (disjoint_image_iff (Homeomorph.addRight (2 : ℝ)).injective).2 h
  locality_white_black f g := hD.locality_white_black f.stretch g.stretch
  additivity {_ _ K} f g h := by
    refine hD.additivity f.stretch g.stretch (Subset.antisymm ?_ fun t ht => ?_)
    · rintro t (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact (f.stretch.toFun u).2
      · exact (g.stretch.toFun u).2
    obtain ⟨h₁, h₂⟩ : K.lo ≤ t ∧ t ≤ K.hi + 2 := ht
    rw [Emb.range_stretch, Emb.range_stretch]
    rcases le_or_gt t 0 with ht0 | ht0
    · rcases h.ge (show t ∈ K.toInterval.carrier from ⟨h₁, ht0.trans K.hi_pos.le⟩) with hu | hu
      · exact Or.inl (Or.inl (Or.inl ⟨hu, ht0⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨hu, ht0⟩))
    rcases le_or_gt t 2 with ht2 | ht2
    · exact Or.inl (Or.inl (Or.inr ⟨ht0.le, ht2⟩))
    · have hm : t - 2 ∈ K.toInterval.carrier := ⟨by linarith [K.lo_neg], by linarith⟩
      rcases h.ge hm with hu | hu
      · exact Or.inl (Or.inr ⟨t - 2, ⟨hu, show (0 : ℝ) ≤ t - 2 by linarith⟩, sub_add_cancel t 2⟩)
      · exact Or.inr (Or.inr ⟨t - 2, ⟨hu, show (0 : ℝ) ≤ t - 2 by linarith⟩, sub_add_cancel t 2⟩)
  additivity_white {_ K _} f g h := by
    refine hD.additivity_white f.stretch g.stretch (Subset.antisymm ?_ fun t ht => ?_)
    · rintro t (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact (f.stretch.toFun u).2
      · exact (g.stretch.toFun u).2
    obtain ⟨h₁, h₂⟩ : K.lo ≤ t ∧ t ≤ K.hi + 2 := ht
    rw [Emb.range_stretch]
    rcases le_or_gt t 0 with ht0 | ht0
    · rcases h.ge (show t ∈ K.toInterval.carrier from ⟨h₁, ht0.trans K.hi_pos.le⟩) with hu | hu
      · exact Or.inl (Or.inl (Or.inl ⟨hu, ht0⟩))
      · exact Or.inr hu
    rcases le_or_gt t 2 with ht2 | ht2
    · exact Or.inl (Or.inl (Or.inr ⟨ht0.le, ht2⟩))
    · have hm : t - 2 ∈ K.toInterval.carrier := ⟨by linarith [K.lo_neg], by linarith⟩
      rcases h.ge hm with hu | ⟨v, hv⟩
      · exact Or.inl (Or.inr ⟨t - 2, ⟨hu, show (0 : ℝ) ≤ t - 2 by linarith⟩, sub_add_cancel t 2⟩)
      · exact absurd (g.neg v) (not_lt.2 (by linarith [show (g.toFun v : ℝ) = t - 2 from hv]))
  additivity_black {_ K _} f g h := by
    refine hD.additivity_black f.stretch g.stretch (Subset.antisymm ?_ fun t ht => ?_)
    · rintro t (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact (f.stretch.toFun u).2
      · exact (g.stretch.toFun u).2
    obtain ⟨h₁, h₂⟩ : K.lo ≤ t ∧ t ≤ K.hi + 2 := ht
    rw [Emb.range_stretch, BlackEmb.range_stretch]
    rcases le_or_gt t 0 with ht0 | ht0
    · rcases h.ge (show t ∈ K.toInterval.carrier from ⟨h₁, ht0.trans K.hi_pos.le⟩) with hu | ⟨v, hv⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hu, ht0⟩))
      · exact absurd (g.pos v) (not_lt.2 ((show (g.toFun v : ℝ) = t from hv).trans_le ht0))
    rcases le_or_gt t 2 with ht2 | ht2
    · exact Or.inl (Or.inl (Or.inr ⟨ht0.le, ht2⟩))
    · have hm : t - 2 ∈ K.toInterval.carrier := ⟨by linarith [K.lo_neg], by linarith⟩
      rcases h.ge hm with hu | hu
      · exact Or.inl (Or.inr ⟨t - 2, ⟨hu, show (0 : ℝ) ≤ t - 2 by linarith⟩, sub_add_cancel t 2⟩)
      · exact Or.inr ⟨t - 2, hu, sub_add_cancel t 2⟩
  vacuumSectorLo I _ h h' hI := hD.vacuumSectorLo I.stretch h h' hI
  vacuumSectorHi I m h h' hI := by
    let K := I.toInterval.final h'
    have hm₀ : (0 : ℝ) < m + 2 := add_pos h two_pos
    have hm₁ : m + 2 < I.hi + 2 := (add_lt_add_iff_right 2).2 h'
    let K' := I.stretch.toInterval.final hm₁
    obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := hD.vacuumSectorHi I.stretch hm₀ hm₁ hI
    have ek : m + 2 ≤ K.lo + 2 := le_rfl
    let s : Interval.Emb K.doubleHi K'.doubleHi := Interval.Emb.shift 2 ek
      (show 2 * I.hi - m + 2 ≤ 2 * (I.hi + 2) - (m + 2) by linarith)
    let k : Interval.Emb K K' := Interval.Emb.shift 2 le_rfl le_rfl
    have hs : s.IsPreserving := Interval.Emb.isPreserving_shift _ _ _
    have hB : ∀ x, D.stretched.black (I.finalBlack h h') x =
        D.black (I.stretch.finalBlack hm₀ hm₁) (B.map k x) := fun x => by
      rw [← D.black_comp]
      exact congrArg (fun g => D.black g x) (BlackEmb.ext rfl)
    refine ⟨S, compHom Φ (B.map s) (B.isOrientedHom s) hs,
      isNormalMap_comp (φ := fun z => B.map s z) (π := fun z => Φ z) (B.map_normal s) hΦ,
      fun x => ?_, fun x => ?_⟩
    · refine (congrArg Φ ?_).trans ((hσ (B.map k x)).trans (congrArg S.rep (hB x).symm))
      refine (B.map_comp s _ x).symm.trans (Eq.trans ?_ (B.map_comp _ k x))
      exact congrArg (fun g => B.map g x) (Interval.Emb.ext rfl)
    · refine (congrArg Φ ?_).trans
        ((hτ (B.map k x)).trans (congrArg (fun y => (S.right y).unop) (hB x).symm))
      refine (B.map_comp s _ x).symm.trans (Eq.trans ?_ (B.map_comp _ k x))
      refine congrArg (fun g => B.map g x) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
      show 2 * I.hi - (t : ℝ) + 2 = 2 * (I.hi + 2) - ((t : ℝ) + 2)
      ring

end BicolouredNet

/-- The stretched identity defect of a conformal net is a defect. -/
theorem Net.IsConformal.isDefect_stretched {A : Net} (hA : A.IsConformal) :
    (BicolouredNet.identity A).stretched.IsDefect :=
  hA.isDefect_identity.stretched

end ConformalNet
