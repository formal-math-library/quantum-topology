/-
A padded defect is a defect.
-/
import Canon.Lemmas.ConformalNet.Dual.Padded
import Canon.ConformalNet.Sector
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Padded defects are defects

A defect pulled back along the padding of bicoloured intervals by a white segment of length `a`
and a black one of length `b` satisfies the axioms of a defect. This is the general form of the
statement for stretched defects, and gives that the fusion of a defect with an identity defect,
computed as a padded defect, is a defect.

## Main results

* `FieldTheoryResults.ConformalNets.range_pad`: the image of a padded embedding.
* `FieldTheoryResults.ConformalNets.isDefect_padded`: a padded defect is a defect.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped NNReal

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {I J K : BiInterval} {L : Interval} {a b : ℝ≥0}

/-- The image of a padded embedding: the white part translated, the segment put in, and the black
part translated. -/
theorem range_pad (f : BiInterval.Emb I J) :
    (f.pad a b).toEmb.range =
      ((fun t => t + -(a : ℝ)) '' (f.toEmb.range ∩ Iic 0) ∪ Icc (-(a : ℝ)) b) ∪
        (fun t => t + (b : ℝ)) '' (f.toEmb.range ∩ Ici 0) := by
  have ha := a.coe_nonneg
  have hb := b.coe_nonneg
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨h₁, h₂⟩ : I.lo - a ≤ (x : ℝ) ∧ (x : ℝ) ≤ I.hi + b := x.2
    rcases le_or_gt (x : ℝ) (-(a : ℝ)) with hx | hx
    · let u : I.toInterval.carrier := ⟨(x : ℝ) + a, by linarith, by linarith [I.hi_pos]⟩
      have hu : (u : ℝ) ≤ 0 := show (x : ℝ) + a ≤ 0 by linarith
      exact Or.inl (Or.inl ⟨_, ⟨⟨u, rfl⟩, f.apply_nonpos (x := u) hu⟩,
        ((BiInterval.Emb.pad_apply_nonpos f x u hu (show (x : ℝ) = x + a - a by ring)).trans
          (sub_eq_add_neg _ _)).symm⟩)
    rcases le_or_gt (x : ℝ) b with hx' | hx'
    · have e := BiInterval.Emb.pad_apply_mid f x hx.le hx'
      exact Or.inl (Or.inr ⟨hx.le.trans_eq e.symm, e.trans_le hx'⟩)
    · let u : I.toInterval.carrier := ⟨(x : ℝ) - b, by linarith [I.lo_neg], by linarith⟩
      have hu : 0 ≤ (u : ℝ) := show (0 : ℝ) ≤ (x : ℝ) - b by linarith
      exact Or.inr ⟨_, ⟨⟨u, rfl⟩, f.apply_nonneg (x := u) hu⟩,
        (BiInterval.Emb.pad_apply_nonneg f x u hu (show (x : ℝ) = x - b + b by ring)).symm⟩
  · rintro ((⟨_, ⟨⟨u, rfl⟩, hu⟩, rfl⟩ | ⟨h₀, h₂⟩) | ⟨_, ⟨⟨u, rfl⟩, hu⟩, rfl⟩)
    · have hu' : (u : ℝ) ≤ 0 := le_of_not_gt fun h => not_le.2 (f.apply_pos h) hu
      refine ⟨⟨(u : ℝ) - a, ?_, ?_⟩,
        (BiInterval.Emb.pad_apply_nonpos f _ u hu' rfl).trans (sub_eq_add_neg _ _)⟩
      · show I.lo - a ≤ (u : ℝ) - a
        linarith [u.2.1]
      · show (u : ℝ) - a ≤ I.hi + b
        linarith [u.2.2]
    · refine ⟨⟨t, ?_, ?_⟩, BiInterval.Emb.pad_apply_mid f _ h₀ h₂⟩
      · show I.lo - a ≤ t
        linarith [I.lo_neg]
      · show t ≤ I.hi + b
        linarith [I.hi_pos]
    · have hu' : 0 ≤ (u : ℝ) := le_of_not_gt fun h => not_le.2 (f.apply_neg h) hu
      refine ⟨⟨(u : ℝ) + b, ?_, ?_⟩, BiInterval.Emb.pad_apply_nonneg f _ u hu' rfl⟩
      · show I.lo - a ≤ (u : ℝ) + b
        linarith [u.2.1]
      · show (u : ℝ) + b ≤ I.hi + b
        linarith [u.2.2]

/-- The image of a padded white interval. -/
theorem range_pad_white (g : BiInterval.WhiteEmb L I) :
    (g.pad a b).toEmb.range = (fun t => t + -(a : ℝ)) '' g.toEmb.range := by
  rw [Interval.Emb.range, Interval.Emb.range, ← range_comp]
  exact congrArg range (funext fun u => sub_eq_add_neg (g.toFun u : ℝ) a)

/-- The image of a padded black interval. -/
theorem range_pad_black (g : BiInterval.BlackEmb L I) :
    (g.pad a b).toEmb.range = (fun t => t + (b : ℝ)) '' g.toEmb.range := by
  rw [Interval.Emb.range, Interval.Emb.range, ← range_comp]
  rfl

/-- Sets whose interiors are disjoint keep this after a translation, also when the first is only
the part of a larger set in an open set around the translate of the second. -/
theorem disjoint_interior_translate {R R' s U : Set ℝ} {c : ℝ} (hU : IsOpen U)
    (hs : (fun t => t + c) '' s ⊆ U) (hsub : R' ∩ U ⊆ (fun t => t + c) '' R)
    (h : Disjoint (interior R) (interior s)) :
    Disjoint (interior R') (interior ((fun t => t + c) '' s)) := by
  refine disjoint_left.2 fun t ht ht' => ?_
  have hc : (fun t => t + c) = ⇑(Homeomorph.addRight c) := rfl
  have htU : t ∈ interior (R' ∩ U) := by
    rw [interior_inter, hU.interior_eq]
    exact ⟨ht, hs (interior_subset ht')⟩
  have ht₂ := interior_mono hsub htU
  rw [hc, ← (Homeomorph.addRight c).image_interior] at ht₂ ht'
  exact disjoint_left.1 ((disjoint_image_iff (Homeomorph.addRight c).injective).2 h) ht₂ ht'

/-- A padded embedding meets a padded white interval as the embedding meets the interval. -/
theorem disjoint_interior_pad_white (f : BiInterval.Emb I J) (g : BiInterval.WhiteEmb L J)
    (h : Disjoint (interior f.toEmb.range) (interior g.toEmb.range)) :
    Disjoint (interior (f.pad a b).toEmb.range) (interior (g.pad a b).toEmb.range) := by
  rw [range_pad_white]
  refine disjoint_interior_translate (isOpen_Iio (a := -(a : ℝ))) ?_ ?_ h
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    show (g.toFun u : ℝ) + -(a : ℝ) < -(a : ℝ)
    linarith [g.neg u]
  · rw [range_pad]
    rintro t ⟨(⟨u, ⟨hu, -⟩, rfl⟩ | ⟨h0, -⟩) | ⟨u, ⟨-, hu⟩, rfl⟩, ht⟩
    · exact ⟨u, hu, rfl⟩
    · exact absurd (show t < -(a : ℝ) from ht) (not_lt.2 h0)
    · have : u + (b : ℝ) < -(a : ℝ) := ht
      linarith [show (0 : ℝ) ≤ u from hu, a.coe_nonneg, b.coe_nonneg]

/-- A padded embedding meets a padded black interval as the embedding meets the interval. -/
theorem disjoint_interior_pad_black (f : BiInterval.Emb I J) (g : BiInterval.BlackEmb L J)
    (h : Disjoint (interior f.toEmb.range) (interior g.toEmb.range)) :
    Disjoint (interior (f.pad a b).toEmb.range) (interior (g.pad a b).toEmb.range) := by
  rw [range_pad_black]
  refine disjoint_interior_translate (isOpen_Ioi (a := (b : ℝ))) ?_ ?_ h
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    show (b : ℝ) < (g.toFun u : ℝ) + b
    linarith [g.pos u]
  · rw [range_pad]
    rintro t ⟨(⟨u, ⟨-, hu⟩, rfl⟩ | ⟨-, h2⟩) | ⟨u, ⟨hu, -⟩, rfl⟩, ht⟩
    · have : (b : ℝ) < u + -(a : ℝ) := ht
      linarith [show u ≤ (0 : ℝ) from hu, a.coe_nonneg, b.coe_nonneg]
    · exact absurd (show (b : ℝ) < t from ht) (not_lt.2 h2)
    · exact ⟨u, hu, rfl⟩

variable {A B : Net} {D : BicolouredNet A B}

/-- **A padded defect is a defect.** -/
theorem isDefect_padded (hD : D.IsDefect) (a b : ℝ≥0) : (D.padded a b).IsDefect where
  locality_white f g h :=
    hD.locality_white (f.pad a b) (g.pad a b) (disjoint_interior_pad_white f g h)
  locality_black f g h :=
    hD.locality_black (f.pad a b) (g.pad a b) (disjoint_interior_pad_black f g h)
  locality_white_white f g h := hD.locality_white_white (f.pad a b) (g.pad a b) <| by
    rw [range_pad_white, range_pad_white,
      show (fun t : ℝ => t + -(a : ℝ)) = Homeomorph.addRight (-(a : ℝ)) from rfl,
      ← (Homeomorph.addRight (-(a : ℝ))).image_interior,
      ← (Homeomorph.addRight (-(a : ℝ))).image_interior]
    exact (disjoint_image_iff (Homeomorph.addRight (-(a : ℝ))).injective).2 h
  locality_black_black f g h := hD.locality_black_black (f.pad a b) (g.pad a b) <| by
    rw [range_pad_black, range_pad_black,
      show (fun t : ℝ => t + (b : ℝ)) = Homeomorph.addRight (b : ℝ) from rfl,
      ← (Homeomorph.addRight (b : ℝ)).image_interior,
      ← (Homeomorph.addRight (b : ℝ)).image_interior]
    exact (disjoint_image_iff (Homeomorph.addRight (b : ℝ)).injective).2 h
  locality_white_black f g := hD.locality_white_black (f.pad a b) (g.pad a b)
  additivity {_ _ K} f g h := by
    refine hD.additivity (f.pad a b) (g.pad a b) (Subset.antisymm ?_ fun t ht => ?_)
    · rintro t (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact ((f.pad a b).toFun u).2
      · exact ((g.pad a b).toFun u).2
    obtain ⟨h₁, h₂⟩ : K.lo - a ≤ t ∧ t ≤ K.hi + b := ht
    rw [range_pad, range_pad]
    rcases le_or_gt t (-(a : ℝ)) with ht0 | ht0
    · rcases h.ge (show t + a ∈ K.toInterval.carrier from
        ⟨by linarith, by linarith [K.hi_pos]⟩) with hu | hu
      · exact Or.inl (Or.inl (Or.inl ⟨t + a, ⟨hu, show t + a ≤ (0 : ℝ) by linarith⟩,
          show t + (a : ℝ) + -(a : ℝ) = t by ring⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨t + a, ⟨hu, show t + a ≤ (0 : ℝ) by linarith⟩,
          show t + (a : ℝ) + -(a : ℝ) = t by ring⟩))
    rcases le_or_gt t b with ht2 | ht2
    · exact Or.inl (Or.inl (Or.inr ⟨ht0.le, ht2⟩))
    · have hm : t - b ∈ K.toInterval.carrier := ⟨by linarith [K.lo_neg], by linarith⟩
      rcases h.ge hm with hu | hu
      · exact Or.inl (Or.inr ⟨t - b, ⟨hu, show (0 : ℝ) ≤ t - b by linarith⟩, sub_add_cancel t _⟩)
      · exact Or.inr (Or.inr ⟨t - b, ⟨hu, show (0 : ℝ) ≤ t - b by linarith⟩, sub_add_cancel t _⟩)
  additivity_white {_ K _} f g h := by
    refine hD.additivity_white (f.pad a b) (g.pad a b) (Subset.antisymm ?_ fun t ht => ?_)
    · rintro t (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact ((f.pad a b).toFun u).2
      · exact ((g.pad a b).toFun u).2
    obtain ⟨h₁, h₂⟩ : K.lo - a ≤ t ∧ t ≤ K.hi + b := ht
    rw [range_pad, range_pad_white]
    rcases le_or_gt t (-(a : ℝ)) with ht0 | ht0
    · rcases h.ge (show t + a ∈ K.toInterval.carrier from
        ⟨by linarith, by linarith [K.hi_pos]⟩) with hu | hu
      · exact Or.inl (Or.inl (Or.inl ⟨t + a, ⟨hu, show t + a ≤ (0 : ℝ) by linarith⟩,
          show t + (a : ℝ) + -(a : ℝ) = t by ring⟩))
      · exact Or.inr ⟨t + a, hu, show t + (a : ℝ) + -(a : ℝ) = t by ring⟩
    rcases le_or_gt t b with ht2 | ht2
    · exact Or.inl (Or.inl (Or.inr ⟨ht0.le, ht2⟩))
    · have hm : t - b ∈ K.toInterval.carrier := ⟨by linarith [K.lo_neg], by linarith⟩
      rcases h.ge hm with hu | ⟨v, hv⟩
      · exact Or.inl (Or.inr ⟨t - b, ⟨hu, show (0 : ℝ) ≤ t - b by linarith⟩, sub_add_cancel t _⟩)
      · exact absurd (g.neg v) (not_lt.2 (by linarith [show (g.toFun v : ℝ) = t - b from hv]))
  additivity_black {_ K _} f g h := by
    refine hD.additivity_black (f.pad a b) (g.pad a b) (Subset.antisymm ?_ fun t ht => ?_)
    · rintro t (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact ((f.pad a b).toFun u).2
      · exact ((g.pad a b).toFun u).2
    obtain ⟨h₁, h₂⟩ : K.lo - a ≤ t ∧ t ≤ K.hi + b := ht
    rw [range_pad, range_pad_black]
    rcases le_or_gt t (-(a : ℝ)) with ht0 | ht0
    · rcases h.ge (show t + a ∈ K.toInterval.carrier from
        ⟨by linarith, by linarith [K.hi_pos]⟩) with hu | ⟨v, hv⟩
      · exact Or.inl (Or.inl (Or.inl ⟨t + a, ⟨hu, show t + a ≤ (0 : ℝ) by linarith⟩,
          show t + (a : ℝ) + -(a : ℝ) = t by ring⟩))
      · exact absurd (g.pos v) (not_lt.2 (by linarith [show (g.toFun v : ℝ) = t + a from hv]))
    rcases le_or_gt t b with ht2 | ht2
    · exact Or.inl (Or.inl (Or.inr ⟨ht0.le, ht2⟩))
    · have hm : t - b ∈ K.toInterval.carrier := ⟨by linarith [K.lo_neg], by linarith⟩
      rcases h.ge hm with hu | hu
      · exact Or.inl (Or.inr ⟨t - b, ⟨hu, show (0 : ℝ) ≤ t - b by linarith⟩, sub_add_cancel t _⟩)
      · exact Or.inr ⟨t - b, hu, sub_add_cancel t _⟩
  vacuumSectorLo I m h h' hI := by
    let M := I.toInterval.initial h
    have hm₀ : m - (a : ℝ) < 0 := by linarith [a.coe_nonneg]
    have hm₁ : (I.pad a b).lo < m - (a : ℝ) := show I.lo - (a : ℝ) < m - a by linarith
    let M' := (I.pad a b).toInterval.initial hm₁
    obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := hD.vacuumSectorLo (I.pad a b) hm₁ hm₀ hI
    let s : Interval.Emb M.doubleLo M'.doubleLo := Interval.Emb.shift (-(a : ℝ))
      (show 2 * (I.lo - a) - (m - a) ≤ 2 * I.lo - m + -(a : ℝ) by linarith)
      (show m + -(a : ℝ) ≤ m - a by linarith)
    let k : Interval.Emb M M' := Interval.Emb.shift (-(a : ℝ))
      (show I.lo - (a : ℝ) ≤ I.lo + -(a : ℝ) by linarith)
      (show m + -(a : ℝ) ≤ m - (a : ℝ) by linarith)
    have hs : s.IsPreserving := Interval.Emb.isPreserving_shift _ _ _
    have hA : ∀ x, (D.padded a b).white (I.initialWhite h h') x =
        D.white ((I.pad a b).initialWhite hm₁ hm₀) (A.map k x) := fun x => by
      rw [← D.white_comp]
      exact congrArg (fun g => D.white g x) (BiInterval.WhiteEmb.ext (funext fun u =>
        Subtype.ext (sub_eq_add_neg (u : ℝ) (a : ℝ))))
    refine ⟨S, compHom Φ (A.map s) (A.isOrientedHom s) hs,
      isNormalMap_comp (φ := fun z => A.map s z) (π := fun z => Φ z) (A.map_normal s) hΦ,
      fun x => ?_, fun x => ?_⟩
    · refine (congrArg Φ ?_).trans ((hσ (A.map k x)).trans (congrArg S.rep (hA x).symm))
      refine (A.map_comp s _ x).symm.trans (Eq.trans ?_ (A.map_comp _ k x))
      exact congrArg (fun g => A.map g x) (Interval.Emb.ext rfl)
    · refine (congrArg Φ ?_).trans
        ((hτ (A.map k x)).trans (congrArg (fun y => (S.right y).unop) (hA x).symm))
      refine (A.map_comp s _ x).symm.trans (Eq.trans ?_ (A.map_comp _ k x))
      refine congrArg (fun g => A.map g x) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
      show 2 * I.lo - (t : ℝ) + -(a : ℝ) = 2 * (I.lo - a) - ((t : ℝ) + -(a : ℝ))
      ring
  vacuumSectorHi I m h h' hI := by
    let M := I.toInterval.final h'
    have hm₀ : (0 : ℝ) < m + b := by linarith [b.coe_nonneg]
    have hm₁ : m + (b : ℝ) < (I.pad a b).hi := show m + (b : ℝ) < I.hi + b by linarith
    let M' := (I.pad a b).toInterval.final hm₁
    obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := hD.vacuumSectorHi (I.pad a b) hm₀ hm₁ hI
    let s : Interval.Emb M.doubleHi M'.doubleHi := Interval.Emb.shift (b : ℝ)
      (show m + (b : ℝ) ≤ m + b from le_rfl)
      (show 2 * I.hi - m + (b : ℝ) ≤ 2 * (I.hi + b) - (m + b) by linarith)
    let k : Interval.Emb M M' := Interval.Emb.shift (b : ℝ) le_rfl le_rfl
    have hs : s.IsPreserving := Interval.Emb.isPreserving_shift _ _ _
    have hB : ∀ x, (D.padded a b).black (I.finalBlack h h') x =
        D.black ((I.pad a b).finalBlack hm₀ hm₁) (B.map k x) := fun x => by
      rw [← D.black_comp]
      exact congrArg (fun g => D.black g x) (BiInterval.BlackEmb.ext rfl)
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
      show 2 * I.hi - (t : ℝ) + (b : ℝ) = 2 * (I.hi + b) - ((t : ℝ) + b)
      ring

end FieldTheoryResults.ConformalNets
