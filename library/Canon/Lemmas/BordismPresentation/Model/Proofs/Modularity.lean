/-
The Modularity relation for the data of the circle.
-/
import Canon.Lemmas.BordismPresentation.Model.BubbleTorus
import Canon.Lemmas.BordismPresentation.Model.BubbleInput
import Canon.Lemmas.BordismPresentation.Model.LegTwists
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoEquiv

/-!
# Modularity

The bubble with the twist on one leg and the inverse twist on the other, and `μ†` followed by
`μ`, are doubles of cofolds: of the pair of pants, glued by the twists of its legs, and of the
disc, glued by the identity.  Both are the solid torus, with the same four faces: the first by
the shear `BordismPresentation.Model.shearMap`, which is the identity over the waist, the second
by the product.  So their classes are equal.

## Main results

* `BordismPresentation.Model.BuildInput.IsCircleInput.modularity`: the relation (20).
-/

open Set CategoryTheory Bicategory
open scoped Manifold ContDiff Topology
open Manifold (halfLineMk)
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model

/-- A point of the circle as a point of the closed disc. -/
def rimPoint (y : Circle) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨y, mem_closedBall_zero_iff.2 (Circle.norm_coe y).le⟩

/-- **The solid torus with its four faces**, the product of the closed disc with the circle: the
four faces are quarters of the boundary, read on the circle through `s ↦ exp (2π i s)`. -/
def torusShape : CellShape (BordismB.cylinder circle) (BordismB.cylinder circle) where
  carrier := Metric.closedBall (0 : ℂ) 1 × Circle
  src c := (rimPoint (cylinderDiffeomorph circle c).2,
    Circle.exp (2 * Real.pi * (3 / 8 - ((cylinderDiffeomorph circle c).1 : ℝ) / 4)))
  tgt c := (rimPoint (cylinderDiffeomorph circle c).2,
    Circle.exp (2 * Real.pi * (5 / 8 + ((cylinderDiffeomorph circle c).1 : ℝ) / 4)))
  inSide c := (rimPoint c.2, Circle.exp (2 * Real.pi * (3 / 8 + (c.1 : ℝ) / 4)))
  outSide c := (rimPoint c.2, Circle.exp (2 * Real.pi * (1 / 8 - (c.1 : ℝ) / 4)))

instance : T2Space torusShape.carrier :=
  inferInstanceAs (T2Space (Metric.closedBall (0 : ℂ) 1 × Circle))

/-- The solid torus is connected, so its faces reach it. -/
theorem isReached_torusShape : torusShape.IsReached := by
  have hb : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  intro x
  refine ⟨torusShape.inSide (⟨0, left_mem_Icc.2 zero_le_one⟩, (1 : Circle)),
    Or.inr (Or.inl (mem_range_self _)), ?_⟩
  have : PreconnectedSpace torusShape.carrier :=
    inferInstanceAs (PreconnectedSpace (Metric.closedBall (0 : ℂ) 1 × Circle))
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ _

/-- A map from the times and a planar model onto the solid torus, with the fibres of a doubled
cofold and the identity over the unit circle, gives the solid torus as a doubled shape. -/
theorem exists_isDoubledShape_torus {M : ClosedOrientedManifold 1} {S : BordismB M circle}
    (L : CollarDiffeo S S) {ι : S.carrier → ℂ} (hι : Continuous ι)
    (hout : ∀ y : Circle, ι (S.outCollar (halfLineMk 0, y)) = y) (F : ℝ × ℂ → ℂ × Circle)
    (hF : ContinuousOn F (univ ×ˢ range ι))
    (hmaps : MapsTo F (univ ×ˢ range ι) (Metric.closedBall 0 1 ×ˢ univ))
    (hsurj : SurjOn F (Icc (0 : ℝ) 1 ×ˢ range ι) (Metric.closedBall 0 1 ×ˢ univ))
    (hrim : ∀ (s : ℝ) (y : Circle), F (s, y) = ((y : ℂ), Circle.exp (2 * Real.pi * s)))
    (hfib : IsDoubledMap L fun a : Icc (0 : ℝ) 1 × S.carrier => F (a.1, ι a.2)) :
    ∃ Φ, IsDoubledShape L torusShape Φ := by
  let Φ : Icc (0 : ℝ) 1 × S.carrier → torusShape.carrier := fun a =>
    (⟨(F (a.1, ι a.2)).1, (hmaps (x := ((a.1 : ℝ), ι a.2)) ⟨trivial, mem_range_self _⟩).1⟩,
      (F (a.1, ι a.2)).2)
  have hface : ∀ (s : Icc (0 : ℝ) 1) (y : Circle), Φ (s, S.outCollar (halfLineMk 0, y)) =
      (rimPoint y, Circle.exp (2 * Real.pi * s)) := fun s y => by
    have e : F ((s : ℝ), ι (S.outCollar (halfLineMk 0, y))) =
        ((y : ℂ), Circle.exp (2 * Real.pi * s)) := by rw [hout, hrim]
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun q : ℂ × Circle => q.2) e)
  refine ⟨Φ, ⟨?_, fun w => ?_, fun a b => ?_, fun u s y hs => ?_, fun u s y hs => ?_,
    fun u s y hs => ?_, fun u s y hs => ?_⟩⟩
  · have h : Continuous fun a : Icc (0 : ℝ) 1 × S.carrier => F (a.1, ι a.2) :=
      hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (hι.comp continuous_snd)) fun a => ⟨trivial, mem_range_self _⟩
    exact ((continuous_fst.comp h).subtype_mk _).prodMk (continuous_snd.comp h)
  · obtain ⟨⟨z, hz⟩, v⟩ := w
    obtain ⟨⟨t, _⟩, ⟨ht, p, rfl⟩, hp⟩ := hsurj (show (z, v) ∈ _ from ⟨hz, trivial⟩)
    exact ⟨(⟨t, ht⟩, p), Prod.ext (Subtype.ext (congrArg Prod.fst hp))
      (congrArg (fun q : ℂ × Circle => q.2) hp)⟩
  · refine Iff.trans ⟨fun e => ?_, fun e => ?_⟩ (hfib a b)
    · exact Prod.ext (congrArg (fun w : torusShape.carrier => (w.1 : ℂ)) e)
        (congrArg (fun w : torusShape.carrier => w.2) e)
    · exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun q : ℂ × Circle => q.2) e)
  · refine Eq.trans ?_ (hface s y).symm
    rw [hs]
    exact congrArg (fun c : Icc (0 : ℝ) 1 × circle.carrier =>
      ((rimPoint c.2, Circle.exp (2 * Real.pi * (3 / 8 - (c.1 : ℝ) / 4))) : torusShape.carrier))
      ((cylinderDiffeomorph circle).apply_symm_apply (u, y))
  · refine Eq.trans ?_ (hface s y).symm
    rw [hs]
    exact congrArg (fun c : Icc (0 : ℝ) 1 × circle.carrier =>
      ((rimPoint c.2, Circle.exp (2 * Real.pi * (5 / 8 + (c.1 : ℝ) / 4))) : torusShape.carrier))
      ((cylinderDiffeomorph circle).apply_symm_apply (u, y))
  · refine Eq.trans ?_ (hface s y).symm
    rw [hs]
    rfl
  · refine Eq.trans ?_ (hface s y).symm
    refine congrArg (fun c : Circle => ((rimPoint y, c) : torusShape.carrier)) ?_
    rcases hs with hs | hs
    · rw [hs]
    · rw [hs, show 2 * Real.pi * (9 / 8 - (u : ℝ) / 4) =
        2 * Real.pi * (1 / 8 - (u : ℝ) / 4) + 2 * Real.pi by ring, Circle.exp_add,
        Circle.exp_two_pi, mul_one]

/-- The two ends of the disc times the segment close up to the solid torus. -/
theorem exists_isDoubledShape_disc {D : BordismB (ClosedOrientedManifold.empty 1) circle}
    {κ : D.carrier → ℂ} (hD : IsStandardDisc D κ) :
    ∃ Φ, IsDoubledShape (CollarDiffeo.refl D) torusShape Φ := by
  refine exists_isDoubledShape_torus _ hD.1.2.1.continuous (fun y => ?_)
    (fun q => (q.2, Circle.exp (2 * Real.pi * q.1))) ?_ ?_ ?_ (fun s y => rfl) ?_
  · refine (hD.2.2 (halfLineMk 0, y)).trans ?_
    simp [halfLineMk]
  · exact (Continuous.continuousOn (by fun_prop))
  · exact fun q hq => ⟨hD.2.1 ▸ hq.2, trivial⟩
  · rintro ⟨z, v⟩ ⟨hz, -⟩
    obtain ⟨t, ht, htv⟩ := exists_exp_mem v
    exact ⟨(t, z), ⟨ht, hD.2.1.symm ▸ hz⟩, Prod.ext rfl htv⟩
  · rintro ⟨s, p⟩ ⟨t, p'⟩
    constructor
    · intro e
      obtain rfl : p = p' := hD.1.1 (congrArg Prod.fst e)
      have e₂ : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
        congrArg (fun q : ℂ × Circle => q.2) e
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e₂
      have hk' : (s : ℝ) = t + k := by
        have : 2 * Real.pi * (s : ℝ) = 2 * Real.pi * (t + k) := by rw [hk]; ring
        exact mul_left_cancel₀ (by positivity) this
      have ha : (-2 : ℝ) < k := by linarith [s.2.1, t.2.2]
      have hb : (k : ℝ) < 2 := by linarith [s.2.2, t.2.1]
      have ha' : (-2 : ℤ) < k := by exact_mod_cast ha
      have hb' : k < 2 := by exact_mod_cast hb
      rcases (show k = 0 ∨ k = 1 ∨ k = -1 by omega) with rfl | rfl | rfl <;>
        simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, add_zero] at hk'
      · exact Or.inl (Prod.ext (Subtype.ext hk') rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1]),
          Prod.ext (Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, t.2.1])) rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2]),
          Prod.ext (Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])) rfl⟩))
    · rintro (h | ⟨x, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [h]
      · exact isEmptyElim x
      all_goals
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
        simp only at h
        subst h h₁ h₂
        exact Prod.ext rfl (show Circle.exp _ = Circle.exp _ by simp)

/-- **The bubble of the pair of pants with opposite twists on the legs has the shape of the solid
torus.** -/
theorem exists_isDoubledShape_pants {m : BordismB (circle.sum circle) circle} {ι : m.carrier → ℂ}
    (hm : IsStandardPants m ι) {G : ℝ → ℝ} (hc : Continuous G) (hG₀ : G (1 / 12) = 0)
    (hG : ∀ r, 1 / 8 ≤ r → G r = 1) (L : CollarDiffeo m m)
    (hL : ∀ x, ι (L x) = twistPath G (-1) (ι x)) :
    ∃ Φ, IsDoubledShape L torusShape Φ := by
  have hr : range ι = planePants := by
    rw [hm.2.1]
    exact Set.ext fun z => mem_pants_iff
  refine exists_isDoubledShape_torus L hm.1.2.1.continuous (fun y => ?_) (shearMap G) ?_ ?_ ?_
    (fun s y => shearMap_of_norm_eq_one hG s (Circle.norm_coe y)) ?_
  · refine (hm.2.2.2.2 (halfLineMk 0, y)).trans ?_
    simp [halfLineMk]
  · exact hr.symm ▸ continuousOn_shearMap hc hG
  · exact hr.symm ▸ mapsTo_shearMap hG
  · exact hr.symm ▸ surjOn_shearMap hG₀ hG
  rintro ⟨s, p⟩ ⟨t, p'⟩
  have hleg : ∀ p : m.carrier,
      (‖ι p - -1 / 4‖ = 1 / 12 ∨ ‖ι p - 1 / 4‖ = 1 / 12) ↔
        ∃ x, p = m.inCollar (halfLineMk 0, x) := by
    intro p
    have h0 : (((1 + Real.arctan ((halfLineMk 0).1 0) / Real.pi) / 12 : ℝ)) = 1 / 12 := by
      simp [halfLineMk]
    constructor
    · rintro (h | h)
      · obtain ⟨w, hw⟩ := exists_eq_centre_add (-1 / 4) (ι p)
        rw [h] at hw
        exact ⟨Sum.inl w, hm.1.1 (hw.trans
          ((hm.2.2.1 (halfLineMk 0, w)).trans (by rw [h0])).symm)⟩
      · obtain ⟨w, hw⟩ := exists_eq_centre_add (1 / 4) (ι p)
        rw [h] at hw
        exact ⟨Sum.inr w, hm.1.1 (hw.trans
          ((hm.2.2.2.1 (halfLineMk 0, w)).trans (by rw [h0])).symm)⟩
    · rintro ⟨w | w, rfl⟩
      · left
        rw [show ι (m.inCollar (halfLineMk 0, Sum.inl w)) = _ from hm.2.2.1 (halfLineMk 0, w), h0,
          add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
        norm_num
      · right
        rw [show ι (m.inCollar (halfLineMk 0, Sum.inr w)) = _ from hm.2.2.2.1 (halfLineMk 0, w),
          h0, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
        norm_num
  have key := shearMap_eq_iff hG₀ hG s.2 t.2 (hr ▸ mem_range_self p) (hr ▸ mem_range_self p')
  refine key.trans ⟨?_, ?_⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₂, h⟩ | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩)
    · exact Or.inl (Prod.ext (Subtype.ext h₁) (hm.1.1 h₂))
    · obtain ⟨x, hx⟩ := (hleg p).1 h
      exact Or.inr (Or.inl ⟨x, hx, (hm.1.1 h₂).symm.trans hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Subtype.ext h₁,
        Prod.ext (Subtype.ext h₂) (hm.1.1 (h.trans (hL p).symm))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Subtype.ext h₂,
        Prod.ext (Subtype.ext h₁) (hm.1.1 (h.trans (hL p').symm))⟩))
  · rintro (h | ⟨x, hx, hx'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inl ⟨rfl, rfl⟩
    · obtain rfl : p = _ := hx
      obtain rfl : p' = _ := hx'
      exact Or.inr (Or.inl ⟨rfl, (hleg _).2 ⟨x, rfl⟩⟩)
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
      exact Or.inr (Or.inr (Or.inl ⟨congrArg Subtype.val h, congrArg Subtype.val h₁,
        (congrArg ι h₂).trans (hL p)⟩))
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
      exact Or.inr (Or.inr (Or.inr ⟨congrArg Subtype.val h₁, congrArg Subtype.val h,
        (congrArg ι h₂).trans (hL p')⟩))

/-- **Modularity (20)** for the data of the circle: the bubble with the twist on the first leg
and the inverse twist on the second is `μ†` followed by `μ`. -/
theorem BuildInput.IsCircleInput.modularity {I : BuildInput} (hI : I.IsCircleInput) :
    I.data.bubble I.data.twist.hom I.data.twist.inv = I.data.muDagger ≫ I.data.mu := by
  obtain ⟨ι, κ, ⟨-, -, V, ι₀, hV, hVV, hιι⟩, ⟨-, -, E, κ₀, hE, hEE, hκκ⟩, σ, δ, -, -, -, -, -, -,
    hθ⟩ := hI.circleCells
  obtain rfl := eq_of_heq hVV
  obtain rfl := eq_of_heq hιι
  obtain rfl := eq_of_heq hEE
  obtain rfl := eq_of_heq hκκ
  obtain ⟨G, a, D, hG, ha, -, hG0, hG1, hD, hDu⟩ := exists_legProfile
  have hθ₁ : I.twist.hom = Class.ofDiffeo D := hθ.unique hD
  have hθ₂ : I.twist.inv = Class.ofDiffeo D.symm := inv_eq_ofDiffeo I.twist D hθ₁
  have h18 := legRadius_one_mem.2
  let L : CollarDiffeo (M := circle.sum circle) (N := circle) I.mul I.mul :=
    legsDiffeo (M := circle) (M' := circle) (N := circle) I.mul D D.symm
  have hL : ∀ x, ι (L.toDiffeomorph x) = twistPath G (-1) (ι x) := fun x => by
    have hx : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), D ((cylinderDiffeomorph circle).symm (u, w)) =
        (cylinderDiffeomorph circle).symm
          (u, Circle.exp (2 * Real.pi * (1 : ℤ) * G (legRadius u)) * w) := fun u w => by
      rw [hDu, Int.cast_one, mul_one]
    refine (legsDiffeo_eq_radialTurn hV hG1 hx
      (symm_rotate (g := fun r => G (legRadius r)) hx) x).trans ?_
    rw [twistPath]
    push_cast
    simp only [mul_one, mul_neg, neg_neg]
  obtain ⟨Φ, hΦ⟩ := exists_isDoubledShape_pants hV hG.continuous (hG0 _ ha.le)
    (fun r hr => hG1 r (h18.le.trans hr)) L hL
  have h₁ := BuildInput.hasShape_bubble hI D D.symm torusShape Φ hΦ
  obtain ⟨W, q, hW, hq⟩ := hI.mu
  obtain ⟨Ψ, hΨ⟩ := exists_isDoubledShape_disc hE
  have h₂ := Model.hasShape_bubble hq (fun p => ⟨p, rfl⟩) hΨ
  have e : glueDiffeo (CollarDiffeo.refl (BordismB.reverse I.unit))
      (CollarDiffeo.refl (M := ClosedOrientedManifold.empty 1) (N := circle) I.unit) =
        CollarDiffeo.refl _ := CollarDiffeo.ext fun x => by
    rcases glue_cases _ _ x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact glueDiffeo_glueL _ _ w
    · exact glueDiffeo_glueR _ _ w
  have h₂' : HasShape (M := circle) (N := circle)
      (Class.vcomp (classTimeReverse (Class.mk W)) (Class.mk W)) torusShape := by
    refine Eq.mpr (congrArg (HasShape (M := circle) (N := circle) · torusShape) ?_) h₂
    refine congrArg (fun t => Class.vcomp (classTimeReverse (Class.mk W)) t) ?_
    exact ((congrArg (fun t => Class.vcomp t (Class.mk W))
      ((congrArg Class.ofDiffeo e).trans (Class.ofDiffeo_refl _))).trans
      (Category.id_comp (X := BordismB.reverse I.unit ≫ I.unit) (Y := 𝟙 circleObj)
        (Class.mk W))).symm
  have e₁ : I.data.bubble I.data.twist.hom I.data.twist.inv =
      I.data.bubble (Class.ofDiffeo D) (Class.ofDiffeo D.symm) :=
    congrArg₂ I.data.bubble hθ₁ hθ₂
  refine e₁.trans ((h₁.eq h₂' isReached_torusShape).trans ?_)
  exact congrArg (fun t => Class.vcomp (classTimeReverse t) t) hW

end BordismPresentation.Model
