/-
The shape of a cofold doubled along an isomorphism of its source.
-/
import Canon.Lemmas.Bordism.Oriented.CompanionCell
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.ShapeGlue
import Canon.Lemmas.BordismPresentation.Model.ShapeReverseSum

/-!
# The shape of a bubble

A cofold `W` of `S'` and `S` is `[0, 1] × S` pinched over the incoming end.  Its time reversal,
followed by the mapping cylinder of the identity of `S'` next to an isomorphism `L` of `S`,
followed by `W`, is two copies of `[0, 1] × S`: they meet along their ends at `S'` and, through
`L`, along their ends at `S`.  So its shape is `[0, 1] × S`, the coordinate being the loop
parameter, with the ends identified by `L` and the segments over the incoming end pinched.

## Main definitions

* `BordismPresentation.Model.IsDoubledShape L Q Φ`: `Φ` presents `Q` as such a space.

## Main results

* `BordismPresentation.Model.DoubledCofold.exists_maps`: the two pieces of such a space.
* `BordismPresentation.Model.IsDoubledShape.faces`: the pieces respect the faces.
* `BordismPresentation.Model.hasShape_bubble`: the shape of the doubled cofold.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism Oriented
open Manifold (halfLineMk)
open BordismPresentation.Fold (IsCofoldMap left right lowArm bottomArm highArm)

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N} {S' : BordismB N M}

/-- The identifications of a doubled cofold: the segments over the incoming end of `S` are
collapsed and `(0, p)` is glued to `(1, L p)`. -/
def IsDoubledMap {X : Type*} (L : CollarDiffeo S S)
    (Φ : Icc (0 : ℝ) 1 × S.carrier → X) : Prop :=
  ∀ a b, Φ a = Φ b ↔ a = b ∨
    (∃ x, a.2 = S.inCollar (halfLineMk 0, x) ∧ b.2 = S.inCollar (halfLineMk 0, x)) ∨
    (a.1 = left ∧ b = (right, L a.2)) ∨ (b.1 = left ∧ a = (right, L b.2))

/-- The loop parameter on the copy run backwards: `t ↦ (1 - t) / 2`. -/
def loopBack (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 - (t : ℝ)) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

/-- The loop parameter on the copy run forwards: `t ↦ (1 + t) / 2`. -/
def loopForth (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

/-- A continuous map of `[0, 1] × S` which pinches the segments over the incoming end factors
continuously through every cofold. -/
theorem exists_factor_cofold {X : Type*} [TopologicalSpace X] {r : S.carrier → S'.carrier}
    {W : TwoBordism (glue S' S) (BordismB.cylinder N)} {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier}
    (hq : IsCofoldMap r W q) (f : Icc (0 : ℝ) 1 × S.carrier → X) (hf : Continuous f)
    (hpinch : ∀ t t' x, f (t, S.inCollar (halfLineMk 0, x)) =
      f (t', S.inCollar (halfLineMk 0, x))) :
    ∃ j : W.carrier → X, Continuous j ∧ ∀ a, j (q a) = f a := by
  have hquot : Topology.IsQuotientMap q :=
    hq.continuous.isClosedMap.isQuotientMap hq.continuous hq.surjective
  have hfac : ∀ a b, q a = q b → f a = f b := fun a b h => by
    rcases (hq.eq_iff a b).1 h with rfl | ⟨x, ha, hb⟩
    · rfl
    · obtain ⟨t, p⟩ := a
      obtain ⟨t', p'⟩ := b
      obtain rfl : p = _ := ha
      obtain rfl : p' = _ := hb
      exact hpinch t t' x
  have hj : ∀ a, f (surjInv hq.surjective (q a)) = f a := fun a =>
    hfac _ _ (surjInv_eq hq.surjective _)
  refine ⟨fun w => f (surjInv hq.surjective w), hquot.continuous_iff.2 ?_, hj⟩
  exact hf.congr fun a => (hj a).symm

/-- **The two pieces of a doubled cofold.**  A space covered by `[0, 1] × S` with the
identifications of `IsDoubledMap` is covered by two copies of a cofold, which meet exactly along
the source, read on the one copy through the identity next to `L`. -/
theorem DoubledCofold.exists_maps {X : Type*} [TopologicalSpace X] {r : S.carrier → S'.carrier}
    {W : TwoBordism (glue S' S) (BordismB.cylinder N)} {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier}
    (hq : IsCofoldMap r W q) (hr : Surjective r) (L : CollarDiffeo S S)
    {Φ : Icc (0 : ℝ) 1 × S.carrier → X} (hΦ : Continuous Φ) (hΦs : Surjective Φ)
    (hΦe : IsDoubledMap L Φ) :
    ∃ j₁ j₂ : W.carrier → X, Continuous j₁ ∧ Continuous j₂ ∧ Injective j₁ ∧ Injective j₂ ∧
      range j₁ ∪ range j₂ = univ ∧
      (∀ w w', j₁ w = j₂ w' ↔ ∃ z, w = W.sourceCollar (halfLineMk 0, z) ∧
        w' = W.sourceCollar (halfLineMk 0, glueDiffeo (CollarDiffeo.refl S') L z)) ∧
      ∀ t p, j₁ (q (t, p)) = Φ (loopBack t, p) ∧ j₂ (q (t, p)) = Φ (loopForth t, p) := by
  have hpinch : ∀ s s' x, Φ (s, S.inCollar (halfLineMk 0, x)) =
      Φ (s', S.inCollar (halfLineMk 0, x)) :=
    fun s s' x => (hΦe _ _).2 (Or.inr (Or.inl ⟨x, rfl, rfl⟩))
  have cB : Continuous loopBack := Continuous.subtype_mk (by fun_prop) _
  have cF : Continuous loopForth := Continuous.subtype_mk (by fun_prop) _
  obtain ⟨j₁, hc₁, hj₁⟩ := exists_factor_cofold hq (fun a => Φ (loopBack a.1, a.2))
    (hΦ.comp ((cB.comp continuous_fst).prodMk continuous_snd)) (fun t t' x => hpinch (_) (_) x)
  obtain ⟨j₂, hc₂, hj₂⟩ := exists_factor_cofold hq (fun a => Φ (loopForth a.1, a.2))
    (hΦ.comp ((cF.comp continuous_fst).prodMk continuous_snd)) (fun t t' x => hpinch (_) (_) x)
  have hB : ∀ t t', loopBack t = loopBack t' → t = t' := fun t t' h => by
    have := congrArg Subtype.val h; exact Subtype.ext (by simp only [loopBack] at this; linarith)
  have hF : ∀ t t', loopForth t = loopForth t' → t = t' := fun t t' h => by
    have := congrArg Subtype.val h; exact Subtype.ext (by simp only [loopForth] at this; linarith)
  have hB1 : ∀ t, loopBack t ≠ right := fun t h => by
    have := congrArg Subtype.val h; simp only [loopBack] at this; linarith [t.2.1]
  have hF0 : ∀ t, loopForth t ≠ left := fun t h => by
    have := congrArg Subtype.val h; simp only [loopForth] at this; linarith [t.2.1]
  refine ⟨j₁, j₂, hc₁, hc₂, ?_, ?_, ?_, fun w w' => ⟨fun h => ?_, ?_⟩,
    fun t p => ⟨hj₁ (t, p), hj₂ (t, p)⟩⟩
  · intro w w' h
    obtain ⟨⟨t, p⟩, rfl⟩ := hq.surjective w
    obtain ⟨⟨t', p'⟩, rfl⟩ := hq.surjective w'
    rw [hj₁, hj₁] at h; dsimp only at h
    rcases (hΦe _ _).1 h with h | ⟨x, hx, hx'⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨ht, rfl⟩ := Prod.mk.inj h
      rw [hB _ _ ht]
    · exact (hq.eq_iff _ _).2 (Or.inr ⟨x, hx, hx'⟩)
    all_goals exact absurd (congrArg Prod.fst h) (hB1 _)
  · intro w w' h
    obtain ⟨⟨t, p⟩, rfl⟩ := hq.surjective w
    obtain ⟨⟨t', p'⟩, rfl⟩ := hq.surjective w'
    rw [hj₂, hj₂] at h; dsimp only at h
    rcases (hΦe _ _).1 h with h | ⟨x, hx, hx'⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨ht, rfl⟩ := Prod.mk.inj h
      rw [hF _ _ ht]
    · exact (hq.eq_iff _ _).2 (Or.inr ⟨x, hx, hx'⟩)
    all_goals exact absurd h (hF0 _)
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨⟨s, p⟩, rfl⟩ := hΦs z
    rcases le_total (s : ℝ) (1 / 2) with hs | hs
    · refine Or.inl ⟨q (⟨1 - 2 * (s : ℝ), by constructor <;> linarith [s.2.1, s.2.2]⟩, p), ?_⟩
      rw [hj₁]
      exact congrArg (fun u => Φ (u, p)) (Subtype.ext (by simp only [loopBack]; ring))
    · refine Or.inr ⟨q (⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.1, s.2.2]⟩, p), ?_⟩
      rw [hj₂]
      exact congrArg (fun u => Φ (u, p)) (Subtype.ext (by simp only [loopForth]; ring))
  · obtain ⟨⟨t, p⟩, rfl⟩ := hq.surjective w
    obtain ⟨⟨t', p'⟩, rfl⟩ := hq.surjective w'
    rw [hj₁, hj₂] at h; dsimp only at h
    rcases (hΦe _ _).1 h with h | ⟨x, hx, hx'⟩ | ⟨h₀, h⟩ | ⟨h₀, -⟩
    · obtain ⟨ht, rfl⟩ := Prod.mk.inj h
      have hts := congrArg Subtype.val ht
      simp only [loopBack, loopForth] at hts
      have h0 : t = left := Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1, t'.2.1])
      have h0' : t' = left := Subtype.ext (show (t' : ℝ) = 0 by linarith [t.2.1, t'.2.1])
      subst h0 h0'
      exact ⟨glueL S' S (r p), hq.source_left p, (hq.source_left p).trans
        (congrArg (fun z => W.sourceCollar (halfLineMk 0, z))
          (glueDiffeo_glueL (CollarDiffeo.refl S') L (r p)).symm)⟩
    · refine ⟨glueL S' S (r p), ((hq.eq_iff (t, p) (left, p)).2 (Or.inr ⟨x, hx, hx⟩)).trans
        (hq.source_left p), ((hq.eq_iff (t', p') (left, p)).2 (Or.inr ⟨x, hx', hx⟩)).trans
        ((hq.source_left p).trans (congrArg (fun z => W.sourceCollar (halfLineMk 0, z))
          (glueDiffeo_glueL (CollarDiffeo.refl S') L (r p)).symm))⟩
    · have e := congrArg Subtype.val h₀
      have e' := congrArg Subtype.val (Prod.mk.inj h).1
      simp only [loopBack, loopForth] at e e'
      have h1 : t = right := Subtype.ext (show (t : ℝ) = 1 by linarith)
      have h1' : t' = right := Subtype.ext (show (t' : ℝ) = 1 by linarith)
      obtain rfl : p' = L p := (Prod.mk.inj h).2
      subst h1 h1'
      exact ⟨glueR S' S p, hq.source_right p, (hq.source_right (L p)).trans
        (congrArg (fun z => W.sourceCollar (halfLineMk 0, z))
          (glueDiffeo_glueR (CollarDiffeo.refl S') L p).symm)⟩
    · exact absurd h₀ (hF0 _)
  · rintro ⟨z, rfl, rfl⟩
    rcases glue_cases S' S z with ⟨y, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨p, rfl⟩ := hr y
      rw [glueDiffeo_glueL]
      change j₁ _ = j₂ (W.sourceCollar (halfLineMk 0, glueL S' S (r p)))
      rw [← hq.source_left p, hj₁, hj₂]
      exact congrArg (fun u => Φ (u, p)) (Subtype.ext (by simp [loopBack, loopForth]))
    · rw [glueDiffeo_glueR, ← hq.source_right p, ← hq.source_right (L p), hj₁, hj₂]
      refine (hΦe _ _).2 (Or.inr (Or.inr (Or.inl ⟨Subtype.ext ?_, Prod.ext (Subtype.ext ?_) rfl⟩)))
        <;> simp [loopBack, loopForth]

/-- The faces of a doubled cofold: `Φ` carries the four quarters around `1 / 2` and around `0 = 1`
over the outgoing end of `S` to the faces of `Q`. -/
structure IsDoubledShape (L : CollarDiffeo S S)
    (Q : CellShape (BordismB.cylinder N) (BordismB.cylinder N))
    (Φ : Icc (0 : ℝ) 1 × S.carrier → Q.carrier) : Prop where
  continuous : Continuous Φ
  surjective : Surjective Φ
  isDoubledMap : IsDoubledMap L Φ
  src : ∀ (u s : Icc (0 : ℝ) 1) y, (s : ℝ) = 3 / 8 - u / 4 →
    Q.src ((cylinderDiffeomorph N).symm (u, y)) = Φ (s, S.outCollar (halfLineMk 0, y))
  tgt : ∀ (u s : Icc (0 : ℝ) 1) y, (s : ℝ) = 5 / 8 + u / 4 →
    Q.tgt ((cylinderDiffeomorph N).symm (u, y)) = Φ (s, S.outCollar (halfLineMk 0, y))
  inSide : ∀ (u s : Icc (0 : ℝ) 1) y, (s : ℝ) = 3 / 8 + u / 4 →
    Q.inSide (u, y) = Φ (s, S.outCollar (halfLineMk 0, y))
  outSide : ∀ (u s : Icc (0 : ℝ) 1) y, (s : ℝ) = 1 / 8 - u / 4 ∨ (s : ℝ) = 9 / 8 - u / 4 →
    Q.outSide (u, y) = Φ (s, S.outCollar (halfLineMk 0, y))

/-- The two pieces carry the faces of the two copies to the faces of the doubled shape. -/
theorem IsDoubledShape.faces {r : S.carrier → S'.carrier}
    {W : TwoBordism (glue S' S) (BordismB.cylinder N)} {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier}
    (hq : IsCofoldMap r W q) {L : CollarDiffeo S S}
    {Q : CellShape (BordismB.cylinder N) (BordismB.cylinder N)}
    {Φ : Icc (0 : ℝ) 1 × S.carrier → Q.carrier} (h : IsDoubledShape L Q Φ)
    {j₁ j₂ : W.carrier → Q.carrier}
    (hj : ∀ t p, j₁ (q (t, p)) = Φ (loopBack t, p) ∧ j₂ (q (t, p)) = Φ (loopForth t, p)) :
    (∀ c, j₁ ((shapeOf W).reverse.src c) = Q.src c) ∧ (∀ c, j₂ ((shapeOf W).tgt c) = Q.tgt c) ∧
      (∀ (t u : Icc (0 : ℝ) 1) y, (u : ℝ) = t / 2 →
        j₁ ((shapeOf W).reverse.inSide (t, y)) = Q.inSide (u, y) ∧
        j₁ ((shapeOf W).reverse.outSide (t, y)) = Q.outSide (u, y)) ∧
      ∀ (t u : Icc (0 : ℝ) 1) y, (u : ℝ) = (1 + t) / 2 →
        j₂ ((shapeOf W).inSide (t, y)) = Q.inSide (u, y) ∧
        j₂ ((shapeOf W).outSide (t, y)) = Q.outSide (u, y) := by
  refine ⟨fun c => ?_, fun c => ?_, fun t u y hu => ⟨?_, ?_⟩, fun t u y hu => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective c
    change j₁ (W.targetCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (u, y))) = _
    rw [← hq.target u y, (hj _ _).1]
    exact (h.src u _ y (by simp only [loopBack, bottomArm]; ring)).symm
  · obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective c
    change j₂ (W.targetCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (u, y))) = _
    rw [← hq.target u y, (hj _ _).2]
    exact (h.tgt u _ y (by simp only [loopForth, bottomArm]; ring)).symm
  · change j₁ (W.inCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (segmentFlip t, y))) = _
    rw [← hq.inSide (segmentFlip t) y, (hj _ _).1]
    exact (h.inSide u _ y (by simp only [loopBack, lowArm, coe_segmentFlip, hu]; ring)).symm
  · change j₁ (W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (segmentFlip t, y))) = _
    rw [← hq.outSide (segmentFlip t) y, (hj _ _).1]
    exact (h.outSide u _ y (Or.inl (by
      simp only [loopBack, highArm, coe_segmentFlip, hu]; ring))).symm
  · change j₂ (W.inCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (t, y))) = _
    rw [← hq.inSide t y, (hj _ _).2]
    exact (h.inSide u _ y (by simp only [loopForth, lowArm, hu]; ring)).symm
  · change j₂ (W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (t, y))) = _
    rw [← hq.outSide t y, (hj _ _).2]
    exact (h.outSide u _ y (Or.inr (by simp only [loopForth, highArm, hu]; ring))).symm

/-- **The shape of a bubble**: the time reversal of a cofold, followed by the mapping cylinder of
the identity next to `L`, followed by the cofold, has every doubled shape of `L`. -/
theorem hasShape_bubble {r : S.carrier → S'.carrier}
    {W : TwoBordism (glue S' S) (BordismB.cylinder N)} {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier}
    (hq : IsCofoldMap r W q) (hr : Surjective r) {L : CollarDiffeo S S}
    {Q : CellShape (BordismB.cylinder N) (BordismB.cylinder N)} [T2Space Q.carrier]
    {Φ : Icc (0 : ℝ) 1 × S.carrier → Q.carrier} (h : IsDoubledShape L Q Φ) :
    HasShape (Class.vcomp (classTimeReverse (Class.mk W)) (Class.vcomp
      (Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl S') L)) (Class.mk W))) Q := by
  obtain ⟨j₁, j₂, hc₁, hc₂, hi₁, hi₂, hcov, hmeet, hj⟩ := DoubledCofold.exists_maps hq hr L
    h.continuous h.surjective h.isDoubledMap
  obtain ⟨hs, ht, hl, hu⟩ := h.faces hq hj
  have hW : HasShape (Class.mk W) (shapeOf W) := ⟨W, rfl, isShapeOf_shapeOf W⟩
  exact HasShape.vcomp hW.timeReverse
    (hW.ofDiffeo_vcomp (glueDiffeo (CollarDiffeo.refl S') L)) Q j₁ j₂ hc₁ hc₂ hi₁ hi₂ hcov hmeet
    (fun c => (hs c).symm) (fun c => (ht c).symm)
    (fun u y => (hl u _ y rfl).1.symm)
    (fun u y => (hu u _ y (by simp [upperHalf, add_comm])).1.symm)
    (fun u y => (hl u _ y rfl).2.symm)
    (fun u y => (hu u _ y (by simp [upperHalf, add_comm])).2.symm)

end BordismPresentation.Model
