/-
Annuli made of two bands which meet a seam in collar lines.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.InteriorPieces
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Surface.DehnTwist

/-!
# The double of a band

A band of a piece with both ends on a seam, straight in the collar coordinates near its ends, and
such a band of the other piece with the same ends fit to an annulus of the gluing.  The height in
the collar must be an odd function of the length along the band: then the fit is smooth.

## Main definitions

* `BordismPresentation.Generation.IsSeamBand`: a band with both ends on an end.
* `BordismPresentation.Generation.doubleBand`: the periodic double of two bands.

## Main results

* `BordismPresentation.Generation.exists_annulus_of_bands`: the annulus.
-/

open Set Function Topology
open scoped Manifold ContDiff
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Generation

open BordismB

/-- The band `F` runs from the line `z₀` to the line `z₁` of the end with collar `c`: at distance
`x` from either end it is at height `T x`, and between the ends it is a local chart inside. -/
structure IsSeamBand {M N Q : ClosedOrientedManifold 1} {S : BordismB M N}
    (c : EuclideanHalfSpace 1 × Q.carrier → S.carrier) (T : ℝ → ℝ) (z₀ z₁ : ℝ → Q.carrier) (ρ : ℝ)
    (F : ℝ × ℝ → S.carrier) : Prop where
  isInteriorPoint : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (-1 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (F (x, w))
  isLocalDiffeomorphAt : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (-1 : ℝ) 1,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ F (x, w)
  start : ∀ x ∈ Icc (0 : ℝ) ρ, ∀ w ∈ Ioo (-1 : ℝ) 1, F (x, w) = c (halfLineMk (T x), z₀ w)
  finish : ∀ x ∈ Icc (1 - ρ) (1 : ℝ), ∀ w ∈ Ioo (-1 : ℝ) 1,
    F (x, w) = c (halfLineMk (T (1 - x)), z₁ w)
  injOn : InjOn F (Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)

/-- A translation of the line is a local diffeomorphism. -/
theorem isLocalDiffeomorph_add_const (c : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => s + c :=
  ({ toEquiv := Equiv.addRight c
     contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
     contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff } :
    ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ).isLocalDiffeomorph

/-- The representative in `[-1, 1)` of a real number modulo `2`. -/
def wrapTwo (x : ℝ) : ℝ :=
  x - 2 * ⌊x / 2 + 1 / 2⌋

theorem wrapTwo_mem (x : ℝ) : wrapTwo x ∈ Ico (-1 : ℝ) 1 := by
  have h1 := Int.floor_le (x / 2 + 1 / 2)
  have h2 := Int.lt_floor_add_one (x / 2 + 1 / 2)
  constructor <;> unfold wrapTwo <;> linarith

theorem wrapTwo_of_mem {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) : wrapTwo x = x := by
  have h : ⌊x / 2 + 1 / 2⌋ = 0 := Int.floor_eq_iff.2 ⟨by
    push_cast
    linarith [hx.1], by
    push_cast
    linarith [hx.2]⟩
  rw [wrapTwo, h, Int.cast_zero, mul_zero, sub_zero]

theorem wrapTwo_add (x : ℝ) (k : ℤ) : wrapTwo (x + 2 * k) = wrapTwo x := by
  have : (x + 2 * k) / 2 + 1 / 2 = x / 2 + 1 / 2 + k := by ring
  simp only [wrapTwo, this, Int.floor_add_intCast]
  push_cast
  ring

variable {M N P : ClosedOrientedManifold 1} (S : BordismB M N) (S' : BordismB N P)

/-- The double of a band of the first piece and one of the second, of period `2` along. -/
def doubleBand (F : ℝ × ℝ → S.carrier) (F' : ℝ × ℝ → S'.carrier) (p : ℝ × ℝ) :
    (glue S S').carrier :=
  if 0 ≤ wrapTwo p.1 then glueL S S' (F (wrapTwo p.1, p.2))
  else glueR S S' (F' (-wrapTwo p.1, p.2))

variable {S S'} {T : ℝ → ℝ} {z₀ z₁ : ℝ → N.carrier} {ρ : ℝ}
  {F : ℝ × ℝ → S.carrier} {F' : ℝ × ℝ → S'.carrier}

/-- The double has period two. -/
theorem doubleBand_add (x w : ℝ) (k : ℤ) :
    doubleBand S S' F F' (x + 2 * k, w) = doubleBand S S' F F' (x, w) := by
  simp only [doubleBand, wrapTwo_add]

section Band

variable (hF : IsSeamBand (S := S) S.outCollar T z₀ z₁ ρ F)
  (hF' : IsSeamBand (S := S') S'.inCollar T z₀ z₁ ρ F') (hρ : 0 < ρ)
  (hT : ∀ x, T (-x) = -T x)

include hF hF' hρ hT

/-- The two bands agree at their ends. -/
theorem glueL_end_eq_glueR_end {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    glueL S S' (F (0, w)) = glueR S S' (F' (0, w)) ∧
      glueL S S' (F (1, w)) = glueR S S' (F' (1, w)) := by
  have hT0 : T 0 = 0 := by have := hT 0; rw [neg_zero] at this; linarith
  constructor
  · rw [hF.start 0 ⟨le_rfl, hρ.le⟩ w hw, hF'.start 0 ⟨le_rfl, hρ.le⟩ w hw, hT0]
    exact ((isGluing_glueL_glueR S S').eq_iff _ _).2 ⟨_, rfl, rfl⟩
  · rw [hF.finish 1 ⟨by linarith, le_rfl⟩ w hw, hF'.finish 1 ⟨by linarith, le_rfl⟩ w hw, sub_self,
      hT0]
    exact ((isGluing_glueL_glueR S S').eq_iff _ _).2 ⟨_, rfl, rfl⟩

/-- On `[0, 1]` the double is the first band. -/
theorem doubleBand_left {x w : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hw : w ∈ Ioo (-1 : ℝ) 1) :
    doubleBand S S' F F' (x, w) = glueL S S' (F (x, w)) := by
  rcases hx.2.eq_or_lt with rfl | h
  · have e : wrapTwo 1 = -1 := by
      have := wrapTwo_add (-1) 1
      norm_num at this
      rw [this, wrapTwo_of_mem ⟨le_rfl, by norm_num⟩]
    simp only [doubleBand, e]
    rw [if_neg (by norm_num), neg_neg]
    exact (glueL_end_eq_glueR_end hF hF' hρ hT hw).2.symm
  · simp only [doubleBand, wrapTwo_of_mem (x := x) ⟨by linarith [hx.1], h⟩]
    exact if_pos hx.1

/-- On `[-1, 0]` the double is the second band, read backwards. -/
theorem doubleBand_right {x w : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) (hw : w ∈ Ioo (-1 : ℝ) 1) :
    doubleBand S S' F F' (x, w) = glueR S S' (F' (-x, w)) := by
  simp only [doubleBand, wrapTwo_of_mem (x := x) ⟨hx.1, by linarith [hx.2]⟩]
  rcases hx.2.eq_or_lt with rfl | h
  · rw [if_pos le_rfl, neg_zero]
    exact (glueL_end_eq_glueR_end hF hF' hρ hT hw).1
  · exact if_neg (not_le.2 h)

/-- The double is injective up to the period. -/
theorem doubleBand_inj {x x' w w' : ℝ}
    (hw : w ∈ Ioo (-1 : ℝ) 1) (hw' : w' ∈ Ioo (-1 : ℝ) 1)
    (h : doubleBand S S' F F' (x, w) = doubleBand S S' F F' (x', w')) :
    wrapTwo x = wrapTwo x' ∧ w = w' := by
  have hG := isGluing_glueL_glueR S S'
  have key : ∀ {a b v v' : ℝ}, a ∈ Ico (0 : ℝ) 1 → b ∈ Ioc (0 : ℝ) 1 → v ∈ Ioo (-1 : ℝ) 1 →
      v' ∈ Ioo (-1 : ℝ) 1 → glueL S S' (F (a, v)) ≠ glueR S S' (F' (b, v')) := by
    intro a b v v' ha hb hv hv' e
    obtain ⟨y, hy, hy'⟩ := (hG.eq_iff _ _).1 e
    rcases hb.2.eq_or_lt with rfl | hb1
    · have e1 : glueL S S' (F (a, v)) = glueL S S' (F (1, v')) := by
        rw [e, (glueL_end_eq_glueR_end hF hF' hρ hT hv').2]
      have := hF.injOn ⟨⟨ha.1, ha.2.le⟩, hv⟩ ⟨⟨zero_le_one, le_rfl⟩, hv'⟩ (hG.injective_left e1)
      linarith [ha.2, (Prod.ext_iff.1 this).1]
    · exact ((isInteriorPoint_iff_notMem S' _).1
        (hF'.isInteriorPoint b ⟨hb.1, hb1⟩ v' hv')).1 y hy'
  obtain ⟨hm₁, hm₂⟩ := wrapTwo_mem x
  obtain ⟨hn₁, hn₂⟩ := wrapTwo_mem x'
  simp only [doubleBand] at h
  split_ifs at h with h1 h2 h2
  · have := hF.injOn (mk_mem_prod ⟨h1, hm₂.le⟩ hw) (mk_mem_prod ⟨h2, hn₂.le⟩ hw')
      (hG.injective_left h)
    exact Prod.ext_iff.1 this
  · exact absurd h (key ⟨h1, hm₂⟩ ⟨by linarith, by linarith⟩ hw hw')
  · exact absurd h.symm (key ⟨h2, hn₂⟩ ⟨by linarith, by linarith⟩ hw' hw)
  · have := hF'.injOn (mk_mem_prod ⟨by linarith, by linarith⟩ hw)
      (mk_mem_prod ⟨by linarith, by linarith⟩ hw') (hG.injective_right h)
    exact ⟨by linarith [(Prod.ext_iff.1 this).1], (Prod.ext_iff.1 this).2⟩

variable (hTd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ T 0)
  (hz₀ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ z₀) (hz₁ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ z₁)
  (hTpos : ∀ x ∈ Ioc (0 : ℝ) ρ, 0 < T x) (hρ' : ρ < 1)

include hTd hz₀ hz₁ hTpos hρ'

/-- The double is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_doubleBand (p : ℝ × ℝ) (hw : p.2 ∈ Ioo (-1 : ℝ) 1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (doubleBand S S' F F') p := by
  have hT0 : T 0 = 0 := by have := hT 0; rw [neg_zero] at this; linarith
  have hG := isGluing_glueL_glueR S S'
  have hnb : ∀ (a b : ℝ), ∀ p : ℝ × ℝ, p.1 ∈ Ioo a b → p.2 ∈ Ioo (-1 : ℝ) 1 →
      ∀ᶠ q in 𝓝 p, q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo (-1 : ℝ) 1 := fun a b p h1 h2 =>
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (mk_mem_prod h1 h2)
  -- the interiors of the two bands
  have hleft : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (doubleBand S S' F F') (x, w) := by
    intro x hx w hw
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hF.isLocalDiffeomorphAt x hx w hw).comp (K := 𝓡∂ 2) (P := (glue S S').carrier)
        ((isInteriorPiece_glueL S S').isLocalDiffeomorphAt _ (hF.isInteriorPoint x hx w hw)))
      (Filter.EventuallyEq.symm ?_)
    filter_upwards [hnb 0 1 (x, w) hx hw] with q hq
    exact doubleBand_left hF hF' hρ hT ⟨hq.1.1.le, hq.1.2.le⟩ hq.2
  have hright : ∀ x ∈ Ioo (-1 : ℝ) 0, ∀ w ∈ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (doubleBand S S' F F') (x, w) := by
    intro x hx w hw
    have hn : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Neg.neg : ℝ → ℝ) x :=
      (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph x
    have hp : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map Neg.neg (id : ℝ → ℝ)) (x, w) :=
      hn.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph w)
    have hx' : -x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((hp.comp (K := 𝓡∂ 2)
      (P := S'.carrier) (hF'.isLocalDiffeomorphAt _ hx' w hw)).comp (K := 𝓡∂ 2)
      (P := (glue S S').carrier) ((isInteriorPiece_glueR S S').isLocalDiffeomorphAt _
        (hF'.isInteriorPoint _ hx' w hw))) (Filter.EventuallyEq.symm ?_)
    filter_upwards [hnb (-1) 0 (x, w) hx hw] with q hq
    exact doubleBand_right hF hF' hρ hT ⟨hq.1.1.le, hq.1.2.le⟩ hq.2
  -- the seam at `0`
  have hzero : ∀ w ∈ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (doubleBand S S' F F') (0, w) := by
    intro w hw
    have hq : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (Prod.map (Neg.neg ∘ T) z₀) (0, w) :=
      (hTd.comp (K := 𝓘(ℝ, ℝ)) (P := ℝ)
        ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph _)).prodMap
          (hz₀ w)
    have hb : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞
        (bicollar S S' (glueL S S') (glueR S S')) (Prod.map (Neg.neg ∘ T) z₀ (0, w)) := by
      simpa [hT0] using hG.isLocalDiffeomorphAt_bicollar (z₀ w)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hq.comp (K := 𝓡∂ 2) (P := (glue S S').carrier) hb) (Filter.EventuallyEq.symm ?_)
    filter_upwards [hnb (-ρ) ρ (0, w) ⟨by simpa using hρ, hρ⟩ hw] with ⟨x, v⟩ ⟨hx, hv⟩
    simp only [comp_apply, Prod.map_apply, bicollar]
    rcases lt_trichotomy x 0 with h | rfl | h
    · have hpos : 0 < T (-x) := hTpos _ ⟨by linarith, by linarith [hx.1]⟩
      rw [if_neg (by rw [← hT]; linarith), doubleBand_right hF hF' hρ hT
          ⟨by linarith [hx.1], h.le⟩ hv, hF'.start _ ⟨by linarith, by linarith [hx.1]⟩ v hv, hT]
    · rw [hT0, if_pos (by simp), doubleBand_left hF hF' hρ hT ⟨le_rfl, zero_le_one⟩ hv,
        hF.start 0 ⟨le_rfl, hρ.le⟩ v hv, hT0, neg_zero, neg_zero]
    · have hpos : 0 < T x := hTpos _ ⟨h, hx.2.le⟩
      rw [if_pos (by linarith), neg_neg, doubleBand_left hF hF' hρ hT ⟨h.le, by linarith [hx.2]⟩
        hv, hF.start _ ⟨h.le, hx.2.le⟩ v hv]
  -- the seam at `1`
  have hone : ∀ w ∈ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (doubleBand S S' F F') (1, w) := by
    intro w hw
    have hs : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (T ∘ fun x => x - 1) 1 :=
      (isLocalDiffeomorph_add_const (-1) 1).comp (K := 𝓘(ℝ, ℝ)) (P := ℝ) (by simpa using hTd)
    have hq : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (Prod.map (T ∘ fun x => x - 1) z₁) (1, w) := hs.prodMap (hz₁ w)
    have hb : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞
        (bicollar S S' (glueL S S') (glueR S S')) (Prod.map (T ∘ fun x => x - 1) z₁ (1, w)) := by
      simpa [hT0] using hG.isLocalDiffeomorphAt_bicollar (z₁ w)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hq.comp (K := 𝓡∂ 2) (P := (glue S S').carrier) hb) (Filter.EventuallyEq.symm ?_)
    filter_upwards [hnb (1 - ρ) (1 + ρ) (1, w) ⟨by simpa using hρ, by simpa using hρ⟩ hw] with
      ⟨x, v⟩ ⟨hx, hv⟩
    simp only [comp_apply, Prod.map_apply, bicollar]
    have hxT : T (x - 1) = -T (1 - x) := by rw [← hT, neg_sub]
    rcases lt_trichotomy x 1 with h | rfl | h
    · have hpos : 0 < T (1 - x) := hTpos _ ⟨by linarith, by linarith [hx.1]⟩
      rw [if_pos (by linarith), hxT, neg_neg, doubleBand_left hF hF' hρ hT
        ⟨by linarith [hx.1], h.le⟩ hv, hF.finish _ ⟨hx.1.le, h.le⟩ v hv]
    · rw [sub_self, hT0, if_pos le_rfl, doubleBand_left hF hF' hρ hT ⟨zero_le_one, le_rfl⟩ hv,
        hF.finish 1 ⟨by linarith, le_rfl⟩ v hv, sub_self, hT0, neg_zero]
    · have hpos : 0 < T (x - 1) := hTpos _ ⟨by linarith, by linarith [hx.2]⟩
      have e : doubleBand S S' F F' (x, v) = doubleBand S S' F F' (x - 2, v) := by
        have := doubleBand_add (S := S) (S' := S') (F := F) (F' := F') x v (-1)
        push_cast at this
        rw [← this]
        congr 2
        ring
      rw [if_neg (by linarith), e, doubleBand_right hF hF' hρ hT
          ⟨by linarith [hx.1], by linarith [hx.2]⟩ hv,
        hF'.finish _ ⟨by linarith [hx.2], by linarith⟩ v hv]
      congr 4
      ring_nf
  -- every point by the period
  obtain ⟨x, w⟩ := p
  set k : ℤ := ⌊x / 2 + 1 / 2⌋
  have hm : x + 2 * (-k : ℤ) ∈ Ico (-1 : ℝ) 1 := by
    have := wrapTwo_mem x
    push_cast
    simpa [wrapTwo, sub_eq_add_neg, k] using this
  have hsh : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (doubleBand S S' F F')
      (x + 2 * (-k : ℤ), w) ∨ x + 2 * (-k : ℤ) = -1 := by
    rcases hm.1.eq_or_lt with h | h
    · exact Or.inr h.symm
    · left
      rcases lt_trichotomy (x + 2 * (-k : ℤ) : ℝ) 0 with h' | h' | h'
      · exact hright _ ⟨h, h'⟩ w hw
      · rw [h']
        exact hzero w hw
      · exact hleft _ ⟨h', hm.2⟩ w hw
  have hshift : ∀ j : ℤ, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (doubleBand S S' F F') (x + 2 * j, w) →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (doubleBand S S' F F') (x, w) := by
    intro j h
    have ht : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => s + 2 * j) x :=
      isLocalDiffeomorph_add_const _ x
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((ht.prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph w)).comp (K := 𝓡∂ 2)
      (P := (glue S S').carrier) h) (Filter.Eventually.of_forall fun q => ?_)
    exact doubleBand_add q.1 q.2 j
  rcases hsh with h | h
  · exact hshift _ h
  · refine hshift (-k + 1) ?_
    have e : x + 2 * ((-k + 1 : ℤ) : ℝ) = 1 := by
      push_cast at h ⊢
      linarith
    rw [e]
    exact hone w hw

/-- The double takes values inside. -/
theorem isInteriorPoint_doubleBand (p : ℝ × ℝ) (hw : p.2 ∈ Ioo (-1 : ℝ) 1) :
    (𝓡∂ 2).IsInteriorPoint (doubleBand S S' F F' p) :=
  ((isLocalDiffeomorphAt_doubleBand hF hF' hρ hT hTd hz₀ hz₁ hTpos hρ' p hw).isInteriorPoint_iff
    (by simp)).1 (BoundarylessManifold.isInteriorPoint' p)

/-- **The annulus of two bands.**  Two bands with common ends on the seam make an embedded
annulus of the gluing, positively oriented, whose middle circle consists of their middle lines. -/
theorem exists_annulus_of_bands :
    ∃ e : Circle × Icc (0 : ℝ) 1 → (glue S S').carrier, Injective e ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e ∧
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
        (glue S S').orientation e ∧
      (∀ p, (𝓡∂ 2).IsInteriorPoint (e p)) ∧
      e '' {p | (p.2 : ℝ) = 1 / 2} =
        glueL S S' '' ((fun x => F (x, 0)) '' Icc (0 : ℝ) 1) ∪
          glueR S S' '' ((fun x => F' (x, 0)) '' Icc (0 : ℝ) 1) := by
  set D := doubleBand S S' F F'
  let a : Icc (0 : ℝ) 1 → ℝ := fun t => (t : ℝ) - 1 / 2
  have ha : ∀ t, a t ∈ Ioo (-1 : ℝ) 1 := fun t =>
    ⟨by simp only [a]; linarith [t.2.1], by simp only [a]; linarith [t.2.2]⟩
  -- the parameter along the annulus and its independence of the branch
  have hexp : ∀ {x y : ℝ}, Circle.exp (Real.pi * x) = Circle.exp (Real.pi * y) →
      ∃ k : ℤ, x = y + 2 * k := fun {x y} h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    exact ⟨k, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩
  let u : Circle → ℝ := fun z => Complex.arg (z : ℂ) / Real.pi
  have hu : ∀ z, Circle.exp (Real.pi * u z) = z := fun z => by
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  let e : Circle × Icc (0 : ℝ) 1 → (glue S S').carrier := fun p => D (u p.1, a p.2)
  have hed : ∀ x t, e (Circle.exp (Real.pi * x), t) = D (x, a t) := fun x t => by
    obtain ⟨k, hk⟩ := hexp (hu (Circle.exp (Real.pi * x)))
    show D (u _, a t) = _
    rw [hk]
    exact doubleBand_add x _ k
  have hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (e p) := fun p =>
    isInteriorPoint_doubleBand hF hF' hρ hT hTd hz₀ hz₁ hTpos hρ' _ (ha p.2)
  have hinj : Injective e := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ h
    obtain ⟨h1, h2⟩ := doubleBand_inj hF hF' hρ hT (ha t) (ha t') h
    refine Prod.ext ?_ (Subtype.ext (sub_left_injective h2))
    have hw : ∀ y : ℝ, Circle.exp (Real.pi * wrapTwo y) = Circle.exp (Real.pi * y) := fun y =>
      Circle.exp_eq_exp.2 ⟨-⌊y / 2 + 1 / 2⌋, by rw [wrapTwo]; push_cast; ring⟩
    show z = z'
    rw [← hu z, ← hw, h1, hw, hu]
  -- near each point the annulus is the double read through a branch of the argument
  have hloc : ∀ (z : Circle), ∃ Λ : Circle → ℝ, IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ Λ z ∧
      ∀ t, e =ᶠ[𝓝 (z, t)] fun p => D (Λ p.1, a p.2) := fun z => by
    have hΦ := Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) Real.pi_ne_zero (u z)
    refine ⟨hΦ.localInverse, ?_, fun t => ?_⟩
    · have := hΦ.localInverse_isLocalDiffeomorphAt
      simpa only [hu] using this
    · have hs : hΦ.localInverse.source ∈ 𝓝 z := by
        refine hΦ.localInverse.open_source.mem_nhds ?_
        simpa only [hu] using hΦ.localInverse_mem_source
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hs] with q hq
      conv_lhs => rw [show q = (Circle.exp (Real.pi * hΦ.localInverse q.1), q.2) from
        Prod.ext (hΦ.localInverse_right_inv hq).symm rfl]
      exact hed _ _
  have hasm : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ a :=
    (contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_subtypeVal_Icc
  have hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e := fun p => by
    obtain ⟨Λ, hΛ, hev⟩ := hloc p.1
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hev p.2)
    exact (isLocalDiffeomorphAt_doubleBand hF hF' hρ hT hTd hz₀ hz₁ hTpos hρ'
      (Λ p.1, a p.2) (ha p.2)).contMDiffAt.comp p
        ((hΛ.contMDiffAt.comp p contMDiffAt_fst).prodMk ((hasm p.2).comp p contMDiffAt_snd))
  have hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p) := fun p => by
    obtain ⟨Λ, hΛ, hev⟩ := hloc p.1
    have hD := isLocalDiffeomorphAt_doubleBand hF hF' hρ hT hTd hz₀ hz₁ hTpos hρ'
      (Λ p.1, a p.2) (ha p.2)
    have hda : Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) a p.2) := by
      have e1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) a p.2 =
          mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 := by
        refine ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
          ).hasMFDerivAt.sub (hasMFDerivAt_const _ _) |>.mfderiv.trans ?_
        exact sub_zero _
      rw [e1]
      let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2
      have hL : L (oneTangentSpaceIcc p.2) = 1 := mfderiv_subtypeVal_Icc_one p.2
      have hs : Surjective (L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ) := fun r =>
        ⟨r • (oneTangentSpaceIcc p.2 : EuclideanSpace ℝ (Fin 1)), (L.map_smul r _).trans
          ((congrArg (fun y : ℝ => r • y) hL).trans (mul_one r))⟩
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)) (by simp)).2 hs, hs⟩
    rw [(hev p.2).mfderiv_eq, show (fun q : Circle × Icc (0 : ℝ) 1 => D (Λ q.1, a q.2)) =
      D ∘ Prod.map Λ a from rfl, mfderiv_comp p (hD.mdifferentiableAt (by simp))
      ((hΛ.mdifferentiableAt (by simp)).prodMap' (hasm.mdifferentiableAt (by simp))),
      mfderiv_prodMap (hΛ.mdifferentiableAt (by simp)) (hasm.mdifferentiableAt (by simp))]
    exact ((hD.mfderivToContinuousLinearEquiv (by simp)).bijective).comp
      (((hΛ.mfderivToContinuousLinearEquiv (by simp)).bijective).prodMap hda)
  -- the middle circle
  have himg : e '' {p | (p.2 : ℝ) = 1 / 2} =
      glueL S S' '' ((fun x => F (x, 0)) '' Icc (0 : ℝ) 1) ∪
        glueR S S' '' ((fun x => F' (x, 0)) '' Icc (0 : ℝ) 1) := by
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨z, t⟩, ht, rfl⟩
      have e0 : a t = 0 := sub_eq_zero.2 ht
      obtain ⟨h1, h2⟩ := wrapTwo_mem (u z)
      show doubleBand S S' F F' (u z, a t) ∈ _
      simp only [doubleBand, e0]
      split_ifs with h
      · exact Or.inl ⟨_, ⟨_, ⟨h, h2.le⟩, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨_, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
    · have hh : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) = 1 / 2 → a t = 0 := fun t h => sub_eq_zero.2 h
      let t₀ : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
      rintro _ (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
      · exact ⟨(Circle.exp (Real.pi * x), t₀), rfl, (hed x t₀).trans (by
          rw [hh t₀ rfl, ← doubleBand_left hF hF' hρ hT hx h0])⟩
      · exact ⟨(Circle.exp (Real.pi * -x), t₀), rfl, (hed (-x) t₀).trans (by
          rw [hh t₀ rfl, show D (-x, 0) = _ from doubleBand_right hF hF' hρ hT
            ⟨by linarith [hx.2], by linarith [hx.1]⟩ h0, neg_neg])⟩
  -- one of the two directions along the annulus is positive
  set o₁ := Surface.circleOrientation.prod (Manifold.Orientation.icc (0 : ℝ) 1)
  have hall : ∀ o₂ : Manifold.Orientation (𝓡∂ 2) (glue S S').carrier,
      o₁.PreservesAt o₂ e (1, ⟨0, by norm_num⟩) → o₁.Preserves o₂ e := fun o₂ h x =>
    h.of_isPreconnected isPreconnected_univ (fun y _ => (hsm y).of_le (by simp))
      (fun y _ => hbij y) (mem_univ _) (mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg o₁ (glue S S').orientation
    (hbij (1, ⟨0, by norm_num⟩)) with h | h
  · exact ⟨e, hinj, hsm, hall _ h, hint, himg⟩
  · let R : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 :=
      Prod.map (fun z => z⁻¹) id
    have hR : o₁.Preserves (-o₁) R := by
      rw [← Manifold.Orientation.neg_prod]
      exact Surface.reverses_circleOrientation_inv.prodMap
        (fun x => Manifold.Orientation.preservesAt_id _ x)
        ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id
    have hRs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ R :=
      (contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id
    have hn : (-o₁).Preserves (glue S S').orientation e := fun x => by
      have h' := hall _ h x
      have hnn : - -(glue S S').orientation = (glue S S').orientation :=
        Manifold.Orientation.ext fun y => neg_neg ((glue S S').orientation.toFun y)
      rw [← Manifold.Orientation.preservesAt_neg_neg_iff, hnn] at h'
      exact h'
    refine ⟨e ∘ R, hinj.comp (inv_injective.prodMap injective_id), hsm.comp hRs,
      fun x => Manifold.Orientation.PreservesAt.comp (hn (R x)) (hR x)
        (hsm.mdifferentiableAt (by simp)) (hRs.mdifferentiableAt (by simp)),
      fun p => hint _, ?_⟩
    rw [image_comp, ← himg]
    congr 1
    ext ⟨z, t⟩
    exact ⟨fun ⟨q, hq, hqe⟩ =>
        (congrArg (fun y : Icc (0 : ℝ) 1 => (y : ℝ)) (Prod.ext_iff.1 hqe).2.symm).trans hq,
      fun ht => ⟨(z⁻¹, t), ht, Prod.ext (inv_inv z) rfl⟩⟩

end Band

end BordismPresentation.Generation
