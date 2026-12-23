/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.Coordinates
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.Transverse
import Canon.Lemmas.Skein.TangleEnds
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneSystem

/-!
# Vertical bands over systems of arcs of the upper half-plane

A system of disjoint arcs of the closed upper half-plane with no end at `0` gives, with heights
that increase along each of the two half-lines, a tangle of the bigon.  A smooth family of such
systems gives an isotopy, so every such tangle is isotopic to the bands over the semicircles on
its ends, and to the bands over the semicircles on any other places in the same order.

## Main statements

* `Skein.MullerBigon.isTangleParam_of_isArcSystem`: the tangle of a system.
* `Skein.MullerBigon.isotopicB_of_systems`: families of systems give isotopies.
* `Skein.MullerBigon.exists_mk_eq_semicircles`: the semicircles on the ends.
* `Skein.MullerBigon.exists_mk_eq_of_order`: the semicircles on other places in the same order.
-/

open scoped Manifold ContDiff Topology
open Set Complex Canon Canon.PlaneCurves

noncomputable section

namespace Skein.MullerBigon

variable {n : ℕ}

/-- The vertical bands over the points of a family of curves of the plane. -/
def planeBands (u : Fin n → ℝ → ℂ) (η : Fin n → ℝ → ℝ) (ρ : ℝ) (k : Fin n) :
    ℝ × ℝ → puncturedHalfPlane × ℝ :=
  verticalBand (fun t => point (u k t)) (η k) ρ

/-- The real parts of the ends. -/
def endPlace (u : Fin n → ℝ → ℂ) (p : Fin n × Bool) : ℝ := (u p.1 (endParam p.2)).re

/-- The heights increase along each of the two half-lines, with room for bands of half-width
`ρ`. -/
def IsPositive (x h : Fin n × Bool → ℝ) (ρ : ℝ) : Prop :=
  ∀ p q, (x p < 0 ↔ x q < 0) → x p < x q → h p + (ρ + ρ) < h q

/-- The ends of an arc are real. -/
theorem im_endParam {w : ℝ → ℂ} (hw : IsHalfPlaneArc w) (b : Bool) : (w (endParam b)).im = 0 := by
  cases b <;> simp [endParam, hw.im_zero, hw.im_one]

/-- A point of an arc is real exactly at the ends. -/
theorem im_eq_zero_iff {w : ℝ → ℂ} (hw : IsHalfPlaneArc w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (w t).im = 0 ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hne
    rw [not_or] at hne
    exact (hw.im_pos t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩).ne' h
  · rintro (rfl | rfl)
    exacts [hw.im_zero, hw.im_one]

/-- An arc without end at `0` avoids `0` and stays in the closed upper half-plane. -/
theorem mem_domain {w : ℝ → ℂ} (hw : IsHalfPlaneArc w)
    (hne : ∀ b, (w (endParam b)).re ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (w t).im ∧ w t ≠ 0 := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact ⟨hw.im_zero.ge, fun h => hne false (by simp [endParam, h])⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · exact ⟨hw.im_one.ge, fun h => hne true (by simp [endParam, h])⟩
  · exact ⟨(hw.im_pos t ⟨h0, h1⟩).le, fun h => (hw.im_pos t ⟨h0, h1⟩).ne' (by simp [h])⟩

/-- The points of a system of arcs form a family of arcs of the surface. -/
theorem isArcFamily_of_isArcSystem {u : Fin n → ℝ → ℂ} (hu : PlaneCurves.IsArcSystem u)
    (hne : ∀ p, endPlace u p ≠ 0) :
    MullerSmoothing.IsArcFamily (𝓡∂ 2) (∅ : Set puncturedHalfPlane)
      fun k t => point (u k t) := by
  have hdom : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (u k t).im ∧ u k t ≠ 0 := fun k t ht =>
    mem_domain (hu.arc k) (fun b => hne (k, b)) ht
  have hco : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, coord (point (u k t)) = u k t := fun k t ht =>
    coord_point (hdom k t ht).1 (hdom k t ht).2
  have hsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => point (u k t)) (Icc 0 1) := fun k => by
    obtain ⟨U, -, hsub, hU⟩ := (hu.arc k).smooth
    exact contMDiffOn_point_comp (hU.mono hsub) (fun t ht => (hdom k t ht).1)
      fun t ht => (hdom k t ht).2
  refine ⟨hsm, fun k t ht => ?_, fun k t ht => ?_, fun k k' t ht t' ht' e => ?_,
    fun k t _ => notMem_empty _⟩
  · exact mfderivWithin_ne_zero ((hsm k).mdifferentiableOn (by simp) t ht) ht
      ((hu.arc k).hasDerivAt ht) ((hu.arc k).deriv_ne t ht) (hco k)
  · rw [mem_boundary_iff, hco k t ht, im_eq_zero_iff (hu.arc k) ht]
  · have e' : u k t = u k' t' := by rw [← hco k t ht, ← hco k' t' ht', e]
    have hk : k = k' := by
      by_contra h
      exact disjoint_left.1 (hu.disjoint h) (mem_image_of_mem _ ht)
        (e' ▸ mem_image_of_mem _ ht')
    subst hk
    exact ⟨rfl, (hu.arc k).injOn ht ht' e'⟩

/-- **The tangle of a system of arcs.** -/
theorem isTangleParam_of_isArcSystem {u : Fin n → ℝ → ℂ} (hu : PlaneCurves.IsArcSystem u)
    (hne : ∀ p, endPlace u p ≠ 0) {η : Fin n → ℝ → ℝ}
    (hη : ∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hpos : IsPositive (endPlace u) (arcEndHeight η) ρ)
    (cb : Fin 0 → ℝ × ℝ → puncturedHalfPlane × ℝ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb (planeBands u η ρ) := by
  have hA := isArcFamily_of_isArcSystem hu hne
  refine isTangleParam_verticalArcs (isBandFamily_fin_zero _ cb) ?_ hA.contMDiffOn
    hA.mfderivWithin_ne_zero hη (fun _ => hρ)
    (fun j j' t ht t' ht' e => Or.inl (hA.eq_imp j j' t ht t' ht' e)) hA.mem_boundary_iff
    (fun j => ⟨(hA.mem_boundary_iff j 0 (endParam_mem_Icc false)).2 (Or.inl rfl),
      (hA.mem_boundary_iff j 1 (endParam_mem_Icc true)).2 (Or.inr rfl)⟩)
    fun j j' t ht t' ht' hcc => ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  obtain ⟨b, rfl⟩ : ∃ b, t = endParam b := by
    rcases ht with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  obtain ⟨b', rfl⟩ : ∃ b, t' = endParam b := by
    rcases ht' with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hb : ∀ i c, point (u i (endParam c)) ∈ (𝓡∂ 2).boundary puncturedHalfPlane := fun i c =>
    (hA.mem_boundary_iff i _ (endParam_mem_Icc c)).2 (by cases c <;> simp [endParam])
  have hco : ∀ i c, coord (point (u i (endParam c))) = u i (endParam c) := fun i c =>
    coord_point (im_endParam (hu.arc i) c).ge
      fun h => hne (i, c) (by simp [endPlace, h])
  rw [connectedComponentIn_eq_iff (hb j b) (hb j' b'), hco, hco] at hcc
  by_cases he : (j, b) = (j', b')
  · rw [Prod.mk.injEq] at he
    exact Or.inl ⟨he.1, by rw [he.2]⟩
  right
  have hpne : endPlace u (j, b) ≠ endPlace u (j', b') := by
    have := hu.re_end_injective.ne he
    simpa [endPlace, endParam] using this
  rcases lt_or_gt_of_ne hpne with h | h
  · have := hpos (j, b) (j', b') hcc h
    simp only [arcEndHeight] at this
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have := hpos (j', b') (j, b) hcc.symm h
    simp only [arcEndHeight] at this
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- Parametrisations that agree on the rectangle give the same tangle. -/
theorem ofParam_congr {cb : Fin 0 → ℝ × ℝ → puncturedHalfPlane × ℝ}
    {a a' : Fin n → ℝ × ℝ → puncturedHalfPlane × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb a)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb a')
    (he : ∀ k, EqOn (a k) (a' k) bandRect) (σ : Fin n → Bool → ℤˣ) :
    StatedTangle.ofParam h σ = StatedTangle.ofParam h' σ := by
  refine Subtype.ext ?_
  rw [StatedTangle.ofParam_val, StatedTangle.ofParam_val]
  refine Prod.ext ?_ (funext fun l => Set.ext fun x => ?_)
  · simp only [bandSystemSet, arcBandSet, (he _).image_eq]
  · have key : ∀ e : Fin n × Bool, ∀ s ∈ Icc (-1 : ℝ) 1,
        a e.1 (endParam e.2, s) = a' e.1 (endParam e.2, s) := fun e s hs =>
      he e.1 (endParam_mem_bandRect e.2 hs)
    rw [mem_bandEnds_iff, mem_bandEnds_iff]
    constructor <;> rintro ⟨e, hl, s, hs, rfl⟩ <;> refine ⟨e, hl, s, hs, ?_⟩
    · exact (key e s hs).symm
    · exact key e s hs

/-- **A smooth family of systems of arcs gives an isotopy of the tangles.** -/
theorem isotopicB_of_systems {F : ℝ → Fin n → ℝ → ℂ} {N : ℝ → Fin n → ℝ → ℝ} {W : ℝ → ℝ}
    (hF : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F q.1 k q.2) (univ ×ˢ Icc 0 1))
    (hN : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => N q.1 k q.2) (univ ×ˢ Icc 0 1))
    (hW : ContDiff ℝ ∞ W) (hWpos : ∀ s, 0 < W s) (hsys : ∀ s, PlaneCurves.IsArcSystem (F s))
    (hne : ∀ s p, endPlace (F s) p ≠ 0)
    (hpos : ∀ s, IsPositive (endPlace (F s)) (arcEndHeight (N s)) (W s))
    {cb : Fin 0 → ℝ × ℝ → puncturedHalfPlane × ℝ}
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb
      (planeBands (F 0) (N 0) (W 0)))
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb
      (planeBands (F 1) (N 1) (W 1)))
    (σ : Fin n → Bool → ℤˣ) :
    (StatedTangle.ofParam h₀ σ).IsotopicB (StatedTangle.ofParam h₁ σ) := by
  have hslice : ∀ s : ℝ, MapsTo (fun t : ℝ => (s, t)) (Icc (0 : ℝ) 1)
      ((univ : Set ℝ) ×ˢ Icc 0 1) := fun s t ht => ⟨mem_univ _, ht⟩
  have hpair : ∀ s : ℝ, ContDiff ℝ ∞ fun t : ℝ => (s, t) := fun s =>
    contDiff_const.prodMk contDiff_id
  refine ⟨0, n, fun _ => cb, fun s => planeBands (F s) (N s) (W s), σ,
    ⟨fun i => i.elim0, fun k => ?_⟩, fun s _ => isTangleParam_of_isArcSystem (hsys s) (hne s)
      (fun k => (hN k).comp (hpair s).contDiffOn (hslice s)) (hWpos s) (hpos s) cb, rfl, rfl⟩
  have hproj : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hmaps : MapsTo (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) ((univ : Set ℝ) ×ˢ bandRect)
      ((univ : Set ℝ) ×ˢ Icc 0 1) := fun p hp => ⟨mem_univ _, hp.2.1⟩
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => N p.1 k p.2.1 + W p.1 * p.2.2)
      (univ ×ˢ bandRect) :=
    ((hN k).comp hproj.contDiffOn hmaps).add
      ((hW.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)).contDiffOn
  refine (contMDiffOn_point_comp ((hF k).comp hproj.contDiffOn hmaps) (fun p hp => ?_)
    fun p hp => ?_).prodMk h2.contMDiffOn
  · exact (mem_domain ((hsys p.1).arc k) (fun b => hne p.1 (k, b)) hp.2.1).1
  · exact (mem_domain ((hsys p.1).arc k) (fun b => hne p.1 (k, b)) hp.2.1).2

/-- The places of the ends of the semicircles on given places. -/
theorem endPlace_semicircle (x : Fin n × Bool → ℝ) (p : Fin n × Bool) :
    endPlace (fun k => semicircleArc (x (k, false)) (x (k, true))) p = x p := by
  obtain ⟨k, b⟩ := p
  cases b <;> simp [endPlace, endParam]

/-- A system and the semicircles on its ends give isotopic tangles. -/
theorem exists_mk_eq_semicircles {u : Fin n → ℝ → ℂ} (hu : PlaneCurves.IsArcSystem u)
    (hne : ∀ p, endPlace u p ≠ 0) {η : Fin n → ℝ → ℝ}
    (hη : ∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hpos : IsPositive (endPlace u) (arcEndHeight η) ρ)
    {cb : Fin 0 → ℝ × ℝ → puncturedHalfPlane × ℝ} (σ : Fin n → Bool → ℤˣ)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb (planeBands u η ρ)) :
    ∃ h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb
        (planeBands (fun k => semicircleArc (u k 0).re (u k 1).re) η ρ),
      Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h σ) =
        Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h' σ) := by
  suffices H : ∀ v, Relation.ReflTransGen ArcFamily u v →
      PlaneCurves.IsArcSystem v ∧ endPlace v = endPlace u ∧
        ∃ h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb (planeBands v η ρ),
          Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h σ) =
            Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h' σ) from
    (H _ hu.reflTransGen_semicircleArc).2.2
  intro v hv
  induction hv with
  | refl => exact ⟨hu, rfl, h, rfl⟩
  | tail _ hstep ih =>
    rename_i v w _
    obtain ⟨-, hvp, hv', hq⟩ := ih
    obtain ⟨F, hFs, hsys, hFe, hF0, rfl⟩ := hstep
    have hpl : ∀ s, endPlace (F s) = endPlace u := fun s => by
      rw [← hvp]
      funext p
      obtain ⟨k, b⟩ := p
      cases b <;> simp [endPlace, endParam, (hFe s k).1, (hFe s k).2]
    have hpar : ∀ s, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb
        (planeBands (F s) η ρ) := fun s =>
      isTangleParam_of_isArcSystem (hsys s) (by rw [hpl s]; exact hne) hη hρ
        (by rw [hpl s]; exact hpos) cb
    refine ⟨hsys 1, hpl 1, hpar 1, hq.trans ?_⟩
    rw [ofParam_congr hv' (hpar 0) (fun k p hp => Prod.ext
      (congrArg point (hF0 k hp.1).symm) rfl) σ]
    exact Quot.sound (isotopicB_of_systems (N := fun _ => η) (W := fun _ => ρ) hFs
      (fun k => (hη k).comp contDiff_snd.contDiffOn fun q hq => hq.2) contDiff_const
      (fun _ => hρ) hsys (fun s => by rw [hpl s]; exact hne)
      (fun s => by rw [hpl s]; exact hpos) (hpar 0) (hpar 1) σ)

/-- The linear height function between given heights at the ends. -/
def linearHeight (H : Fin n × Bool → ℝ) (k : Fin n) (t : ℝ) : ℝ :=
  H (k, false) + (H (k, true) - H (k, false)) * t

/-- The semicircles on other places in the same order, with other heights in the same order,
give isotopic tangles. -/
theorem exists_mk_eq_of_order {u : Fin n → ℝ → ℂ} (hu : PlaneCurves.IsArcSystem u)
    (hne : ∀ p, endPlace u p ≠ 0) {η : Fin n → ℝ → ℝ}
    (hη : ∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hpos : IsPositive (endPlace u) (arcEndHeight η) ρ)
    {x H : Fin n × Bool → ℝ} {r : ℝ} (hr : 0 < r)
    (hsign : ∀ p, x p ≠ 0 ∧ (x p < 0 ↔ endPlace u p < 0))
    (hord : ∀ p q, endPlace u p < endPlace u q → x p < x q) (hH : IsPositive x H r)
    {cb : Fin 0 → ℝ × ℝ → puncturedHalfPlane × ℝ} (σ : Fin n → Bool → ℤˣ)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb (planeBands u η ρ)) :
    ∃ h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb
        (planeBands (fun k => semicircleArc (x (k, false)) (x (k, true))) (linearHeight H) r),
      Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h σ) =
        Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h' σ) := by
  obtain ⟨h₁, hq⟩ := exists_mk_eq_semicircles hu hne hη hρ hpos σ h
  set y := endPlace u with hy
  have hy0 : ∀ k, y (k, false) = (u k 0).re ∧ y (k, true) = (u k 1).re := fun k => ⟨rfl, rfl⟩
  set β := Real.smoothTransition
  have hβ0 : ∀ s, 0 ≤ β s := fun s => Real.smoothTransition.nonneg s
  have hβ1 : ∀ s, β s ≤ 1 := fun s => Real.smoothTransition.le_one s
  set z : ℝ → Fin n × Bool → ℝ := fun s p => (1 - β s) * y p + β s * x p with hz
  set F : ℝ → Fin n → ℝ → ℂ := fun s k => semicircleArc (z s (k, false)) (z s (k, true))
  set N : ℝ → Fin n → ℝ → ℝ := fun s k t => (1 - β s) * η k t + β s * linearHeight H k t
  set W : ℝ → ℝ := fun s => (1 - β s) * ρ + β s * r
  have hmix : ∀ s a b, 0 < a → 0 < b → 0 < (1 - β s) * a + β s * b := fun s a b ha hb => by
    rcases (hβ0 s).eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith [mul_pos e hb, mul_nonneg (sub_nonneg.2 (hβ1 s)) ha.le]
  have hzord : ∀ s p q, y p < y q → z s p < z s q := fun s p q hpq => by
    have := hmix s _ _ (sub_pos.2 hpq) (sub_pos.2 (hord p q hpq))
    simp only [hz]
    linarith
  have hzsign : ∀ s p, z s p ≠ 0 ∧ (z s p < 0 ↔ y p < 0) := fun s p => by
    rcases lt_or_gt_of_ne (hne p) with e | e
    · have hx : x p < 0 := (hsign p).2.2 e
      have := hmix s _ _ (neg_pos.2 e) (neg_pos.2 hx)
      exact ⟨by simp only [hz]; intro h0; linarith,
        iff_of_true (by simp only [hz]; linarith) e⟩
    · have hx : 0 < x p := lt_of_le_of_ne (not_lt.1 fun hlt => (e.trans ((hsign p).2.1 hlt)).false)
        (hsign p).1.symm
      have := hmix s _ _ e hx
      exact ⟨by simp only [hz]; intro h0; linarith,
        iff_of_false (by simp only [hz]; linarith) (by linarith)⟩
  have hpl : ∀ s, endPlace (F s) = z s := fun s => funext (endPlace_semicircle (z s))
  have hsys : ∀ s, PlaneCurves.IsArcSystem (F s) := fun s => hu.semicircles_of_order fun p q hpq =>
    hzord s p q (by
      obtain ⟨k, b⟩ := p
      obtain ⟨k', b'⟩ := q
      cases b <;> cases b' <;> exact hpq)
  have hNh : ∀ s p, arcEndHeight (N s) p = (1 - β s) * arcEndHeight η p + β s * H p := fun s p => by
    obtain ⟨k, b⟩ := p
    cases b <;> simp [N, arcEndHeight, linearHeight, endParam]
  have hzpos : ∀ s, IsPositive (endPlace (F s)) (arcEndHeight (N s)) (W s) := by
    intro s p q hiff hlt
    rw [hpl] at hiff hlt
    rw [hNh, hNh]
    rw [(hzsign s p).2, (hzsign s q).2] at hiff
    have hyp : y p < y q := by
      rcases lt_trichotomy (y p) (y q) with e | e | e
      · exact e
      · exfalso
        have : p = q := hu.re_end_injective (by
          obtain ⟨k, b⟩ := p
          obtain ⟨k', b'⟩ := q
          cases b <;> cases b' <;> exact e)
        rw [this] at hlt
        exact lt_irrefl _ hlt
      · exact absurd (hzord s q p e) hlt.le.not_gt
    have hx' : x p < 0 ↔ x q < 0 := by rw [(hsign p).2, (hsign q).2]; exact hiff
    have := hmix s _ _ (sub_pos.2 (hpos p q hiff hyp)) (sub_pos.2 (hH p q hx' (hord p q hyp)))
    simp only [W]
    linarith
  have hWpos : ∀ s, 0 < W s := fun s => hmix s _ _ hρ hr
  have hβc : ContDiff ℝ ∞ fun q : ℝ × ℝ => β q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hFs : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F q.1 k q.2) (univ ×ˢ Icc 0 1) := fun k =>
    (contDiff_semicircleArc_comp
      (((contDiff_const.sub hβc).mul contDiff_const).add (hβc.mul contDiff_const))
      (((contDiff_const.sub hβc).mul contDiff_const).add (hβc.mul contDiff_const))
      contDiff_snd fun q => by
        have := (hsys q.1).re_zero_ne_re_one k
        simpa [F] using this).contDiffOn
  have hNs : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => N q.1 k q.2) (univ ×ˢ Icc 0 1) := fun k =>
    (((contDiff_const.sub hβc).contDiffOn).mul
      ((hη k).comp contDiff_snd.contDiffOn fun q hq => hq.2)).add
      (hβc.contDiffOn.mul (contDiff_const.add (contDiff_const.mul contDiff_snd)).contDiffOn)
  have hpar : ∀ s, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb
      (planeBands (F s) (N s) (W s)) := fun s =>
    isTangleParam_of_isArcSystem (hsys s) (fun p => by rw [hpl]; exact (hzsign s p).1)
      (fun k => (hNs k).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun t ht => ⟨mem_univ _, ht⟩) (hWpos s) (hzpos s) cb
  have hiso := Quot.sound (r := StatedTangle.IsotopicB) (isotopicB_of_systems hFs hNs
    (((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const))
    hWpos hsys (fun s p => by rw [hpl]; exact (hzsign s p).1) hzpos (hpar 0) (hpar 1) σ)
  have e1 : planeBands (F 1) (N 1) (W 1) =
      planeBands (fun k => semicircleArc (x (k, false)) (x (k, true))) (linearHeight H) r := by
    have hW1 : W 1 = r := by simp [W, β]
    have hN1 : N 1 = linearHeight H := by funext k t; simp [N, β]
    have hF1 : F 1 = fun k => semicircleArc (x (k, false)) (x (k, true)) := by
      funext k; simp [F, hz, β]
    rw [hW1, hN1, hF1]
  have e0 : planeBands (F 0) (N 0) (W 0) =
      planeBands (fun k => semicircleArc (u k 0).re (u k 1).re) η ρ := by
    have hW0 : W 0 = ρ := by simp [W, β]
    have hN0 : N 0 = η := by funext k t; simp [N, β]
    have hF0 : F 0 = fun k => semicircleArc (u k 0).re (u k 1).re := by
      funext k; simp [F, hz, β, hy0]
    rw [hW0, hN0, hF0]
  have h₂ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) cb
      (planeBands (fun k => semicircleArc (x (k, false)) (x (k, true))) (linearHeight H) r) := by
    rw [← e1]
    exact hpar 1
  refine ⟨h₂, hq.trans ?_⟩
  rw [ofParam_congr h₁ (hpar 0) (fun k => by rw [e0]; exact eqOn_refl _ _) σ,
    ofParam_congr h₂ (hpar 1) (fun k => by rw [e1]; exact eqOn_refl _ _) σ]
  exact hiso

end Skein.MullerBigon
