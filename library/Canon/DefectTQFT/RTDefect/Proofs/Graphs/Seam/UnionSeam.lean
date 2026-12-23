/-
A squeezed band and the bubble of a fill in it.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.BandRoom
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.BandChart
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.FillFigure
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.ModelUnion
import Canon.Lemmas.FieldTheoryResults.RTDefect.Seam.ArcSplit

/-!
# A squeezed band and the bubble in it

A band over an annulus carries curves in its coordinates of height and angle to curves of the
cylinder squeezed into the collar, framed across the circle.  In a fill by squeezed bubbles a
segment runs along the squeezed leg of the flip up to the end of the band and from there along the
leg of its piece.

## Main definitions

* `FieldTheoryResults.RTDefect.IsSqueezedBand`: bands over the squeezed collar of an annulus.

## Main results

* `FieldTheoryResults.RTDefect.IsSqueezedBand.pushFigure_curve`: the figures of curves.
* `FieldTheoryResults.RTDefect.IsBubbleFill.exists_segFigure_split`: the two parts of a segment.
* `FieldTheoryResults.RTDefect.IsBubbleFill.bubbleFigure_eq`: the inner ribbons of a bubble.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect
open RibbonGraphB (unitSquare IsSameCoupon)
open CGP (cylinderPoint)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}

section Band

variable {θ : 𝟭 C ≅ 𝟭 C} {S' : BordismB.ExtendedSurface} {Q : CircleModel θ S'}
  {T : BordismB.ClosedOrientedManifold 2} {V' : BordismB S'.surface T}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- A band which is the collar over an annulus, pushed on by `j`, up to the depth of a profile. -/
structure IsSqueezedBand (Φ : Y.carrier × ℝ → X) (j : V'.carrier → X)
    (b : ℝ × Circle → Y.carrier) (c : Fin Q.count) (w η : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- The profile fits. -/
  profile : IsBandProfile w η φ
  /-- The coordinates are regular. -/
  regular : ∀ t z, |t| < w →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (t, z)
  /-- The band is the collar over the annulus. -/
  band_eq : ∀ t z r, t ∈ Icc 0 η →
    Φ (b (t, z), r) = j (V'.inCollar (halfLineMk t, Q.annulus c (z, r)))
  /-- The band is differentiable. -/
  mdifferentiable_band : MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) Φ
  /-- So is the map. -/
  mdifferentiable_map : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j

variable {Φ : Y.carrier × ℝ → X} {j : V'.carrier → X} {b : ℝ × Circle → Y.carrier}
  {c : Fin Q.count} {w η : ℝ} {φ : ℝ → ℝ}

namespace IsSqueezedBand

variable (hS : IsSqueezedBand Φ j b c w η φ)
include hS

/-- A point of the band read in the cylinder. -/
theorem squeezed_apply {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (s r : ℝ) :
    j (collarInsert V' φ (bandPoint Q c (h, s, r))) = Φ (b (φ h, Circle.exp s), r) := by
  rw [hS.band_eq _ _ _ (hS.profile.mem_Icc hh), collarInsert, bandPoint,
    CGP.cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ hh]

/-- The insertion is differentiable inside the cylinder. -/
theorem mdifferentiableAt_insert {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (s r : ℝ) :
    MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (j ∘ collarInsert V' φ)
      (bandPoint Q c (h, s, r)) := by
  set z := bandPoint Q c (h, s, r)
  set cd := BordismB.cylinderDiffeomorph S'.surface
  have hz : ((cd z).1 : ℝ) = h := by
    simp only [cd, z, bandPoint, CGP.cylinderDiffeomorph_cylinderPoint,
      projIcc_of_mem _ (Ioo_subset_Icc_self hh)]
  have h1 : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ (fun w => φ (cd w).1) z :=
    (hS.profile.smooth.contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp cd.contMDiff))).contMDiffAt
  have h2 : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ 1) ∞ (fun w => halfLineMk (φ (cd w).1)) z := by
    rw [contMDiffAt_iff_halfLineCoord_comp]
    refine h1.congr_of_eventuallyEq ?_
    have hpos : 0 < φ (cd z).1 := hz.symm ▸ (hS.profile.mem_Ioo hh).1
    filter_upwards [h1.continuousAt.eventually_const_lt hpos] with w hw
    exact halfLineCoord_mk_of_nonneg hw.le
  exact (hS.mdifferentiable_map _).comp z
    ((V'.isLocalDiffeomorph_inCollar.contMDiff.contMDiffAt.comp z
      (h2.prodMk (contMDiff_snd.comp cd.contMDiff).contMDiffAt)).mdifferentiableAt (by simp))

/-- A curve in the coordinates is differentiable. -/
theorem mdifferentiableAt_curve {H W : ℝ → ℝ} {s : ℝ} (hH : H s ∈ Icc (0 : ℝ) 1)
    (dH : DifferentiableAt ℝ H s) (dW : DifferentiableAt ℝ W s) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => b (φ (H u), Circle.exp (W u))) s := by
  have hd := ((hS.profile.smooth.differentiable (by simp) (H s)).comp s dH).mdifferentiableAt
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun u => Circle.exp (W u)) s :=
    (contMDiff_circleExp.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).comp s
      dW.mdifferentiableAt
  exact ((hS.regular _ _ (hS.profile.abs_lt hH)).mdifferentiableAt (by simp)).comp s
    (hd.prodMk he)

/-- **Curves in the coordinates of the band**: the slice figures of the band are the figures of
the curves of the cylinder, framed across the circle, squeezed into the collar. -/
theorem pushFigure_curve {H W : ℝ → ℝ} {J : Set ℝ} (col : C)
    (hJ : ∀ s ∈ J, H s ∈ Ioo (0 : ℝ) 1 ∧ DifferentiableAt ℝ H s ∧ DifferentiableAt ℝ W s) :
    pushFigure (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (j ∘ collarInsert V' φ)
        (curveFigure (𝓡∂ (2 + 1)) (fun s => bandPoint Q c (H s, W s, 0))
          (fun s => bandFrame Q c (H s) (W s)) col J) =
      pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) Φ
        (sliceFigure (fun s => b (φ (H s), Circle.exp (W s)))
          (curveVel (𝓡∂ 2) fun s => b (φ (H s), Circle.exp (W s))) col J) := by
  set f : ℝ → Y.carrier := fun s => b (φ (H s), Circle.exp (W s))
  set w' : ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun s =>
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) Φ (f s, 0)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
  have hf : ∀ s ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f s := fun s hs =>
    hS.mdifferentiableAt_curve (Ioo_subset_Icc_self (hJ s hs).1) (hJ s hs).2.1 (hJ s hs).2.2
  rw [pushFigure_sliceFigure (γ := fun s => Φ (f s, 0)) (w' := w') (fun s hs => ⟨hf s hs, rfl⟩)
    (fun s _ => hS.mdifferentiable_band _) (fun s _ => Eventually.of_forall fun _ => rfl)
    fun s _ => rfl]
  refine (pushFigure_curveFigure (φ := id) (γ' := fun s => Φ (f s, 0)) (w' := w')
    (fun s hs => hS.mdifferentiableAt_insert (hJ s hs).1 _ _) (fun s hs => ?_)
    (fun s hs => ?_) (fun s _ => ⟨1, one_pos, hasDerivAt_id s⟩) (fun s hs => ?_)
    fun s hs => ⟨1, one_pos, 0, ?_⟩).trans (by rw [image_id])
  · exact (((contMDiffAt_bandPoint Q c (p := (H s, W s, 0)) (hJ s hs).1).mdifferentiableAt
      (by simp)).comp s (f := fun u => (H u, W u, (0 : ℝ)))
      ((hJ s hs).2.1.prodMk ((hJ s hs).2.2.prodMk (differentiableAt_const _))).mdifferentiableAt)
  · exact (hS.mdifferentiable_band _).comp s ((hf s hs).prodMk mdifferentiableAt_const)
  · filter_upwards [(hJ s hs).2.1.continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds (hJ s hs).1)] with u hu
    exact hS.squeezed_apply (Ioo_subset_Icc_self hu) _ _
  · rw [one_smul, zero_smul, add_zero]
    have hh := (hJ s hs).1
    have hpath : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun r => bandPoint Q c (H s, W s, r)) 0 :=
      ((contMDiffAt_bandPoint Q c (p := (H s, W s, 0)) hh).mdifferentiableAt (by simp)).comp 0
        (f := fun r : ℝ => (H s, W s, r))
        ((differentiableAt_const (H s)).prodMk
          ((differentiableAt_const (W s)).prodMk differentiableAt_id)).mdifferentiableAt
    have hfun : (j ∘ collarInsert V' φ) ∘ (fun r => bandPoint Q c (H s, W s, r)) =
        Φ ∘ fun r : ℝ => (f s, r) :=
      funext fun r => hS.squeezed_apply (Ioo_subset_Icc_self hh) _ r
    refine (mfderiv_comp_apply (0 : ℝ) (g := j ∘ collarInsert V' φ)
      (f := fun r => bandPoint Q c (H s, W s, r)) (hS.mdifferentiableAt_insert hh _ _) hpath
      (1 : ℝ)).symm.trans ?_
    rw [hfun, mfderiv_comp (0 : ℝ) (g := Φ) (f := fun r : ℝ => (f s, r))
      (hS.mdifferentiable_band _) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)]
    refine congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) Φ (f s, 0)) ?_
    exact DFunLike.congr_fun ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) (f s)
      (0 : ℝ)).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ))).mfderiv (1 : ℝ)

/-- A square in the coordinates read in the cylinder. -/
theorem image_isSameCoupon {H W : ℝ × ℝ → ℝ} (m : Arrow C)
    (hH : ∀ q ∈ unitSquare, H q ∈ Icc (0 : ℝ) 1) :
    (fun x : (unitSquare → (BordismB.cylinder S'.surface).carrier) × Arrow C =>
        ((j ∘ collarInsert V' φ) ∘ x.1, x.2)) ''
      {x | x.2 = m ∧ IsSameCoupon (fun q : unitSquare => bandPoint Q c (H q, W q, 0)) x.1} =
    {x : (unitSquare → X) × Arrow C | x.2 = m ∧
      IsSameCoupon (fun q : unitSquare => Φ (b (φ (H q), Circle.exp (W q)), (0 : ℝ))) x.1} := by
  have he : (j ∘ collarInsert V' φ) ∘ (fun q : unitSquare => bandPoint Q c (H q, W q, 0)) =
      fun q : unitSquare => Φ (b (φ (H q), Circle.exp (W q)), (0 : ℝ)) :=
    funext fun q => hS.squeezed_apply (hH q q.2) _ _
  ext ⟨x, m'⟩
  constructor
  · rintro ⟨⟨x₀, m₀⟩, ⟨hm, hs⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hm, he ▸ IsSameCoupon.comp_left hs _⟩
  · rintro ⟨hm, ρ, hρ, hb, hmon⟩
    refine ⟨(fun q => bandPoint Q c (H (ρ q), W (ρ q), 0), m'), ⟨hm, ρ, fun q => rfl, hb, hmon⟩,
      Prod.ext (funext fun q => ?_) rfl⟩
    exact (congrFun he (ρ q)).trans (hρ q).symm

end IsSqueezedBand

end Band

section Fill

variable {S : SeamPieces Y} {F : SeamFill S} {B : SeamBands S} {φ : ℝ → ℝ} {η : ℝ}
  (hF : IsBubbleFill F B φ η) (hp : IsBandProfile B.width η φ)

/-- The height of a squeezed leg of the flip is in the band. -/
theorem squeezedHeight_mem {w : ℝ} (hp : IsBandProfile w η φ) (s : Bool) {x : ℝ} (hx : x ≤ 1) :
    φ (flipHeight s x) ∈ Icc 0 η :=
  squeezed_mem hp.deriv_pos hp.zero hp.one s hx

include hp in
/-- A squeezed leg of the flip is a regular arc, and differentiable up to its end. -/
theorem isRegularArc_squeezedFlip (l : S.Seam) (s : Bool) {a : ℝ} (ha : -1 ≤ a) (ha1 : a < 1) :
    IsRegularArc (𝓡∂ 2) (squeezedFlip (B.band l) φ s) (Icc a 1) ∧
      ∀ x ∈ Icc a 1, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (squeezedFlip (B.band l) φ s) x := by
  have hcurve : ∀ x ∈ Icc a 1, ∃ L, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (squeezedFlip (B.band l) φ s) x L ∧ L 1 ≠ 0 := fun x hx => by
    have hh := contDiffAt_flipHeight s hx.2
    have hc : ContDiffAt ℝ ∞ (fun u => (φ (flipHeight s u), flipTurn u)) x :=
      (hp.smooth.contDiffAt.comp x hh).prodMk contDiff_flipTurn.contDiffAt
    refine (exists_regular_velocity (B.regular l) hc (fun h0 => ?_) ?_).2
    · have hd : HasDerivAt (fun u => (φ (flipHeight s u), flipTurn u))
          (deriv φ (flipHeight s x) * deriv (flipHeight s) x, deriv flipTurn x) x :=
        (((hp.smooth.differentiable (by simp) _).hasDerivAt).comp x
          (hh.differentiableAt (by simp)).hasDerivAt).prodMk
          ((contDiff_flipTurn.differentiable (by simp) x).hasDerivAt)
      rw [hd.deriv] at h0
      obtain ⟨h1, h2⟩ := Prod.mk.inj h0
      rcases deriv_flip_ne_zero s hx.2 with h | h
      · exact h ((mul_eq_zero.1 h1).resolve_left (hp.deriv_pos _).ne')
      · exact h h2
    · exact hp.abs_lt (flipHeight_mem_Icc s hx.2)
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy e => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨L, hL, -⟩ := hcurve x hx
    exact hL.mdifferentiableAt.mdifferentiableWithinAt
  · obtain ⟨L, hL, hne⟩ := hcurve x hx
    rw [(hL.hasMFDerivWithinAt (s := Icc a 1)).mfderivWithin
      ((uniqueDiffOn_Icc ha1) x hx).uniqueMDiffWithinAt]
    exact hne
  · have hx' := squeezedHeight_mem hp s hx.2
    have hy' := squeezedHeight_mem hp s hy.2
    obtain ⟨e1, e2⟩ := Prod.mk.inj (B.injOn l
      ⟨⟨by linarith [hx'.1, B.width_pos], hx'.2.trans_lt hp.lt⟩, mem_univ _⟩
      ⟨⟨by linarith [hy'.1, B.width_pos], hy'.2.trans_lt hp.lt⟩, mem_univ _⟩ e)
    obtain ⟨w0, w1⟩ := flipTurn_mem_Icc (s := x) ⟨ha.trans hx.1, hx.2⟩
    obtain ⟨v0, v1⟩ := flipTurn_mem_Icc (s := y) ⟨ha.trans hy.1, hy.2⟩
    exact (flipHeight_inj hx.2 hy.2 (hp.strictMono.injective e1)
      (eq_of_circleExp_eq e2 (abs_le.2 ⟨by linarith, by linarith⟩))).2
  · obtain ⟨L, hL, -⟩ := hcurve x hx
    exact hL.mdifferentiableAt

/-- The angle at which the leg of a side leaves its bubble. -/
theorem slotAngle_mem (s : Bool) :
    seamAngle (bubbleSlot (sideSlot s) 1) ∈ Icc (-1 / 5 : ℝ) (1 / 10) := by
  cases s <;> norm_num [sideSlot, bubbleSlot, seamAngle]

namespace IsBubbleFill

include hF

/-- A segment starts on the squeezed leg of the flip. -/
theorem seg_zero (l : S.Seam) (s : Bool) :
    F.seg l s 0 = squeezedFlip (B.band l) φ s (seamAngle (bubbleSlot (sideSlot s) 1)) := by
  have hp0 : bubbleSlot (sideSlot s) 0 = legPlace s := by
    cases s <;> norm_num [sideSlot, bubbleSlot, legPlace]
  have h := slotAngle_mem s
  rw [F.seg_zero, hF.pt, bandContent, hp0, squeezedFlip,
    flipHeight_eq_seamHeight s (by linarith [h.2]), flipTurn_of_le (by linarith [h.2])]

include hp

/-- **A segment is the squeezed leg of the flip, one point at the end of the band and the leg of
the piece from there on.** -/
theorem exists_segFigure_split [T2Space Y.carrier] (l : S.Seam) (s : Bool) :
    ∃ (τ : ℝ → ℝ) (u₀ u₁ m : ℝ),
      IsSeamLeg (B.band l) B.width η s (S.legCurve l s) τ u₀ ∧
      u₁ ∈ Ico (0 : ℝ) u₀ ∧ τ u₁ = seamLimit s η ∧ m ∈ Icc (0 : ℝ) 1 ∧
      F.seg l s m = B.band l (seamLimit s η, 1) ∧
      (∀ u ∈ Ioc u₁ 1, S.legCurve l s u ∉ B.band l '' (Icc 0 η ×ˢ univ)) ∧
      F.segFigure l s =
        sliceFigure (squeezedFlip (B.band l) φ s)
            (curveVel (𝓡∂ 2) (squeezedFlip (B.band l) φ s)) A
            (Ico (seamAngle (bubbleSlot (sideSlot s) 1)) 1) ∪
          (sliceFigure (F.seg l s) (coreVel (F.seg l s)) A {m} ∪
            sliceFigure (S.legCurve l s) (coreVel (S.legCurve l s)) A (Ioc u₁ 1)) := by
  obtain ⟨τ, u₀, hleg, himg⟩ := hF.seg l s
  change IsSeamLeg (B.band l) B.width η s (S.legCurve l s) τ u₀ at hleg
  set a := seamAngle (bubbleSlot (sideSlot s) 1)
  obtain ⟨ha0, ha1⟩ := slotAngle_mem s
  have hτm : StrictMonoOn τ (Icc 0 u₀) := SeamJoin.strictMonoOn_legCoord hleg
  have hlim : seamLimit s η ∈ Icc 0 η := by cases s <;> simp [seamLimit, hp.pos.le]
  obtain ⟨u₁, hu₁, hτu₁⟩ : ∃ u₁ ∈ Ico (0 : ℝ) u₀, τ u₁ = seamLimit s η := by
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc hleg.pos.le hleg.smooth_coord.continuousOn
      (show seamLimit s η ∈ Icc (τ 0) (τ u₀) from
        ⟨by rw [hleg.coord_zero]; exact hlim.1, hlim.2.trans hleg.band_lt.le⟩)
    exact ⟨u, ⟨hu.1, hu.2.lt_of_ne fun h => ((hlim.2.trans_lt hleg.band_lt).ne
      (h ▸ e).symm)⟩, e⟩
  have hu1 : u₁ < 1 := hu₁.2.trans_le hleg.le_one
  have hset : {u ∈ Icc (0 : ℝ) 1 | seamLimit s η ≤ τ u ∨ u₀ < u} = Icc u₁ 1 := by
    ext u
    constructor
    · rintro ⟨hu, h | h⟩
      · refine ⟨le_of_not_gt fun hlt => ?_, hu.2⟩
        have := hτm ⟨hu.1, hlt.le.trans hu₁.2.le⟩ ⟨hu₁.1, hu₁.2.le⟩ hlt
        linarith
      · exact ⟨(hu₁.2.trans h).le, hu.2⟩
    · intro hu
      refine ⟨⟨hu₁.1.trans hu.1, hu.2⟩, (le_or_gt u u₀).imp_left fun h => ?_⟩
      exact hτu₁ ▸ hτm.monotoneOn ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₁.1.trans hu.1, h⟩ hu.1
  rw [hset] at himg
  have hwidth : ∀ {t : ℝ}, t ∈ Icc 0 η → ((t, (1 : Circle)) : ℝ × Circle) ∈
      Ioo (-B.width) B.width ×ˢ univ := fun h =>
    ⟨⟨by linarith [h.1, B.width_pos], h.2.trans_lt hp.lt⟩, mem_univ _⟩
  have hjoin : squeezedFlip (B.band l) φ s 1 = S.legCurve l s u₁ := by
    have h := squeezedReach_one hp.zero hp.one s (φ := φ)
    rw [hleg.line u₁ ⟨hu₁.1, hu₁.2.le⟩, hτu₁, squeezedFlip, flipTurn_of_ge (by norm_num),
      Circle.exp_zero]
    refine congrArg (B.band l) (Prod.ext ?_ rfl)
    show φ (flipHeight s 1) = seamSign s * seamLimit s η
    rw [← h, squeezedReach, ← mul_assoc, seamSign_mul_self, one_mul]
  have hout : ∀ u ∈ Icc u₁ 1, ∀ t ∈ Icc 0 η, ∀ z, S.legCurve l s u = B.band l (t, z) →
      u = u₁ ∧ t = seamLimit s η := by
    intro u hu t ht z e
    rcases le_or_gt u u₀ with h | h
    · have hge : seamLimit s η ≤ τ u :=
        hτu₁ ▸ hτm.monotoneOn ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₁.1.trans hu.1, h⟩ hu.1
      have hlt : τ u ≤ τ u₀ := hτm.monotoneOn ⟨hu₁.1.trans hu.1, h⟩ ⟨hleg.pos.le, le_rfl⟩ h
      rw [hleg.line u ⟨hu₁.1.trans hu.1, h⟩] at e
      obtain ⟨et, -⟩ := Prod.mk.inj (B.injOn l
        ⟨abs_lt.1 (SeamJoin.abs_sign_mul_lt (side := s) hp.pos hp.lt hleg.coord_lt
          (by linarith [hp.pos]) hlt), mem_univ _⟩
        (show ((t, z) : ℝ × Circle) ∈ Ioo (-B.width) B.width ×ˢ univ from
          ⟨(hwidth ht).1, mem_univ _⟩) e)
      have htau : τ u = seamLimit s η := by
        cases s <;> simp only [seamSign, seamLimit, Bool.false_eq_true, if_false, if_true] at * <;>
          linarith [ht.1, ht.2]
      refine ⟨hτm.injOn ⟨hu₁.1.trans hu.1, h⟩ ⟨hu₁.1, hu₁.2.le⟩ (htau.trans hτu₁.symm), ?_⟩
      cases s <;> simp only [seamSign, seamLimit, Bool.false_eq_true, if_false, if_true] at * <;>
        linarith
    · exact absurd ⟨(t, z), ⟨ht, mem_univ _⟩, e.symm⟩ (hleg.outside u ⟨h, hu.2⟩)
  obtain ⟨hA, hAd⟩ := isRegularArc_squeezedFlip hp l s (a := a) (by linarith) (by linarith)
  have hL : IsRegularArc (𝓡∂ 2) (S.legCurve l s) (Icc 0 1) :=
    ⟨fun u hu => (S.contMDiffOn_legCurve l s u hu).mdifferentiableWithinAt (by simp),
      fun u hu => S.legCurve_regular l s hu, S.injOn_legCurve l s⟩
  obtain ⟨hL', hLv⟩ := hL.mono hu1 hu₁.1 le_rfl
  have hseg : IsRegularArc (𝓡∂ 2) (F.seg l s) (Icc 0 1) :=
    ⟨fun u hu => (F.seg_smooth l s u hu).mdifferentiableWithinAt (by simp), F.seg_regular l s,
      fun u hu u' hu' e => (F.seg_injective l s s u hu u' hu' e).2⟩
  obtain ⟨m, hm, hfm, hA1, hA2, hL1, hL2⟩ := exists_arc_split (a := a) (b := (1 : ℝ)) (c := u₁)
    (d := (1 : ℝ)) (by linarith) hu1 hseg hA hL' himg hjoin
    (fun x hx u hu e => by
      obtain ⟨-, ht⟩ := hout u hu _ (squeezedHeight_mem hp s hx.2) _ e.symm
      by_contra hne
      obtain ⟨h0, h1⟩ := flipHeight_mem_Ioo s (hx.2.lt_of_ne hne)
      have h0' := hp.strictMono h0
      have h1' := hp.strictMono h1
      rw [hp.zero] at h0'
      rw [hp.one] at h1'
      cases s <;> simp only [seamLimit, Bool.false_eq_true, if_false, if_true] at ht <;> linarith)
    (hF.seg_zero l s) (F.seg_one l s)
  have hmark : F.seg l s m = B.band l (seamLimit s η, 1) := by
    rw [hfm, hjoin, hleg.line u₁ ⟨hu₁.1, hu₁.2.le⟩, hτu₁]
    cases s <;> simp [seamSign, seamLimit]
  refine ⟨τ, u₀, u₁, m, hleg, hu₁, hτu₁, Ioo_subset_Icc_self hm, hmark, ?_, ?_⟩
  · rintro u hu ⟨⟨t, z⟩, ⟨ht, -⟩, e⟩
    exact hu.1.ne' (hout u (Ioc_subset_Icc_self hu) t ht z e.symm).1
  rw [SeamFill.segFigure, ← Ico_union_Icc_eq_Icc hm.1.le hm.2.le,
    ← Icc_union_Ioc_eq_Icc le_rfl hm.2.le, Icc_self, sliceFigure_union, sliceFigure_union]
  have hvA : ∀ x ∈ Ico a 1, (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (squeezedFlip (B.band l) φ s)
      (Icc a 1) x (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      curveVel (𝓡∂ 2) (squeezedFlip (B.band l) φ s) x := fun x hx => by
    rw [curveVel, mfderivWithin_eq_mfderiv
      ((uniqueDiffOn_Icc (by linarith : a < 1)) x (Ico_subset_Icc_self hx)).uniqueMDiffWithinAt
      (hAd x (Ico_subset_Icc_self hx))]
  refine congrArg₂ (· ∪ ·) (sliceFigure_eq_of_forall (fun x hx => ?_) fun x hx => ?_)
    (congrArg₂ (· ∪ ·) rfl (sliceFigure_eq_of_forall (fun x hx => ?_) fun x hx => ?_))
  · obtain ⟨t, ht, e, d, hd, ev⟩ := hA1 x hx
    exact ⟨t, ht, e, d, hd, ev.trans (congrArg (d • ·) (hvA t ht))⟩
  · obtain ⟨t, ht, e, d, hd, ev⟩ := hA2 x hx
    exact ⟨t, ht, e, d, hd, ev.trans (congrArg (d • ·) (hvA x hx))⟩
  · obtain ⟨t, ht, e, d, hd, ev⟩ := hL1 x hx
    exact ⟨t, ht, e, d, hd, ev.trans (congrArg (d • ·)
      (congrArg (fun L => L (1 : ℝ)) (hLv t (Ioc_subset_Icc_self ht))))⟩
  · obtain ⟨t, ht, e, d, hd, ev⟩ := hL2 x hx
    exact ⟨t, ht, e, d, hd, ev.trans (congrArg (d • ·)
      (congrArg (fun L => L (1 : ℝ)) (hLv x (Ioc_subset_Icc_self hx))))⟩

/-- **The inner ribbons of a bubble** are the vertical curves in the band. -/
theorem bubbleFigure_eq (l : S.Seam) :
    (⋃ r, F.bubbleFigure l r) = ⋃ r : InnerRibbon (bubbleContent A) bubbleLegs,
      sliceFigure
        (fun x => B.band l (φ (seamHeight ((bubbleContent A).place r.1)), Circle.exp x))
        (curveVel (𝓡∂ 2) fun x =>
          B.band l (φ (seamHeight ((bubbleContent A).place r.1)), Circle.exp x)) A
        (Icc (seamAngle ((bubbleContent A).levels r.1).1)
          (seamAngle ((bubbleContent A).levels r.1).2)) := by
  obtain ⟨e, he⟩ := hF.core l
  rw [← e.surjective.iUnion_comp]
  refine iUnion_congr fun r => ?_
  set p := (bubbleContent A).place (e r).1
  set lo := ((bubbleContent A).levels (e r).1).1
  set hi := ((bubbleContent A).levels (e r).1).2
  have hlt : lo < hi := (bubbleContent A).levels_lt _
  set f : ℝ → Y.carrier := fun x => B.band l (φ (seamHeight p), Circle.exp x)
  set σ : ℝ → ℝ := fun x => seamAngle lo + 3 / 10 * (hi - lo) * x with hσ
  have hcore : ∀ x ∈ Icc (0 : ℝ) 1, (F.bubble l).core r x = f (σ x) := fun x hx => by
    rw [he r x hx]
    refine congrArg (fun a => B.band l (φ (seamHeight p), Circle.exp a)) ?_
    simp only [seamAngle, hσ]
    ring
  have hfd : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f x := fun x => by
    have hh : seamHeight p ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h0, h1⟩ : seamHeight p ∈ Icc (37 / 80 : ℝ) (43 / 80) :=
        seamHeight_mem (Ioo_subset_Icc_self ((bubbleContent A).place_mem (e r).1))
      exact ⟨by linarith, by linarith⟩
    exact ((B.regular l _ _ (hp.abs_lt hh)).mdifferentiableAt (by simp)).comp x
      (mdifferentiableAt_const.prodMk
        (contMDiff_circleExp.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)))
  refine (sliceFigure_reparam (g := f) (w := curveVel (𝓡∂ 2) f) (σ := σ) hcore fun x hx => ?_).trans
    (congrArg (sliceFigure f (curveVel (𝓡∂ 2) f) A) ?_)
  · refine ⟨3 / 10 * (hi - lo), by linarith, ?_⟩
    have hd : HasDerivAt σ (3 / 10 * (hi - lo)) x :=
      (((hasDerivAt_id' x).const_mul _).const_add _).congr_deriv (mul_one _)
    have h := ((hfd (σ x)).hasMFDerivAt.comp x hd.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    have h' := h.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hcore) (hcore x hx)
    rw [coreVel, h'.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one) x hx).uniqueMDiffWithinAt]
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f (σ x)
    show L (ContinuousLinearMap.toSpanSingleton ℝ (3 / 10 * (hi - lo)) 1) = _ • L 1
    rw [ContinuousLinearMap.toSpanSingleton_apply_one, ← map_smul, smul_eq_mul, mul_one]
  · rw [show σ = fun x => 3 / 10 * (hi - lo) * x + seamAngle lo from funext fun x => add_comm _ _,
      image_affine_Icc' (by linarith : (0 : ℝ) < 3 / 10 * (hi - lo))]
    congr 1 <;> simp only [seamAngle] <;> ring

end IsBubbleFill

end Fill

end FieldTheoryResults.RTDefect

end
