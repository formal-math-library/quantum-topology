/-
The curves between neighbouring holes have the sectors of the legs over their gaps.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.GapCurve
import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CurveSectors

/-!
# The sectors of the curves between the holes

The curve between two neighbouring holes lies in the plane of the axis, and so do the normal lines
at its points. Pushed to a small constant depth, it moves straight in that plane to the upright
loop over a segment of the axis that crosses all legs between the holes, and this loop slides down
to the level of the window of the legs.

## Main results

* `Canon.BHMVPlanar.hasBunchSectors_gapCurve`: the sectors of the curve between two holes.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.BHMVPlanar

open HandlebodyProfile RegularFunction
open Skein (spaceFramedPoint IsSpaceKnot)
open Skein.Closure (cn sn)
open Skein.LineKink (Space)
open StandardSurface (holeAbscissa gapSet cn_mem)
open SegmentSlide (uprightSupport uprightLoop)
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (bundleEnd)

/-- The loop of the plane of the axis with the abscissa by the cosine and a given height. -/
private def axisLoop (Y Z : ℝ → ℝ) (t : ℝ) : Space := !₂[Y (cn t), 0, Z t]

private theorem contDiff_axisLoop {Y Z : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (axisLoop Y Z) :=
  contDiff_piLp' 2 fun i => by
    fin_cases i
    exacts [hY.comp Skein.Closure.contDiff_cn, contDiff_const, hZ]

/-- An axis loop is a knot with any framing across the plane or transverse to it. -/
private theorem isSpaceKnot_axisLoop {Y Z : ℝ → ℝ} {W : ℝ → Space} (hY : ContDiff ℝ ∞ Y)
    (hY' : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < deriv Y a) (hZ : ContDiff ℝ ∞ Z) (hW : ContDiff ℝ ∞ W)
    (hper : ∀ t, Z (t + 1) = Z t ∧ W (t + 1) = W t) (hpos : ∀ t, 0 < sn t → Z (-t) < Z t)
    (hpole : ∀ t, sn t = 0 → deriv Z t ≠ 0)
    (hind : ∀ t, W t 1 ≠ 0 ∨ LinearIndependent ℝ ![deriv (axisLoop Y Z) t, W t]) :
    IsSpaceKnot (axisLoop Y Z) W := by
  have hknot := StandardSurface.isSpaceKnot_oval (X := fun _ => 0) (β := fun _ => 0) contDiff_const
    hY hZ contDiff_const (fun t => ⟨rfl, (hper t).1, rfl⟩) hY' hpos hpole fun _ => .inl rfl
  have hs := contDiff_axisLoop hY hZ
  refine ⟨hs, hW, fun t => ⟨?_, (hper t).2⟩, fun s t e => hknot.injective s t ?_, fun t =>
    (hind t).elim (fun h => ?_) id⟩
  · simp [axisLoop, Skein.Closure.cn_add_one, (hper t).1]
  · have e0 := congrArg (fun x : Space => x 0) e
    have e2 := congrArg (fun x : Space => x 2) e
    simp [axisLoop] at e0 e2
    simp [e0, e2]
  have hd : ∀ i : Fin 3,
      deriv (axisLoop Y Z) t i = deriv (fun t => axisLoop Y Z t i) t := fun i =>
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hs.differentiable (by simp) t).hasDerivAt).deriv.symm
  have h1 : deriv (axisLoop Y Z) t 1 = 0 := by rw [hd 1]; simp [axisLoop]
  by_cases hsn : sn t = 0
  · refine Skein.linearIndependent_pair_of_minor 2 1 ?_
    rw [h1, hd 2]
    simpa [axisLoop, h] using hpole t hsn
  · refine Skein.linearIndependent_pair_of_minor 0 1 ?_
    rw [h1, hd 0]
    have h0 : deriv (fun t => axisLoop Y Z t 0) t = deriv Y (cn t) * -(2 * π * sn t) := by
      simpa [axisLoop, Function.comp_def] using ((hY.differentiable (by simp) _).hasDerivAt.comp t
        (Skein.Closure.hasDerivAt_cn t)).deriv
    rw [h0]
    simp [h, hsn, (hY' _ (cn_mem t)).ne', Real.pi_ne_zero]

variable {g k : ℕ}

/-- The curve between two holes by the cosine, with its normal lines, which stay in the plane of
the axis. -/
private theorem exists_gapLine (hk : k + 1 < g) {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hγ : γ.range = gapSet g k) :
    ∃ (δ : SimpleClosedCurve (𝓡 2) (Surface g)) (Φ G₀ : ℝ → ℝ), γ.range = δ.range ∧
      ContDiff ℝ ∞ G₀ ∧ ContDiff ℝ ∞ Φ ∧
      (∀ t, 0 < Φ t ∧ Φ (t + 1) = Φ t ∧ Φ (-t) = Φ t) ∧
      (∀ t, incl (δ t) 1 = 0) ∧
      ∀ w t, StandardCollar.normalMap g (δ t, w) =
        !₂[holeAbscissa k + 3 / 2 + cn t / 2 + w * G₀ (cn t), 0, sn t * Φ t * (1 - 2 * w)] := by
  obtain ⟨Φ, hΦ, hprof⟩ := StandardSurface.exists_gapStretch (g := g) hk
  set c := holeAbscissa k with hc
  set x : ℝ → ℝ := fun a => c + 3 / 2 + a / 2 with hx
  have hxs : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.div_const 2)
  have hx' : ∀ a, deriv x a = 1 / 2 := fun a =>
    (((hasDerivAt_id a).div_const 2).const_add _).deriv
  have hΦc : ContDiff ℝ ∞ fun t => Φ (cn t) := contDiff_iff_contDiffAt.2 fun t =>
    (hΦ _ (cn_mem t)).1.comp t Skein.Closure.contDiff_cn.contDiffAt
  have hneg : ∀ t, sn (-t) = -sn t ∧ cn (-t) = cn t := fun t => by simp [sn, cn]
  -- the curve by the cosine
  have hP : IsSpaceKnot (axisLoop x fun t => sn t * Φ (cn t)) fun _ => !₂[0, 1, 0] := by
    refine isSpaceKnot_axisLoop hxs (fun a _ => by rw [hx']; norm_num)
      (Skein.Closure.contDiff_sn.mul hΦc) contDiff_const (fun t => ⟨?_, rfl⟩) (fun t ht => ?_)
      (fun t ht => ?_) fun _ => .inl (by simp)
    · simp [Skein.Closure.sn_add_one, Skein.Closure.cn_add_one]
    · rw [(hneg t).1, (hneg t).2]
      nlinarith [(hΦ _ (cn_mem t)).2]
    · rw [((Skein.Closure.hasDerivAt_sn t).fun_mul
        (hΦc.differentiable (by simp) t).hasDerivAt).deriv, ht, zero_mul, add_zero]
      refine mul_ne_zero (mul_ne_zero (by positivity) fun h => ?_) (hΦ _ (cn_mem t)).2.ne'
      have := Skein.Closure.sn_sq_add_cn_sq t
      norm_num [ht, h] at this
  have hbase : ∀ a z, profile g !₂[x a, 0, z] = profile g !₂[x a, 0, 0] := fun a z =>
    profile_congr (by simp) (by simp)
  have h0 : ∀ t, HandlebodyProfile.rounded g (axisLoop x (fun t => sn t * Φ (cn t)) t) = 0 :=
    fun t => by
    rw [HandlebodyProfile.rounded, axisLoop, hbase, hprof _ (cn_mem t)]
    simp
    linear_combination (Φ (cn t)) ^ 2 * (-Skein.Closure.sn_sq_add_cn_sq t)
  obtain ⟨δ, hδ⟩ := StandardSurface.exists_simpleClosedCurve_of_incl hP.smooth h0
    (fun t => (hP.periodic t).1) hP.injective fun t => by simpa using (hP.independent t).ne_zero 0
  have hrange : γ.range = δ.range := by
    rw [hγ]
    ext p
    constructor
    · rintro ⟨hy, hx1, hx2⟩
      set a := 2 * (incl p 0 - c - 3 / 2) with ha
      have hax : x a = incl p 0 := by simp only [hx, ha]; ring
      have ha1 : a ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hpos := (hΦ a ha1).2
      have h : HandlebodyProfile.rounded g (incl p) = 0 := toFun_incl p
      rw [HandlebodyProfile.rounded,
        profile_congr (q' := !₂[x a, 0, 0]) (by simp [hax]) (by simp [hy]),
        hprof a ha1] at h
      obtain ⟨t, hs, hct⟩ := Skein.Closure.exists_sn_cn (S := incl p 2 / Φ a) (C := a) (by
        rw [div_pow, show incl p 2 ^ 2 = (1 - a ^ 2) * Φ a ^ 2 by linarith]
        field_simp
        ring)
      refine ⟨t, isEmbedding_incl.injective ?_⟩
      rw [hδ, axisLoop, hct, hs]
      ext i
      fin_cases i <;> simp [hax, hy, hpos.ne']
    · rintro ⟨t, rfl⟩
      obtain ⟨h1, h2⟩ := cn_mem t
      show incl (δ t) 1 = 0 ∧ incl (δ t) 0 ∈ _
      rw [hδ]
      refine ⟨by simp [axisLoop], ?_, ?_⟩ <;> simp [axisLoop, hx] <;> linarith
  -- the gradient along it
  set G₀ : ℝ → ℝ := fun a => StandardCollar.gradient g !₂[x a, 0, 0] 0
  have hG₀ : ContDiff ℝ ∞ G₀ := (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff.comp
    ((StandardCollar.contDiff_gradient g).comp (contDiff_piLp' 2 fun i => by
      fin_cases i
      exacts [hxs, contDiff_const, contDiff_const]))
  have hgrad : ∀ t, StandardCollar.gradient g (axisLoop x (fun t => sn t * Φ (cn t)) t) =
      !₂[G₀ (cn t), 0, -2 * (sn t * Φ (cn t))] := fun t => by
    set q : Space := axisLoop x (fun t => sn t * Φ (cn t)) t with hq
    have e : StandardSurface.flatten q = StandardSurface.flatten !₂[x (cn t), 0, 0] := by
      simp [StandardSurface.flatten_apply, hq, axisLoop]
    ext i
    fin_cases i
    · simp [G₀, StandardCollar.gradient, StandardSurface.fderiv_rounded, e,
        StandardSurface.flatten_apply]
    · simpa using StandardSurface.gradient_one_of_axis (g := g) (q := q) (by simp [hq, axisLoop])
    · simp [StandardCollar.gradient, StandardSurface.fderiv_rounded, e,
        StandardSurface.flatten_apply]
      simp [hq, axisLoop, show (!₂[(0 : ℝ), 0, 0] : Space) = 0 by ext j; fin_cases j <;> simp]
  refine ⟨δ, fun t => Φ (cn t), G₀, hrange, hG₀, hΦc, fun t => ⟨(hΦ _ (cn_mem t)).2,
    by simp [Skein.Closure.cn_add_one], by simp [(hneg t).2]⟩,
    fun t => by rw [hδ]; simp [axisLoop], fun w t => ?_⟩
  rw [StandardCollar.normalMap, hδ, hgrad]
  ext i
  fin_cases i <;> simp [axisLoop, hx, hc]
  ring

/-- A depth in the band below which the normal lines stay above a height of the collar and drift
little along the axis. -/
private theorem exists_gapDepth (g : ℕ) (a₀ : openUnitInterval) {G₀ : ℝ → ℝ}
    (hG₀ : ContDiff ℝ ∞ G₀) :
    ∃ w : ℝ, 0 < w ∧ w < 1 / 2 ∧ (∀ p, (p, w) ∈ StandardCollar.band g) ∧
      (∀ p, HandlebodyProfile.rounded g (StandardCollar.normalMap g (p, w)) <
        StandardCollar.level g * (1 - (a₀ : ℝ))) ∧
      ∀ a ∈ Icc (-1 : ℝ) 1, 0 < 1 / 2 + w * deriv G₀ a ∧ |w * G₀ a| < 1 / 20 := by
  have hL := (StandardCollar.level_spec g).1
  set L := StandardCollar.level g
  have hW0 := (StandardCollar.width_spec g).1
  obtain ⟨d₁, hd₁, -, H₁⟩ := StandardSurface.exists_forall_pos (isCompact_univ (X := Surface g))
    (F := fun p => L * (1 - (a₀ : ℝ)) -
      HandlebodyProfile.rounded g (StandardCollar.normalMap g (p.2, p.1)))
    (continuous_const.sub ((HandlebodyProfile.contDiff_rounded g).continuous.comp
      ((StandardCollar.contMDiff_normalMap g).continuous.comp continuous_swap))).continuousOn
    fun p _ => by
      rw [StandardCollar.rounded_normalMap_zero, sub_zero]
      exact mul_pos hL (sub_pos.2 a₀.2.2)
  obtain ⟨d₂, hd₂, -, H₂⟩ := StandardSurface.exists_forall_pos
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (F := fun p => 1 / 2 + p.1 * deriv G₀ p.2)
    (continuous_const.add (continuous_fst.mul
      ((hG₀.continuous_deriv (by simp)).comp continuous_snd))).continuousOn fun a _ => by norm_num
  obtain ⟨d₃, hd₃, -, H₃⟩ := StandardSurface.exists_forall_pos
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (F := fun p => 1 / 20 - |p.1 * G₀ p.2|)
    (continuous_const.sub ((continuous_fst.mul (hG₀.continuous.comp continuous_snd)).abs)
      ).continuousOn fun a _ => by norm_num
  suffices h : ∃ w : ℝ, 0 < w ∧ |w| ≤ d₁ ∧ |w| ≤ d₂ ∧ |w| ≤ d₃ ∧
      w < 2 * StandardCollar.width g ∧ w < 1 / 2 by
    obtain ⟨w, hw0, hw1, hw2, hw3, hwW, hw4⟩ := h
    exact ⟨w, hw0, hw4, fun p => ⟨mem_univ _, by linarith, hwW⟩,
      fun p => sub_pos.1 (H₁ w hw1 p (mem_univ _)),
      fun a ha => ⟨H₂ w hw2 a ha, sub_pos.1 (H₃ w hw3 a ha)⟩⟩
  refine ⟨min (min d₁ d₂) (min d₃ (min (StandardCollar.width g) (1 / 4))), by positivity, ?_⟩
  have h := lt_min (lt_min hd₁ hd₂) (lt_min hd₃ (lt_min hW0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [abs_of_pos h]
  refine ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
  · have := (min_le_right (min d₁ d₂) _).trans
      ((min_le_right d₃ _).trans (min_le_left (StandardCollar.width g) (1 / 4)))
    linarith
  · have := (min_le_right (min d₁ d₂) _).trans
      ((min_le_right d₃ _).trans (min_le_right (StandardCollar.width g) (1 / 4)))
    linarith

/-- High in the collar the curve between two holes becomes a loop of the plane of the axis, close
to the curve and framed in that plane. -/
private theorem exists_gapPush (hk : k + 1 < g) {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hγ : γ.range = gapSet g k) (a₀ : openUnitInterval) :
    ∃ (L₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval)) (Y G : ℝ → ℝ)
      (W : ℝ → Space), γ.flatLift.IsIsotopic L₁ ∧ L₁.image ⊆ univ ×ˢ Ioi a₀ ∧
      ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ W ∧
      (∀ a ∈ Icc (-1 : ℝ) 1, 0 < deriv Y a ∧
        Y a ∈ Ioo (holeAbscissa k + 1) (holeAbscissa k + 2)) ∧
      Y (-1) < holeAbscissa k + 21 / 20 ∧ holeAbscissa k + 39 / 20 < Y 1 ∧
      (∀ t, 0 < G t ∧ G (t + 1) = G t ∧ G (-t) = G t ∧ 1 / 2 + sn t * G t ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t, W (t + 1) = W t ∧ W t 1 = 0 ∧
        LinearIndependent ℝ ![deriv (axisLoop Y fun t => 1 / 2 + sn t * G t) t, W t]) ∧
      tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ StandardCollar.collar g) '' L₁.support =
        range fun t => spaceFramedPoint (axisLoop Y (fun t => 1 / 2 + sn t * G t) t) (W t) := by
  obtain ⟨δ, Φ, G₀, hrange, hG₀, hΦs, hΦ, hyδ, hnormal₀⟩ := exists_gapLine hk hγ
  obtain ⟨w, hw0, hw4, hband, hlow, hdrift⟩ := exists_gapDepth g a₀ hG₀
  set c := holeAbscissa k with hc
  have hL := (StandardCollar.level_spec g).1
  set L := StandardCollar.level g
  set Y : ℝ → ℝ := fun a => c + 3 / 2 + a / 2 + w * G₀ a with hY
  have hYs : ContDiff ℝ ∞ Y :=
    (contDiff_const.add (contDiff_id.div_const 2)).add (contDiff_const.mul hG₀)
  have hnormal : ∀ t, StandardCollar.normalMap g (δ t, w) =
      !₂[Y (cn t), 0, sn t * Φ t * (1 - 2 * w)] := hnormal₀ w
  have hr : ∀ t, 0 < HandlebodyProfile.rounded g (StandardCollar.normalMap g (δ t, w)) ∧
      HandlebodyProfile.rounded g (StandardCollar.normalMap g (δ t, w)) < L * (1 - (a₀ : ℝ)) :=
    fun t =>
    ⟨(StandardCollar.rounded_normalMap_pos_iff g (hband _)).2 hw0,
      hlow (δ t)⟩
  set τ : ℝ → ℝ :=
    fun t => 1 - HandlebodyProfile.rounded g (StandardCollar.normalMap g (δ t, w)) / L with hτ
  have hτmem : ∀ t, τ t ∈ Ioo (0 : ℝ) 1 ∧ (a₀ : ℝ) < τ t := fun t => by
    obtain ⟨h1, h2⟩ := hr t
    have e1 : HandlebodyProfile.rounded g (StandardCollar.normalMap g (δ t, w)) / L <
        1 - (a₀ : ℝ) := by
      rw [div_lt_iff₀ hL]; linarith
    have e2 := div_pos h1 hL
    exact ⟨⟨by linarith [a₀.2.1], by linarith⟩, by linarith⟩
  have hτs : ContDiff ℝ ∞ τ := contDiff_const.sub (ContDiff.div_const
    (contMDiff_iff_contDiff.1 ((HandlebodyProfile.contDiff_rounded g).contMDiff.comp
      ((StandardCollar.contMDiff_normalMap g).comp
        (δ.contMDiff_toFun.prodMk contMDiff_const)))) L)
  let L₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval) :=
    ⟨1, fun _ t => δ.verticalBand ⟨τ t, (hτmem t).1⟩ 1 t,
      isFramedLinkBand_graphLift (fun _ : Fin 1 => δ)
        (fun i j h => absurd (Subsingleton.elim i j) h) (h := fun _ => τ) (w := fun _ _ => 1)
        (fun _ => hτs) (fun _ => contDiff_const)
        (fun _ t => by simp only [τ]; rw [δ.periodic t]) (fun _ _ => rfl)
        (fun _ t => (hτmem t).1) fun _ _ => one_pos⟩
  have hiso : γ.flatLift.IsIsotopic L₁ :=
    .trans _ _ _ (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq hrange)
      (.symm _ _ (FramedLink.isIsotopic_of_isVerticallyFramed_of_disjoint (L := L₁)
        (L' := δ.flatLift) (fun _ _ => ⟨1, one_pos, rfl⟩) (fun _ => δ) (fun _ _ => rfl)
        (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h) (Equiv.refl _)
        (h := fun _ => middleHeight) (w := fun _ => 1) (fun _ => one_pos) fun _ => rfl))
  -- the pushed loop in space
  let j : Surface g × openUnitInterval → Space := Subtype.val ∘ StandardCollar.collar g
  have hj : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ j :=
    contMDiff_subtype_val.comp (StandardCollar.contMDiff_collar g)
  have hjinj : Injective j := Subtype.val_injective.comp (StandardCollar.injective_collar g)
  have hjd : ∀ p, Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) j p) := fun p => by
    rw [mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((StandardCollar.contMDiff_collar g).mdifferentiableAt (by simp))]
    exact (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _ _).1.comp
      (StandardCollar.bijective_differential_collar g p).1
  have hprofY : ∀ t, 0 < profile g !₂[Y (cn t), 0, 0] := fun t => by
    have h := profile_pos_of_rounded_pos (hr t).1
    rw [hnormal] at h
    rwa [profile_congr (q' := !₂[Y (cn t), 0, 0]) (by simp) (by simp)] at h
  set G : ℝ → ℝ := fun t => Φ t * (1 - 2 * w) / (2 * √(profile g !₂[Y (cn t), 0, 0])) with hG
  have hGpos : ∀ t, 0 < G t := fun t => div_pos (mul_pos (hΦ t).1 (by linarith))
    (by have := hprofY t; positivity)
  have hGs : ContDiff ℝ ∞ G := by
    refine ContDiff.div (hΦs.mul contDiff_const)
      (contDiff_const.mul (ContDiff.sqrt ?_ fun t => (hprofY t).ne')) fun t => ?_
    · exact (contDiff_profile g).comp (contDiff_piLp' 2 fun i => by
        fin_cases i
        exacts [hYs.comp Skein.Closure.contDiff_cn, contDiff_const, contDiff_const])
    · have := hprofY t; positivity
  have hjeq : ∀ t, j (δ t, ⟨τ t, (hτmem t).1⟩) =
      axisLoop Y (fun t => 1 / 2 + sn t * G t) t := fun t => by
    have e : StandardCollar.levelPoint g (δ t, ⟨τ t, (hτmem t).1⟩) =
        StandardCollar.climb g (δ t, w) := Prod.ext rfl (by
      show L * (1 - τ t) = HandlebodyProfile.rounded g (StandardCollar.normalMap g (δ t, w))
      simp only [hτ]
      field_simp
      ring)
    obtain ⟨hb, he⟩ := StandardCollar.sink_spec g
      (StandardCollar.levelPoint_snd_mem g (δ t, ⟨τ t, (hτmem t).1⟩))
    have hsink := StandardCollar.injOn_climb g hb (hband (δ t)) (he.trans e)
    show squeeze g (StandardCollar.normalMap g _) = _
    rw [hsink, hnormal, squeeze,
      profile_congr (q' := !₂[Y (cn t), 0, 0]) (by simp) (by simp)]
    ext i
    fin_cases i <;> simp [axisLoop, hG]
    ring
  let M := L₁.map hj hjinj hjd
  let B : ℝ → TangentBundle (𝓡 3) Space := fun t => M.band ⟨0, Nat.one_pos⟩ t
  have hBs : ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞ B := M.isFramedLinkBand.smooth _
  let W : ℝ → Space := fun t => (B t).2
  have hWs : ContDiff ℝ ∞ W := ContMDiff.contDiff
    ((contMDiff_snd_tangentBundle_modelSpace Space (𝓡 3) (n := ∞)).comp hBs)
  have hproj : (fun t => (B t).proj) = axisLoop Y fun t => 1 / 2 + sn t * G t := funext hjeq
  have hflat : ∀ t, W t 1 = 0 := fun t => by
    set q : Surface g × openUnitInterval := (δ t, ⟨τ t, (hτmem t).1⟩)
    have hzero : ∀ s : openUnitInterval, j (δ t, s) 1 = 0 := fun s => by
      have hy := hyδ t
      have hfst : (StandardCollar.sink g (StandardCollar.levelPoint g (δ t, s))).1 = δ t :=
        congrArg Prod.fst
          (StandardCollar.sink_spec g (StandardCollar.levelPoint_snd_mem g (δ t, s))).2
      show squeeze g (StandardCollar.normalMap g _) 1 = 0
      simp [squeeze, StandardCollar.normalMap, hfst, hy,
        StandardSurface.gradient_one_of_axis hy]
    have hg : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun s : openUnitInterval => (δ t, s))
        (⟨τ t, (hτmem t).1⟩ : openUnitInterval)
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const (δ t) _).prodMk (hasMFDerivAt_id _)
    have h := ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.comp _
      ((hj.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt)).comp
        (⟨τ t, (hτmem t).1⟩ : openUnitInterval) hg
    have h' := h.congr_of_eventuallyEq (f₁ := fun _ : openUnitInterval => (0 : ℝ))
      (.of_forall fun s => (hzero s).symm)
    exact DFunLike.congr_fun (hasMFDerivAt_unique h' (hasMFDerivAt_const (0 : ℝ) _)) (1 : ℝ)
  refine ⟨L₁, Y, G, W, hiso, ?_, hYs, hGs, hWs, fun a ha => ⟨?_, ?_⟩, ?_, ?_,
    fun t => ⟨hGpos t, ?_, ?_, ?_⟩, fun t => ⟨?_, hflat t, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
    exact ⟨mem_univ _, (hτmem t).2⟩
  · have hd : HasDerivAt Y (1 / 2 + w * deriv G₀ a) a :=
      ((((hasDerivAt_id a).div_const 2).const_add (c + 3 / 2)).fun_add
        ((hG₀.differentiable (by simp) a).hasDerivAt.const_mul w)).congr_deriv (by ring)
    rw [hd.deriv]
    exact (hdrift a ha).1
  · obtain ⟨t, rfl⟩ : ∃ t, cn t = a := ⟨Real.arccos a / (2 * π), by
      rw [cn, mul_div_cancel₀ _ (by positivity), Real.cos_arccos ha.1 ha.2]⟩
    have hp := profile_pos_iff.1 (hprofY t)
    have h1 := hp (some ⟨k, k.lt_succ_self.trans hk⟩)
    have h2 := hp (some ⟨k + 1, hk⟩)
    simp [factor] at h1 h2
    obtain ⟨e1, e2⟩ := abs_le.1 (hdrift _ ha).2.le
    have hlo : c + 1 / 2 < Y (cn t) ∧ Y (cn t) < c + 5 / 2 := by
      simp only [hY]; constructor <;> linarith [ha.1, ha.2]
    simp only [hc, holeAbscissa] at hlo ⊢
    constructor
    · rcases lt_abs.1 h1 with h | h <;> linarith [hlo.1]
    · rcases lt_abs.1 h2 with h | h <;> linarith [hlo.2]
  · obtain ⟨e1, e2⟩ := abs_lt.1 (hdrift (-1) (by norm_num)).2
    simp only [hY]; linarith
  · obtain ⟨e1, e2⟩ := abs_lt.1 (hdrift 1 (by norm_num)).2
    simp only [hY]; linarith
  · simp [hG, Skein.Closure.cn_add_one, (hΦ t).2.1]
  · simp [hG, (hΦ t).2.2, show cn (-t) = cn t by simp [cn]]
  · have h := (mem_handlebody.1 (StandardCollar.collar g (δ t, ⟨τ t, (hτmem t).1⟩)).2).2
    have e : (StandardCollar.collar g (δ t, ⟨τ t, (hτmem t).1⟩) : Space) = _ := hjeq t
    rw [e] at h
    simpa [axisLoop] using h
  · exact congrArg (fun p : TangentBundle (𝓡 3) Space => (p.2 : Space))
      (M.isFramedLinkBand.periodic _ t)
  · have h := M.isFramedLinkBand.independent ⟨0, Nat.one_pos⟩ t
    rw [← hproj, ← curveVelocity_eq_deriv]
    exact h
  · rw [show tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ StandardCollar.collar g) ''
      L₁.support = M.support from (FramedLink.support_map ..).symm]
    have hM : M.support = range B := by
      ext y
      simp only [FramedLink.support, mem_iUnion, mem_range]
      exact ⟨fun ⟨i, t, e⟩ => ⟨t, by rwa [Subsingleton.elim (α := Fin 1) i ⟨0, Nat.one_pos⟩] at e⟩,
        fun ⟨t, e⟩ => ⟨_, t, e⟩⟩
    rw [hM]
    exact congrArg range (funext fun t => Bundle.TotalSpace.ext (hjeq t) (heq_of_eq rfl))

variable {R : Type*} [CommRing R] {A' : Rˣ}

/-- A family of knots of space in the handlebody off a link gives one vector beside the link. -/
private theorem exists_vector_eq_of_family (P W : ℝ × ℝ → Space) (hP : ContDiff ℝ ∞ P)
    (hW : ContDiff ℝ ∞ W)
    (hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t))
    {K : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∈ standardHandlebodyUnion [g])
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∉ (inSpace K).image)
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL : (inSpace L).support =
      (range fun t => spaceFramedPoint (P (0, t)) (W (0, t))) ∪ (inSpace K).support) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), (inSpace L').support =
        (range fun t => spaceFramedPoint (P (1, t)) (W (1, t))) ∪ (inSpace K).support ∧
      bhmvStateSpace.vector R A' L = bhmvStateSpace.vector R A' L' := by
  have hF := Skein.isSmoothFamily_spaceKnot P W hP hW hknot
  have hmem : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hsupp : ∀ s, (hF.member s).support = range fun t =>
      spaceFramedPoint (P (Real.smoothTransition s, t)) (W (Real.smoothTransition s, t)) :=
    fun s => by
      ext x
      simp [FramedLink.support, FramedLink.IsSmoothFamily.member]
  have himgF : ∀ s, (hF.member s).image = range fun t => P (Real.smoothTransition s, t) :=
    fun s => by rw [FramedLink.image, hsupp, ← range_comp]; rfl
  have : Nonempty (standardHandlebodyUnion [g]) := ⟨⟨_, hU _ (hmem 0) 0⟩⟩
  have hval := ManifoldOrientation.bijective_differential_val (I := 𝓡 3)
    (standardHandlebodyUnion [g])
  obtain ⟨Ψ, hΨ, hm⟩ := hF.exists_lift contMDiff_subtype_val Subtype.val_injective hval fun s => by
    rw [himgF]
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨_, hU _ (hmem s) t⟩, rfl⟩
  have himg : ∀ s, Subtype.val '' (hΨ.member s).image = (hF.member s).image := fun s => by
    rw [FramedLink.image, FramedLink.image, ← hm, image_image, image_image]
    rfl
  have hd : ∀ s, Disjoint (hΨ.member s).image K.image := fun s => by
    rw [← disjoint_image_iff Subtype.val_injective, himg, himgF,
      show Subtype.val '' K.image = (inSpace K).image from (FramedLink.image_map ..).symm]
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩
    exact hoff _ (hmem s) t
  have hmap : ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support = (inSpace L).support := fun L =>
    (FramedLink.support_map ..).symm
  have hunion : ∀ s, (inSpace ((hΨ.member s).union K (hd s))).support =
      (range fun t => spaceFramedPoint (P (Real.smoothTransition s, t))
        (W (Real.smoothTransition s, t))) ∪ (inSpace K).support := fun s => by
    rw [← hmap, FramedLink.support_union, image_union, hm, hsupp, hmap]
  refine ⟨_, by rw [hunion 1, Real.smoothTransition.one], congrArg Submodule.Quotient.mk
    (SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _ (FramedLink.isIsotopic_of_support_eq
      ((injective_tangentMap (I := 𝓡 3) (J := 𝓡 3) Subtype.val_injective
        fun p => (hval p).injective).image_injective ?_)) (hΨ.isIsotopic_union K hd)))⟩
  rw [hmap, hmap, hL, hunion 0, Real.smoothTransition.zero]

/-- The legs between two holes are the right bundle of the first and the left bundle of the
second. -/
private theorem petalRow_gap (a : Fin g → ℕ) (hk : k + 1 < g) (r : Fin (petalSize a)) :
    ((r : ℕ) < bundleEnd a (2 * k + 1) → petalRow a r < holeAbscissa k + 1) ∧
      (bundleEnd a (2 * k + 1) ≤ r → holeAbscissa k + 21 / 20 < petalRow a r) ∧
      ((r : ℕ) < bundleEnd a (2 * k + 1) + (a ⟨k, k.lt_succ_self.trans hk⟩ + a ⟨k + 1, hk⟩) →
        petalRow a r < holeAbscissa k + 39 / 20) ∧
      (bundleEnd a (2 * k + 1) + (a ⟨k, k.lt_succ_self.trans hk⟩ + a ⟨k + 1, hk⟩) ≤ r →
        holeAbscissa k + 2 < petalRow a r) := by
  set i₀ : Fin g := ⟨k, k.lt_succ_self.trans hk⟩
  set i₁ : Fin g := ⟨k + 1, hk⟩
  have h0 : petalCentre i₀ = holeAbscissa k := rfl
  have h1 : petalCentre i₁ = holeAbscissa k + 3 := by
    simp [petalCentre, i₁, holeAbscissa]; ring
  have hO : bundleEnd a (2 * k + 1) = ∑ m ∈ Finset.Iio i₀, 2 * a m + a i₀ :=
    (bundleEnd_petal a i₀).2.1
  have hO' : ∑ m ∈ Finset.Iio i₁, 2 * a m = ∑ m ∈ Finset.Iio i₀, 2 * a m + 2 * a i₀ := by
    rw [show Finset.Iio i₁ = insert i₀ (Finset.Iio i₀) by
      ext m
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff,
        show (i₀ : ℕ) = k from rfl, show (i₁ : ℕ) = k + 1 from rfl]
      omega, Finset.sum_insert (by simp)]
    ring
  obtain ⟨p1, p2, p3, p4⟩ := petalRow_bundles a i₀ r
  obtain ⟨q1, q2, q3, q4⟩ := petalRow_bundles a i₁ r
  simp only [mem_Ioo, h0] at p1 p2 p3 p4
  simp only [mem_Ioo, h1, hO'] at q1 q2 q3 q4
  rw [hO]
  set O := ∑ m ∈ Finset.Iio i₀, 2 * a m
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases lt_or_ge (r : ℕ) O with e | e
    · linarith [p1 e]
    · linarith [(p2 e h).2]
  · rcases lt_or_ge (r : ℕ) (O + a i₀ + a i₀) with e | e
    · linarith [(p3 h e).1]
    · linarith [p4 e]
  · rcases lt_or_ge (r : ℕ) (O + 2 * a i₀) with e | e
    · linarith [q1 e]
    · linarith [(q2 e (by omega)).2]
  · rcases lt_or_ge (r : ℕ) (O + 2 * a i₀ + a i₁ + a i₁) with e | e
    · linarith [(q3 (by omega) e).1]
    · linarith [q4 e]

variable {Φ : SkeinAlgebra (StandardCollar.orientation g) R A' →ₐ[R]
    Module.End R (bhmvStateSpace R A' [g])}
  (hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
    (Φ (SkeinAlgebra.mk _ R A' L)))
  {N Z : ℝ → ℝ} (hN : ContDiff ℝ ∞ N) (hN' : ∀ x, 0 < deriv N x) (hZ : ContDiff ℝ ∞ Z)
  (hZ' : ∀ x, 0 < deriv Z x) (hN0 : N (-1) = 0) (hN1 : N 1 = 1) (hZ0 : Z 0 = 1 / 2)
  (hZmem : ∀ x ∈ Icc (-1 : ℝ) 1, Z x ∈ Ioo (0 : ℝ) 1)
  {a : Fin g → ℕ} {y₀ : ℝ}
  {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} (hL : (inSpace L).image ⊆ legSpan a y₀)
include hΦ hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL

/-- The curve between two holes acts beside a link over the legs as the upright loop across the
axis between them. -/
private theorem exists_vector_eq_between_holes (hk : k + 1 < g) (hy₀ : y₀ < 0)
    {γ : SimpleClosedCurve (𝓡 2) (Surface g)} (hγ : γ.range = gapSet g k) :
    ∃ (X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (c : ℝ), c ≠ 0 ∧
      (inSpace X).support = uprightSupport N Z (holeAbscissa k + 102 / 100, 0)
        (holeAbscissa k + 198 / 100, 0) c ∪ (inSpace L).support ∧
      Φ (SkeinAlgebra.mk _ R A' γ.flatLift) (bhmvStateSpace.vector R A' L) =
        bhmvStateSpace.vector R A' X := by
  have hc := StandardCollar.isBoundaryCollar g
  obtain ⟨t₀, ht₀⟩ := hc.exists_disjoint L.image (FramedLink.isCompact_image _)
  let a₀ : openUnitInterval :=
    ⟨(1 + t₀ : ℝ) / 2, by linarith [t₀.2.1], by linarith [t₀.2.2]⟩
  obtain ⟨L₁, Y, G, W, hiso, hL₁a, hY, hG, hW, hYa, hYl, hYr, hGt, hWt, hsupp⟩ :=
    exists_gapPush hk hγ a₀
  have hKa : Disjoint L.image (StandardCollar.collar g '' (univ ×ˢ Ici a₀)) :=
    ht₀.mono_right (image_mono (prod_mono Subset.rfl
      (Ici_subset_Ioi.2 (show (t₀ : ℝ) < (1 + t₀ : ℝ) / 2 by linarith [t₀.2.2]))))
  have d : Disjoint (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).image L.image := by
    rw [FramedLink.image_map]
    exact (hKa.mono_right (image_mono (hL₁a.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))).symm
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A' hiso, hΦ L₁ a₀ L hL₁a hKa d]
  set p := holeAbscissa k + 102 / 100 with hp
  set q := holeAbscissa k + 198 / 100 with hq
  have hpq : 0 < q - p := by linarith
  let Yu : ℝ → ℝ → ℝ := fun u a => (1 - u) * Y a + u * (p + N a * (q - p))
  let Zu : ℝ → ℝ → ℝ := fun u t => (1 - u) * (1 / 2 + sn t * G t) + u * Z (sn t)
  let P : ℝ × ℝ → Space := fun v => axisLoop (Yu v.1) (Zu v.1) v.2
  let V : ℝ × ℝ → Space := fun v => (1 - v.1) • W v.2 + v.1 • !₂[0, 1, 0]
  have hYu : ∀ u, ContDiff ℝ ∞ (Yu u) := fun u => (contDiff_const.mul hY).add
    (contDiff_const.mul (contDiff_const.add (hN.mul contDiff_const)))
  have hZu : ∀ u, ContDiff ℝ ∞ (Zu u) := fun u =>
    (contDiff_const.mul (contDiff_const.add (Skein.Closure.contDiff_sn.mul hG))).add
      (contDiff_const.mul (hZ.comp Skein.Closure.contDiff_sn))
  have hP : ContDiff ℝ ∞ P := contDiff_piLp' 2 fun i => by
    fin_cases i
    exacts [((contDiff_const.sub contDiff_fst).mul
        (hY.comp (Skein.Closure.contDiff_cn.comp contDiff_snd))).add (contDiff_fst.mul
          (contDiff_const.add
            ((hN.comp (Skein.Closure.contDiff_cn.comp contDiff_snd)).mul contDiff_const))),
      contDiff_const,
      ((contDiff_const.sub contDiff_fst).mul (contDiff_const.add
        ((Skein.Closure.contDiff_sn.comp contDiff_snd).mul (hG.comp contDiff_snd)))).add
          (contDiff_fst.mul (hZ.comp (Skein.Closure.contDiff_sn.comp contDiff_snd)))]
  have hV : ContDiff ℝ ∞ V :=
    ((contDiff_const.sub contDiff_fst).smul (hW.comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_const)
  have hZm : StrictMono Z := strictMono_of_deriv_pos hZ'
  have hNm : StrictMono N := strictMono_of_deriv_pos hN'
  have hsn : ∀ t, sn t ∈ Icc (-1 : ℝ) 1 := fun t =>
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hYd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1, 0 < deriv (Yu u) b := fun u hu b hb => by
    rw [show deriv (Yu u) b = (1 - u) * deriv Y b + u * (deriv N b * (q - p)) from
      (((hY.differentiable (by simp) b).hasDerivAt.const_mul _).add
        ((((hN.differentiable (by simp) b).hasDerivAt.mul_const _).const_add _).const_mul _)).deriv]
    exact convex_Ioi (0 : ℝ) (hYa b hb).1 (mul_pos (hN' b) hpq) (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel _ _)
  have hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => V (u, t) := by
    intro u hu
    refine isSpaceKnot_axisLoop (hYu u) (hYd u hu) (hZu u)
      (hV.comp (contDiff_const.prodMk contDiff_id)) (fun t => ⟨?_, ?_⟩) (fun t ht => ?_)
      (fun t ht => ?_) fun t => ?_
    · simp [Zu, Skein.Closure.sn_add_one, (hGt t).2.1]
    · simp [V, (hWt t).1]
    · have e : sn (-t) = -sn t := by simp [sn]
      have h1 : 1 / 2 + sn (-t) * G (-t) < 1 / 2 + sn t * G t := by
        rw [e, (hGt t).2.2.1]; nlinarith [(hGt t).1]
      have h2 : Z (sn (-t)) < Z (sn t) := hZm (by rw [e]; linarith)
      exact sub_pos.1 (by
        have := convex_Ioi (0 : ℝ) (sub_pos.2 h1) (sub_pos.2 h2) (sub_nonneg.2 hu.2) hu.1
          (sub_add_cancel _ _)
        simp only [smul_eq_mul, mem_Ioi] at this
        simp only [Zu]
        linarith)
    · have hd : HasDerivAt (Zu u) ((1 - u) * (2 * π * cn t * G t) +
          u * (deriv Z 0 * (2 * π * cn t))) t := by
        have h1 := (((Skein.Closure.hasDerivAt_sn t).fun_mul
          (hG.differentiable (by simp) t).hasDerivAt).const_add (1 / 2 : ℝ)).const_mul (1 - u)
        have h2 := (((hZ.differentiable (by simp) _).hasDerivAt).comp t
          (Skein.Closure.hasDerivAt_sn t)).const_mul u
        refine (h1.add h2).congr_deriv ?_
        simp [ht]
      rw [hd.deriv, show (1 - u) * (2 * π * cn t * G t) + u * (deriv Z 0 * (2 * π * cn t)) =
        cn t * (2 * π * ((1 - u) * G t + u * deriv Z 0)) by ring]
      refine mul_ne_zero (fun h => ?_) (mul_pos (by positivity)
        (convex_Ioi (0 : ℝ) (hGt t).1 (hZ' 0) (sub_nonneg.2 hu.2) hu.1
          (sub_add_cancel _ _))).ne'
      have := Skein.Closure.sn_sq_add_cn_sq t
      norm_num [ht, h] at this
    · rcases eq_or_ne u 0 with rfl | hu0
      · right
        have := (hWt t).2.2
        simpa [Yu, Zu, V] using this
      · left
        simp [V, (hWt t).2.1, hu0]
  -- the legs between the holes keep clear of the ends
  have hlegs : ∀ r : Fin (petalSize a), petalRow a r ∉
      Ioc (holeAbscissa k + 1) (holeAbscissa k + 21 / 20) ∪
        Ico (holeAbscissa k + 39 / 20) (holeAbscissa k + 2) := by
    intro r hr
    obtain ⟨s1, s2, s3, s4⟩ := petalRow_gap a hk r
    simp only [mem_union, mem_Ioc, mem_Ico] at hr
    rcases lt_or_ge (r : ℕ) (bundleEnd a (2 * k + 1)) with e | e
    · rcases hr with h | h <;> linarith [s1 e, h.1]
    rcases hr with h | h
    · linarith [s2 e, h.2]
    rcases lt_or_ge (r : ℕ)
      (bundleEnd a (2 * k + 1) + (a ⟨k, k.lt_succ_self.trans hk⟩ + a ⟨k + 1, hk⟩)) with e' | e'
    · linarith [s3 e', h.1]
    · linarith [s4 e', h.2]
  have hPU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∈ standardHandlebodyUnion [g] ∧
      Yu u (cn t) ∈ Ioo (holeAbscissa k + 1) (holeAbscissa k + 2) := fun u hu t => by
    have hN01 : N (cn t) ∈ Icc (0 : ℝ) 1 :=
      ⟨hN0 ▸ hNm.monotone (cn_mem t).1, hN1 ▸ hNm.monotone (cn_mem t).2⟩
    have hx : Yu u (cn t) ∈ Ioo (holeAbscissa k + 1) (holeAbscissa k + 2) :=
      convex_Ioo _ _ (hYa _ (cn_mem t)).2
        ⟨by nlinarith [hN01.1], by nlinarith [hN01.2]⟩
        (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)
    have hz : Zu u t ∈ Ioo (0 : ℝ) 1 := convex_Ioo _ _ (hGt t).2.2.2 (hZmem _ (hsn t))
      (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)
    refine ⟨mem_union_singleton.2 ⟨mem_planarRegion.2 ⟨?_, fun i => ?_⟩,
      by simpa [P, axisLoop] using hz⟩, hx⟩
    · have h1 : (k : ℝ) + 2 ≤ g := by exact_mod_cast hk
      simp only [holeAbscissa, mem_Ioo] at hx
      simp [P, axisLoop]
      nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    · simp only [holeAbscissa, mem_Ioo] at hx
      simp [P, axisLoop]
      rcases Nat.lt_or_ge k i with h | h
      · have : (k : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        exact lt_abs.2 (.inr (by linarith))
      · have : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast h
        exact lt_abs.2 (.inl (by linarith))
  have hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∉ (inSpace L).image := by
    intro u hu t hmem
    obtain ⟨h2, -, -, -, hrow, -⟩ := legSpan_spec (hL hmem)
    simp [P, axisLoop] at h2 hrow
    obtain ⟨r, hr⟩ := hrow hy₀
    have hs : sn t = 0 := by
      by_contra hs
      rcases lt_or_gt_of_ne hs with h | h
      · have e1 : 1 / 2 + sn t * G t < 1 / 2 := by nlinarith [(hGt t).1]
        have e2 : Z (sn t) < 1 / 2 := hZ0 ▸ hZm h
        have : Zu u t < 1 / 2 := convex_Iio (1 / 2 : ℝ) e1 e2 (sub_nonneg.2 hu.2) hu.1
          (sub_add_cancel _ _)
        simp only [one_div] at h2 this
        linarith
      · have e1 : 1 / 2 < 1 / 2 + sn t * G t := by nlinarith [(hGt t).1]
        have e2 : 1 / 2 < Z (sn t) := hZ0 ▸ hZm h
        have : 1 / 2 < Zu u t := convex_Ioi (1 / 2 : ℝ) e1 e2 (sub_nonneg.2 hu.2) hu.1
          (sub_add_cancel _ _)
        simp only [one_div] at h2 this
        linarith
    have hx := (hPU u hu t).2
    refine hlegs r ?_
    rcases sq_eq_one_iff.1 (show cn t ^ 2 = 1 by
      have := Skein.Closure.sn_sq_add_cn_sq t; rw [hs] at this; linarith) with e | e
    · refine .inr ⟨?_, hr ▸ hx.2⟩
      rw [← hr, e]
      have e1 : N 1 * (q - p) = q - p := by rw [hN1, one_mul]
      exact convex_Ici (holeAbscissa k + 39 / 20) hYr.le
        (show _ ≤ p + N 1 * (q - p) by rw [e1]; linarith) (sub_nonneg.2 hu.2) hu.1
        (sub_add_cancel _ _)
    · refine .inl ⟨hr ▸ hx.1, ?_⟩
      rw [← hr, e]
      have e1 : N (-1) * (q - p) = 0 := by rw [hN0, zero_mul]
      exact convex_Iic (holeAbscissa k + 21 / 20) hYl.le
        (show p + N (-1) * (q - p) ≤ _ by rw [e1]; linarith) (sub_nonneg.2 hu.2) hu.1
        (sub_add_cancel _ _)
  obtain ⟨X, hX, hvec⟩ := exists_vector_eq_of_family (R := R) (A' := A') P V hP hV hknot
    (fun u hu t => (hPU u hu t).1) hoff
    (L := (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).union L d) (by
      have hmap : ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
          tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support = (inSpace L).support := fun L =>
        (FramedLink.support_map ..).symm
      rw [← hmap, FramedLink.support_union, image_union, hmap L]
      refine congrArg (· ∪ _) ?_
      rw [FramedLink.support_map, image_image]
      refine Eq.trans (image_congr fun v _ => ?_) (hsupp.trans ?_)
      · exact (tangentMap_comp_at v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          ((StandardCollar.contMDiff_collar g).mdifferentiableAt (by simp))).symm
      · simp [P, V, Yu, Zu, axisLoop])
  refine ⟨X, -(100 / 96), by norm_num, ?_, hvec⟩
  rw [hX]
  refine congrArg (· ∪ _) (congrArg range (funext fun t => ?_))
  refine congrArg₂ spaceFramedPoint ?_ ?_
  · ext i
    fin_cases i <;> simp [P, Yu, Zu, axisLoop, uprightLoop]
  · ext i
    fin_cases i <;> simp [V, hp, hq]
    norm_num

/-- An upright loop across the axis between two holes slides to the loop of the window round the
legs between them. -/
private theorem vector_eq_of_between_holes (hk : k + 1 < g) {y₁ u₀ u₁ : ℝ}
    (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100))) (hy₀ : -(3 / 2) < y₀) (hy₀' : y₀ < 0)
    {γ : SimpleClosedCurve (𝓡 2) (Surface g)} (hγ : γ.range = gapSet g k) (hu : u₀ < u₁)
    (hu' : u₀ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2) ∧ u₁ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2))
    (hcut : ∀ r : Fin (petalSize a),
      ((r : ℕ) < bundleEnd a (2 * k + 1) → petalRow a r < u₀) ∧
        (bundleEnd a (2 * k + 1) ≤ r → u₀ < petalRow a r) ∧
        ((r : ℕ) < bundleEnd a (2 * k + 1) + (a ⟨k, k.lt_succ_self.trans hk⟩ + a ⟨k + 1, hk⟩) →
          petalRow a r < u₁) ∧
        (bundleEnd a (2 * k + 1) + (a ⟨k, k.lt_succ_self.trans hk⟩ + a ⟨k + 1, hk⟩) ≤ r →
          u₁ < petalRow a r))
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hX : (inSpace X).support = uprightSupport N Z (u₀, y₁) (u₁, y₁) c₀ ∪ (inSpace L).support) :
    Φ (SkeinAlgebra.mk _ R A' γ.flatLift) (bhmvStateSpace.vector R A' L) =
      bhmvStateSpace.vector R A' X := by
  obtain ⟨X₁, c₁, hc₁, hX₁, h₁⟩ := exists_vector_eq_between_holes hΦ hN hN' hZ hZ' hN0 hN1 hZ0
    hZmem hL hk hy₀' hγ
  rw [h₁]
  set i₀ : Fin g := ⟨k, k.lt_succ_self.trans hk⟩
  set i₁ : Fin g := ⟨k + 1, hk⟩
  set c := holeAbscissa k with hc
  have hcg : 3 ≤ c ∧ c + 3 ≤ 3 * g := by
    have h1 : (k : ℝ) + 2 ≤ g := by exact_mod_cast hk
    have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [c, holeAbscissa]
    constructor <;> linarith
  have hcentre : ∀ j : Fin g, petalCentre j ≤ c ∨ c + 3 ≤ petalCentre j := fun j => by
    rcases lt_trichotomy j i₀ with e | e | e
    exacts [.inl (by linarith [petalCentre_add_three_le e, show petalCentre i₀ = c from rfl]),
      .inl (by rw [e]; rfl), .inr (petalCentre_add_three_le e)]
  have hne : ∀ r, petalRow a r ≠ c + 102 / 100 ∧ petalRow a r ≠ c + 198 / 100 := fun r => by
    obtain ⟨s1, s2, s3, s4⟩ := petalRow_gap a hk r
    constructor <;> intro h
    · rcases lt_or_ge (r : ℕ) (bundleEnd a (2 * k + 1)) with e | e
      · linarith [s1 e]
      · linarith [s2 e]
    · rcases lt_or_ge (r : ℕ) (bundleEnd a (2 * k + 1) + (a i₀ + a i₁)) with e | e
      · linarith [s3 e]
      · linarith [s4 e]
  have hdown : ∀ v : ℝ, (∀ r, petalRow a r ≠ v) →
      ∀ z ∈ segment ℝ ((v, 0) : ℝ × ℝ) (v, y₁), ∀ x ∈ legSpan a y₀, (x 0, x 1) ≠ z :=
    fun v hv z hz x hx e => by
      obtain ⟨e1, e2⟩ := (mem_segment_axes hz).1 rfl
      subst e
      dsimp only at e1 e2
      rw [uIcc_of_ge (by linarith [hy₁.2] : y₁ ≤ 0)] at e2
      obtain ⟨r, hr⟩ := (legSpan_spec hx).2.2.2.2.1 (by linarith [hy₁.1, e2.1])
        (by linarith [e2.2])
      exact hv r (hr.symm.trans e1)
  obtain ⟨X₂, hX₂, h₂⟩ := exists_line_slide (R := R) (A' := A') hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL
    (p := (c + 102 / 100, 0)) (p' := (c + 102 / 100, y₁)) (q := (c + 198 / 100, 0))
    (q' := (c + 198 / 100, y₁))
    (fun s hs e => by
      have := congrArg Prod.fst e
      simp [← add_mul] at this)
    (fun s hs z hz => by
      have hb : z ∈ Icc (c + 102 / 100) (c + 198 / 100) ×ˢ Icc (-2 : ℝ) 0 := by
        refine ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset ?_ ?_ hz <;>
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;>
            nlinarith [hs.1, hs.2, hy₁.1, hy₁.2]
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
      refine mem_planarRegion.2 ⟨by nlinarith, fun j => ?_⟩
      rcases hcentre j with e | e <;> simp only [petalCentre] at e <;> nlinarith [sq_nonneg z.2])
    (hdown _ fun r => (hne r).1) (hdown _ fun r => (hne r).2) hc₁ hc₁ hX₁
  rw [h₂]
  refine vector_eq_of_level hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL hy₁ hy₀ i₀.pos
    (v₀ := c + 102 / 100) (v₁ := c + 198 / 100) (by linarith) hu
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    ⟨⟨by linarith [hu'.1.1], hu'.1.2.le⟩, by linarith [hu'.2.1], hu'.2.2.le⟩
    (fun r h => ?_) (fun r h => ?_) hc₁ hc₀ hX₂ hX
  · obtain ⟨s1, s2, -, -⟩ := petalRow_gap a hk r
    obtain ⟨j1, j2, -, -⟩ := hcut r
    rcases lt_or_ge (r : ℕ) (bundleEnd a (2 * k + 1)) with e | e <;>
      rcases mem_uIcc.1 h with h' | h' <;>
      first | linarith [h'.1, s1 e, j1 e] | linarith [h'.2, s2 e, j2 e]
  · obtain ⟨-, -, s3, s4⟩ := petalRow_gap a hk r
    obtain ⟨-, -, j3, j4⟩ := hcut r
    rcases lt_or_ge (r : ℕ) (bundleEnd a (2 * k + 1) + (a i₀ + a i₁)) with e | e <;>
      rcases mem_uIcc.1 h with h' | h' <;>
      first | linarith [h'.1, s3 e, j3 e] | linarith [h'.2, s4 e, j4 e]

omit hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL hΦ

/-- The curve between two neighbouring holes has the sectors of the legs between them: the right
bundle of the first hole and the left bundle of the second. -/
theorem hasBunchSectors_gapCurve {K : Type*} [Field K] {A : Kˣ} {δ : K}
    {Φ : SkeinAlgebra (StandardCollar.orientation g) K A →ₐ[K]
      Module.End K (bhmvStateSpace K A [g])}
    (hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
      (Φ (SkeinAlgebra.mk _ K A L)))
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (a : Fin g → ℕ)
    (hk : k + 1 < g) {γ : SimpleClosedCurve (𝓡 2) (Surface g)} (hγ : γ.range = gapSet g k) :
    HasBunchSectors δ (Φ (SkeinAlgebra.mk _ K A γ.flatLift)) a (bundleEnd a (2 * k + 1))
      (a ⟨k, k.lt_succ_self.trans hk⟩ + a ⟨k + 1, hk⟩) :=
  hasBunchSectors_of_vector_eq (by omega) hδA hδ
    fun _ _ hN hN' hZ hZ' hN0 hN1 hZ0 hZm _ _ _ _ _ _ _ hL hy hy₁ hu hu' hcut hc₀ hX =>
      vector_eq_of_between_holes hΦ hN hN' hZ hZ' hN0 hN1 hZ0 hZm hL hk hy₁ (by linarith)
        (by linarith [hy₁.1, hy₁.2]) hγ hu hu' hcut hc₀ hX

end Canon.BHMVPlanar

end
