/-
The marked points at the ends of bands along the axes of balls.
-/
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble
import Canon.Lemmas.DefectTQFT.FRS.RoundCap
import Canon.Lemmas.FurtherTheory.FRSGluing.TwicePieces

/-!
# Bands along the axes of balls

If a surface consists of spheres, and its filling of round balls in which all bands run along the
axes, then the marked points of the surface are at the poles of the spheres, and the directions and
framings of the bands are those of the marked points.

## Main definitions

* `FurtherNotions.SurfaceGluing.IsAxisReading sphere colour σ ρ B Ψ`: in the coordinates `Ψ` the bands
  of the filling `B` run along the axes.

## Main results

* `FurtherNotions.SurfaceGluing.IsAxisReading.mark`: the marked points.
* `FurtherNotions.SurfaceGluing.IsAxisReading.vec_eq`: their framings.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Filter BordismB Manifold
open DefectTQFT.FRS DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open DefectTQFT.RoundSheets (spacePoint ofSpace_spacePoint sqLength_spacePoint toE3_spacePoint
  contMDiff_spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {H : DecoratedSurface C} {ι : Type} {sphere : ι → S2 → H.surface.carrier}
  {B : DecoratedCobordism DecoratedSurface.empty H}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {colour : ι → Bool → C} {σ ρ : ℝ}

/-- In the coordinates `Ψ` the bands of the filling `B` run along the `z`-axes of balls, outwards if
`σ = 1` and inwards if `σ = -1`, and `ρ` times their framing is on the side of positive `y`. -/
structure IsAxisReading (sphere : ι → S2 → H.surface.carrier) (colour : ι → Bool → C) (σ ρ : ℝ)
    (B : DecoratedCobordism DecoratedSurface.empty H)
    (Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)) : Prop where
  isOpen : ∀ i, IsOpen {x | (Ψ x).1 = i}
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x => (Ψ x).2)
  preserves : B.toBordismB.orientation.Preserves
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (fun x => (Ψ x).2)
  outEnd : ∀ i u, Ψ (B.toBordismB.outEnd (sphere i u)) = (i, spacePoint u)
  figure_fst : ∀ z ∈ B.graph.figure.1, ∃ (i : ι) (b : Bool), ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ),
    ∃ d > (0 : ℝ), ∃ c : ℝ, Ψ z.1 = (i, (0, 0, side b * r)) ∧ z.2.2.2 = colour i b ∧
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.1 =
        ((0 : ℝ), (0 : ℝ), σ * (a * side b)) ∧
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.2.1 = ((0 : ℝ), ρ * d, c)

/-- Along the outgoing collar the images of a tangent vector of the end are continuous. -/
theorem continuousAt_mfderiv_outCollar {f : B.toBordismB.carrier → ℝ × ℝ × ℝ}
    (hf : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f) (y : H.surface.carrier)
    (v : TangentSpace (𝓡 2) y) (t₀ : EuclideanHalfSpace 1) :
    ContinuousAt (fun t => (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => f (B.toBordismB.outCollar (t, y))) y v : ℝ × ℝ × ℝ)) t₀ := by
  let F : EuclideanHalfSpace 1 → H.surface.carrier → ℝ × ℝ × ℝ :=
    fun t y => f (B.toBordismB.outCollar (t, y))
  have hF : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Function.uncurry F) (t₀, y) :=
    (hf.comp B.toBordismB.isLocalDiffeomorph_outCollar.contMDiff).contMDiffAt
  have h := (ContMDiffAt.mfderiv (m := 0) F (fun _ => y) hF contMDiffAt_const
      (by simp)).continuousAt.clm_apply (continuousAt_const (y := (v : EuclideanSpace ℝ (Fin 2))))
  refine h.congr (Eventually.of_forall fun t => ?_)
  refine (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ => A v)
    (inTangentCoordinates_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (fun _ => y) (fun t => F t y)
      (fun t => mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (F t) y) (x₀ := t₀) (x := t) (mem_chart_source _ _)
      (mem_univ _))).trans ?_
  refine (congrArg (fun A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => A _)
    (tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (F t y) (F t₀ y)
      (F t y))).trans ?_
  exact congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (F t) y)
    ((tangentBundleCore (𝓡 2) H.surface.carrier).coordChange_self _ _ (mem_chart_source _ _) _)

/-- Near a marked point its collar line is on the axis of a ball.  There `σ` is the sign of the
marked point, as the core of the band and the collar line have the same direction, and the framing
is on the side of `ρ`. -/
theorem IsAxisReading.exists_collarLine (h : IsAxisReading sphere colour σ ρ B Ψ)
    {m : MarkedPoint C H.surface} (hm : m ∈ H.marks) :
    ∃ ε > (0 : ℝ), ∀ v ∈ Ioo (-ε) 0, ∃ i b, ∃ r ∈ Ico (1 / 4 : ℝ) 1,
      Ψ (collarLine B.toBordismB.outCollar true (v, m.pt)) = (i, (0, 0, side b * r)) ∧
        m.colour = colour i b ∧ ∃ a > (0 : ℝ), ∃ d > (0 : ℝ), ∃ c,
          HasDerivAt (fun t => (Ψ (collarLine B.toBordismB.outCollar true (t, m.pt))).2.2.2)
            (outward m.positive * (σ * (a * side b))) v ∧
          (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (Ψ (B.toBordismB.outCollar
            (halfLineMk (-outward true * v), y))).2) m.pt m.vec : ℝ × ℝ × ℝ) = (0, ρ * d, c) := by
  obtain ⟨ε, hε, -, hst, -⟩ := B.graph.exists_isStraightBelow_outCollar
  refine ⟨ε, hε, fun v hv => ?_⟩
  let q : ℝ → B.toBordismB.carrier := fun v => collarLine B.toBordismB.outCollar true (v, m.pt)
  have hv' : 0 < -outward true * v := by
    simp only [outward, if_true]
    linarith [hv.2]
  have hz := (hst.ge (mem_ribbonsOver_iff.2 ⟨m, hm, v, ⟨hv', by
    simp only [outward, if_true]
    linarith [hv.1]⟩, 1, one_pos, 1, one_pos, 0, rfl⟩)).1
  obtain ⟨i, b, r, hr, a, ha, d, hd, c, hp, hc, hτ, hn⟩ := h.figure_fst _ hz
  have hΨd := h.contMDiff.mdifferentiable (by simp) (q v)
  have hcol := mdifferentiableAt_collarLine (top := true)
    B.toBordismB.isLocalDiffeomorph_outCollar hv' m.pt
  refine ⟨i, b, r, hr, hp, hc, a, ha, d, hd, c, ?_, ?_⟩
  · have hqd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) q v :=
      MDifferentiableAt.comp v (f := fun t => (t, m.pt))
        (g := collarLine B.toBordismB.outCollar true) hcol
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    let L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ × ℝ × ℝ :=
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) (q v)
    let w : EuclideanSpace ℝ (Fin (2 + 1)) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) q v 1
    have hg : HasDerivAt (fun t => (Ψ (q t)).2) (L w) v := by
      have h1 := (MDifferentiableAt.comp v (g := fun x => (Ψ x).2) hΨd hqd)
      refine (mdifferentiableAt_iff_differentiableAt.1 h1).hasDerivAt.congr_deriv ?_
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply v (g := fun x => (Ψ x).2) hΨd hqd 1
    have hL : L w = outward m.positive • ((0 : ℝ), (0 : ℝ), σ * (a * side b)) := by
      have h1 : (1 * outward m.positive) • L w = ((0 : ℝ), (0 : ℝ), σ * (a * side b)) :=
        (map_smul L _ w).symm.trans hτ
      rw [← h1, smul_smul]
      rcases m.positive <;> simp [outward]
    have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt v hg
    rw [hL] at h2
    exact h2
  · have hyd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => collarLine B.toBordismB.outCollar true (v, y)) m.pt :=
      MDifferentiableAt.comp m.pt (f := fun y => (v, y))
        (g := collarLine B.toBordismB.outCollar true) hcol
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    refine (mfderiv_comp_apply m.pt (g := fun x => (Ψ x).2) hΨd hyd m.vec).trans
      (Eq.trans ?_ hn)
    simp

/-- **The marked points** are at the poles of the spheres, with the colours of the bands there, and
positive if the bands run outwards. -/
theorem IsAxisReading.mark (h : IsAxisReading sphere colour σ ρ B Ψ) (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ y, ∃ i u, sphere i u = y) {m : MarkedPoint C H.surface} (hm : m ∈ H.marks) :
    outward m.positive = σ ∧ ∃ i b, m.pt = sphere i (ofSpace (pole b)) ∧ m.colour = colour i b := by
  obtain ⟨ε, hε, key⟩ := h.exists_collarLine hm
  obtain ⟨i₀, u, hu⟩ := hs m.pt
  let q : ℝ → B.toBordismB.carrier := fun v => collarLine B.toBordismB.outCollar true (v, m.pt)
  have hq : Continuous q := B.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((continuous_halfLineMk.comp (continuous_const.mul continuous_id)).prodMk continuous_const)
  have hΨc : Continuous fun v => (Ψ (q v)).2 := h.contMDiff.continuous.comp hq
  have h0 : Ψ (q 0) = (i₀, spacePoint u) := by
    rw [← h.outEnd, hu]
    simp only [q, collarLine, mul_zero]
    rfl
  -- the limit point is a pole
  have hax : (spacePoint u).1 = 0 ∧ (spacePoint u).2.1 = 0 := by
    have h1 : ∀ᶠ v in 𝓝[<] (0 : ℝ), (Ψ (q v)).2.1 = 0 ∧ (Ψ (q v)).2.2.1 = 0 := by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hε)] with v hv
      obtain ⟨i, b, r, -, hp, -⟩ := key v hv
      rw [hp]
      exact ⟨rfl, rfl⟩
    have h2 := (hΨc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    rw [h0] at h2
    exact ⟨tendsto_nhds_unique ((continuous_fst.tendsto _).comp h2)
        (tendsto_const_nhds.congr' (h1.mono fun v hv => hv.1.symm)),
      tendsto_nhds_unique ((continuous_snd.fst.tendsto _).comp h2)
        (tendsto_const_nhds.congr' (h1.mono fun v hv => hv.2.symm))⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b, spacePoint u = pole b := by
    have h1 := sqLength_spacePoint u
    rw [sqLength, hax.1, hax.2] at h1
    have h2 : (spacePoint u).2.2 * (spacePoint u).2.2 = 1 := by linarith
    rcases mul_self_eq_one_iff.1 h2 with h | h
    · exact ⟨true, Prod.ext hax.1 (Prod.ext hax.2 h)⟩
    · exact ⟨false, Prod.ext hax.1 (Prod.ext hax.2 h)⟩
  have hs0 : side b₀ * side b₀ = 1 := by cases b₀ <;> norm_num [side]
  have hz0 : side b₀ * (Ψ (q 0)).2.2.2 = 1 := by
    rw [h0, hb₀]
    exact hs0
  have hzc : Continuous fun v => side b₀ * (Ψ (q v)).2.2.2 :=
    continuous_const.mul hΨc.snd.snd
  obtain ⟨l, hl, hI⟩ : ∃ l < 0, Ioo l 0 ⊆ {v | v ∈ Ioo (-ε) 0 ∧ (Ψ (q v)).1 = i₀ ∧
      0 < side b₀ * (Ψ (q v)).2.2.2} := by
    refine (mem_nhdsLT_iff_exists_Ioo_subset).1 ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hε),
      nhdsWithin_le_nhds (((h.isOpen i₀).preimage hq).mem_nhds (congrArg Prod.fst h0)),
      nhdsWithin_le_nhds ((isOpen_lt continuous_const hzc).mem_nhds (hz0.ge.trans_lt' one_pos))]
      with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hb : ∀ v ∈ Ioo l 0, m.colour = colour i₀ b₀ ∧ side b₀ * (Ψ (q v)).2.2.2 < 1 ∧
      ∃ a > (0 : ℝ), HasDerivAt (fun t => side b₀ * (Ψ (q t)).2.2.2)
        (outward m.positive * σ * a) v := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := hI hv
    obtain ⟨i, b, r, hr, hp, hc, a, ha, -, -, -, hd, -⟩ := key v h1
    rw [hp] at h2 h3
    obtain rfl : i = i₀ := h2
    obtain rfl : b = b₀ := by
      have h4 : 0 ≤ r := hr.1.trans' (by norm_num)
      revert h3
      cases b <;> cases b₀ <;> simp [side, h4]
    refine ⟨hc, ?_, a, ha, (hd.const_mul (side b)).congr_deriv ?_⟩
    · rw [hp]
      linear_combination hr.2 + r * hs0
    · linear_combination outward m.positive * σ * a * hs0
  refine ⟨?_, i₀, b₀, by rw [← hb₀, ofSpace_spacePoint, hu],
    (hb (l / 2) ⟨by linarith, by linarith⟩).1⟩
  by_contra hm0
  have hm1 : outward m.positive * σ = -1 := by
    rcases hσ with rfl | rfl <;> revert hm0 <;> cases m.positive <;> norm_num [outward]
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc (l / 2) 0) hzc.continuousOn fun v hv => by
    rw [interior_Icc] at hv
    obtain ⟨-, -, a, ha, hd⟩ := hb v ⟨by linarith [hv.1], hv.2⟩
    rw [hd.deriv, hm1]
    linarith
  have h1 := hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    (by linarith : l / 2 < 0)
  exact (hz0.symm.trans_lt h1).not_gt (hb (l / 2) ⟨by linarith, by linarith⟩).2.1

/-- **The framings of the marked points** are `ρ` times the direction of `y`, up to positive
factors. -/
theorem IsAxisReading.vec_eq (h : IsAxisReading sphere colour σ ρ B Ψ) (hρ : ρ * ρ = 1)
    (hsm : ∀ i, MDifferentiable (𝓡 2) (𝓡 2) (sphere i)) (hs : ∀ y, ∃ i u, sphere i u = y)
    {m : MarkedPoint C H.surface} (hm : m ∈ H.marks) {i : ι} {b : Bool}
    (hp : m.pt = sphere i (ofSpace (pole b))) :
    ∃ d > (0 : ℝ), (m.vec : EuclideanSpace ℝ (Fin 2)) = (ρ * d) •
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (sphere i ∘ ofSpace) (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨ε, hε, key⟩ := h.exists_collarLine hm
  have hq0 : sqLength (pole b) = 1 := by cases b <;> simp [pole, sqLength]
  let w : EuclideanHalfSpace 1 → ℝ × ℝ × ℝ := fun t => mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (fun y => (Ψ (B.toBordismB.outCollar (t, y))).2) m.pt m.vec
  let G : H.surface.carrier → ℝ × ℝ × ℝ := fun y => (Ψ (B.toBordismB.outEnd y)).2
  have hG : MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) G :=
    (h.contMDiff.comp B.toBordismB.contMDiff_outEnd).mdifferentiable (by simp)
  have hGs : ∀ i u, G (sphere i u) = spacePoint u := fun i u => congrArg Prod.snd (h.outEnd i u)
  have hlim : Tendsto (fun v => w (halfLineMk (-outward true * v))) (𝓝[<] 0)
      (𝓝 (w (halfLineMk 0))) := by
    have h1 := (continuousAt_mfderiv_outCollar h.contMDiff m.pt m.vec (halfLineMk 0)).tendsto
    have h2 : Tendsto (fun v => halfLineMk (-outward true * v)) (𝓝[<] 0) (𝓝 (halfLineMk 0)) := by
      have h3 : Continuous fun v : ℝ => halfLineMk (-outward true * v) :=
        continuous_halfLineMk.comp (continuous_const.mul continuous_id)
      simpa using (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    exact h1.comp h2
  have hev : ∀ᶠ v in 𝓝[<] (0 : ℝ), w (halfLineMk (-outward true * v)) ∈
      {p : ℝ × ℝ × ℝ | p.1 = 0 ∧ 0 ≤ ρ * p.2.1} := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hε)] with v hv
    obtain ⟨-, -, -, -, -, -, -, -, d, hd, c, -, hw⟩ := key v hv
    refine (congrArg (· ∈ {p : ℝ × ℝ × ℝ | p.1 = 0 ∧ 0 ≤ ρ * p.2.1}) hw).mpr ?_
    exact ⟨rfl, by rw [← mul_assoc, hρ, one_mul]; exact hd.le⟩
  have hcl : IsClosed {p : ℝ × ℝ × ℝ | p.1 = 0 ∧ 0 ≤ ρ * p.2.1} :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul continuous_snd.fst))
  obtain ⟨hw1, hw2⟩ := hcl.mem_of_tendsto hlim hev
  have hpole : G m.pt = pole b := by
    rw [hp, hGs]
    exact toE3_injective ((toE3_spacePoint _).trans (val_ofSpace_of_sqLength hq0))
  have hw3 : (w (halfLineMk 0)).2.2 = 0 := by
    have h1 : (sqLength ∘ G) = fun _ => 1 := funext fun y => by
      obtain ⟨i, u, rfl⟩ := hs y
      exact (congrArg sqLength (hGs i u)).trans (sqLength_spacePoint u)
    have e1 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (G m.pt) := hasFDerivAt_fst
    have e2 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (G m.pt) := hasFDerivAt_snd.fst
    have e3 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (G m.pt) := hasFDerivAt_snd.snd
    have h2 : HasFDerivAt sqLength _ (G m.pt) := ((e1.pow 2).add (e2.pow 2)).add (e3.pow 2)
    have h3 := mfderiv_comp_apply m.pt h2.differentiableAt.mdifferentiableAt (hG m.pt) m.vec
    rw [h1, mfderiv_const, mfderiv_eq_fderiv] at h3
    replace h3 : (0 : ℝ) = fderiv ℝ sqLength (G m.pt) (w (halfLineMk 0)) := h3
    rw [h2.fderiv, hpole] at h3
    cases b <;> simpa [pole] using h3
  have hin : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) G m.pt) := by
    obtain ⟨L, hL, -⟩ := h.preserves (B.toBordismB.outEnd m.pt)
    intro v v' hv
    refine B.toBordismB.injective_mfderiv_outEnd m.pt (L.injective ?_)
    have h1 := mfderiv_comp_apply m.pt (h.contMDiff.mdifferentiable (by simp) _)
      (B.toBordismB.contMDiff_outEnd.mdifferentiable (by simp) m.pt)
    exact (hL _).trans ((h1 v).symm.trans (hv.trans ((h1 v').trans (hL _).symm)))
  have hod : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (pole b) :=
    (contMDiffAt_ofSpace (hq0.symm ▸ one_pos)).mdifferentiableAt (by simp)
  have hy : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) G (sphere i (ofSpace (pole b)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (sphere i ∘ ofSpace) (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ))) :
        ℝ × ℝ × ℝ) = (0, 1, 0) := by
    refine (mfderiv_comp_apply (pole b) (hG _) ((hsm i _).comp _ hod) _).symm.trans ?_
    rw [show G ∘ sphere i ∘ ofSpace = spacePoint ∘ ofSpace from funext fun p => hGs i _]
    refine (mfderiv_comp_apply (pole b) (contMDiff_spacePoint.mdifferentiable (by simp) _) hod
      _).trans ?_
    exact DefectTQFT.FlatDisc.spaceRate_ofSpace hq0 (by simp [pole])
  have hd : (w (halfLineMk 0)).2.1 ≠ 0 := fun h0 => m.vec_ne_zero (hin (by
    rw [map_zero]
    exact Prod.ext hw1 (Prod.ext h0 hw3)))
  refine ⟨ρ * (w (halfLineMk 0)).2.1, lt_of_le_of_ne hw2 (Ne.symm (mul_ne_zero ?_ hd)), ?_⟩
  · rintro rfl
    simp at hρ
  · rw [← mul_assoc, hρ, one_mul]
    refine hin (Eq.trans (b := ((0 : ℝ), (w (halfLineMk 0)).2.1, (0 : ℝ)))
      (Prod.ext hw1 (Prod.ext rfl hw3)) ?_)
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) G m.pt
    have hA : A = mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) G (sphere i (ofSpace (pole b))) := by
      rw [← hp]
    refine Eq.trans ?_ (map_smul A _ _).symm
    rw [hA]
    have hc : ∀ c : ℝ, ((0 : ℝ), c, (0 : ℝ)) = c • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by simp
    exact (hc _).trans (congrArg ((w (halfLineMk 0)).2.1 • ·) hy).symm

end FurtherNotions.SurfaceGluing

end
