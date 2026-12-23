/-
A separated side leg at a rim in the ray frame, for the last levels of a band.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.RimPoints
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.StemLegs

/-!
# A leg over the band at a rim

The last levels of a band, shrunk by a small parameter, put the separated end of a side leg on the
band near the surface, where the reading in the ray frame is smooth in the parameter as well.  At
the parameter zero it is the reading of the screen of the weights with the time of the surface.  So
what holds strictly there holds for every small parameter: the depth, the place across beyond the
strands, the sense of the framing and, where the leg falls on the surface, its falling.

## Main definitions

* `FurtherProofs.Orbifold.LayerSeparation.bandTime`: the time over the shrunk last levels.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.eventually_legRead`: the leg near a time.
* `FurtherProofs.Orbifold.isToViewer_of_rise`: when a framing is to the viewer.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale openHexagon)
open RibbonGraphB.Diagram (viewerPart)
open BordismB (collarProfile collarProfileInv)
open Canon.HandlebodyProfile (edge edge_pos Surface)
open Canon.StandardSurface (lift plane sign)
open Canon.RegularFunction (incl)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}

/-- **A framing whose depth turns with the time is to the viewer.** -/
theorem isToViewer_of_rise {τ ν : ℝ × ℝ × ℝ}
    (h : 0 < τ.2.2 * (ν.1 * τ.2.2 - ν.2.2 * τ.1)) : IsToViewer τ ν := fun e => by
  have key : viewerPart τ ν * τ.2.2 =
      (ν.1 * τ.2.2 - ν.2.2 * τ.1) * (τ.2.1 ^ 2 + τ.2.2 ^ 2) := by
    simp only [viewerPart]
    linear_combination (-τ.1 * τ.2.1) * e
  have hne : τ.2.2 ≠ 0 := fun h0 => by simp [h0] at h
  have hsq : 0 < τ.2.1 ^ 2 + τ.2.2 ^ 2 := by positivity
  have h₁ : 0 < viewerPart τ ν * τ.2.2 ^ 2 := by
    have := mul_pos h hsq
    linear_combination this - τ.2.2 * key
  nlinarith [show 0 < τ.2.2 ^ 2 by positivity]

namespace LayerSeparation

variable {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ}
  {P : LayerPosition A N Ks ε η r₀} (S : LayerSeparation P d w₁ w₂ σ)

/-- The time of a separated leg over the last levels of a band shrunk by `e`. -/
def bandTime (cl₀ : ℝ → ℝ) (a b : Fin (doubleCollar hδ hK).card × Fin 4) (e t : ℝ) : ℝ :=
  1 / 2 + (bandPoint g
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface
        (P.map ((doubleCollar hδ hK).sew a b (axisPoint t)))).2,
      bandEnd cl₀ e (BordismB.cylinderDiffeomorph (atomSurface g).surface
        (S.move (P.map ((doubleCollar hδ hK).sew a b (axisPoint t))))).1)).2.2 / (2 * √edge)

/-- The height of a separated leg on the axis of the sewn chart. -/
theorem legHeight_eq_axis {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (h : (doubleCollar hδ hK).mate a = some b) {t : ℝ} (ht : t ∈ Icc (19 / 20 : ℝ) 1) :
    S.legHeight a t = (BordismB.cylinderDiffeomorph (atomSurface g).surface
      (S.move (P.map ((doubleCollar hδ hK).sew a b (axisPoint t))))).1 := by
  rw [legHeight, P.legPlace_eq_sew h (by linarith [ht.1]) (by linarith [ht.2])]
  rfl

/-- **A side leg at a rim near a time, for small parameters of the last levels**: from the weights
of its feet, the sense of its velocity and framing on the surface, and its falling. -/
theorem eventually_legRead {R : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
      ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w)))
    {h₁ : ℝ} (hh₁ : h₁ ∈ Ioo (1 / 2 : ℝ) 1) {μ₀ : ℝ} {cl₀ : ℝ → ℝ}
    (hc₀ : IsBandLevel g μ₀ cl₀) {x : RegionIndex g} {c right : Bool}
    {b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hx : regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none)
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b)
    (hbelow : ∀ t ∈ Icc (19 / 20 : ℝ) 1,
      S.legHeight (layerTetrahedron hδ hK x c, sideLeg x right) t ∈ Ico h₁ 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (19 / 20 : ℝ) 1) {Q : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hQ : ContinuousAt Q (axisPoint t₀))
    (hroom : weightScreen x right (Q (axisPoint t₀)) ∈ sideRoom x right) :
    let a := (layerTetrahedron hδ hK x c, sideLeg x right)
    let foot : ℝ × ℝ × ℝ → Surface g := fun w =>
      (BordismB.cylinderDiffeomorph (atomSurface g).surface
      (P.map ((doubleCollar hδ hK).sew a b w))).2
    let screen := fun w => screenRead x (weightScreen x right (Q w))
    (∀ᶠ w in 𝓝 (axisPoint t₀),
      plane (g := g) (foot w) = screenDisc g N x (weightScreen x right (Q w))) →
    (∀ τ ν : ℝ × ℝ × ℝ, HasDerivAt (fun r => screen (axisPoint r)) (τ.1, τ.2.1) t₀ →
      HasDerivAt (fun r => incl (foot (axisPoint r)) 2) (2 * √edge * τ.2.2) t₀ →
      HasDerivAt (fun u => screen (u, 0, 17 / 20 * (t₀ - 1))) (ν.1, ν.2.1) 0 →
      HasDerivAt (fun u => incl (foot (u, 0, 17 / 20 * (t₀ - 1))) 2) (2 * √edge * ν.2.2) 0 →
      (0 < outward (right == x.isLeft) * τ.2.1 ∧
          0 < outward (right == x.isLeft) * (ν.1 * τ.2.1 - ν.2.1 * τ.1)) ∨
        0 < τ.2.2 * (ν.1 * τ.2.2 - ν.2.2 * τ.1)) →
    ((∃ h, outward c * h < 0 ∧ HasDerivAt (fun r => incl (foot (axisPoint r)) 2) h t₀) ∨
      ∀ᶠ p in 𝓝 ((0 : ℝ), t₀), 0 < p.1 → p.2 ∈ Icc (19 / 20 : ℝ) 1 →
        outward c * deriv (S.bandTime cl₀ a b p.1) p.2 < 0) →
    ∀ᶠ p in 𝓝 ((0 : ℝ), t₀), 0 < p.1 → p.2 ∈ Icc (19 / 20 : ℝ) 1 →
      ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl),
        (∀ h ∈ Icc h₁ 1, cl h = cl₀ (1 - collarProfile (p.1 * collarProfileInv (1 - h)))) →
        outward c * (deriv (S.legView (R 1) hc a) p.2).2.2 < 0 ∧
          layerSide (layerOf x) * (1 / 2 - (S.legView (R 1) hc a p.2).1) ∈
            Icc (1 / 32 : ℝ) (1 / 10) ∧
          (∀ s : RegionStrand g, |rayPlace s - 1 / 2| + straightScale (g + 2) / 10 <
            outward (right == x.isLeft) * ((S.legView (R 1) hc a p.2).2.1 - 1 / 2)) ∧
          HasExcess (R 1) g N (S.legView (R 1) hc a p.2) (· = cl (S.legHeight a p.2)) ∧
          IsToViewer (deriv (S.legView (R 1) hc a) p.2) (S.sewFraming (R 1) hc a b p.2) := by
  obtain rfl := exists_rimMate hx hab
  intro a foot screen hplane hcrit hfall
  obtain ⟨-, -, -, hlr, -⟩ := sideCorners_spec (regionAbove x) right
  rw [← hlr] at hx
  let e' := BordismB.cylinderDiffeomorph (atomSurface g).surface
  let z := fun w => P.map ((doubleCollar hδ hK).sew a
    (layerTetrahedron hδ hK x (!c), sideLeg x right) w)
  let Hh := fun w => ((e' (S.move (z w))).1 : ℝ)
  have hz : ∀ t ∈ Icc (19 / 20 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ z (axisPoint t) := fun t ht =>
    P.contMDiffAt_map_sew_side hab (s := 17 / 20 * (t - 1))
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfootC : ∀ t ∈ Icc (19 / 20 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ foot (axisPoint t) := fun t ht =>
    (contMDiffAt_snd.comp _ e'.contMDiff.contMDiffAt).comp _ (hz t ht)
  have hHC : ∀ t ∈ Icc (19 / 20 : ℝ) 1, ContDiffAt ℝ ∞ Hh (axisPoint t) := fun t ht =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiff_subtypeVal_Icc.contMDiffAt.comp _
      (contMDiffAt_fst.comp _ (e'.contMDiff.comp S.move.contMDiff).contMDiffAt)).comp _ (hz t ht))
  set w₀ := axisPoint t₀
  have hheight : ∀ t ∈ Icc (19 / 20 : ℝ) 1, Hh (axisPoint t) ∈ Ico h₁ 1 := fun t ht => by
    have h := hbelow t ht
    rw [S.legHeight_eq_axis hab ht] at h
    exact h
  have hH₀ : 1 / 2 < Hh w₀ ∧ Hh w₀ < 1 :=
    ⟨hh₁.1.trans_le (hheight t₀ ht₀).1, (hheight t₀ ht₀).2⟩
  -- the reading over the shrunk levels
  obtain ⟨G, hG, hleft, -, hgood⟩ := exists_bandRead (N := N) hx hroom
    (a := foot w₀) hplane.self_of_nhds
  set Ψ := fun q : (ℝ × ℝ × ℝ) × ℝ => bandRead x G (foot q.1, q.2)
  set K := fun q : ℝ × ℝ × ℝ × ℝ => bandEnd cl₀ q.1 (Hh q.2)
  set F := fun q : ℝ × ℝ × ℝ × ℝ => Ψ (q.2, K q) with hFdef
  obtain ⟨hbe, hbe0⟩ := contDiffAt_bandEnd hc₀ hH₀.1
  have hK0 : K (0, w₀) = 0 := hbe0
  have hΨ : ContDiffAt ℝ ∞ Ψ (w₀, 0) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := bandRead x G)
      (f := fun q : (ℝ × ℝ × ℝ) × ℝ => (foot q.1, q.2)) _ hG ?_)
    exact (((hfootC t₀ ht₀).comp (w₀, (0 : ℝ)) (f := fun q : (ℝ × ℝ × ℝ) × ℝ => q.1)
      contDiffAt_fst.contMDiffAt)).prodMk contDiffAt_snd.contMDiffAt
  have hKs : ContDiffAt ℝ ∞ K (0, w₀) :=
    hbe.comp ((0 : ℝ), w₀) (f := fun q : ℝ × ℝ × ℝ × ℝ => (q.1, Hh q.2))
      (contDiffAt_fst.prodMk ((hHC t₀ ht₀).comp (f := fun q : ℝ × ℝ × ℝ × ℝ => q.2)
        ((0 : ℝ), w₀) contDiffAt_snd))
  have hF : ContDiffAt ℝ ∞ F (0, w₀) :=
    ContDiffAt.comp ((0 : ℝ), w₀) (g := Ψ) (f := fun q : ℝ × ℝ × ℝ × ℝ => (q.2, K q))
      (by rw [hK0]; exact hΨ) (contDiffAt_snd.prodMk hKs)
  -- at the parameter zero
  have hzero : ∀ᶠ w in 𝓝 w₀, F (0, w) = ((screen w).1, (screen w).2,
      1 / 2 + incl (foot w) 2 / (2 * √edge)) := by
    have hwsc : ContinuousAt (fun w => weightScreen x right (Q w)) w₀ := by
      have : Continuous (weightScreen x right) := by unfold weightScreen; fun_prop
      exact this.continuousAt.comp hQ
    filter_upwards [hplane, hwsc.eventually hleft,
      (hHC t₀ ht₀).continuousAt.eventually (eventually_gt_nhds hH₀.1)] with w hw hG' hH
    have e1 : ((bandPoint g (foot w, 0)).1, (bandPoint g (foot w, 0)).2.1) =
        screenDisc g N x (weightScreen x right (Q w)) := by
      rw [← hw, bandPoint_zero]
      simp [Knot.coords3, plane]
    simp only [hFdef, Ψ, K, (contDiffAt_bandEnd hc₀ hH).2, bandRead, e1, hG']
    rw [bandPoint_zero]
    simp [Knot.coords3, screen]
  set q₀ : ℝ × ℝ × ℝ × ℝ := (0, w₀)
  set aq := fun p : ℝ × ℝ => ((p.1, axisPoint p.2) : ℝ × ℝ × ℝ × ℝ) with haq
  have haxis : Continuous axisPoint := by unfold axisPoint; fun_prop
  have haqc : Tendsto aq (𝓝 ((0 : ℝ), t₀)) (𝓝 q₀) :=
    (continuous_fst.prodMk (haxis.comp continuous_snd)).tendsto' _ _ rfl
  set τ := fun p : ℝ × ℝ => fderiv ℝ F (aq p) (0, 0, 0, 17 / 20)
  set ν := fun p : ℝ × ℝ => fderiv ℝ F (aq p) (0, 1, 0, 0)
  have hdF : ∀ v, ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ F (aq p) v) ((0 : ℝ), t₀) := fun v =>
    ((hF.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).tendsto.comp
      haqc
  have hdF0 : HasFDerivAt (fun w => F (0, w))
      ((fderiv ℝ F q₀).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))) w₀ :=
    (hF.differentiableAt (by simp)).hasFDerivAt.comp w₀ (hasFDerivAt_prodMk_right _ _)
  -- the velocity and the framing on the surface
  have hcomp : ∀ {ι : ℝ → ℝ × ℝ × ℝ} {r : ℝ} {v : ℝ × ℝ × ℝ}, HasDerivAt ι v r → ι r = w₀ →
      HasDerivAt (fun u => screen (ι u)) ((fderiv ℝ F q₀ (0, v)).1, (fderiv ℝ F q₀ (0, v)).2.1) r ∧
        HasDerivAt (fun u => incl (foot (ι u)) 2)
          (2 * √edge * (fderiv ℝ F q₀ (0, v)).2.2) r := by
    intro ι r v hι hr
    have hV : HasDerivAt (fun u => ((screen (ι u)).1, (screen (ι u)).2,
        1 / 2 + incl (foot (ι u)) 2 / (2 * √edge))) (fderiv ℝ F q₀ (0, v)) r := by
      refine ((hdF0.comp_hasDerivAt_of_eq r hι hr.symm).congr_of_eventuallyEq ?_)
      exact (hι.continuousAt.eventually (hr.symm ▸ hzero)).mono fun u hu => hu.symm
    constructor
    · exact ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r hV).prodMk
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt r hV)
    · refine (((GaussLinking.hasDerivAt_c3 hV).sub_const (1 / 2)).const_mul (2 * √edge)
        ).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      have : 0 < √edge := Real.sqrt_pos.2 edge_pos
      field_simp
      ring
  have hτ₀ := hcomp (hasDerivAt_axisPoint t₀) rfl
  have hν₀ := hcomp (ι := fun u => (u, 0, 17 / 20 * (t₀ - 1))) (r := 0) (v := (1, 0, 0))
    ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))) rfl
  -- what holds on the surface holds near it
  have hτv : ∀ᶠ p in 𝓝 ((0 : ℝ), t₀), IsToViewer (τ p) (ν p) := by
    rcases hcrit (τ (0, t₀)) (ν (0, t₀)) hτ₀.1 hτ₀.2 hν₀.1 hν₀.2 with ⟨k₁, k₂⟩ | k
    · filter_upwards [(continuousAt_const.mul (hdF _).snd.fst).eventually (eventually_gt_nhds k₁),
        (continuousAt_const.mul (((hdF _).fst.mul (hdF _).snd.fst).sub
          ((hdF _).snd.fst.mul (hdF _).fst))).eventually (eventually_gt_nhds k₂)] with p h₁ h₂
      exact isToViewer_of_turn h₁ h₂
    · filter_upwards [((hdF _).snd.snd.mul (((hdF _).fst.mul (hdF _).snd.snd).sub
        ((hdF _).snd.snd.mul (hdF _).fst))).eventually (eventually_gt_nhds k)] with p hp
      exact isToViewer_of_rise hp
  have hslope : ∀ᶠ p in 𝓝 ((0 : ℝ), t₀),
      HasDerivAt (fun r => (F (p.1, axisPoint r)).2.2) (τ p).2.2 p.2 := by
    filter_upwards [haqc.eventually ((hF.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
      (by simp))] with p hp
    exact GaussLinking.hasDerivAt_c3
      ((hp.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_axisPoint p.2)) rfl)
  have hfalls : ∀ᶠ p in 𝓝 ((0 : ℝ), t₀), 0 < p.1 → p.2 ∈ Icc (19 / 20 : ℝ) 1 →
      outward c * (τ p).2.2 < 0 := by
    rcases hfall with ⟨h, hh, hd⟩ | hfall
    · have hneg : outward c * (τ (0, t₀)).2.2 < 0 := by
        rw [hd.unique hτ₀.2] at hh
        by_contra hn
        have := mul_nonneg (show 0 ≤ 2 * √edge by positivity) (not_lt.1 hn)
        change outward c * (2 * √edge * (τ (0, t₀)).2.2) < 0 at hh
        linarith
      exact ((continuousAt_const.mul (hdF _).snd.snd).eventually (eventually_lt_nhds hneg)).mono
        fun p hp _ _ => hp
    · filter_upwards [hfall, hslope] with p hp hs he ht
      rw [← hs.deriv]
      exact hp he ht
  have hvalue : ContinuousAt (fun p => F (aq p)) ((0 : ℝ), t₀) := hF.continuousAt.tendsto.comp haqc
  have hv₀ : F (aq (0, t₀)) = ((screen w₀).1, (screen w₀).2,
      1 / 2 + incl (foot w₀) 2 / (2 * √edge)) := hzero.self_of_nhds
  have hdepth : ∀ᶠ p in 𝓝 ((0 : ℝ), t₀),
      layerSide (layerOf x) * (1 / 2 - (F (aq p)).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) :=
    ((continuousAt_const.mul (continuousAt_const.sub hvalue.fst)).eventually
      (isOpen_Ioo.mem_nhds (by
        simp only [Pi.mul_apply, Pi.sub_apply]
        rw [hv₀]
        exact screenRead_depth hroom))).mono fun p hp => Ioo_subset_Icc_self hp
  have hacross : ∀ᶠ p in 𝓝 ((0 : ℝ), t₀), ∀ s : RegionStrand g,
      |rayPlace s - 1 / 2| + straightScale (g + 2) / 10 <
        outward (right == x.isLeft) * ((F (aq p)).2.1 - 1 / 2) :=
    eventually_all.2 fun s => (continuousAt_const.mul (hvalue.snd.fst.sub continuousAt_const)
      ).eventually (eventually_gt_nhds (by
        simp only [Pi.mul_apply, Pi.sub_apply]
        rw [hv₀]
        exact screenRead_across hx hroom s))
  have hnearY : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ => ((foot q.2, K q) : Surface g × ℝ)) (𝓝 q₀)
      (𝓝 (foot w₀, 0)) := by
    have h := ((hfootC t₀ ht₀).continuousAt.comp (f := fun q : ℝ × ℝ × ℝ × ℝ => q.2) (x := q₀)
      continuousAt_snd).prodMk hKs.continuousAt
    simp only [ContinuousAt, comp_apply] at h
    rwa [hK0] at h
  filter_upwards [haqc.eventually (hnearY.eventually hgood.eventually_nhds),
    haqc.eventually ((hF.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)),
    haqc.eventually ((continuousAt_snd.prodMk hKs.continuousAt).eventually
      ((hK0.symm ▸ hΨ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp) :
        ContDiffAt ℝ 1 Ψ (q₀.2, K q₀)).eventually (by simp))),
    haqc.eventually ((continuousAt_fst.prodMk ((hHC t₀ ht₀).continuousAt.comp
      (f := fun q : ℝ × ℝ × ℝ × ℝ => q.2) (x := q₀) continuousAt_snd)).eventually
        ((hbe.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))),
    hτv, hfalls, hdepth, hacross]
    with p hy hFd hΨd hbd hview hfallp hdep hac he ht μ cl hc hagree
  set e := p.1
  set w := axisPoint p.2
  obtain ⟨hlo, hhi⟩ := hheight p.2 ht
  have hkval : cl (Hh w) = K (e, w) := hagree _ ⟨hlo, hhi.le⟩
  have hmem : Hh w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hh₁.1], hhi.le⟩
  have hcd : DifferentiableAt ℝ cl (Hh w) := (hc.contDiffAt _ hmem).differentiableAt (by simp)
  have hbd' : DifferentiableAt ℝ (bandEnd cl₀ e) (Hh w) :=
    (hbd.differentiableAt one_ne_zero).comp (Hh w)
      ((differentiableAt_const e).prodMk differentiableAt_id)
  have hder : deriv cl (Hh w) = deriv (bandEnd cl₀ e) (Hh w) :=
    (uniqueDiffOn_Icc hh₁.2 _ ⟨hlo, hhi.le⟩).eq_deriv _ hcd.hasDerivAt.hasDerivWithinAt
      (hbd'.hasDerivAt.hasDerivWithinAt.congr (fun h hh => hagree h hh) hkval)
  have hHd := ((hHC p.2 ht).differentiableAt (by simp)).hasFDerivAt
  set L := (fderiv ℝ Ψ (w, K (e, w))).comp
    ((ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).prod (deriv cl (Hh w) • fderiv ℝ Hh w))
  have hΨd' := (hΨd.differentiableAt one_ne_zero).hasFDerivAt
  have hM₁ : HasFDerivAt (fun w' => Ψ (w', cl (Hh w'))) L w :=
    HasFDerivAt.comp (g := Ψ) (f := fun w' => (w', cl (Hh w'))) w
      (show HasFDerivAt Ψ _ (w, cl (Hh w)) by rw [hkval]; exact hΨd')
      ((hasFDerivAt_id w).prodMk (hcd.hasDerivAt.comp_hasFDerivAt w hHd))
  have hbe' : HasDerivAt (bandEnd cl₀ e) (deriv cl (Hh w)) (Hh w) := hder ▸ hbd'.hasDerivAt
  have hM₂ : HasFDerivAt (fun w' => F (e, w')) L w :=
    HasFDerivAt.comp (g := Ψ) (f := fun w' => (w', bandEnd cl₀ e (Hh w'))) w hΨd'
      ((hasFDerivAt_id w).prodMk (hbe'.comp_hasFDerivAt w hHd))
  have hL : L = (fderiv ℝ F (e, w)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)) :=
    hM₂.unique ((hFd.differentiableAt one_ne_zero).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right _ _))
  -- the frame near the place
  set M := fun w' => frameRead N (R 1) hc (S.move (z w'))
  have hkc : ContinuousAt (fun w' => ((foot w', cl (Hh w')) : Surface g × ℝ)) w :=
    (hfootC p.2 ht).continuousAt.prodMk
      (ContinuousAt.comp (g := cl) hcd.continuousAt (hHC p.2 ht).continuousAt)
  have hgood' : ∀ᶠ w' in 𝓝 w, M w' = Ψ (w', cl (Hh w')) ∧
      HasExcess (R 1) g N (M w') (· = cl (Hh w')) := by
    have hkc' : Tendsto (fun w' => ((foot w', cl (Hh w')) : Surface g × ℝ)) (𝓝 w)
        (𝓝 (foot w, K (e, w))) := by rw [← hkval]; exact hkc
    filter_upwards [hkc'.eventually hy, (hHC p.2 ht).continuousAt.eventually
      (eventually_lt_nhds hhi)] with w' hw' hlt
    exact hw' hK hR hc (S.move (z w')) (S.move_foot _) rfl hlt
  have hMd : HasFDerivAt M L w := hM₁.congr_of_eventuallyEq (hgood'.mono fun w' h => h.1)
  have hview' : S.legView (R 1) hc a =ᶠ[𝓝 p.2] M ∘ axisPoint := by
    filter_upwards [Ioo_mem_nhds (show (4 / 5 : ℝ) < p.2 by linarith [ht.1])
      (show p.2 < 6 / 5 by linarith [ht.2])] with r hr
    exact congrArg (fun y => frameRead N (R 1) hc (S.move y))
      (P.legPlace_eq_sew hab hr.1.le hr.2.le)
  have hτ : deriv (S.legView (R 1) hc a) p.2 = τ p := by
    rw [((hMd.comp_hasDerivAt_of_eq p.2 (hasDerivAt_axisPoint p.2) rfl).congr_of_eventuallyEq
      hview').deriv, hL]
    rfl
  have hν : S.sewFraming (R 1) hc a (layerTetrahedron hδ hK x (!c), sideLeg x right) p.2 = ν p := by
    show fderiv ℝ M w (1, 0, 0) = _
    rw [hMd.fderiv, hL]
    rfl
  have hval : S.legView (R 1) hc a p.2 = F (aq p) := by
    rw [hview'.self_of_nhds, comp_apply, hgood'.self_of_nhds.1, hkval]
  refine ⟨by rw [hτ]; exact hfallp he ht, by rw [hval]; exact hdep, by rw [hval]; exact hac, ?_,
    by rw [hτ, hν]; exact hview⟩
  rw [hview'.self_of_nhds, S.legHeight_eq_axis hab ht]
  exact hgood'.self_of_nhds.2

end LayerSeparation

end FurtherProofs.Orbifold

end
