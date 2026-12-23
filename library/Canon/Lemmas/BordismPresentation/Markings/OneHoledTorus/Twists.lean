/-
Left-handed twists about the curve and the seam of the one-holed torus.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Chart
import Canon.Surface.HomeoDehnTwist
import Canon.Lemmas.Surface.TorusShear
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.AnnulusTwist
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Topology.TorusLoop

/-!
# The twists about the curve and the seam

Bands of the torus around `u = -1` and `w = i` lie in the interior of the one-holed torus and
carry left-handed twists, which become shears of the torus.  So their product
`t_c ∘ t_b ∘ t_c` acts on the classes of loops in the torus by the quarter turn.

## Main definitions

* `BordismPresentation.OneHoledTorus.seamLoop`: the circle `w = i` as a loop.
* `BordismPresentation.OneHoledTorus.torusClass`: the class in the torus of a loop.

## Main results

* `BordismPresentation.OneHoledTorus.exists_leftTwists`: the twists, with their action.
-/

open scoped Manifold ContDiff
open Set Function Surface

noncomputable section

namespace BordismPresentation.OneHoledTorus

theorem contMDiff_ofTorus_band {e : Circle × Icc (0 : ℝ) 1 → Circle × Circle}
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e)
    (hl : ∀ p, 0 ≤ level (coords (e p))) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (ofTorus ∘ e) := fun p =>
  contMDiffAt_of_toTorus
    ((hsm p).congr_of_eventuallyEq (.of_forall fun q => toTorus_ofTorus (hl q)))

theorem preserves_ofTorus_band {e : Circle × Icc (0 : ℝ) 1 → Circle × Circle}
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves torusOrientation e)
    (hl : ∀ p, 0 ≤ level (coords (e p))) :
    (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves orientation (ofTorus ∘ e) :=
  fun p => preservesAt_of_toTorus ((contMDiff_ofTorus_band hsm hl).mdifferentiableAt (by simp))
    ((hor p).congr_of_eventuallyEq (.of_forall fun q => (toTorus_ofTorus (hl q)).symm))

/-- A band of the torus inside the surface, and the map of the torus which is the twist of the
band by minus one turn, give a left-handed twist of the surface. -/
theorem exists_leftTwist {e : Circle × Icc (0 : ℝ) 1 → Circle × Circle}
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e) (hinj : Injective e)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves torusOrientation e)
    (hl : ∀ p, 0 ≤ level (coords (e p))) {c : Set Body}
    (hc : (ofTorus ∘ e) '' {p | (p.2 : ℝ) = 1 / 2} = c) {F : Circle × Circle → Circle × Circle}
    (hF : ∀ p, F (e p) = e (AnnulusTwist.twist (-1) p)) (hF' : ∀ x, x ∉ range e → F x = x) :
    ∃ t : homeoGroup orientation (∅ : Set Body),
      IsLeftDehnTwist orientation c (HomeoMod.mk t) ∧
        ∀ x, toTorus ((t : Body ≃ₜ Body) x) = F (toTorus x) := by
  set b := ofTorus ∘ e with hb
  have hbe : ∀ p, toTorus (b p) = e p := fun p => toTorus_ofTorus (hl p)
  have hbsm := contMDiff_ofTorus_band hsm hl
  have hbor := preserves_ofTorus_band hsm hor hl
  have hbinj : Injective b := fun p q h => hinj (by rw [← hbe p, ← hbe q, h])
  have hemb : Topology.IsEmbedding b := (hbsm.continuous.isClosedEmbedding hbinj).isEmbedding
  obtain ⟨f, hfe, hfo⟩ := AnnulusExtension.exists_twist orientation hbinj hbsm
    (fun p => AnnulusExtension.bijective_mfderiv_of_preserves hbor p) (disjoint_empty (range b))
  let i := Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := orientation) (∅ : Set Body))
  have hd : IsDehnTwist orientation ∅ c (QuotientGroup.mk f) :=
    ⟨b, f, hemb, hbsm, hbor, disjoint_empty _, hc, hfe, hfo, rfl⟩
  have hp : IsPositiveDehnTwist orientation ∅ c (QuotientGroup.mk f⁻¹) := by
    change IsDehnTwist orientation ∅ c (QuotientGroup.mk f⁻¹)⁻¹
    rwa [QuotientGroup.mk_inv, inv_inv]
  refine ⟨(i f)⁻¹, ⟨1, (i f)⁻¹, f⁻¹, c, rfl, hp, image_id c, by rw [one_mul, inv_one, mul_one]⟩,
    fun x => ?_⟩
  show toTorus ((f : Body ≃ₜ Body).symm x) = F (toTorus x)
  by_cases hx : x ∈ range b
  · obtain ⟨p, rfl⟩ := hx
    have h : (f : Body ≃ₜ Body).symm (b p) = b (AnnulusTwist.twist (-1) p) := by
      rw [Homeomorph.symm_apply_eq, hfe, ← Homeomorph.mul_apply, ← AnnulusTwist.twist_add,
        add_neg_cancel, AnnulusTwist.twist_zero, Homeomorph.one_apply]
    rw [h, hbe, hbe, hF]
  · rw [(f : Body ≃ₜ Body).symm_apply_eq.2 (hfo x hx).symm, hF']
    rintro ⟨p, hp⟩
    exact hx ⟨p, injective_toTorus ((hbe p).trans hp)⟩

/-- The band around `u = -1`. -/
def verticalBand (p : Circle × Icc (0 : ℝ) 1) : Circle × Circle :=
  Torus.linMap 0 (-1) 1 0 (TorusShear.band (-Real.pi) p)

theorem verticalBand_eq (p : Circle × Icc (0 : ℝ) 1) :
    verticalBand p = (Circle.exp (Real.pi + 1 / 2 - p.2), p.1) := by
  simp only [verticalBand, Torus.linMap, TorusShear.band, zpow_zero, zpow_one, one_mul, mul_one,
    zpow_neg, ← Circle.exp_neg]
  refine Prod.ext (congrArg Circle.exp ?_) rfl
  ring

theorem level_verticalBand (p : Circle × Icc (0 : ℝ) 1) :
    0 ≤ level (coords (verticalBand p)) := by
  rw [verticalBand_eq]
  obtain ⟨h0, h1⟩ := p.2.2
  have hcos : 0 ≤ Real.cos (1 / 2 - p.2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])
  have hr : (Circle.exp (Real.pi + 1 / 2 - p.2) : ℂ).re = -Real.cos (1 / 2 - p.2) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_sub_assoc, add_comm, Real.cos_add_pi]
  show 0 ≤ 39 - 13 * (Circle.exp _ : ℂ).re - 38 * (p.1 : ℂ).re
  rw [hr]
  linarith [(abs_le.1 (abs_circle_re_le p.1)).2]

theorem level_horizontalBand (p : Circle × Icc (0 : ℝ) 1) :
    0 ≤ level (coords (TorusShear.band (Real.pi / 2) p)) := by
  obtain ⟨h0, h1⟩ := p.2.2
  have hsin : Real.sin (1 / 2 - p.2) ≤ 1 / 2 := by
    rcases le_or_gt 0 (1 / 2 - (p.2 : ℝ)) with h | h
    · exact (Real.sin_le h).trans (by linarith)
    · exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le h.le
        (by linarith [Real.pi_gt_three])).trans (by norm_num)
  have hr : (Circle.exp (Real.pi / 2 + p.2 - 1 / 2) : ℂ).re = Real.sin (1 / 2 - p.2) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      show Real.pi / 2 + (p.2 : ℝ) - 1 / 2 = Real.pi / 2 - (1 / 2 - p.2) by ring,
      Real.cos_pi_div_two_sub]
  show 0 ≤ 39 - 13 * (p.1 : ℂ).re - 38 * (Circle.exp _ : ℂ).re
  rw [hr]
  linarith [(abs_le.1 (abs_circle_re_le p.1)).2]

/-- The loop `w = i`. -/
def seamLoop (z : Circle) : Body :=
  ofTorus (z, Circle.exp (Real.pi / 2))

theorem coe_exp_pi_div_two : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
  rw [Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem toTorus_seamLoop (z : Circle) : toTorus (seamLoop z) = (z, Circle.exp (Real.pi / 2)) :=
  toTorus_ofTorus (by
    show 0 ≤ 39 - 13 * (z : ℂ).re - 38 * (Circle.exp _ : ℂ).re
    rw [coe_exp_pi_div_two, Complex.I_re]
    linarith [(abs_le.1 (abs_circle_re_le z)).2])

theorem isEmbedding_seamLoop : Topology.IsEmbedding seamLoop := by
  refine (Topology.IsEmbedding.of_comp_iff isEmbedding_toTorus).1 ?_
  rw [show toTorus ∘ seamLoop = _ from funext toTorus_seamLoop]
  exact isEmbedding_prodMkLeft _

theorem range_seamLoop : range seamLoop = seam := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    show ((toTorus (seamLoop z)).2 : ℂ) = _
    rw [toTorus_seamLoop, coe_exp_pi_div_two]
  · intro hx
    exact ⟨(toTorus x).1, injective_toTorus ((toTorus_seamLoop _).trans
      (Prod.ext rfl (Subtype.ext (coe_exp_pi_div_two.trans hx.symm))))⟩

theorem image_verticalBand_core :
    (ofTorus ∘ verticalBand) '' {p | (p.2 : ℝ) = 1 / 2} = curve := by
  have key : ∀ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) = 1 / 2 →
      (ofTorus ∘ verticalBand) p = curveLoop p.1 := fun p hp => by
    rw [comp_apply, verticalBand_eq, hp, add_sub_cancel_right, curveLoop]
    congr 2
    exact Subtype.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I]; rfl)
  rw [← range_curveLoop]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, (key p hp).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨(w, ⟨1 / 2, by norm_num, by norm_num⟩), rfl,
      key (w, ⟨1 / 2, by norm_num, by norm_num⟩) rfl⟩

theorem image_horizontalBand_core :
    (ofTorus ∘ TorusShear.band (Real.pi / 2)) '' {p | (p.2 : ℝ) = 1 / 2} = seam := by
  rw [image_comp, TorusShear.band_image_core, ← range_seamLoop, ← range_comp]
  rfl

/-- The inclusion in the torus as a continuous map. -/
def inclusion : C(Body, Circle × Circle) :=
  ⟨toTorus, isEmbedding_toTorus.continuous⟩

/-- The class in the torus of a loop in the surface. -/
def torusClass (γ : C(Circle, Body)) : Fin 2 → ℤ :=
  Torus.loopClass (inclusion.comp γ)

theorem torusClass_seamLoop :
    torusClass ⟨seamLoop, isEmbedding_seamLoop.continuous⟩ = ![1, 0] := by
  have h1 : ContinuousMap.fst.comp (inclusion.comp ⟨seamLoop, isEmbedding_seamLoop.continuous⟩) =
      ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => congrArg Prod.fst (toTorus_seamLoop z)
  have h2 : ContinuousMap.snd.comp (inclusion.comp ⟨seamLoop, isEmbedding_seamLoop.continuous⟩) =
      ContinuousMap.const Circle (Circle.exp (Real.pi / 2)) :=
    ContinuousMap.ext fun z => congrArg Prod.snd (toTorus_seamLoop z)
  unfold torusClass Torus.loopClass
  rw [h1, h2, Circle.degree_id, Circle.degree_const]

theorem torusClass_curveLoop :
    torusClass ⟨curveLoop, isEmbedding_curveLoop.continuous⟩ = ![0, 1] := by
  have h1 : ContinuousMap.fst.comp (inclusion.comp ⟨curveLoop, isEmbedding_curveLoop.continuous⟩) =
      ContinuousMap.const Circle negOne :=
    ContinuousMap.ext fun w => congrArg Prod.fst (toTorus_curveLoop w)
  have h2 : ContinuousMap.snd.comp (inclusion.comp ⟨curveLoop, isEmbedding_curveLoop.continuous⟩) =
      ContinuousMap.id Circle :=
    ContinuousMap.ext fun w => congrArg Prod.snd (toTorus_curveLoop w)
  unfold torusClass Torus.loopClass
  rw [h1, h2, Circle.degree_id, Circle.degree_const]

/-- The twist of a band around a horizontal circle is homotopic to the linear shear. -/
theorem homotopic_shearFamily (n : ℤ) (a : ℝ) :
    ((TorusShear.shearFamily n a 0 : C(Circle × Circle, Circle × Circle))).Homotopic
      (Torus.monomialMap !![1, n; 0, 1]) := by
  have hc : Continuous fun q : unitInterval × (Circle × Circle) =>
      TorusShear.shearFamily n a (q.1 : ℝ) q.2 := by
    simp only [TorusShear.shearFamily_apply]
    have hc : Continuous (TorusShear.circleFamily n a) :=
      (TorusShear.contMDiff_circleFamily n a).continuous
    have hp : Continuous fun q : unitInterval × (Circle × Circle) => ((q.1 : ℝ), q.2.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
    exact ((continuous_fst.comp continuous_snd).mul (hc.comp hp)).prodMk
      (continuous_snd.comp continuous_snd)
  have h1 : ∀ p, TorusShear.shearFamily n a 1 p = Torus.monomialMap !![1, n; 0, 1] p := fun p => by
    rw [TorusShear.shearFamily_one, TorusShear.slDiffeo_shearMatrix_apply,
      Torus.monomialMap_apply]
    simp
  exact ⟨⟨⟨_, hc⟩, fun p => by simp, fun p => by simpa using h1 p⟩⟩

/-- There are left-handed twists about the curve and the seam such that `t_c t_b t_c` acts on the
classes in the torus as the quarter turn. -/
theorem exists_leftTwists :
    ∃ tc tb : homeoGroup orientation (∅ : Set Body),
      IsLeftDehnTwist orientation curve (HomeoMod.mk tc) ∧
      IsLeftDehnTwist orientation seam (HomeoMod.mk tb) ∧
      ∀ γ : C(Circle, Body),
        torusClass ((((tc * tb * tc : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
          C(Body, Body)).comp γ) = ![-torusClass γ 1, torusClass γ 0] := by
  let L : C(Circle × Circle, Circle × Circle) := Torus.monomialMap !![0, -1; 1, 0]
  let L' : C(Circle × Circle, Circle × Circle) := Torus.monomialMap !![0, 1; -1, 0]
  have hL : ∀ x, Torus.linMap 0 (-1) 1 0 x = L x := fun x => rfl
  have hLL : ∀ x, L (L' x) = x := fun x => by
    simp [L, L', Torus.monomialMap_apply]
  have hL'L : ∀ x, L' (L x) = x := fun x => by
    simp [L, L', Torus.monomialMap_apply]
  let G : C(Circle × Circle, Circle × Circle) :=
    TorusShear.shearFamily (-1) (-Real.pi) 0
  let Fc : C(Circle × Circle, Circle × Circle) := L.comp (G.comp L')
  let Fb : C(Circle × Circle, Circle × Circle) :=
    TorusShear.shearFamily (-1) (Real.pi / 2) 0
  obtain ⟨tc, htc, hc⟩ := exists_leftTwist (e := verticalBand) (F := Fc) (c := curve)
    ((Torus.contMDiff_linMap 0 (-1) 1 0).comp (TorusShear.contMDiff_band _))
    (fun p q h => TorusShear.injective_band _ (by
      have h' : L (TorusShear.band (-Real.pi) p) = L (TorusShear.band (-Real.pi) q) := h
      rw [← hL'L (TorusShear.band _ p), ← hL'L (TorusShear.band _ q), h']))
    (fun p => (preserves_torusOrientation_linMap (by norm_num) _).comp
      (TorusShear.preserves_band _ p)
      ((Torus.contMDiff_linMap 0 (-1) 1 0).mdifferentiableAt (by simp))
      ((TorusShear.contMDiff_band _).mdifferentiableAt (by simp)))
    level_verticalBand image_verticalBand_core
    (fun p => by
      show L (G (L' (L _))) = _
      rw [hL'L]
      refine congrArg L ((TorusShear.shearFamily_zero_band (-1) _ p).trans ?_)
      norm_num)
    (fun x hx => by
      show L (G (L' x)) = x
      rw [show G (L' x) = L' x from TorusShear.shearFamily_zero_of_notMem (-1) _
        (fun ⟨p, hp⟩ => hx ⟨p, (congrArg L hp).trans (hLL x)⟩), hLL])
  obtain ⟨tb, htb, hb⟩ := exists_leftTwist (e := TorusShear.band (Real.pi / 2)) (F := Fb)
    (c := seam) (TorusShear.contMDiff_band _) (TorusShear.injective_band _)
    (TorusShear.preserves_band _) level_horizontalBand image_horizontalBand_core
    (fun p => (TorusShear.shearFamily_zero_band (-1) _ p).trans (by norm_num))
    (fun x hx => TorusShear.shearFamily_zero_of_notMem (-1) _ hx)
  refine ⟨tc, tb, htc, htb, fun γ => ?_⟩
  have hG := homotopic_shearFamily (-1) (-Real.pi)
  have hFb := homotopic_shearFamily (-1) (Real.pi / 2)
  have hFc : Fc.Homotopic (Torus.monomialMap
      (!![0, -1; 1, 0] * (!![1, -1; 0, 1] * !![0, 1; -1, 0]))) := by
    rw [Torus.monomialMap_mul, Torus.monomialMap_mul]
    exact (ContinuousMap.Homotopic.refl L).comp (hG.comp (ContinuousMap.Homotopic.refl L'))
  have hall := (hFc.comp hFb).comp hFc
  rw [← Torus.monomialMap_mul, ← Torus.monomialMap_mul] at hall
  have he : torusClass ((((tc * tb * tc : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp γ) = Torus.loopClass (((Fc.comp Fb).comp Fc).comp
        (inclusion.comp γ)) := by
    refine congrArg Torus.loopClass (ContinuousMap.ext fun z => ?_)
    show toTorus ((tc : Body ≃ₜ Body) ((tb : Body ≃ₜ Body) ((tc : Body ≃ₜ Body) (γ z)))) =
      Fc (Fb (Fc (toTorus (γ z))))
    rw [hc, hb, hc]
  rw [he, Torus.loopClass_comp_of_homotopic hall]
  ext i
  fin_cases i <;> simp [torusClass, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

end BordismPresentation.OneHoledTorus
