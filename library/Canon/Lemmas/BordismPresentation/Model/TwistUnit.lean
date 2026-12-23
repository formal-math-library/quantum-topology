/-
The Dehn twist after a disc has the class of the cylinder.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.Bordism.CircleBalanceTwists
import Canon.Lemmas.Bordism.Oriented.CompanionCell
import Canon.Lemmas.Bordism.PlanarIsotopyClass

/-!
# The twist on the cup

In a disc a Dehn twist of the collar of the boundary circle is joined to the identity by turning
the middle of the disc by a full turn.  So the class of the Dehn twist, whiskered by a disc, is
an identity: this is the unit equation of the twist of the circle.

## Main results

* `BordismPresentation.exists_outTwist`: a Dehn twist glued to the outgoing circle of a planar
  bordism is a twist of a collar of the unit circle.
* `BordismPresentation.isStandardDisc_whiskerLeft_isDehnTwist`,
  `BordismPresentation.isDiscModel_whiskerLeft_isDehnTwist`: the twist on the cup.
-/

open Set Filter CategoryTheory Bicategory
open scoped Manifold ContDiff Topology
open Manifold (halfLineCoord halfLineMk halfLineMap)
open SmoothReparam (shrink step)
open Unoriented.BordismB (stdReparam isCylinderReparam_stdReparam)

noncomputable section

namespace BordismPresentation

open BordismB BordismB.PlanarBalance BordismB.TwoBordism Oriented Oriented.CobBicat

/-- **A twist glued to the outgoing circle**: in a planar model inside the unit disc whose
outgoing collar is radial at the unit circle, a Dehn twist of the cylinder glued after the
bordism is the twist of a collar of the unit circle. -/
theorem exists_outTwist {M : ClosedOrientedManifold 1} {W : BordismB M circle}
    {ι : W.carrier → ℂ} (hι : Function.Injective ι) (hle : ∀ x, ‖ι x‖ ≤ 1)
    (hout : ∀ p : EuclideanHalfSpace 1 × Circle,
      ι (W.outCollar p) = ((1 - Real.arctan (p.1.1 0) / Real.pi : ℝ) : ℂ) * (p.2 : ℂ)) :
    ∃ (G : ℝ → ℝ) (b : ℝ) (D : CollarDiffeo (cylinder circle) (cylinder circle)),
      ContDiff ℝ ∞ G ∧ b < 1 ∧ (∀ r ≤ 3 / 4, G r = 0) ∧ (∀ r, b ≤ r → G r = 1) ∧
      (Class.ofDiffeo D).IsDehnTwist ∧
      ∀ x, ι ((rightUnitDiffeo W 1 one_pos).symm.trans
        ((glueDiffeo (CollarDiffeo.refl W) D).trans (rightUnitDiffeo W 1 one_pos)) x) =
          waistTwist G (ι x) := by
  let rad : ℝ → ℝ := fun t => 1 - Real.arctan t / Real.pi
  let R : ℝ → ℝ := fun u => rad (shrink 1 (1 - stdReparam u))
  have hβ := isCylinderReparam_stdReparam
  have hR : ContDiff ℝ ∞ R := (contDiff_const.sub (Real.contDiff_arctan.div_const _)).comp
    ((SmoothReparam.contDiff_shrink 1).comp (contDiff_const.sub hβ.contDiff))
  have hR1 : R 1 = 1 := by
    simp only [R, rad, hβ.apply_one, sub_self, SmoothReparam.shrink_zero one_pos,
      Real.arctan_zero, zero_div, sub_zero]
  have hc : 3 / 4 < R 0 ∧ R 0 < 1 := by
    have h0 := SmoothReparam.shrink_nonneg (δ := 1) one_pos (zero_le_one)
    have hp : 0 < shrink 1 1 := (SmoothReparam.shrink_zero one_pos).symm.trans_lt
      (SmoothReparam.strictMono_shrink one_pos zero_lt_one)
    have e := arctan_div_pi_mem h0 (SmoothReparam.shrink_lt one_pos 1)
    have := div_pos (Real.arctan_pos.2 hp) Real.pi_pos
    simp only [R, rad, hβ.apply_zero, sub_zero]
    constructor <;> linarith
  let a₀ := (3 * R 0 + 1) / 4
  let b := (R 0 + 1) / 2
  have hab : a₀ < b := by simp only [a₀, b]; linarith
  let G := step a₀ b
  have hG0 : ∀ r ≤ a₀, G r = 0 := fun r hr => SmoothReparam.step_of_le hab hr
  have hG1 : ∀ r, b ≤ r → G r = 1 := fun r hr => SmoothReparam.step_of_ge hab hr
  have ha₀ : R 0 < a₀ ∧ b < 1 := by simp only [a₀, b]; constructor <;> linarith
  have hg : ContDiff ℝ ∞ fun u => G (R u) := (SmoothReparam.contDiff_step _ _).comp hR
  obtain ⟨D, hD, hDt⟩ := exists_twist_of_profile hg
    (by
      filter_upwards [hR.continuous.continuousAt.eventually_lt continuousAt_const ha₀.1] with u hu
      exact hG0 _ hu.le)
    (by
      filter_upwards [continuousAt_const.eventually_lt hR.continuous.continuousAt
        (hR1.symm ▸ ha₀.2 : b < R 1)] with u hu
      exact hG1 _ hu.le)
  refine ⟨G, b, D, SmoothReparam.contDiff_step _ _, ha₀.2,
    fun r hr => hG0 r (by linarith [ha₀.1]), hG1, hDt, fun x => ?_⟩
  let U := rightUnitDiffeo W 1 one_pos
  have hcyl : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      ι (U (glueR W (cylinder circle) ((cylinderDiffeomorph circle).symm (u, w)))) =
        (R u : ℂ) * w := fun u w => by
    rw [rightUnitDiffeo_glueR, Diffeomorph.apply_symm_apply]
    change ι (W.outCollar (halfLineMap (shrink 1) (halfLineMk (1 - stdReparam u)), w)) = _
    refine (hout (_, w)).trans ?_
    change ((1 - Real.arctan (halfLineCoord _) / Real.pi : ℝ) : ℂ) * (w : ℂ) = _
    rw [halfLineCoord_shrink_mk (sub_nonneg.2 (hβ.le_one u.2.2))]
  obtain ⟨y, rfl⟩ : ∃ y, U y = x := U.toDiffeomorph.surjective x
  change ι (U (glueDiffeo (CollarDiffeo.refl W) D (U.symm (U y)))) = waistTwist G (ι (U y))
  rw [U.symm_apply_apply, waistTwist, radialTurn_neg_two_pi, sub_zero, zero_add]
  by_cases hy : R 0 ≤ ‖ι (U y)‖
  · obtain ⟨u, hu, hru⟩ := intermediate_value_Icc zero_le_one hR.continuous.continuousOn
      (show ‖ι (U y)‖ ∈ Icc (R 0) (R 1) from ⟨hy, hR1.symm ▸ hle _⟩)
    obtain ⟨w, hw⟩ := exists_eq_centre_add 0 (ι (U y))
    rw [sub_zero, zero_add, ← hru] at hw
    obtain rfl : y = glueR W (cylinder circle) ((cylinderDiffeomorph circle).symm (⟨u, hu⟩, w)) :=
      U.toDiffeomorph.injective (hι (hw.trans (hcyl ⟨u, hu⟩ w).symm))
    rw [glueDiffeo_glueR, hD, hcyl, hcyl]
    change (R u : ℂ) * _ = (Circle.exp (2 * Real.pi * G ‖(R u : ℂ) * (w : ℂ)‖) : ℂ) * _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (by rw [hru]; exact norm_nonneg _), Circle.coe_mul]
    ring
  · have e : G ‖ι (U y)‖ = 0 := hG0 _ (le_of_lt (lt_trans (not_le.1 hy) ha₀.1))
    rw [e, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul]
    rcases glue_cases W (cylinder circle) y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [glueDiffeo_glueL]; rfl
    · obtain ⟨⟨u, w⟩, rfl⟩ := (cylinderDiffeomorph circle).symm.surjective q
      refine absurd ?_ hy
      have hmono : R 0 ≤ R u := by
        simp only [R, rad]
        gcongr
        exact (SmoothReparam.strictMono_shrink one_pos).monotone
          (by linarith [hβ.strictMono.monotone u.2.1, hβ.apply_zero])
      refine le_of_le_of_eq hmono ((congrArg norm (hcyl u w)).trans ?_).symm
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact (congrArg (R u * ·) (Circle.norm_coe w)).trans (mul_one _)

/-- **The twist on the cup**: the class of a Dehn twist, whiskered by a disc with a standard
model, is the identity. -/
theorem isStandardDisc_whiskerLeft_isDehnTwist
    {u : CobBicat.of (ClosedOrientedManifold.empty 1) ⟶ CobBicat.of circle}
    {κ : BordismB.carrier u → ℂ} (hu : IsStandardDisc u κ)
    {θ : 𝟙 (CobBicat.of circle) ⟶ 𝟙 (CobBicat.of circle)} (hθ : θ.IsDehnTwist) :
    u ◁ θ = 𝟙 (u ≫ 𝟙 (CobBicat.of circle)) := by
  have hle : ∀ x, ‖κ x‖ ≤ 1 := fun x => by
    simpa using hu.2.1.le (mem_range_self x)
  obtain ⟨G, b, D, hG, hb, hG0, hG1, hD, hL⟩ := exists_outTwist hu.1.1 hle hu.2.2
  let U := rightUnitDiffeo u 1 one_pos
  let L := U.symm.trans ((glueDiffeo (CollarDiffeo.refl u) D).trans U)
  have hrad := contDiff_radialTurn 0 hG (show (0 : ℝ) < 3 / 4 by norm_num) hG0
  let K : ℝ × ℂ → ℂ := fun p => radialTurn 0 G (-(2 * Real.pi * (1 - p.1)), p.2)
  let K' : ℝ × ℂ → ℂ := fun p => radialTurn 0 G (2 * Real.pi * (1 - p.1), p.2)
  have hK : ContDiff ℝ ∞ K :=
    hrad.comp ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).neg.prodMk contDiff_snd)
  have hK' : ContDiff ℝ ∞ K' :=
    hrad.comp ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).prodMk contDiff_snd)
  have hinv : ∀ s z, K' (s, K (s, z)) = z ∧ K (s, K' (s, z)) = z := fun s z => by
    refine ⟨?_, radialTurn_neg 0 G (2 * Real.pi * (1 - s)) z⟩
    have h := radialTurn_neg 0 G (-(2 * Real.pi * (1 - s))) z
    rwa [neg_neg] at h
  have hfix : ∀ s z, b ≤ ‖z‖ → K (s, z) = z := fun s z hz =>
    radialTurn_of_one (hG1 _ (by rwa [sub_zero])) _
  obtain ⟨ε, hε, hrb⟩ : ∃ ε > 0, ∀ t : ℝ, |t| < ε → b ≤ 1 - Real.arctan t / Real.pi := by
    have e := (continuousAt_const (x := (0 : ℝ)) (y := b)).eventually_lt
      ((continuous_const (y := (1 : ℝ))).sub
        (Real.continuous_arctan.div_const Real.pi)).continuousAt (by simpa using hb)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 e
    exact ⟨ε, hε, fun t ht => (h (by simpa [Real.dist_eq] using ht)).le⟩
  have hid : Class.ofDiffeo L = Class.id u := by
    rw [← Class.ofDiffeo_refl]
    refine (hu.1.ofDiffeo_eq_of_isotopy (p := L) (q := CollarDiffeo.refl u) hK hK' hinv
      (fun x => ?_) (fun x => ?_) (fun s z hz => hfix s z ?_) hε (fun s t x _ => isEmptyElim x)
      fun s t w ht => hfix s _ ?_).symm
    · refine (hL x).trans ?_
      simp only [K, waistTwist, sub_zero, mul_one]
    · simp only [K, sub_self, mul_zero, neg_zero, radialTurn, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, one_mul, sub_zero, zero_add]
      rfl
    · rw [hu.2.1, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      linarith
    · have hr := hrb (halfLineCoord t) (by
        rwa [abs_of_nonneg (Manifold.halfLineCoord_nonneg t)])
      refine le_of_le_of_eq hr (Eq.symm ((congrArg norm (hu.2.2 (t, w))).trans ?_))
      have hnn : 0 ≤ 1 - Real.arctan (halfLineCoord t) / Real.pi := by
        have h : Real.arctan (halfLineCoord t) / Real.pi ≤ 1 / 2 := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith [Real.arctan_lt_pi_div_two (halfLineCoord t)]
        linarith
      rw [norm_mul, Complex.norm_real]
      exact (congrArg (_ * ·) (Circle.norm_coe w)).trans ((mul_one _).trans
        (Real.norm_of_nonneg hnn))
  rw [hθ.unique hD]
  refine (mapCyl_whiskerLeft u D).trans ?_
  have e : glueDiffeo (CollarDiffeo.refl u) D = U.trans (L.trans U.symm) :=
    CollarDiffeo.ext fun x => by
      simp only [L, CollarDiffeo.trans_apply, CollarDiffeo.symm_apply_apply]
  refine (congrArg Class.ofDiffeo e).trans ?_
  refine (Class.vcomp_ofDiffeo U (L.trans U.symm)).symm.trans ?_
  refine (congrArg (Class.vcomp (Class.ofDiffeo U)) ((Class.vcomp_ofDiffeo L U.symm).symm.trans
    ((congrArg (Class.vcomp · (Class.ofDiffeo U.symm)) hid).trans (Class.id_vcomp _)))).trans ?_
  exact Class.vcomp_ofDiffeo_symm U

/-- The unit equation of the twist in the bordism bicategory, for any disc with a standard
model and any class of a Dehn twist. -/
theorem isDiscModel_whiskerLeft_isDehnTwist {A : (BordismBicat 1).carrier}
    {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A} {κ : BordismB.carrier u → ℂ}
    (hu : IsDiscModel u κ) {θ : 𝟙 A ⟶ 𝟙 A} (hθ : θ.IsDehnTwist) :
    u ◁ θ = 𝟙 (u ≫ 𝟙 A) := by
  obtain ⟨-, hA, u₀, κ₀, hu₀, huu, hκ⟩ := hu
  obtain rfl : A = CobBicat.of circle := hA
  obtain rfl := eq_of_heq huu
  obtain rfl := eq_of_heq hκ
  exact isStandardDisc_whiskerLeft_isDehnTwist hu₀ hθ

end BordismPresentation
