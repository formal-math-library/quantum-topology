/-
The twists at the two ends of a bent cylinder.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.BordismPresentation.Model.LevelRotation
import Canon.Lemmas.Bordism.CircleBalanceTwists
import Canon.Lemmas.Bordism.CircleWeight
import Canon.Bordism.Bend

/-!
# The twists at the two ends of a bent cylinder

The cylinder over the circle, bent, is a bordism from two circles to the empty manifold.  The
positive Dehn twist glued to one of its two ends is, in the coordinates `[0, 1] × S¹`, a rotation
of the levels by an angle which grows by one full turn, and so is the twist glued to the other
end.  So the two have the same class.

## Main definitions

* `BordismPresentation.Model.Ribbon.bentCircle`: the bent cylinder.

## Main results

* `BordismPresentation.Model.Ribbon.exists_twist_bentCircle`: one positive Dehn twist gives the same
  class on the first and on the second end.
-/

open Set Filter BordismB
open scoped Manifold ContDiff Topology
open Manifold (halfLineCoord halfLineMk halfLineMap shrunkCollar)
open SmoothReparam (shrink step)
open Unoriented.BordismB (stdReparam isCylinderReparam_stdReparam)

noncomputable section

namespace BordismPresentation.Model.Ribbon

open TwoBordism (Class)

/-- The cylinder over the circle with both ends incoming: the first end is the top, read through
complex conjugation, and the second the bottom. -/
def bentCircle : BordismB (circle.sum circle) (ClosedOrientedManifold.empty 1) :=
  (cylinder circle).bendOut.relabelIn
    (Diffeomorph.sumCongr circleConjugation (Diffeomorph.refl (𝓡 1) Circle ∞))
    (Manifold.Orientation.Preserves.sumMap Surface.reverses_circleOrientation_inv
      (Manifold.Orientation.preserves_diffeomorph_refl _))

/-- The height at which the point `v` of a cylinder glued to an end lies. -/
def endHeight (v : ℝ) : ℝ :=
  collarProfile (shrink 1 (stdReparam v))

/-- The end height starts at `0`. -/
theorem endHeight_zero : endHeight 0 = 0 := by
  simp [endHeight, isCylinderReparam_stdReparam.apply_zero, SmoothReparam.shrink_zero one_pos,
    collarProfile]

/-- The reparametrised shrink of a non-negative height is non-negative. -/
theorem shrink_stdReparam_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ shrink 1 (stdReparam v) :=
  SmoothReparam.shrink_nonneg one_pos
    (isCylinderReparam_stdReparam.apply_zero.ge.trans
      (isCylinderReparam_stdReparam.strictMono.monotone h))

/-- The end height stays below `1/2`. -/
theorem endHeight_lt_half {v : ℝ} (h : 0 ≤ v) : endHeight v < 1 / 2 :=
  collarProfile_lt_half (shrink_stdReparam_nonneg h)

/-- The glued point is at the height `endHeight v` in the incoming collar of the cylinder. -/
theorem inCollar_shrunk (v : Icc (0 : ℝ) 1) (w : Circle) :
    (((cylinder circle).inCollar
        (halfLineMap (shrink 1) (halfLineMk (stdReparam (v : ℝ))), w)).1 : ℝ) =
      endHeight (v : ℝ) := by
  refine (cylinderInCollar_fst (X := Circle) _).trans (congrArg collarProfile ?_)
  exact halfLineCoord_shrink_mk (isCylinderReparam_stdReparam.nonneg v.2.1)

/-- The glued point is at the height `1 - endHeight v` in the outgoing collar of the cylinder. -/
theorem outCollar_shrunk (v : Icc (0 : ℝ) 1) (w : Circle) :
    (((cylinder circle).outCollar
        (halfLineMap (shrink 1) (halfLineMk (stdReparam (v : ℝ))), w)).1 : ℝ) =
      1 - endHeight (v : ℝ) := by
  refine (cylinderOutCollar_fst (X := Circle) _).trans (congrArg (1 - collarProfile ·) ?_)
  exact halfLineCoord_shrink_mk (isCylinderReparam_stdReparam.nonneg v.2.1)

/-- **The twists of the two ends of a bent cylinder.**  There is a Dehn twist `D` such that `D`
glued to the first end and `D` glued to the second end give isomorphisms of the bent cylinder of
equal class. -/
theorem exists_twist_bentCircle :
    ∃ D : CollarDiffeo (cylinder circle) (cylinder circle), (Class.ofDiffeo D).IsDehnTwist ∧
      Class.ofDiffeo (glueDiffeo (D.sum (CollarDiffeo.refl (cylinder circle)))
          (CollarDiffeo.refl bentCircle)) =
        Class.ofDiffeo (glueDiffeo ((CollarDiffeo.refl (cylinder circle)).sum D)
          (CollarDiffeo.refl bentCircle)) := by
  have hβ := isCylinderReparam_stdReparam
  have hR : ∀ v ≥ (0 : ℝ), 0 ≤ endHeight v := fun v hv =>
    collarProfile_nonneg (shrink_stdReparam_nonneg hv)
  have hcont : ContinuousOn endHeight (Ici 0) := by
    refine ContinuousOn.comp (t := Ici 0) ?_ ((SmoothReparam.contDiff_shrink 1).continuous.comp
      hβ.contDiff.continuous).continuousOn fun v hv => shrink_stdReparam_nonneg hv
    refine continuousOn_id.div ((continuous_const.add
      (continuous_const.mul continuous_id)).continuousOn) fun v hv => ?_
    have : (0 : ℝ) ≤ v := hv
    show (1 : ℝ) + 2 * id v ≠ 0
    simp only [id]
    positivity
  have hR1 : 0 < endHeight 1 := by
    have hp : 0 < shrink 1 (stdReparam 1) := by
      rw [hβ.apply_one]
      exact (SmoothReparam.shrink_zero one_pos).symm.trans_lt
        (SmoothReparam.strictMono_shrink one_pos zero_lt_one)
    exact div_pos hp (by linarith)
  let a := endHeight 1 / 3
  let b := 2 * endHeight 1 / 3
  have hab : a < b := by simp only [a, b]; linarith
  have hR1' := endHeight_lt_half (v := 1) zero_le_one
  let d : ℝ → ℝ := step a b
  have hd : ContDiff ℝ ∞ d := SmoothReparam.contDiff_step _ _
  have hd0 : ∀ r ≤ a, d r = 0 := fun r hr => SmoothReparam.step_of_le hab hr
  have hd1 : ∀ r, b ≤ r → d r = 1 := fun r hr => SmoothReparam.step_of_ge hab hr
  -- a smooth extension of `d ∘ endHeight` to the line
  let φ : ℝ → ℝ := fun t => t * step (-1 / 4) 0 t
  have hφ : ∀ t, -1 / 4 ≤ φ t := fun t => by
    have h1 := SmoothReparam.step_nonneg (-1 / 4) 0 t
    have h2 := SmoothReparam.step_le_one (-1 / 4) 0 t
    rcases le_or_gt t (-1 / 4) with ht | ht
    · simp only [φ, SmoothReparam.step_of_le (by norm_num : (-1 / 4 : ℝ) < 0) ht, mul_zero]
      norm_num
    · simp only [φ]; nlinarith
  have hφ' : ∀ t ≥ (0 : ℝ), φ t = t := fun t ht => by
    simp only [φ, SmoothReparam.step_of_ge (by norm_num : (-1 / 4 : ℝ) < 0) ht, mul_one]
  let g : ℝ → ℝ := fun v => d (collarProfile (φ (shrink 1 (stdReparam v))))
  have hg : ContDiff ℝ ∞ g := by
    refine hd.comp ?_
    exact contDiffOn_collarProfile.comp_contDiff
      ((contDiff_id.mul (SmoothReparam.contDiff_step _ _)).comp
        ((SmoothReparam.contDiff_shrink 1).comp hβ.contDiff))
      fun v => show -(1 / 2 : ℝ) < φ (shrink 1 (stdReparam v)) by
        linarith [hφ (shrink 1 (stdReparam v))]
  have hgR : ∀ v ≥ (0 : ℝ), g v = d (endHeight v) := fun v hv => by
    simp only [g, endHeight, hφ' _ (shrink_stdReparam_nonneg hv)]
  have hK : Continuous fun v => collarProfile (φ (shrink 1 (stdReparam v))) :=
    ((contDiffOn_collarProfile.comp_contDiff
      ((contDiff_id.mul (SmoothReparam.contDiff_step _ _)).comp
        ((SmoothReparam.contDiff_shrink 1).comp hβ.contDiff))
      fun v => show -(1 / 2 : ℝ) < φ (shrink 1 (stdReparam v)) by
        linarith [hφ (shrink 1 (stdReparam v))])).continuous
  obtain ⟨D, hD, hDt⟩ := exists_twist_of_profile hg
    (by
      filter_upwards [hK.continuousAt.eventually_lt continuousAt_const
        (show collarProfile (φ (shrink 1 (stdReparam 0))) < a by
          rw [hφ' _ (shrink_stdReparam_nonneg le_rfl)]
          exact endHeight_zero.trans_lt (by simp only [a]; linarith))] with v hv
      exact hd0 _ hv.le)
    (by
      filter_upwards [continuousAt_const.eventually_lt hK.continuousAt
        (show b < collarProfile (φ (shrink 1 (stdReparam 1))) by
          rw [hφ' _ (shrink_stdReparam_nonneg zero_le_one)]
          exact lt_of_lt_of_eq (show b < endHeight 1 by simp only [b]; linarith) rfl)] with v hv
      exact hd1 _ hv.le)
  refine ⟨D, hDt, ?_⟩
  let c : (Icc (0 : ℝ) 1 × Circle) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯
      (cylinder circle).carrier := (cylinderDiffeomorph circle).symm
  let c₂ := (cylinderDiffeomorph (circle.sum circle)).symm
  let U := leftUnitDiffeo bentCircle 1 one_pos
  let V : CollarDiffeo (glue ((cylinder circle).sum (cylinder circle)) bentCircle) bentCircle :=
    (glueDiffeo (cylinderSumIso circle circle) (CollarDiffeo.refl bentCircle)).trans U
  let gL := glueDiffeo (D.sum (CollarDiffeo.refl (cylinder circle)))
    (CollarDiffeo.refl bentCircle)
  let gR := glueDiffeo ((CollarDiffeo.refl (cylinder circle)).sum D)
    (CollarDiffeo.refl bentCircle)
  -- the two cylinders in the coordinates of the bent cylinder
  have hheight : ∀ v : Icc (0 : ℝ) 1, endHeight (v : ℝ) ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨hR _ v.2.1, by linarith [endHeight_lt_half v.2.1]⟩
  let hi : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun v => ⟨1 - endHeight (v : ℝ),
    by linarith [(hheight v).2], by linarith [(hheight v).1]⟩
  let lo : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun v => ⟨endHeight (v : ℝ), hheight v⟩
  have hVR : ∀ (v : Icc (0 : ℝ) 1) (w : Circle),
      V (glueL _ bentCircle (Sum.inr (c (v, w)))) = c (lo v, w) := fun v w => by
    refine (congrArg U ((glueDiffeo_glueL _ _ _).trans (congrArg (glueL _ bentCircle)
      ((cylinderSumIso_inr circle circle _).trans (congrArg
        (fun q : Icc (0 : ℝ) 1 × Circle => c₂ (q.1, Sum.inr q.2))
        ((cylinderDiffeomorph circle).apply_symm_apply (v, w))))))).trans
          ((leftUnitDiffeo_glueL bentCircle one_pos _).trans ?_)
    rw [Diffeomorph.apply_symm_apply]
    exact Prod.ext (Subtype.ext (inCollar_shrunk v w)) rfl
  have hVL : ∀ (v : Icc (0 : ℝ) 1) (w : Circle),
      V (glueL _ bentCircle (Sum.inl (c (v, w)))) = c (hi v, w⁻¹) := fun v w => by
    refine (congrArg U ((glueDiffeo_glueL _ _ _).trans (congrArg (glueL _ bentCircle)
      ((cylinderSumIso_inl circle circle _).trans (congrArg
        (fun q : Icc (0 : ℝ) 1 × Circle => c₂ (q.1, Sum.inl q.2))
        ((cylinderDiffeomorph circle).apply_symm_apply (v, w))))))).trans
          ((leftUnitDiffeo_glueL bentCircle one_pos _).trans ?_)
    rw [Diffeomorph.apply_symm_apply]
    exact Prod.ext (Subtype.ext (outCollar_shrunk v _)) rfl
  have hR' : ∀ v : Icc (0 : ℝ) 1, endHeight (v : ℝ) < 1 / 2 := fun v => endHeight_lt_half v.2.1
  have hivt : ∀ r ∈ Icc (0 : ℝ) b, ∃ v : Icc (0 : ℝ) 1, endHeight (v : ℝ) = r := fun r hr => by
    obtain ⟨v, hv, e⟩ := intermediate_value_Icc zero_le_one (hcont.mono Icc_subset_Ici_self)
      (show r ∈ Icc (endHeight 0) (endHeight 1) from
        ⟨endHeight_zero.trans_le hr.1, hr.2.trans (by simp only [b]; linarith)⟩)
    exact ⟨⟨v, hv⟩, e⟩
  have hbhalf : b < 1 / 2 := by simp only [b]; linarith
  let dA : ℝ → ℝ := fun u => 2 * Real.pi * (1 - d (1 - u))
  let dB : ℝ → ℝ := fun u => 2 * Real.pi * d u
  have hone : ∀ u, d u = 1 → Circle.exp (dB u) = 1 := fun u h => by
    simp only [dB, h, mul_one, Circle.exp_two_pi]
  have hzero : ∀ u, d (1 - u) = 1 → Circle.exp (dA u) = 1 := fun u h => by
    simp only [dA, h, sub_self, mul_zero, Circle.exp_zero]
  have key : ∀ (u : Icc (0 : ℝ) 1) (w : Circle) y, V y = c (u, w) →
      V (gL y) = c (u, Circle.exp (dA u) * w) ∧ V (gR y) = c (u, Circle.exp (dB u) * w) := by
    intro u w y hy
    have hcylL : ∀ v z, y = glueL _ bentCircle (Sum.inl (c (v, z))) →
        V (gL y) = c (u, Circle.exp (dA u) * w) ∧ V (gR y) = c (u, Circle.exp (dB u) * w) := by
      rintro v z rfl
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (c.injective ((hVL v z).symm.trans hy))
      constructor
      · refine (congrArg V ((glueDiffeo_glueL _ _ _).trans
          (congrArg (fun q : (cylinder circle).carrier =>
            glueL ((cylinder circle).sum (cylinder circle)) bentCircle (Sum.inl q))
            (hD v z)))).trans ((hVL _ _).trans ?_)
        refine congrArg (fun q => c (hi v, q)) ?_
        change (Circle.exp (2 * Real.pi * g (v : ℝ)) * z)⁻¹ =
          Circle.exp (2 * Real.pi * (1 - d (1 - (1 - endHeight (v : ℝ))))) * z⁻¹
        rw [sub_sub_cancel, hgR _ v.2.1, mul_sub, mul_one, sub_eq_add_neg, Circle.exp_add,
          Circle.exp_two_pi, one_mul, Circle.exp_neg, mul_inv]
      · refine (congrArg V (glueDiffeo_glueL _ _ _)).trans ((hVL v z).trans ?_)
        change c (hi v, z⁻¹) = c (hi v, Circle.exp (dB (1 - endHeight (v : ℝ))) * z⁻¹)
        rw [hone _ (hd1 _ (by linarith [hR' v])), one_mul]
    have hcylR : ∀ v z, y = glueL _ bentCircle (Sum.inr (c (v, z))) →
        V (gL y) = c (u, Circle.exp (dA u) * w) ∧ V (gR y) = c (u, Circle.exp (dB u) * w) := by
      rintro v z rfl
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (c.injective ((hVR v z).symm.trans hy))
      constructor
      · refine (congrArg V (glueDiffeo_glueL _ _ _)).trans ((hVR v z).trans ?_)
        change c (lo v, z) = c (lo v, Circle.exp (dA (endHeight (v : ℝ))) * z)
        rw [hzero _ (hd1 _ (by linarith [hR' v])), one_mul]
      · refine (congrArg V ((glueDiffeo_glueL _ _ _).trans
          (congrArg (fun q : (cylinder circle).carrier =>
            glueL ((cylinder circle).sum (cylinder circle)) bentCircle (Sum.inr q))
            (hD v z)))).trans ((hVR _ _).trans ?_)
        refine congrArg (fun q => c (lo v, q)) ?_
        change Circle.exp (2 * Real.pi * g (v : ℝ)) * z =
          Circle.exp (2 * Real.pi * d (endHeight (v : ℝ))) * z
        rw [hgR _ v.2.1]
    by_cases h1 : (u : ℝ) ≤ b
    · obtain ⟨v, hv⟩ := hivt _ ⟨u.2.1, h1⟩
      exact hcylR v w (V.toDiffeomorph.injective (hy.trans ((hVR v w).trans
        (congrArg (fun q => c (q, w)) (Subtype.ext hv : lo v = u))).symm))
    by_cases h2 : 1 - (u : ℝ) ≤ b
    · obtain ⟨v, hv⟩ := hivt _ ⟨by linarith [u.2.2], h2⟩
      refine hcylL v w⁻¹ (V.toDiffeomorph.injective (hy.trans ?_))
      refine Eq.symm ((hVL v w⁻¹).trans ?_)
      rw [inv_inv, (Subtype.ext (by change 1 - endHeight (v : ℝ) = u; linarith) : hi v = u)]
    rcases glue_cases ((cylinder circle).sum (cylinder circle)) bentCircle y with
      ⟨q, rfl⟩ | ⟨p, rfl⟩
    · rcases q with q | q
      · obtain ⟨⟨v, z⟩, rfl⟩ : ∃ x, c x = q := c.surjective q
        exact hcylL v z rfl
      · obtain ⟨⟨v, z⟩, rfl⟩ : ∃ x, c x = q := c.surjective q
        exact hcylR v z rfl
    · rw [hzero _ (hd1 _ (not_le.1 h2).le), hone _ (hd1 _ (not_le.1 h1).le), one_mul]
      exact ⟨(congrArg V (glueDiffeo_glueR _ _ _)).trans hy,
        (congrArg V (glueDiffeo_glueR _ _ _)).trans hy⟩
  -- the two isomorphisms of the bent cylinder
  let qL := V.symm.trans (gL.trans V)
  let qR := V.symm.trans (gR.trans V)
  have hval : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), qL (c (u, w)) = c (u, Circle.exp (dA u) * w) ∧
      qR (c (u, w)) = c (u, Circle.exp (dB u) * w) := fun u w =>
    key u w _ (V.apply_symm_apply _)
  have hq : Class.ofDiffeo qR = Class.ofDiffeo qL := by
    refine Class.ofDiffeo_eq_of_symm_trans ?_
    refine CollarDiffeo.ofDiffeo_eq_id_of_levelRotation (S := bentCircle) c
      (d := fun u => dB u - dA u) ?_ (ε := collarProfileInv a) ?_ ?_ (fun p => isEmptyElim p.2) _
      fun u w => ?_
    · exact (contDiff_const.mul hd).sub (contDiff_const.mul
        (contDiff_const.sub (hd.comp (contDiff_const.sub contDiff_id))))
    · exact div_pos (by simp only [a]; linarith) (by simp only [a]; linarith)
    · rintro ⟨t, x⟩ ht
      have h0 := Manifold.halfLineCoord_nonneg t
      have hlt : collarProfile (halfLineCoord t) ≤ a := by
        have e := collarProfile_collarProfileInv (s := a) (by simp only [a]; linarith)
        have ha' : 0 < 1 - 2 * a := by simp only [a]; linarith
        have : halfLineCoord t < a / (1 - 2 * a) := ht
        rw [lt_div_iff₀ ha'] at this
        unfold collarProfile
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have h12 : ∀ r, d r = 0 → d (1 - r) = 1 → 2 * Real.pi * d r -
          2 * Real.pi * (1 - d (1 - r)) = 0 := fun r e e' => by rw [e, e']; ring
      have ha2 : a ≤ 1 / 2 := by simp only [a]; linarith
      rcases x with x | x
      · change 2 * Real.pi * d ((cylinderOutCollar Circle (t, x⁻¹)).1 : ℝ) -
          2 * Real.pi * (1 - d (1 - ((cylinderOutCollar Circle (t, x⁻¹)).1 : ℝ))) = 0
        rw [cylinderOutCollar_fst, sub_sub_cancel, hd1 _ (by linarith), hd0 _ hlt]
        ring
      · change 2 * Real.pi * d ((cylinderInCollar Circle (t, x)).1 : ℝ) -
          2 * Real.pi * (1 - d (1 - ((cylinderInCollar Circle (t, x)).1 : ℝ))) = 0
        rw [cylinderInCollar_fst]
        exact h12 _ (hd0 _ hlt) (hd1 _ (by linarith))
    · let w₀ : Circle := Circle.exp (-dA (u : ℝ)) * w
      have e : qL (c (u, w₀)) = c (u, w) := by
        rw [(hval u w₀).1, ← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
      refine (congrArg qR ((congrArg qL.symm e.symm).trans (qL.symm_apply_apply _))).trans
        ((hval u w₀).2.trans (congrArg (fun q => c (u, q)) ?_))
      rw [← mul_assoc, ← Circle.exp_add, ← sub_eq_add_neg]
  have hback : ∀ (f : CollarDiffeo (glue ((cylinder circle).sum (cylinder circle)) bentCircle)
      (glue ((cylinder circle).sum (cylinder circle)) bentCircle)), Class.ofDiffeo f =
        Class.vcomp (Class.vcomp (Class.ofDiffeo V) (Class.ofDiffeo (V.symm.trans (f.trans V))))
          (Class.ofDiffeo V.symm) := fun f => by
    rw [Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
    exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => by
      simp only [CollarDiffeo.trans_apply, CollarDiffeo.symm_apply_apply])
  refine (hback gL).trans (Eq.trans ?_ (hback gR).symm)
  rw [show V.symm.trans (gL.trans V) = qL from rfl,
    show V.symm.trans (gR.trans V) = qR from rfl, hq]

end BordismPresentation.Model.Ribbon
