/-
A band of the other part of the library from an embedded annulus of this one, with the same twist.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Skein.Torus.Orientation
import Canon.Surface.DehnTwist
import Canon.Lemmas.Surface.TorusShear

/-!
# Bands of embedded annuli

The open annulus inside an embedded closed annulus, read in the coordinates
`(u, v) ↦ (exp 2πiu, σ v)` with `σ` an increasing map of the line into `(0, 1)`, is an annular
band.  When `σ v = 1/2 + v/3` for `|v| ≤ 1/2` the twist along the band is the twist of the annulus.

## Main results

* `Surface.exists_height`: such a height function.
* `Surface.exists_band_of_isDehnTwist`: a Dehn twist about a curve inside an open set is the class
  of the twist along a positive band in that set with this curve as core.
-/

open Set Function Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

/-- An increasing smooth map of the line into `(0, 1)` with `σ v = 1/2 + v/3` for `|v| ≤ 1/2`. -/
theorem exists_height : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ v, 0 < deriv σ v) ∧
    (∀ v, σ v ∈ Ioo (0 : ℝ) 1) ∧ ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), σ v = 1 / 2 + v / 3 := by
  obtain ⟨φ, hφ, hφd, hφl, hφr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -(3 / 4)) (b := -(1 / 2)) (f₀ := fun v : ℝ => Real.exp v / 4)
    (f₁ := fun v : ℝ => 1 / 2 + v / 3) (by norm_num) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) (by fun_prop : ContDiff ℝ ∞ fun v : ℝ => Real.exp v / 4).contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun v : ℝ => 1 / 2 + v / 3).contDiffOn
    (fun v _ => by
      rw [((Real.hasDerivAt_exp v).div_const 4).deriv]
      positivity)
    (fun v _ => by
      rw [(((hasDerivAt_id' v).div_const 3).const_add (1 / 2)).deriv]
      norm_num)
    fun v hv => by
      have : Real.exp v ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hv.2])
      linarith [hv.1]
  obtain ⟨σ, hσ, hσd, hσl, hσr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 2) (b := 3 / 4) (f₀ := φ) (f₁ := fun v : ℝ => 1 - Real.exp (-v) / 4) (by norm_num)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) hφ.contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun v : ℝ => 1 - Real.exp (-v) / 4).contDiffOn (fun v _ => hφd v)
    (fun v _ => by
      have hd : HasDerivAt (fun v : ℝ => 1 - Real.exp (-v) / 4) (-(Real.exp (-v) * -1 / 4)) v :=
        (((hasDerivAt_id' v).neg).exp.div_const 4).const_sub 1
      rw [hd.deriv]
      have := Real.exp_pos (-v)
      linarith)
    fun v hv => by
      have h1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hv.1])
      rw [hφr v (by linarith [hv.1])]
      linarith [hv.2]
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσd
  refine ⟨σ, hσ, hσd, fun v => ⟨?_, ?_⟩, fun v hv => by
    rw [hσl v hv.2, hφr v (by linarith [hv.1])]⟩
  · have h := hmono (show min v (-(3 / 4)) - 1 < v by linarith [min_le_left v (-(3 / 4) : ℝ)])
    have h' := min_le_right v (-(3 / 4) : ℝ)
    rw [hσl _ (by linarith), hφl _ (by linarith)] at h
    linarith [Real.exp_pos (min v (-(3 / 4)) - 1)]
  · have h := hmono (show v < max v (3 / 4) + 1 by linarith [le_max_left v (3 / 4 : ℝ)])
    have h' := le_max_right v (3 / 4 : ℝ)
    rw [hσr (max v (3 / 4) + 1) (by linarith)] at h
    linarith [Real.exp_pos (-(max v (3 / 4) + 1))]

/-- The coordinates of the open annulus with height `σ`. -/
private def annulusChart (σ : ℝ → ℝ) (q : ℝ × ℝ) : Circle × Icc (0 : ℝ) 1 :=
  (Circle.exp (2 * Real.pi * q.1), Set.projIcc 0 1 zero_le_one (σ q.2))

section Chart

variable {σ : ℝ → ℝ}

private theorem contMDiff_annulusChart (hσ : ContDiff ℝ ∞ σ) (hσI : ∀ v, σ v ∈ Ioo (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞ (annulusChart σ) := by
  refine (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk ?_
  exact (contMDiffOn_projIcc (n := ∞)).comp_contMDiff (hσ.comp contDiff_snd).contMDiff
    fun q => Ioo_subset_Icc_self (hσI q.2)

/-- The standard orientation of the plane is the product of two lines. -/
private theorem preserves_id_plane :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) Canon.Skein.Torus.planeOrientation).Preserves
      (Manifold.lineOrientation.prod Manifold.lineOrientation) (fun q : ℝ × ℝ => (q.1, q.2)) := by
  intro q
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (q.1, q.2)) q
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    hasFDerivAt_fst.hasMFDerivAt.prodMk hasFDerivAt_snd.hasMFDerivAt
  refine ⟨LinearEquiv.refl ℝ (ℝ × ℝ), fun w => (congrArg (· w) hd.mfderiv).symm, ?_⟩
  have h := _root_.Orientation.prod_basis_orientation
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))
  refine Eq.trans ?_ h.symm
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
  obtain ⟨j, rfl⟩ := (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp)).surjective i
  fin_cases j
  · have hj : (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp)) 0 =
        _root_.Orientation.finSumFinrankEquiv ℝ ℝ ℝ (Sum.inl ⟨0, by simp⟩) :=
      Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])
    change ((Basis.finTwoProd ℝ).reindex _) ((finCongr _) 0) = Basis.reindex _ _ ((finCongr _) 0)
    conv_rhs => rw [hj]
    simp [Basis.finTwoProd_zero]
  · have hj : (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp)) 1 =
        _root_.Orientation.finSumFinrankEquiv ℝ ℝ ℝ (Sum.inr ⟨0, by simp⟩) :=
      Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])
    change ((Basis.finTwoProd ℝ).reindex _) ((finCongr _) 1) = Basis.reindex _ _ ((finCongr _) 1)
    conv_rhs => rw [hj]
    simp [Basis.finTwoProd_one]

/-- The coordinates of the open annulus preserve orientation. -/
private theorem preserves_annulusChart (hσ : ContDiff ℝ ∞ σ) (hσd : ∀ v, 0 < deriv σ v)
    (hσI : ∀ v, σ v ∈ Ioo (0 : ℝ) 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) Canon.Skein.Torus.planeOrientation).Preserves
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)) (annulusChart σ) := by
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun u : ℝ => Circle.exp (2 * Real.pi * u) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hv : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ fun v : ℝ => Set.projIcc 0 1 zero_le_one (σ v) :=
    (contMDiffOn_projIcc (n := ∞)).comp_contMDiff hσ.contMDiff
      fun v => Ioo_subset_Icc_self (hσI v)
  have hu' : Manifold.lineOrientation.Preserves circleOrientation
      fun u : ℝ => Circle.exp (2 * Real.pi * u) := fun u => by
    refine Manifold.Orientation.PreservesAt.comp (g := Circle.exp) (preserves_circleExp _) ?_
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
      ((contDiff_const.mul contDiff_id).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    refine Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl ?_
    simp [Real.pi_pos]
  have hv' : Manifold.lineOrientation.Preserves (Manifold.Orientation.icc 0 1)
      fun v : ℝ => Set.projIcc 0 1 zero_le_one (σ v) := fun v => by
    refine Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_projIcc (hσI v).1 (hσI v).2)
      (Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl (hσd v)) ?_
      (hσ.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    exact ((contMDiffOn_projIcc (n := 1) (σ v) (Ioo_subset_Icc_self (hσI v))).contMDiffAt
      (Icc_mem_nhds (hσI v).1 (hσI v).2)).mdifferentiableAt one_ne_zero
  intro q
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (q.1, q.2)) q
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    hasFDerivAt_fst.hasMFDerivAt.prodMk hasFDerivAt_snd.hasMFDerivAt
  exact Manifold.Orientation.PreservesAt.comp (f := fun r : ℝ × ℝ => (r.1, r.2)) (x := q)
    (Manifold.Orientation.Preserves.prodMap hu' hv' (hu.mdifferentiable (by simp))
      (hv.mdifferentiable (by simp)) (q.1, q.2))
    (preserves_id_plane q)
    (((hu.mdifferentiable (by simp)) _).prodMap ((hv.mdifferentiable (by simp)) _))
    hd.mdifferentiableAt

private theorem annulusChart_eq_iff (hσd : ∀ v, 0 < deriv σ v) (hσI : ∀ v, σ v ∈ Ioo (0 : ℝ) 1)
    {p q : ℝ × ℝ} (h : annulusChart σ p = annulusChart σ q) :
    p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine ⟨?_, ?_⟩
  · have h3 := congrArg Subtype.val h2
    rw [annulusChart, annulusChart, Set.projIcc_of_mem _ (Ioo_subset_Icc_self (hσI _)),
      Set.projIcc_of_mem _ (Ioo_subset_Icc_self (hσI _))] at h3
    exact (strictMono_of_deriv_pos hσd).injective h3
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨-m, ?_⟩
    have h3 : 2 * Real.pi * p.1 = 2 * Real.pi * (q.1 + m) := by rw [hm]; ring
    have h4 := mul_left_cancel₀ Real.two_pi_pos.ne' h3
    push_cast
    linarith

private theorem exists_annulusChart_eq (hσ : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), σ v = 1 / 2 + v / 3)
    {p : Circle × Icc (0 : ℝ) 1} (h₀ : 1 / 3 ≤ (p.2 : ℝ)) (h₁ : (p.2 : ℝ) ≤ 2 / 3) :
    ∃ q, annulusChart σ q = p := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
  refine ⟨(t / (2 * Real.pi), 3 * ((p.2 : ℝ) - 1 / 2)), Prod.ext ?_ ?_⟩
  · change Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) = p.1
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht]
  · change Set.projIcc 0 1 zero_le_one (σ (3 * ((p.2 : ℝ) - 1 / 2))) = p.2
    rw [hσ _ ⟨by linarith, by linarith⟩]
    convert Set.projIcc_val zero_le_one p.2 using 2
    ring

/-- In these coordinates the twist of the annulus is the shear. -/
private theorem twist_annulusChart (hσ : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), σ v = 1 / 2 + v / 3)
    (hσd : ∀ v, 0 < deriv σ v) (hσI : ∀ v, σ v ∈ Ioo (0 : ℝ) 1) (q : ℝ × ℝ) :
    AnnulusTwist.twist 1 (annulusChart σ q) = annulusChart σ (Canon.Band.shear 1 q) := by
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσd
  have hstep : AnnulusTwist.profile (σ q.2) = Canon.Band.step q.2 := by
    rcases lt_or_ge q.2 (-(1 / 2)) with h | h
    · have := hmono h
      rw [hσ _ ⟨le_rfl, by norm_num⟩] at this
      rw [AnnulusTwist.profile_of_le (this.le.trans (by norm_num)), Canon.Band.step,
        Real.smoothTransition.zero_of_nonpos (le_sub_iff_add_le.1 (h.le.trans (by norm_num)))]
    rcases lt_or_ge (1 / 2) q.2 with h' | h'
    · have := hmono h'
      rw [hσ _ ⟨by norm_num, le_rfl⟩] at this
      rw [AnnulusTwist.profile_of_ge (le_trans (by norm_num) this.le), Canon.Band.step,
        Real.smoothTransition.one_of_one_le (sub_le_iff_le_add.1 (le_trans (by norm_num) h'.le))]
    · rw [hσ _ ⟨h, h'⟩, AnnulusTwist.profile, Canon.Band.step]
      ring_nf
  refine Prod.ext ?_ rfl
  rw [AnnulusTwist.twist_apply]
  change Circle.exp (2 * Real.pi * q.1) * Circle.exp (2 * Real.pi * 1 *
      AnnulusTwist.profile (Set.projIcc 0 1 zero_le_one (σ q.2) : Icc (0 : ℝ) 1)) =
    Circle.exp (2 * Real.pi * (Canon.Band.shear 1 q).1)
  rw [Set.projIcc_of_mem _ (Ioo_subset_Icc_self (hσI _)), hstep, ← Circle.exp_add,
    Canon.Band.shear]
  congr 1
  push_cast
  ring

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- A Dehn twist about a curve inside an open set `U` is the class of the twist along a
positively oriented band in `U`, off the marked points, with this curve as core. -/
theorem exists_band_of_isDehnTwist {o : Manifold.Orientation I S} {P c U : Set S}
    {φ : Mod o P} (h : IsDehnTwist o P c φ) (hU : IsOpen U) (hc : c ⊆ U) :
    ∃ e : ℝ × ℝ → S, Canon.IsAnnularBand I e ∧
      Canon.IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o.toOther e ∧
      range e ⊆ U ∧ Disjoint (range e) P ∧ range (fun x : ℝ => e (x, 0)) = c ∧
      ∃ f : diffeoGroup o P, (∀ x, (f : S ≃ₜ S) x = Canon.Band.twist e 1 x) ∧
        (QuotientGroup.mk f : Mod o P) = φ := by
  by_contra hG
  obtain ⟨e, f, he, hsm, hor, hP, hcore, hfe, hfo, hφ⟩ := h
  have hbij := AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨α, β, hα, hβ, hαβ, hmid, hin⟩ : ∃ α β : ℝ, 0 ≤ α ∧ 0 < β ∧ α + β ≤ 1 ∧
      α + β * (1 / 2) = 1 / 2 ∧ range (e ∘ AnnulusExtension.rescale α β) ⊆ U := by
    obtain ⟨u, v, -, hv, hu, hhv, hs⟩ := generalized_tube_lemma
      (isCompact_univ (X := Circle)) (isCompact_singleton (x := (⟨1 / 2, by norm_num⟩ :
        Icc (0 : ℝ) 1))) (hU.preimage hsm.continuous) (fun p hp => hc (hcore ▸
          ⟨p, congrArg Subtype.val hp.2, rfl⟩))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv _ (hhv rfl)
    refine ⟨(1 - min ε 1) / 2, min ε 1, by linarith [min_le_right ε 1],
      lt_min hε one_pos, by linarith [min_le_right ε 1], by ring, ?_⟩
    rintro _ ⟨p, rfl⟩
    refine hs ⟨hu (mem_univ _), hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      AnnulusExtension.coe_rescale_snd (div_nonneg (sub_nonneg.2 (min_le_right ε 1)) zero_le_two)
          (lt_min hε one_pos).le
        (le_sub_iff_add_le.1 (half_le_self (sub_nonneg.2 (min_le_right ε 1)))), abs_lt]
    have := min_le_left ε 1
    have := lt_min hε one_pos
    have := p.2.2.1
    have := p.2.2.2
    constructor <;> nlinarith
  obtain ⟨f', hfe', hfo', hmk⟩ :=
    AnnulusExtension.exists_twist_rescale o he.injective hsm hbij hP hfe hfo hα hβ hαβ
  obtain ⟨σ, hσ, hσd, hσI, hσm⟩ := exists_height
  have hr := AnnulusExtension.contMDiff_rescale hα hβ.le hαβ
  have hchart := contMDiff_annulusChart hσ hσI
  have hchart' : AnnulusExtension.rescale α β ∘ annulusChart σ =
      annulusChart fun v => α + β * σ v := by
    funext q
    refine Prod.ext rfl ?_
    change Set.projIcc 0 1 zero_le_one (α + β * (Set.projIcc 0 1 zero_le_one (σ q.2) :
      Icc (0 : ℝ) 1)) = _
    rw [Set.projIcc_of_mem _ (Ioo_subset_Icc_self (hσI _))]
    rfl
  have hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      Canon.Skein.Torus.planeOrientation).Preserves o
      (e ∘ AnnulusExtension.rescale α β ∘ annulusChart σ) := fun q => by
    refine Manifold.Orientation.PreservesAt.comp (hor _) ?_
      (hsm.mdifferentiableAt (by simp)) ((hr.comp hchart).mdifferentiableAt (by simp))
    rw [hchart']
    refine preserves_annulusChart (contDiff_const.add (contDiff_const.mul hσ)) (fun v => ?_)
      (fun v => ⟨add_pos_of_nonneg_of_pos hα (mul_pos hβ (hσI v).1), by nlinarith [(hσI v).2]⟩) q
    rw [(((hσ.differentiable (by simp)) v).hasDerivAt.const_mul β |>.const_add α).deriv]
    exact mul_pos hβ (hσd v)
  have hinj := he.injective.comp (AnnulusExtension.injective_rescale hα hβ hαβ)
  have hband : Canon.IsAnnularBand I (e ∘ AnnulusExtension.rescale α β ∘ annulusChart σ) := by
    refine ⟨hsm.comp (hr.comp hchart), fun x s => ?_, fun p q hpq =>
      annulusChart_eq_iff hσd hσI (hinj hpq),
      AnnulusExtension.bijective_mfderiv_of_preserves hpos⟩
    refine congrArg (fun z => e (AnnulusExtension.rescale α β z)) (Prod.ext ?_ rfl)
    change Circle.exp (2 * Real.pi * (x + 1)) = Circle.exp (2 * Real.pi * x)
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hσ0 : σ 0 = 1 / 2 := by rw [hσm 0 (by norm_num)]; norm_num
  refine hG ?_
  refine ⟨_, hband, ?_, (range_comp_subset_range (annulusChart σ) (e ∘ AnnulusExtension.rescale α β)).trans hin,
    hP.mono_left (range_comp_subset_range _ _), ?_, f', fun x => ?_, hmk.trans hφ⟩
  · have h := ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      Canon.Skein.Torus.planeOrientation).preserves_toOther_iff o _).2 hpos
    rwa [Manifold.Orientation.toOther_ofModel] at h
  · rw [← hcore]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨_, ?_, rfl⟩
      change ((AnnulusExtension.rescale α β (annulusChart σ (x, 0))).2 : ℝ) = 1 / 2
      rw [AnnulusExtension.coe_rescale_snd hα hβ.le hαβ, annulusChart,
        Set.projIcc_of_mem _ (Ioo_subset_Icc_self (hσI _))]
      simpa [hσ0] using hmid
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
      refine ⟨t / (2 * Real.pi), congrArg e (Prod.ext ?_ (Subtype.ext ?_))⟩
      · change Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) = p.1
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht]
      · simp only [comp_apply]
        rw [AnnulusExtension.coe_rescale_snd hα hβ.le hαβ, annulusChart,
          Set.projIcc_of_mem _ (Ioo_subset_Icc_self (hσI _))]
        change α + β * σ 0 = (p.2 : ℝ)
        rw [hσ0, hmid]
        exact (show (p.2 : ℝ) = 1 / 2 from hp).symm
  · by_cases hx : x ∈ range (e ∘ AnnulusExtension.rescale α β ∘ annulusChart σ)
    · obtain ⟨q, rfl⟩ := hx
      rw [Canon.Band.twist_apply hband]
      simp only [comp_apply, hfe', twist_annulusChart hσm hσd hσI]
    · rw [Canon.Band.twist_of_notMem hx]
      by_cases hx' : x ∈ range (e ∘ AnnulusExtension.rescale α β)
      · obtain ⟨p, rfl⟩ := hx'
        have hp : (p.2 : ℝ) < 1 / 3 ∨ 2 / 3 < (p.2 : ℝ) := by
          by_contra hcon
          simp only [not_or, not_lt] at hcon
          obtain ⟨q, rfl⟩ := exists_annulusChart_eq hσm hcon.1 hcon.2
          exact hx ⟨q, rfl⟩
        rw [comp_apply, hfe']
        refine congrArg (fun z => e (AnnulusExtension.rescale α β z)) (Prod.ext ?_ rfl)
        rw [AnnulusTwist.twist_apply]
        rcases hp with hp | hp
        · rw [AnnulusTwist.profile_of_le hp.le]; simp
        · rw [AnnulusTwist.profile_of_ge hp.le]; simp
      · exact hfo' x hx'

end Surface
