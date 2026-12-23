/-
Operators on the triangle with a small exponential weight at the three ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleSpaces
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperator
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness

/-!
# The weight on the operators of the triangle

Conjugated by `e^{δW}`, `W` the weight of the three ends, an operator changes by `δ` times a
bounded term of order zero, the product of the scale and the derivative of `W` in the complex
structure, and a good right-hand side by a factor that tends to one in `L^p`.  So an operator
bordered to a bijection by good vectors and bounded forms stays so with a small weight.

## Main definitions

* `FarFloer.Signs.slopeTerm`: the term of order zero of the weight.
* `FarFloer.Signs.weightedTriangleTarget`: the weighted right-hand sides.

## Main results

* `FarFloer.Signs.exists_bordered_forms`: borders by good vectors and separating forms.
* `FarFloer.Signs.isPuncturedTerm_slopeTerm`: the term is bounded.
* `FarFloer.Signs.eventually_weightedTriangleTarget`: the weighted right-hand sides converge.
-/

open Set Filter MeasureTheory Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence
open scoped ContDiff Real Topology ENNReal

noncomputable section

namespace FarFloer.Signs

/-- **Borders by good vectors and separating forms.** -/
theorem exists_bordered_forms {W E T : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [AddCommGroup T]
    [Module ℝ T] {T0 : Submodule ℝ T} (tgt : T0 →ₗ[ℝ] E) (htgt : Function.Injective tgt)
    (hdense : DenseRange tgt) {L : W →L[ℝ] E} (hL : L.IsFredholm) (Q : Set (W →L[ℝ] ℝ))
    (hsep : ∀ w : W, (∀ q ∈ Q, q w = 0) → w = 0) :
    ∃ (m n : ℕ) (ψ : Fin m → T0) (ℓ : Fin n → W →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin m) ℝ),
      (∀ i, ℓ i ∈ Q) ∧ Function.Bijective (bordered L (fun j => tgt (ψ j)) ℓ M) := by
  set U : Submodule ℝ W := Submodule.comap L.toLinearMap (LinearMap.range tgt)
  set D : W → T := fun v => ((Function.invFun tgt (L v) : T0) : T)
  have hinv : ∀ v : U, tgt (Function.invFun tgt (L v)) = L v := fun v => Function.invFun_eq v.2
  let R : Realisation U T0 ((fun q : W →L[ℝ] ℝ => (q : W → ℝ)) '' Q) W E :=
    { emb := U.subtype
      tgt := tgt
      emb_injective := U.injective_subtype
      tgt_injective := htgt
      denseRange_tgt := hdense
      exists_form := fun _ ⟨q, _, hq⟩ => ⟨q, fun _ => by rw [← hq]; rfl⟩
      forms_separate := fun v h => Subtype.ext (hsep v fun q hq => h _ ⟨q, hq, rfl⟩) }
  have hR : R.Realises D L :=
    { isLinearMap :=
        ⟨fun v v' => congrArg Subtype.val (htgt (by
            rw [hinv, map_add, hinv, hinv, Submodule.coe_add, map_add]) :
              Function.invFun tgt (L (v + v' : U)) =
                Function.invFun tgt (L v) + Function.invFun tgt (L v')),
          fun c v => congrArg Subtype.val (htgt (by
            rw [hinv, map_smul, hinv, Submodule.coe_smul, map_smul]) :
              Function.invFun tgt (L (c • v : U)) = c • Function.invFun tgt (L v))⟩
      mapsTo := fun v => Subtype.coe_prop _
      comm := fun v => (hinv v).symm
      regular := fun v g hv => ⟨⟨v, ⟨g, hv.symm⟩⟩, rfl⟩ }
  obtain ⟨b, hb⟩ := R.exists_framing hR hL
  choose q hqQ hq using hb.2.1
  exact ⟨b.m, b.n, fun j => ⟨b.ψ j, hb.1 j⟩, q, b.M, hqQ,
    (R.isFraming_iff hR hL b hb.1 hb.2.1 q fun i v => (congrFun (hq i) v).symm).1 hb⟩

variable {d : ℕ}

/-- A smooth field with bounded derivatives at the three ends is bounded. -/
theorem exists_bound_of_ends {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    (hf : ContinuousOn f triangleStrip)
    (hs : ∀ σ : ℤˣ, ∃ T, HasBoundedDerivs (f ∘ Transverse.endMap σ) T)
    (hc : ∃ T, HasBoundedDerivs ((f ∘ cornerPoint) ∘ Transverse.endMap (-1)) T) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ triangleStrip, ‖f x‖ ≤ C := by
  obtain ⟨T₁, h₁⟩ := hs 1
  obtain ⟨T₂, h₂⟩ := hs (-1)
  obtain ⟨T₃, h₃⟩ := hc
  obtain ⟨C₁, hC₁⟩ := h₁.2 0
  obtain ⟨C₂, hC₂⟩ := h₂.2 0
  obtain ⟨C₃, hC₃⟩ := h₃.2 0
  obtain ⟨S, hS, hSs, hcases⟩ := triangle_cases (max T₁ (max T₂ T₃))
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (hf.mono hSs)
  refine ⟨max 0 (max D (max C₁ (max C₂ C₃))), le_max_left _ _, fun x hx => ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  rcases hcases x hx with hm | ht | ⟨q, hq, hq0, hqT, rfl⟩
  · exact (hD x hm).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rcases le_abs.1 (le_refl |x.2|) with h | h
    · have hb := hC₁ (Transverse.endMap 1 x) ⟨(Transverse.endMap_mem_strip 1 hx.1).1, by
        simp [Transverse.endMap_apply]
        exact ((le_max_left _ _).trans ht).trans h⟩
      rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, Transverse.endMap_endMap] at hb
      exact hb.trans (le_max_left _ _)
    · have hb := hC₂ (Transverse.endMap (-1) x) ⟨(Transverse.endMap_mem_strip (-1) hx.1).1, by
        simp [Transverse.endMap_apply]
        exact (((le_max_left _ _).trans (le_max_right _ _)).trans ht).trans h⟩
      rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, Transverse.endMap_endMap] at hb
      exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hb := hC₃ (Transverse.endMap (-1) q) ⟨(Transverse.endMap_mem_strip (-1) hq).1, by
      simp [Transverse.endMap_apply]
      linarith [(le_max_right T₂ T₃).trans (le_max_right T₁ (max T₂ T₃))]⟩
    rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, Transverse.endMap_endMap] at hb
    exact hb.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

/-- The term of order zero of the weight: `-σ (∂W/∂s + A ∂W/∂t)`. -/
def slopeTerm (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  -(Punctured.scale ({0} : Finset ℝ) x •
    (fderiv ℝ endWeight x (1, 0) • ContinuousLinearMap.id ℝ (Fin d → ℂ) +
      fderiv ℝ endWeight x (0, 1) • A x))

/-- The scaled derivative of the weight is bounded in the open strip. -/
theorem scale_mul_norm_fderiv_endWeight_le {x : ℝ × ℝ} (hx : x ∈ openStrip) :
    Punctured.scale ({0} : Finset ℝ) x * ‖fderiv ℝ endWeight x‖ ≤ 3 := by
  set z := equivRealProdCLM.symm x
  have hz : z ∈ complexStrip :=
    mem_interior_strip_iff.1 (Punctured.interior_strip_eq_openStrip.symm ▸ hx)
  have hh : cornerHeight =ᶠ[𝓝 x] fun y => (holoMap (cornerMap 0) y).2 :=
    Eventually.of_forall fun y => by
      simp [holoMap, equivRealProdCLM_apply, im_cornerMap, cornerExp_zero, cornerHeight]
  have hd : HasFDerivAt cornerHeight
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (planeMul (cornerDeriv 0 z))) x :=
    (hasFDerivAt_snd.comp x (hasFDerivAt_holoMap
      (hasDerivAt_cornerMap hz))).congr_of_eventuallyEq hh
  have hW : HasFDerivAt endWeight
      (Transverse.timeSlope x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        Transverse.timeSlope (cornerHeight x) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (planeMul (cornerDeriv 0 z))) x :=
    ((Transverse.hasDerivAt_timeWeight x.2).comp_hasFDerivAt x
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).add
      ((Transverse.hasDerivAt_timeWeight (cornerHeight x)).comp_hasFDerivAt x hd)
  obtain ⟨hσ, hσ1, hσu⟩ := Punctured.scale_spec ({0} : Finset ℝ) x
  have hk : Punctured.scale ({0} : Finset ℝ) x * ‖cornerDeriv 0 z‖ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hσ.le) hσu.le
    refine Real.le_sqrt_of_sq_le ?_
    rw [puncturedDensity, Finset.sum_singleton]
    linarith
  rw [hW.fderiv]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hσ.le).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := (mul_le_of_le_one_left (norm_nonneg (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (Transverse.abs_timeSlope_le x.2)).trans (ContinuousLinearMap.norm_snd_le _ _ _)
  have h2 : |Transverse.timeSlope (cornerHeight x)| *
      ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (planeMul (cornerDeriv 0 z))‖ ≤
        2 * ‖cornerDeriv 0 z‖ :=
    (mul_le_of_le_one_left (norm_nonneg _) (Transverse.abs_timeSlope_le _)).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans
          (Punctured.norm_planeMul_le _)))
  nlinarith

/-- **The term is bounded.** -/
theorem isPuncturedTerm_slopeTerm {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A triangleStrip) {C : ℝ} (hC : ∀ x ∈ triangleStrip, ‖A x‖ ≤ C) :
    Punctured.IsPuncturedTerm (slopeTerm A) := by
  rw [show Punctured.IsPuncturedTerm (slopeTerm A) ↔ _ from
    ⟨fun h => And.intro h.1 h.2, fun h => ⟨h.1, h.2⟩⟩, Punctured.interior_strip_eq_openStrip]
  have hW : ∀ x ∈ openStrip, ContinuousAt (fderiv ℝ endWeight) x := fun x hx =>
    (contDiffAt_endWeight (openStrip_subset_triangleStrip hx)).continuousAt_fderiv (by simp)
  have hσc : ContinuousOn (Punctured.scale ({0} : Finset ℝ)) openStrip := by
    have hden := Punctured.continuousOn_puncturedDensity (C := ({0} : Finset ℝ))
    rw [puncturedStrip_zero] at hden
    exact (Real.continuous_sqrt.comp_continuousOn (hden.mono openStrip_subset_triangleStrip)).inv₀
      fun x _ => (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_puncturedDensity _ x))).ne'
  refine ⟨(hσc.smul ((ContinuousOn.smul (f := fun x => fderiv ℝ endWeight x (1, 0))
    (fun x hx => ((hW x hx).clm_apply continuousAt_const).continuousWithinAt)
    continuousOn_const).add (ContinuousOn.smul (f := fun x => fderiv ℝ endWeight x (0, 1))
      (fun x hx => ((hW x hx).clm_apply continuousAt_const).continuousWithinAt)
      (hA.mono openStrip_subset_triangleStrip)))).neg, 3 * (1 + |C|), fun x hx => ?_⟩
  have hA' := (hC x (openStrip_subset_triangleStrip hx)).trans (le_abs_self C)
  have hv : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖fderiv ℝ endWeight x v‖ ≤ ‖fderiv ℝ endWeight x‖ :=
    fun v hv => ((fderiv ℝ endWeight x).le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hid : ‖ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [slopeTerm, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Punctured.scale_spec _ x).1]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Punctured.scale_spec _ x).1.le)
    (show Punctured.scale ({0} : Finset ℝ) x * (‖fderiv ℝ endWeight x‖ * (1 + |C|)) ≤ _ from by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (scale_mul_norm_fderiv_endWeight_le hx) (by positivity))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, mul_add]
  exact add_le_add (mul_le_mul (hv _ (by simp [Prod.norm_def])) hid (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (hv _ (by simp [Prod.norm_def])) hA' (norm_nonneg _) (norm_nonneg _))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

open Classical in
/-- A right-hand side times the quotient and `e^{δW}` in `L^p`; zero if it is not there. -/
def weightedTriangleTarget (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) (f : ℝ × ℝ → Fin d → ℂ) :
    Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) :=
  if h : MemLp (fun x => (Real.exp (δ * endWeight x) * scaleRatio x) • f x) p
      (puncturedMeasure ({0} : Finset ℝ)) then h.toLp _ else 0

/-- **For small weights** the weighted right-hand side is the multiple, and it tends to the
right-hand side. -/
theorem eventually_weightedTriangleTarget (hp' : p ≠ ⊤) (f : triangleTargetSubmodule d) :
    (∀ᶠ δ : ℝ in 𝓝[>] 0, ⇑(weightedTriangleTarget p δ (f : ℝ × ℝ → Fin d → ℂ))
        =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
      fun x => (Real.exp (δ * endWeight x) * scaleRatio x) • (f : ℝ × ℝ → Fin d → ℂ) x) ∧
    Tendsto (fun δ : ℝ => weightedTriangleTarget p δ (f : ℝ × ℝ → Fin d → ℂ)) (𝓝[>] 0)
      (𝓝 (triangleTargetEmb hp' f)) := by
  obtain ⟨k, hk, K, hK⟩ := exists_le_exp_endWeight f.2
  obtain ⟨M, hM⟩ := exists_scaleRatio_le
  set fv := (f : ℝ × ℝ → Fin d → ℂ)
  set g : ℝ × ℝ → ℝ := fun x => |M| * |K| * (4 / k) * Real.exp (-(k / 2) * endWeight x)
  have hg : MemLp g p (puncturedMeasure ({0} : Finset ℝ)) :=
    memLp_exp_endWeight (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp' (half_pos hk) _
  have hW0 : ∀ x, 0 ≤ endWeight x := fun x => (abs_nonneg _).trans (le_endWeight x).1
  -- the difference is dominated
  have hdom : ∀ δ ∈ Ioo (0 : ℝ) (k / 4), ∀ x ∈ openStrip,
      ‖(Real.exp (δ * endWeight x) * scaleRatio x) • fv x - scaleRatio x • fv x‖ ≤ δ * g x := by
    intro δ hδ x hx
    have hx' := openStrip_subset_triangleStrip hx
    set a := δ * endWeight x
    have ha : 0 ≤ a := mul_nonneg hδ.1.le (hW0 x)
    have hexp : |Real.exp a - 1| ≤ a * Real.exp a := by
      rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp ha))]
      have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (Real.exp_nonneg a)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
      nlinarith
    have hpoly : endWeight x ≤ 4 / k * Real.exp (k / 4 * endWeight x) := by
      have h5 := Real.add_one_le_exp (k / 4 * endWeight x)
      have h6 : 4 / k * (k / 4 * endWeight x) = endWeight x := by field_simp
      nlinarith [show (0 : ℝ) < 4 / k from by positivity]
    have hsr := scaleRatio_pos hx'
    rw [← sub_smul, norm_smul, Real.norm_eq_abs,
      show Real.exp a * scaleRatio x - scaleRatio x = scaleRatio x * (Real.exp a - 1) by ring,
      abs_mul, abs_of_pos hsr]
    calc scaleRatio x * |Real.exp a - 1| * ‖fv x‖
        ≤ |M| * (δ * (4 / k * Real.exp (k / 4 * endWeight x)) * Real.exp (k / 4 * endWeight x)) *
            (|K| * Real.exp (-k * endWeight x)) := by
          refine mul_le_mul (mul_le_mul ((hM x hx').trans (le_abs_self M)) (hexp.trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hpoly hδ.1.le)
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hδ.2.le (hW0 x)))
              (Real.exp_nonneg _) (mul_nonneg hδ.1.le ((hW0 x).trans hpoly))))
            (abs_nonneg _) (abs_nonneg _))
            ((hK x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg _)))
            (norm_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg
              (mul_nonneg hδ.1.le ((hW0 x).trans hpoly)) (Real.exp_nonneg _)))
      _ = δ * g x := by
          show _ = δ * (|M| * |K| * (4 / k) * Real.exp (-(k / 2) * endWeight x))
          rw [show -(k / 2) * endWeight x =
              k / 4 * endWeight x + k / 4 * endWeight x + -k * endWeight x by ring,
            Real.exp_add, Real.exp_add]
          ring
  -- membership
  have hW : AEStronglyMeasurable (fun x => endWeight x) (puncturedMeasure ({0} : Finset ℝ)) := by
    have := contDiff_halfPlanePoint.continuous
    have : Measurable endWeight := by
      unfold endWeight cornerHeight Transverse.timeWeight
      fun_prop
    exact this.aestronglyMeasurable
  have hmem : ∀ δ ∈ Ioo (0 : ℝ) (k / 4), MemLp
      (fun x => (Real.exp (δ * endWeight x) * scaleRatio x) • fv x) p
        (puncturedMeasure ({0} : Finset ℝ)) := by
    intro δ hδ
    have h0 := memLp_scaleRatio_smul (p := p) hp' f.2
    have hsm : AEStronglyMeasurable
        (fun x => (Real.exp (δ * endWeight x) * scaleRatio x) • fv x)
          (puncturedMeasure ({0} : Finset ℝ)) := by
      refine ((Real.continuous_exp.comp_aestronglyMeasurable (hW.const_mul δ)).smul h0.1).congr
        (Eventually.of_forall fun x => ?_)
      exact (mul_smul (Real.exp (δ * endWeight x)) (scaleRatio x) (fv x)).symm
    have hdiff : MemLp (fun x => (Real.exp (δ * endWeight x) * scaleRatio x) • fv x -
        scaleRatio x • fv x) p (puncturedMeasure ({0} : Finset ℝ)) :=
      (hg.const_mul δ).mono (hsm.sub h0.1) (ae_mem_openStrip.mono fun x hx =>
        (hdom δ hδ x hx).trans (Real.le_norm_self _))
    exact (hdiff.add h0).ae_eq (Eventually.of_forall fun x => sub_add_cancel _ _)
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ⇑(weightedTriangleTarget p δ fv)
      =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
        fun x => (Real.exp (δ * endWeight x) * scaleRatio x) • fv x := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < k / 4 by positivity)] with δ hδ
    rw [weightedTriangleTarget, dif_pos (hmem δ hδ)]
    exact MemLp.coeFn_toLp _
  refine ⟨hev, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
    fun δ => norm_nonneg (weightedTriangleTarget p δ fv - triangleTargetEmb hp' f)) ?_
      ((((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const
        ‖hg.toLp g‖).trans_eq (by simp)))⟩
  filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < k / 4 by positivity)] with δ hδe hδ
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (weightedTriangleTarget p δ fv) (triangleTargetEmb hp' f),
    hδe, triangleTargetEmb_ae_eq (p := p) hp' f, hg.coeFn_toLp, ae_mem_openStrip]
    with x h₁ h₂ h₃ h₄ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄]
  exact (hdom δ hδ x hx).trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hδ.1.le)

end FarFloer.Signs
