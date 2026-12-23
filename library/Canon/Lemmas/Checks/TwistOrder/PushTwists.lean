/-
The push of a point along a simple loop is a product of two opposite Dehn twists.
-/
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.IntervalCircle
import Canon.Lemmas.Surface.PointPush.Basic
import Canon.Surface.DehnTwist
import Canon.Surface.PointPush

/-!
# Pushes along simple loops

Let the marked point `x₀` lie on the core of an embedded annulus.  To push it once round the core is
to twist about a parallel curve on one side of it and to twist back on the other side.

## Main results

* `Checks.TwistOrder.preserves_rescale`: sub-annuli are oriented like the annulus.
* `Checks.TwistOrder.exists_isPointPush_core`: the push as a product of twists.
-/

open scoped Manifold ContDiff
open Function Set Topology
open Surface Surface.AnnulusExtension

noncomputable section

namespace Checks.TwistOrder

/-- A sub-annulus of the closed annulus is oriented like the annulus. -/
theorem preserves_rescale {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1) :
    (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)) (rescale α β) := by
  let r : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t => (rescale α β (1, t)).2
  have hr : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ r :=
    contMDiff_snd.comp ((contMDiff_rescale hα hβ.le hαβ).comp (contMDiff_const.prodMk contMDiff_id))
  have hval : ∀ t : Icc (0 : ℝ) 1,
      MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t := fun t =>
    (contMDiff_subtypeVal_Icc (n := 1) t).mdifferentiableAt one_ne_zero
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => α + β * t) β t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul β).const_add α
  refine Manifold.Orientation.Preserves.prodMap (g := r)
    (fun x => Manifold.Orientation.preservesAt_id _ x) (fun t => ?_) mdifferentiable_id
    (hr.mdifferentiable (by simp))
  refine (Manifold.Orientation.preserves_subtypeVal_Icc (r t)).of_comp_left ?_ (hval _)
    (hr.mdifferentiable (by simp) t)
  rw [show Subtype.val ∘ r = (fun t : ℝ => α + β * t) ∘ Subtype.val from
    funext fun t => coe_rescale_snd hα hβ.le hαβ (1, t)]
  exact (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hd t) hβ _).comp
    (Manifold.Orientation.preserves_subtypeVal_Icc t)
    (hd t).differentiableAt.mdifferentiableAt (hval t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **The push along the core of an annulus** is a Dehn twist about a parallel curve on one side
followed by an inverse twist on the other side. -/
theorem exists_isPointPush_core (o : Manifold.Orientation I S) {e : Circle × Icc (0 : ℝ) 1 → S}
    (he : IsEmbedding e) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e) {x₀ : S}
    (q : Path x₀ x₀)
    (hq : ∀ t : unitInterval, q t = e (Circle.exp (2 * Real.pi * t), ⟨1 / 2, by norm_num⟩)) :
    ∃ φ ψ : Mod o {x₀}, IsDehnTwist o {x₀} (e '' {p | (p.2 : ℝ) = 1 / 5}) φ ∧
      IsDehnTwist o {x₀} (e '' {p | (p.2 : ℝ) = 4 / 5}) ψ ∧ Commute φ ψ ∧
      Mod.IsPointPush o x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
        (φ * ψ⁻¹) := by
  have hx₀ : x₀ = e (1, ⟨1 / 2, by norm_num⟩) := by
    have h := hq 0
    rwa [q.source, Set.Icc.coe_zero, mul_zero, Circle.exp_zero] at h
  have hbij := bijective_mfderiv_of_preserves hor
  have key : ∀ α : ℝ, 0 ≤ α → α + 2 / 5 ≤ 1 → (α + 2 / 5 < 1 / 2 ∨ 1 / 2 < α) →
      ∃ f : diffeoGroup o {x₀},
        (∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusSpin.rotation (rescaleAngle α (2 / 5) 1) p)) ∧
        (∀ x, x ∉ range e → (f : S ≃ₜ S) x = x) ∧
        IsDehnTwist o {x₀} (e '' {p | (p.2 : ℝ) = α + 2 / 5 * (1 / 2)}) (QuotientGroup.mk f) := by
    intro α hα hα1 hαx
    have hβ : (0 : ℝ) < 2 / 5 := by norm_num
    obtain ⟨F, hF, -, hFe, hFo⟩ := exists_rescale_family o he.injective hsm hbij
      (disjoint_empty _) hα hβ hα1
    have hmem : ((1, ⟨1 / 2, by norm_num⟩) : Circle × Icc (0 : ℝ) 1) ∉
        range (rescale α (2 / 5)) := by
      rintro ⟨p, hp⟩
      have h := coe_rescale_snd hα hβ.le hα1 p
      rw [hp] at h
      have h0 := p.2.2.1
      have h1 := p.2.2.2
      dsimp only at h
      rcases hαx with h' | h' <;> linarith
    have hfix : F 1 x₀ = x₀ := by
      rw [hx₀, hFe, rotation_rescaleAngle_one_of_notMem hβ hmem]
    have hr := contMDiff_rescale hα hβ.le hα1
    refine ⟨⟨F 1, mem_diffeoGroup_singleton_iff.2 ⟨hF 1, hfix⟩⟩, hFe 1, hFo 1,
      e ∘ rescale α (2 / 5), ⟨F 1, mem_diffeoGroup_singleton_iff.2 ⟨hF 1, hfix⟩⟩,
      he.comp (isEmbedding_rescale hα hβ hα1), hsm.comp hr, fun x => ?_, ?_, ?_, fun p => ?_,
      fun x hx => ?_, rfl⟩
    · exact (hor _).comp (preserves_rescale hα hβ hα1 x) (hsm.mdifferentiableAt (by simp))
        (hr.mdifferentiableAt (by simp))
    · rw [disjoint_singleton_right, hx₀]
      rintro ⟨p, hp⟩
      exact hmem ⟨p, he.injective hp⟩
    · rw [image_comp, rescale_image hα hβ hα1 (by norm_num) (by norm_num)]
    · exact (hFe 1 _).trans (congrArg e (rotation_rescaleAngle_one hα hβ hα1 p))
    · by_cases hxe : x ∈ range e
      · obtain ⟨p, rfl⟩ := hxe
        exact (hFe 1 _).trans (congrArg e (rotation_rescaleAngle_one_of_notMem hβ
          fun ⟨p', hp'⟩ => hx ⟨p', congrArg e hp'⟩))
      · exact hFo 1 x hxe
  obtain ⟨f, hfe, hfo, hf⟩ := key 0 le_rfl (by norm_num) (.inl (by norm_num))
  obtain ⟨g, hge, hgo, hg⟩ := key (3 / 5) (by norm_num) (by norm_num) (.inr (by norm_num))
  rw [show (0 : ℝ) + 2 / 5 * (1 / 2) = 1 / 5 by norm_num] at hf
  rw [show (3 / 5 : ℝ) + 2 / 5 * (1 / 2) = 4 / 5 by norm_num] at hg
  set θ := rescaleAngle 0 (2 / 5) 1
  set η := rescaleAngle (3 / 5) (2 / 5) 1
  have hcomm : f * g = g * f := by
    refine Subtype.ext (Homeomorph.ext fun x => ?_)
    change (f : S ≃ₜ S) ((g : S ≃ₜ S) x) = (g : S ≃ₜ S) ((f : S ≃ₜ S) x)
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [hge, hfe, hfe, hge, ← Homeomorph.mul_apply, ← Homeomorph.mul_apply,
        ← AnnulusSpin.rotation_add, ← AnnulusSpin.rotation_add, add_comm]
    · rw [hgo x hx, hfo x hx, hgo x hx]
  refine ⟨_, _, hf, hg, congrArg QuotientGroup.mk hcomm, ?_⟩
  -- the isotopy that turns the core
  have hθ : ∀ s : ℝ, θ s = 2 * Real.pi * AnnulusTwist.profile (s / (2 / 5)) := fun s => by
    show 2 * Real.pi * ((1 - 1) * AnnulusTwist.profile s +
      1 * AnnulusTwist.profile ((s - 0) / (2 / 5))) = _
    rw [sub_self, zero_mul, zero_add, one_mul, sub_zero]
  have hη : ∀ s : ℝ, η s = 2 * Real.pi * AnnulusTwist.profile ((s - 3 / 5) / (2 / 5)) := fun s => by
    show 2 * Real.pi * ((1 - 1) * AnnulusTwist.profile s +
      1 * AnnulusTwist.profile ((s - 3 / 5) / (2 / 5))) = _
    rw [sub_self, zero_mul, zero_add, one_mul]
  have hs : ∀ α : ℝ, ContDiff ℝ ∞ fun s => rescaleAngle α (2 / 5) 1 s := fun α =>
    (contDiff_rescaleAngle α (2 / 5)).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨F, hF, hFs, hFe, hFo⟩ := exists_rotation_family o he.injective hsm hbij
    (disjoint_empty _) (a := 2 / 15) (b := 13 / 15) (by norm_num) (by norm_num)
    (Θ := fun τ => τ • (θ - η))
    (contDiff_fst.mul (((hs 0).sub (hs (3 / 5))).comp contDiff_snd))
    (fun τ s hs => by
      rw [ContinuousMap.smul_apply, ContinuousMap.sub_apply, hθ, hη,
        AnnulusTwist.profile_of_le (by linarith), AnnulusTwist.profile_of_le (by linarith),
        sub_self, smul_zero, Circle.exp_zero])
    (fun τ s hs => by
      rw [ContinuousMap.smul_apply, ContinuousMap.sub_apply, hθ, hη,
        AnnulusTwist.profile_of_ge (by linarith), AnnulusTwist.profile_of_ge (by linarith),
        sub_self, smul_zero, Circle.exp_zero])
  have hF0 : F 0 = 1 := Homeomorph.ext fun x => by
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [hFe, zero_smul, AnnulusSpin.rotation_zero]
      rfl
    · exact hFo 0 x hx
  have hF1 : F 1 = (f * g⁻¹ : diffeoGroup o {x₀}) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, eq_mul_inv_iff_mul_eq]
    refine Homeomorph.ext fun x => ?_
    change F 1 ((g : S ≃ₜ S) x) = (f : S ≃ₜ S) x
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [hge, hFe, hfe, one_smul, ← Homeomorph.mul_apply, ← AnnulusSpin.rotation_add,
        sub_add_cancel]
    · rw [hgo x hx, hFo 1 x hx, hfo x hx]
  refine ⟨F, hF, hFs, hF0, hF1 ▸ (f * g⁻¹).2, q, fun t => ?_, ?_, rfl⟩
  · rw [hq, hx₀, hFe, AnnulusSpin.rotation_apply]
    refine congrArg e (Prod.ext ?_ rfl)
    dsimp only
    rw [one_mul, ContinuousMap.smul_apply, ContinuousMap.sub_apply, hθ, hη,
      AnnulusTwist.profile_of_ge (by norm_num), AnnulusTwist.profile_of_le (by norm_num), mul_zero,
      mul_one, sub_zero, smul_eq_mul, mul_comm]
  · exact congrArg QuotientGroup.mk (Subtype.ext hF1)

end Checks.TwistOrder

end
