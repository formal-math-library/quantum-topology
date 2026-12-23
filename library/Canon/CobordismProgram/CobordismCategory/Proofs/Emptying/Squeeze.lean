import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.SlabMap
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Flat
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Squeezing a regular slab to a product

For `l ∈ [0, 1]` the members are pulled back along the slab map whose factor goes from `1` to the
shrinking profile and whose height goes from the identity to the flat profile.  At `l = 0` nothing
moves, outside the slab nothing ever moves, and at `l = 1` the member near the middle of the slab
is the invariant member with the fibre over the middle point.  When the slab is regular where
`l = 1` the squeezed family is sliced.

## Main definitions

* `CobordismProgram.Emptying.squeeze`: the squeezed member.

## Main results

* `CobordismProgram.Emptying.IsSliced.squeeze`: squeezed families are sliced.
* `CobordismProgram.Emptying.squeeze_zero`, `squeeze_apply_of_le`, `squeeze_one`.
-/

open Set Filter Canon.Bordism
open CobordismProgram.Submanifolds
open scoped Topology InnerProductSpace ContDiff

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {P : Type} [TopologicalSpace P] {v : P → Member D}

section Profiles

variable {a δ : ℝ}

/-- The shrinking profile lies in `[0, 1]`. -/
theorem shrinkProfile_mem_Icc (a δ t : ℝ) : shrinkProfile a δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Beyond the half-width the shrinking profile is stationary. -/
theorem deriv_shrinkProfile_of_le (hδ : 0 < δ) {t : ℝ} (h : δ ≤ |t - a|) :
    deriv (shrinkProfile a δ) t = 0 :=
  IsLocalMax.deriv_eq_zero <| Eventually.of_forall fun x ↦ by
    rw [show shrinkProfile a δ t = 1 from stepAround_eq_one (by linarith) (by linarith) h]
    exact (shrinkProfile_mem_Icc a δ x).2

/-- Within half of the half-width the shrinking profile is stationary. -/
theorem deriv_shrinkProfile_of_lt (hδ : 0 < δ) {t : ℝ} (h : |t - a| ≤ δ / 2) :
    deriv (shrinkProfile a δ) t = 0 :=
  IsLocalMin.deriv_eq_zero <| Eventually.of_forall fun x ↦ by
    rw [show shrinkProfile a δ t = 0 from stepAround_eq_zero (by linarith) h]
    exact (shrinkProfile_mem_Icc a δ x).1

/-- The flat profile increases. -/
theorem deriv_flatProfile_nonneg (hδ : 0 < δ) (t : ℝ) : 0 ≤ deriv (flatProfile a δ) t := by
  set R := δ / 4
  set r := δ / 8
  have hRr : 0 < R ^ 2 - r ^ 2 := by simp only [R, r]; nlinarith [sq_pos_of_pos hδ]
  set u := ((t - a) ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2)
  have hS := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
  have hu : HasDerivAt (fun x ↦ ((x - a) ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2))
      (2 * (t - a) / (R ^ 2 - r ^ 2)) t := by
    simpa using ((((hasDerivAt_id t).sub_const a).pow 2).sub_const (r ^ 2)).div_const
      (R ^ 2 - r ^ 2)
  have h : HasDerivAt (flatProfile a δ) (1 * stepAround a r R t +
      (t - a) * (deriv Real.smoothTransition u * (2 * (t - a) / (R ^ 2 - r ^ 2)))) t :=
    (((hasDerivAt_id' t).sub_const a).mul (hS.comp t hu)).const_add a
  rw [h.deriv]
  have h₁ : 0 ≤ deriv Real.smoothTransition u := Real.smoothTransition.monotone.deriv_nonneg
  have h₂ : 0 ≤ stepAround a r R t := Real.smoothTransition.nonneg _
  have h₃ : 0 ≤ deriv Real.smoothTransition u * (2 * ((t - a) * (t - a)) / (R ^ 2 - r ^ 2)) :=
    mul_nonneg h₁ (div_nonneg (by nlinarith [mul_self_nonneg (t - a)]) hRr.le)
  have h₄ : (t - a) * (deriv Real.smoothTransition u * (2 * (t - a) / (R ^ 2 - r ^ 2))) =
      deriv Real.smoothTransition u * (2 * ((t - a) * (t - a)) / (R ^ 2 - r ^ 2)) := by ring
  rw [one_mul, h₄]
  linarith

/-- Beyond a quarter of the half-width the flat profile is the identity. -/
theorem flatProfile_eq_self (hδ : 0 < δ) {t : ℝ} (h : δ / 4 ≤ |t - a|) :
    flatProfile a δ t = t := by
  rw [flatProfile, stepAround_eq_one (by linarith) (by linarith) h, mul_one, add_sub_cancel]

/-- Beyond a quarter of the half-width the flat profile has slope one. -/
theorem deriv_flatProfile_eq_one (hδ : 0 < δ) {t : ℝ} (h : δ / 4 < |t - a|) :
    deriv (flatProfile a δ) t = 1 := by
  have hev : flatProfile a δ =ᶠ[𝓝 t] fun x ↦ x :=
    ((continuous_id.sub continuous_const).abs.continuousAt.eventually
      (eventually_gt_nhds h)).mono fun x hx ↦ flatProfile_eq_self hδ hx.le
  rw [hev.deriv_eq, deriv_id'']

end Profiles

/-- The slab map at the stage `l`. -/
def squeezeMap (Y : Submodule ℝ E) (τ y₀ : E) (a δ l : ℝ) : E → E :=
  slabMap Y τ y₀ (fun t ↦ 1 - l * (1 - shrinkProfile a δ t))
    fun t ↦ t + l * (flatProfile a δ t - t)

/-- The bundle map at the stage `l`. -/
def squeezeTwist (Y : Submodule ℝ E) (τ y₀ : E) (a δ l : ℝ) (e : E) : E →L[ℝ] E :=
  slabTwist τ (l * deriv (shrinkProfile a δ) ⟪τ, e⟫_ℝ) (offset Y τ y₀ e)

/-- The member squeezed to the stage `l`. -/
def squeeze (Y : Submodule ℝ E) (τ y₀ : E) (a δ l : ℝ) (μ : Member D) : Member D :=
  transfer (squeezeMap Y τ y₀ a δ l ⁻¹' carrier μ) (squeezeMap Y τ y₀ a δ l)
    (squeezeTwist Y τ y₀ a δ l) fun _ ↦ μ

variable {Y : Submodule ℝ E} {τ y₀ : E} {a δ l : ℝ} {μ : Member D} {e : E}

/-- The points of a member squeezed in a slab. -/
theorem mem_carrier_squeeze :
    e ∈ carrier (squeeze Y τ y₀ a δ l μ) ↔ squeezeMap Y τ y₀ a δ l e ∈ carrier μ := by
  rw [squeeze, carrier_transfer (μ := fun _ ↦ μ) (g := squeezeMap Y τ y₀ a δ l)
    (C := squeezeMap Y τ y₀ a δ l ⁻¹' carrier μ) fun _ he ↦ he]
  rfl

/-- At the start the squeeze of the slab is the identity. -/
theorem squeezeMap_zero (e : E) : squeezeMap Y τ y₀ a δ 0 e = e := by
  simp [squeezeMap, slabMap]

/-- At the start the twist is the identity. -/
theorem squeezeTwist_zero (e : E) :
    squeezeTwist Y τ y₀ a δ 0 e = ContinuousLinearMap.id ℝ E := by
  simp [squeezeTwist, slabTwist]

/-- At the stage zero nothing moves. -/
theorem squeeze_zero
    (hμ : ∀ h : e ∈ carrier μ, D.IsAdmissible (tangentSpan (carrier μ) e) ((μ e).get h)) :
    squeeze Y τ y₀ a δ 0 μ e = μ e := by
  refine transfer_eq_self hμ rfl ?_ (squeezeMap_zero e) fun _ v _ ↦ by rw [squeezeTwist_zero]; rfl
  rw [show squeezeMap Y τ y₀ a δ 0 = id from funext squeezeMap_zero]
  rfl

/-- The derivative of the squeeze of the slab. -/
theorem hasFDerivAt_squeezeMap (Y : Submodule ℝ E) (τ y₀ : E) (a δ l : ℝ) (e : E) :
    HasFDerivAt (squeezeMap Y τ y₀ a δ l)
      (slabDeriv Y τ (1 - l * (1 - shrinkProfile a δ ⟪τ, e⟫_ℝ))
        (l * deriv (shrinkProfile a δ) ⟪τ, e⟫_ℝ)
        (1 + l * (deriv (flatProfile a δ) ⟪τ, e⟫_ℝ - 1)) (offset Y τ y₀ e)) e := by
  set t := ⟪τ, e⟫_ℝ
  have h₁ := ((((contDiff_stepAround a (δ / 2) δ).differentiable (by simp) t).hasDerivAt.const_sub
    1).const_mul l).const_sub 1
  have h₂ := (hasDerivAt_id' t).add ((((contDiff_flatProfile a δ).differentiable
    (by simp) t).hasDerivAt.sub (hasDerivAt_id' t)).const_mul l)
  exact hasFDerivAt_slabMap Y τ y₀ (f' := l * deriv (shrinkProfile a δ) t)
    (g' := 1 + l * (deriv (flatProfile a δ) t - 1))
    (h₁.congr_deriv (by simp [shrinkProfile])) h₂

/-- The squeeze of the slab is smooth. -/
theorem contDiff_squeezeMap (Y : Submodule ℝ E) (τ y₀ : E) (a δ : ℝ) :
    ContDiff ℝ ∞ fun x : E × ℝ ↦ squeezeMap Y τ y₀ a δ x.2 x.1 := by
  have ht : ContDiff ℝ ∞ fun x : E × ℝ ↦ ⟪τ, x.1⟫_ℝ := contDiff_const.inner ℝ contDiff_fst
  have ho : ContDiff ℝ ∞ fun x : E × ℝ ↦ offset Y τ y₀ x.1 :=
    ((Y.starProjection.contDiff.comp contDiff_fst).sub (ht.smul contDiff_const)).sub contDiff_const
  have hq : ContDiff ℝ ∞ fun x : E × ℝ ↦ 1 - x.2 * (1 - shrinkProfile a δ ⟪τ, x.1⟫_ℝ) :=
    contDiff_const.sub (contDiff_snd.mul
      (contDiff_const.sub ((contDiff_stepAround a (δ / 2) δ).comp ht)))
  have hs : ContDiff ℝ ∞ fun x : E × ℝ ↦
      ⟪τ, x.1⟫_ℝ + x.2 * (flatProfile a δ ⟪τ, x.1⟫_ℝ - ⟪τ, x.1⟫_ℝ) :=
    ht.add (contDiff_snd.mul (((contDiff_flatProfile a δ).comp ht).sub ht))
  exact (contDiff_fst.add (((hq.pow 2).sub contDiff_const).smul ho)).add
    ((hs.sub ht).smul contDiff_const)

/-- Outside the slab nothing moves. -/
theorem squeeze_apply_of_le (hδ : 0 < δ) (he : δ ≤ |⟪τ, e⟫_ℝ - a|)
    (hμ : ∀ h : e ∈ carrier μ, D.IsAdmissible (tangentSpan (carrier μ) e) ((μ e).get h)) :
    squeeze Y τ y₀ a δ l μ e = μ e := by
  set g := squeezeMap Y τ y₀ a δ l with hg
  have hge : g e = e := by
    simp [hg, squeezeMap, slabMap,
      show shrinkProfile a δ ⟪τ, e⟫_ℝ = 1 from stepAround_eq_one (by linarith) (by linarith) he,
      flatProfile_eq_self hδ (show δ / 4 ≤ |⟪τ, e⟫_ℝ - a| by linarith)]
  have hd : HasFDerivAt g (ContinuousLinearMap.id ℝ E) e := by
    refine (hasFDerivAt_squeezeMap Y τ y₀ a δ l e).congr_fderiv ?_
    rw [deriv_shrinkProfile_of_le hδ he,
      deriv_flatProfile_eq_one hδ (show δ / 4 < |⟪τ, e⟫_ℝ - a| by linarith),
      show shrinkProfile a δ ⟪τ, e⟫_ℝ = 1 from stepAround_eq_one (by linarith) (by linarith) he]
    simp [slabDeriv]
  have hstrict : HasStrictFDerivAt g
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) e :=
    (((contDiff_squeezeMap Y τ y₀ a δ).comp
      (contDiff_id.prodMk (contDiff_const (c := l)))).contDiffAt.hasStrictFDerivAt' hd (by simp))
  have hT : e ∈ carrier μ →
      tangentSpan (g ⁻¹' carrier μ) e = tangentSpan (carrier μ) e := fun he' ↦ by
    refine le_antisymm (Submodule.span_mono fun v hv ↦ ?_) (Submodule.span_mono fun v hv ↦ ?_)
    · have := hd.hasFDerivWithinAt.mapsTo_tangent_cone hv
      rw [hge] at this
      exact tangentConeAt_mono (image_preimage_subset g _) this
    · have hd' : HasFDerivAt (hstrict.localInverse g _ e) (ContinuousLinearMap.id ℝ E) (g e) :=
        hstrict.to_localInverse.hasFDerivAt
      rw [hge] at hd'
      have hev := hstrict.eventually_right_inverse
      rw [hge] at hev
      obtain ⟨U, hU, hUe⟩ := hev.exists_mem
      rw [← tangentConeAt_inter_nhds hU] at hv
      have := hd'.hasFDerivWithinAt.mapsTo_tangent_cone hv
      rw [show hstrict.localInverse g _ e e = e by
        conv_lhs => arg 5; rw [← hge]
        exact hstrict.localInverse_apply_image] at this
      refine tangentConeAt_mono ?_ this
      rintro _ ⟨x, ⟨hx, hxU⟩, rfl⟩
      show g _ ∈ carrier μ
      rwa [hUe x hxU]
  by_cases he' : e ∈ carrier μ
  · have hmem : e ∈ g ⁻¹' carrier μ := by rwa [mem_preimage, hge]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 he'
    have hy' : D.IsAdmissible (tangentSpan (carrier μ) e) y := by simpa [hy] using hμ he'
    rw [squeeze, transfer_of_mem hmem, hT he', ← hg, hge, hy, Option.map_some,
      D.map_congr hy' (L' := ContinuousLinearMap.id ℝ E) fun v hv ↦
        transferMap_apply_of_eqOn (fun w _ ↦ by
          simp [squeezeTwist, slabTwist, deriv_shrinkProfile_of_le hδ he]) hv, D.map_id]
  · rw [squeeze, transfer, if_neg (show e ∉ g ⁻¹' carrier μ by rwa [mem_preimage, hge]),
      eq_none_of_notMem he']

/-- At the stage one the middle of the slab is the invariant member over the middle point. -/
theorem squeeze_one (hδ : 0 < δ) (he : |⟪τ, e⟫_ℝ - a| < δ / 8) :
    squeeze Y τ y₀ a δ 1 μ e = flatten Y (y₀ + a • τ) μ e := by
  have key : ∀ x : E, |⟪τ, x⟫_ℝ - a| < δ / 8 →
      squeezeMap Y τ y₀ a δ 1 x = x - Y.starProjection x + (y₀ + a • τ) := fun x hx ↦ by
    have h₁ : shrinkProfile a δ ⟪τ, x⟫_ℝ = 0 := stepAround_eq_zero (by linarith) (by linarith)
    have h₂ : flatProfile a δ ⟪τ, x⟫_ℝ = a := by
      rw [flatProfile, stepAround_eq_zero (by linarith) hx.le, mul_zero, add_zero]
    simp [squeezeMap, slabMap, offset, h₁, h₂]
    module
  refine transfer_congr ?_ (key e he) ?_ rfl
  · exact eventuallyEq_set.2 (((continuous_const.inner continuous_id).sub
      continuous_const).abs.continuousAt.eventually (eventually_lt_nhds he) |>.mono fun x hx ↦ by
        rw [mem_preimage, mem_preimage, key x hx])
  · simp [squeezeTwist, slabTwist, deriv_shrinkProfile_of_lt hδ (show |⟪τ, e⟫_ℝ - a| ≤ δ / 2 by
      linarith)]

/-- Squeezed families, regular in the slab where the stage is one, are sliced. -/
theorem IsSliced.squeeze (hv : IsSliced D d Y v) (hτ : τ ∈ Y) (hτ₁ : ‖τ‖ = 1) (hy₀ : y₀ ∈ Y)
    (hτy : ⟪τ, y₀⟫_ℝ = 0) (hδ : 0 < δ) (l : C(P, ℝ)) (hl : ∀ s, l s ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ s, l s = 1 → ∀ t, |t - a| ≤ δ → IsRegular Y (y₀ + t • τ) (v s)) :
    IsSliced D d Y fun s ↦ Emptying.squeeze Y τ y₀ a δ (l s) (v s) := by
  have hττ : ⟪τ, τ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hτ₁, one_pow]
  have hPτ : Y.starProjection τ = τ := Submodule.starProjection_eq_self_iff.2 hτ
  have hPy : Y.starProjection y₀ = y₀ := Submodule.starProjection_eq_self_iff.2 hy₀
  have hoY : ∀ e, offset Y τ y₀ e ∈ Y := fun e ↦
    Y.sub_mem (Y.sub_mem (Y.starProjection_apply_mem e) (Y.smul_mem _ hτ)) hy₀
  have hoτ : ∀ e, ⟪τ, offset Y τ y₀ e⟫_ℝ = 0 := fun e ↦ by
    have : ⟪τ, Y.starProjection e⟫_ℝ = ⟪τ, e⟫_ℝ := by
      rw [← Submodule.inner_starProjection_left_eq_right, hPτ]
    simp [offset, inner_sub_right, real_inner_smul_right, this, hτy, hτ₁]
  let g : E × P → E := fun q ↦ squeezeMap Y τ y₀ a δ (l q.2) q.1
  have hg : IsSmoothAlongFibres g univ := IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : E × ℝ ↦ squeezeMap Y τ y₀ a δ x.2 x.1) (contDiff_squeezeMap Y τ y₀ a δ)
    l.continuous univ
  have hd := fun q : E × P ↦ (hasFDerivAt_squeezeMap Y τ y₀ a δ (l q.2) q.1).fderiv
  have hP : ∀ q : E × P, Y.starProjection (g q) = Y.starProjection q.1 +
      ((1 - l q.2 * (1 - shrinkProfile a δ ⟪τ, q.1⟫_ℝ)) ^ 2 - 1) • offset Y τ y₀ q.1 +
        (l q.2 * (flatProfile a δ ⟪τ, q.1⟫_ℝ - ⟪τ, q.1⟫_ℝ)) • τ := fun q ↦ by
    simp [g, squeezeMap, slabMap, hPτ, Submodule.starProjection_eq_self_iff.2 (hoY _)]
  have hq₀ : ∀ s t, 1 - l s * (1 - shrinkProfile a δ t) = 0 → l s = 1 ∧ |t - a| ≤ δ / 2 := by
    intro s t h
    have h₁ := shrinkProfile_mem_Icc a δ t
    have h₂ := hl s
    rcases h₁.1.eq_or_lt with h₀ | h₀
    · refine ⟨by rw [← h₀] at h; linarith, le_of_not_gt fun hlt ↦ ?_⟩
      exact (stepAround_pos (a := a) (by linarith) (by linarith) hlt).ne h₀
    · nlinarith [mul_nonneg (sub_nonneg.2 h₂.2) (sub_nonneg.2 h₁.2)]
  have hfam : IsFamily D d univ fun s ↦ Emptying.squeeze Y τ y₀ a δ (l s) (v s) := by
    refine hv.isFamily.transfer_preimage (f := id)
      (K := fun q : E × P ↦ squeezeTwist Y τ y₀ a δ (l q.2) q.1) hg continuous_id ?_
      (fun q hq ↦ ?_) fun q hq w hw hKw ↦ ?_
    · have hcd : Continuous (deriv (shrinkProfile a δ)) :=
        (contDiff_stepAround a (δ / 2) δ).continuous_deriv (by simp)
      have ho : Continuous (offset Y τ y₀) := (Y.starProjection.continuous.sub
        ((continuous_const.inner continuous_id).smul continuous_const)).sub continuous_const
      refine (Continuous.congr ((continuous_const (y := ContinuousLinearMap.id ℝ E)).add
        ((((l.continuous.comp continuous_snd).mul
          (hcd.comp ((continuous_const (y := τ)).inner continuous_fst))).pow 2).mul
            ((ho.comp continuous_fst).norm.pow 2) |>.smul
              (continuous_const (y := (innerSL ℝ τ).smulRight τ)))) fun q ↦ ?_).continuousOn
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [squeezeTwist, slabTwist, smul_smul, mul_comm]
    · change (fderiv ℝ _ q.1).range ⊔ _ = ⊤
      rw [hd q]
      refine range_slabDeriv_sup_eq_top hτ hτ₁ (hoτ q.1) (fun hne ↦ ?_) fun h0 ↦ ?_
      · rcases (hl q.2).2.eq_or_lt with h₁ | h₁
        · rw [h₁] at hne ⊢
          have : δ / 2 < |⟪τ, q.1⟫_ℝ - a| := lt_of_not_ge fun hle ↦ hne (by
            rw [show shrinkProfile a δ ⟪τ, q.1⟫_ℝ = 0 from stepAround_eq_zero (by linarith) hle]
            ring)
          rw [deriv_flatProfile_eq_one hδ (by linarith)]
          norm_num
        · nlinarith [deriv_flatProfile_nonneg (a := a) hδ ⟪τ, q.1⟫_ℝ, (hl q.2).1]
      · obtain ⟨h₁, h₂⟩ := hq₀ _ _ h0
        refine hreg q.2 h₁ (flatProfile a δ ⟪τ, q.1⟫_ℝ) ?_ _ hq ?_
        · have := abs_flatProfile_sub_le a δ ⟪τ, q.1⟫_ℝ hδ
          have := abs_sub_le (flatProfile a δ ⟪τ, q.1⟫_ℝ) ⟪τ, q.1⟫_ℝ a
          linarith
        · rw [hP q, h0, h₁, one_mul]
          simp [offset]
          module
    · change fderiv ℝ _ q.1 w ∈ _ at hw
      rw [hd q] at hw
      refine eq_zero_of_orthogonal_slabTwist hτ hτ₁ (hoY q.1) (hoτ q.1) ?_ (fun hne ↦ ?_)
        (fun h0 ↦ ?_) hw hKw
      · rcases le_or_gt |⟪τ, q.1⟫_ℝ - a| (δ / 2) with h | h
        · refine .inl ⟨by rw [deriv_shrinkProfile_of_lt hδ h, mul_zero], ?_⟩
          nlinarith [deriv_flatProfile_nonneg (a := a) hδ ⟪τ, q.1⟫_ℝ, (hl q.2).1, (hl q.2).2]
        · exact .inr (by rw [deriv_flatProfile_eq_one hδ (by linarith)]; ring)
      · rcases (hl q.2).2.eq_or_lt with h₁ | h₁
        · rw [h₁] at hne ⊢
          have : δ / 2 < |⟪τ, q.1⟫_ℝ - a| := lt_of_not_ge fun hle ↦ hne (by
            rw [show shrinkProfile a δ ⟪τ, q.1⟫_ℝ = 0 from stepAround_eq_zero (by linarith) hle]
            ring)
          rw [deriv_flatProfile_eq_one hδ (by linarith)]
          norm_num
        · nlinarith [deriv_flatProfile_nonneg (a := a) hδ ⟪τ, q.1⟫_ℝ, (hl q.2).1]
      · obtain ⟨h₁, h₂⟩ := hq₀ _ _ h0
        refine hreg q.2 h₁ (flatProfile a δ ⟪τ, q.1⟫_ℝ) ?_ _ hq ?_
        · have := abs_flatProfile_sub_le a δ ⟪τ, q.1⟫_ℝ hδ
          have := abs_sub_le (flatProfile a δ ⟪τ, q.1⟫_ℝ) ⟪τ, q.1⟫_ℝ a
          linarith
        · rw [hP q, h0, h₁, one_mul]
          simp [offset]
          module
  refine hv.of_map hfam continuous_id (g := fun s e ↦ g (e, s))
    (fun s e he ↦ mem_carrier_squeeze.1 he) (fun s e ↦ ?_) fun s₀ R ↦ ?_
  · rw [hP]
    simp only [g, squeezeMap, slabMap]
    module
  · refine ⟨3 * R + ‖y₀‖ + δ, Eventually.of_forall fun s e he ↦ ?_⟩
    rw [hP]
    have ht : |⟪τ, e⟫_ℝ| ≤ ‖Y.starProjection e‖ := by
      rw [← hPτ, Submodule.inner_starProjection_left_eq_right]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hτ₁, one_mul])
    have ho : ‖offset Y τ y₀ e‖ ≤ 2 * R + ‖y₀‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
      rw [norm_smul, hτ₁, mul_one, Real.norm_eq_abs]
      linarith
    have hq : |(1 - l s * (1 - shrinkProfile a δ ⟪τ, e⟫_ℝ)) ^ 2 - 1| ≤ 1 := by
      have h₁ := shrinkProfile_mem_Icc a δ ⟪τ, e⟫_ℝ
      have h₂ := hl s
      have hq₁ : 0 ≤ 1 - l s * (1 - shrinkProfile a δ ⟪τ, e⟫_ℝ) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h₂.2) (sub_nonneg.2 h₁.2), h₁.1]
      have hq₂ : 0 ≤ l s * (1 - shrinkProfile a δ ⟪τ, e⟫_ℝ) :=
        mul_nonneg h₂.1 (sub_nonneg.2 h₁.2)
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hq₁ hq₂]
    have hσ : |l s * (flatProfile a δ ⟪τ, e⟫_ℝ - ⟪τ, e⟫_ℝ)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (hl s).1]
      nlinarith [abs_flatProfile_sub_le a δ ⟪τ, e⟫_ℝ hδ, (hl s).1, (hl s).2,
        abs_nonneg (flatProfile a δ ⟪τ, e⟫_ℝ - ⟪τ, e⟫_ℝ)]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, hτ₁, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [mul_le_mul hq ho (norm_nonneg _) zero_le_one]

end CobordismProgram.Emptying
