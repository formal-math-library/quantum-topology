/-
Complete ends that flare out have infinite volume.
-/
import Canon.Lemmas.DehnSurgeryCompleteness.CuspVolume
import Canon.Lemmas.DehnSurgeryCompleteness.LiftedHolonomy
import Canon.Lemmas.DehnSurgeryCompleteness.LiftedPaths
import Canon.Lemmas.Hyperbolic.CyclicCovolume

/-!
# Ends that flare out have infinite volume

Let a hyperbolic structure be complete near an end, as a metric space, and let the holonomy of the
end permute the vertical lines of hyperbolic 3-space and keep a function with value `w z / t ^ 2` at
the point with complex coordinate `z` and height `t`. So it is for `w = 1` if the holonomy keeps the
heights, and for `w = |z| ^ 2` if it translates along the vertical geodesic over `0` and rotates
about it. Suppose that near the end this function has a value greater than all its values on the
boundary of a neighbourhood of the end. It grows downwards, so the vertical lines near this point
can be followed downwards for ever without meeting this boundary, and they fill a set of infinite
volume: the end flares out. Hence the function is bounded near the end if the volume is finite.

## Main definition

* `ComparisonTheorems.CompleteEnd.verticalGroup`: the isometries that permute the vertical lines and keep
  such a function.

## Main results

* `ComparisonTheorems.CompleteEnd.exists_coverMeasure_eq_top`: the set of infinite volume.
* `ComparisonTheorems.CompleteEnd.exists_forall_le_mul_sq`: the bound if the volume is finite.
-/

open Set Topology Filter MeasureTheory
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups Pointwise

noncomputable section

namespace ComparisonTheorems.CompleteEnd

/-- The group of the isometries that permute the vertical lines of the coordinate `k`, with a
translation of the logarithm of the height, and keep the function with value `w z / t ^ 2` at the
point with complex coordinate `z` and height `t`. -/
def verticalGroup (k : SL(2, ℂ)) (w : ℂ → ℝ) :
    Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) where
  carrier := {f | ∀ z, ∃ z' r, w z' = Real.exp r ^ 2 * w z ∧
    ∀ u, f (point k (z, u)) = point k (z', u + r)}
  mul_mem' {f f'} hf hf' z := by
    obtain ⟨z', r', hw', hz'⟩ := hf' z
    obtain ⟨z'', r, hw, hz''⟩ := hf z'
    refine ⟨z'', r' + r, ?_, fun u => ?_⟩
    · rw [hw, hw', Real.exp_add]
      ring
    · rw [IsometryEquiv.mul_apply, hz', hz'', add_assoc]
  one_mem' z := ⟨z, 0, by simp, fun u => by simp⟩
  inv_mem' {f} hf z := by
    obtain ⟨x, hx⟩ : ∃ x, point k x = f⁻¹ (point k (z, 0)) := (pointHomeomorph k).surjective _
    obtain ⟨z', r, hw, hz'⟩ := hf x.1
    have h1 : point k (z, 0) = point k (z', x.2 + r) := by
      rw [← hz']
      exact ((congrArg f hx).trans (f.apply_symm_apply _)).symm
    obtain ⟨rfl, h2⟩ := Prod.mk.inj ((pointHomeomorph k).injective h1)
    refine ⟨x.1, -r, ?_, fun u => f.injective ?_⟩
    · rw [hw, ← mul_assoc, ← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow,
        one_mul]
    · rw [IsometryEquiv.apply_inv_self, hz', neg_add_cancel_right]

/-- The part of hyperbolic space below a height over an open set has infinite volume. -/
theorem volume_image_point_eq_top (k : SL(2, ℂ)) {A : Set ℂ} (hA : IsOpen A) (hA' : A.Nonempty)
    (u : ℝ) : volume (point k '' (A ×ˢ Iio u)) = ⊤ := by
  have h1 : point k '' (A ×ˢ Iio u) = moebius k '' (point 1 '' (A ×ˢ Iio u)) := by
    rw [image_image]
    exact image_congr fun x _ => by rw [point, point, one_smul, moebius_apply]
  have ho : IsOpen (point 1 '' (A ×ˢ Iio u)) :=
    (pointHomeomorph 1).isOpenMap _ (hA.prod isOpen_Iio)
  rw [h1, volume_image_isometryEquiv]
  by_contra hne
  have h2 : raise ⁻¹' (point 1 '' (A ×ˢ Iio u)) ⊆ point 1 '' (A ×ˢ Iio u) := by
    rintro p ⟨x, hx, hxp⟩
    refine ⟨(p.z, Real.log p.t), ?_, ?_⟩
    · have hz := congrArg Hyperbolic.UpperHalfSpace.z hxp
      have ht := congrArg Hyperbolic.UpperHalfSpace.t hxp
      simp only [point, one_smul, mk_z, mk_t, raise_z, raise_t] at hz ht
      refine ⟨hz ▸ hx.1, ?_⟩
      have h3 : Real.log p.t < x.2 := by
        rw [Real.log_lt_iff_lt_exp p.t_pos, ht]
        linarith [p.t_pos]
      exact h3.trans hx.2
    · simp only [point, one_smul]
      exact Hyperbolic.UpperHalfSpace.ext rfl (Real.exp_log p.t_pos)
  have h3 := measure_mono (μ := volume) h2
  rw [volume_preimage_raise ho.measurableSet] at h3
  have h4 : volume (point 1 '' (A ×ˢ Iio u)) ≠ 0 :=
    (ho.measure_pos volume ((hA'.prod nonempty_Iio).image _)).ne'
  refine absurd ((ENNReal.mul_le_mul_iff_left h4 hne).1 (h3.trans_eq (one_mul _).symm)) ?_
  norm_num

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g k : SL(2, ℂ)} {z₁ z₂ : ℂ}

/-- **An end that flares out has infinite volume.** Let a hyperbolic structure be complete near a
cusp, and let the holonomies of a group `H` keep the function `w z / t ^ 2`. If this function has a
greater value at the developed image of some point above the height `T` than at those of the points
of this height, then the points above this height contain a set of infinite volume that is disjoint
from its translates by the elements of `H`. -/
theorem exists_coverMeasure_eq_top (h : P.IsCompleteNear m l) (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p) {T : ℝ} (hT : 0 < T)
    {w : ℂ → ℝ} (hw : Continuous w) {M : ℝ} (hM : 0 ≤ M)
    (hwM : ∀ p, (g⁻¹ • p).t = T → ∀ x, P.dev p = point k x → w x.1 ≤ M * Real.exp x.2 ^ 2)
    {H : Subgroup S.Γ} (hH : ∀ γ ∈ H, P.hol γ ∈ verticalGroup k w)
    {p₁ : Hyperbolic.UpperHalfSpace} {x₁ : ℂ × ℝ} (hp₁ : T < (g⁻¹ • p₁).t)
    (hd : P.dev p₁ = point k x₁) (hx₁ : M * Real.exp x₁.2 ^ 2 < w x₁.1) :
    ∃ B, MeasurableSet B ∧ (∀ q ∈ B, T < (g⁻¹ • q).t) ∧
      (∀ γ ∈ H, γ ≠ 1 → Disjoint (γ • B) B) ∧
        Published2.DevelopedVolume.coverMeasure P B = ⊤ := by
  have hinj : Function.Injective (point k) := (pointHomeomorph k).injective
  obtain ⟨U, hU, hUγ⟩ := S.proj_isQuotientCoveringMap.disjoint p₁
  obtain ⟨e, hpe, he⟩ := Checks.MetricCompleteness.isLocalHomeomorph_dev P p₁
  have hpx : point k x₁ ∈ e.target := by
    rw [← hd, he]
    exact e.map_source hpe
  have hex : e.symm (point k x₁) = p₁ := by rw [← hd, he, e.left_inv hpe]
  have hnhds : {x | point k x ∈ e.target ∧ e.symm (point k x) ∈ U ∧
      M * Real.exp x.2 ^ 2 < w x.1} ∈ 𝓝 x₁ := by
    refine inter_mem ((continuous_point k).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds hpx)) (inter_mem (((e.continuousAt_symm hpx).comp
        (continuous_point k).continuousAt).preimage_mem_nhds ?_) ?_)
    · exact (congrArg (U ∈ 𝓝 ·) hex).mpr hU
    · exact (isOpen_lt (f := fun x : ℂ × ℝ => M * Real.exp x.2 ^ 2) (g := fun x => w x.1)
        (by fun_prop) (by fun_prop)).mem_nhds hx₁
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hw₁ : 0 < w x₁.1 := (by positivity : 0 ≤ M * Real.exp x₁.2 ^ 2).trans_lt hx₁
  obtain ⟨ρ, hρ, hlog⟩ := Metric.continuousAt_iff.1 (hw.continuousAt.log hw₁.ne') ε hε
  let A : Set ℂ := Metric.ball x₁.1 (min ρ ε)
  have hA₁ : x₁.1 ∈ A := Metric.mem_ball_self (lt_min hρ hε)
  have hx₁C : x₁ ∈ A ×ˢ Iio (x₁.2 + ε) := ⟨hA₁, lt_add_of_pos_right _ hε⟩
  have hbox : ∀ z ∈ A, ∀ u, |u - x₁.2| < ε → (z, u) ∈ Metric.ball x₁ ε := fun z hz u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.1 hz).trans_le (min_le_right _ _), hu⟩
  have hCT : ∀ p, (g⁻¹ • p).t = T → ∀ x ∈ A ×ˢ Iio (x₁.2 + ε), P.dev p ≠ point k x :=
    fun p hp x hx hpx => by
      have h1 : M * Real.exp (max x.2 x₁.2) ^ 2 < w x.1 := (hball (hbox x.1 hx.1 _ (by
        rw [abs_of_nonneg (sub_nonneg.2 (le_max_right _ _)), sub_lt_iff_lt_add']
        exact max_lt hx.2 (lt_add_of_pos_right _ hε)))).2.2
      refine (hwM p hp x hpx).not_gt (lt_of_le_of_lt ?_ h1)
      gcongr
      exact le_max_left _ _
  obtain ⟨ψ, hψ, hψ₁, hψC⟩ := exists_section h hz hm hl hT ((convex_ball _ _).prod (convex_Iio _))
    hCT hx₁C hp₁ hd
  -- near `x₁` the section has its values in `U`
  have hψU : ∀ z ∈ A, ∀ u, |u - x₁.2| < ε → ψ (z, u) ∈ U := fun z hz u hu => by
    have hsub : A ×ˢ Metric.ball x₁.2 ε ⊆ A ×ˢ Iio (x₁.2 + ε) := prod_mono_right fun v hv =>
      sub_lt_iff_lt_add'.1 (abs_lt.1 (show |v - x₁.2| < ε from hv)).2
    have h1 : ψ (z, u) = e.symm (point k (z, u)) := by
      refine eqOn_of_dev_eqOn (P := P) ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
        (f₂ := fun x => e.symm (point k x)) (hψ.mono hsub) ?_ (fun x hx => ?_) (x := x₁)
        ⟨hA₁, Metric.mem_ball_self hε⟩ (hψ₁.trans hex.symm) ⟨hz, hu⟩
      · exact e.continuousOn_symm.comp (continuous_point k).continuousOn fun x hx =>
          (hball (hbox x.1 hx.1 x.2 hx.2)).1
      · rw [(hψC x (hsub hx)).1, he]
        exact (e.right_inv (hball (hbox x.1 hx.1 x.2 hx.2)).1).symm
    rw [h1]
    exact (hball (hbox z hz u hu)).2.1
  have hψinj : InjOn P.dev (ψ '' (A ×ˢ Iio (x₁.2 + ε))) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [(hψC x hx).1, (hψC y hy).1] at hxy
    rw [hinj hxy]
  have himg : P.dev '' (ψ '' (A ×ˢ Iio (x₁.2 + ε))) = point k '' (A ×ˢ Iio (x₁.2 + ε)) := by
    rw [image_image]
    exact image_congr fun x hx => (hψC x hx).1
  have ho : IsOpen (A ×ˢ Iio (x₁.2 + ε)) := Metric.isOpen_ball.prod isOpen_Iio
  have hB : MeasurableSet (ψ '' (A ×ˢ Iio (x₁.2 + ε))) :=
    ho.measurableSet.image_of_continuousOn_injOn hψ fun x hx y hy hxy => hinj (by
      rw [← (hψC x hx).1, ← (hψC y hy).1, hxy])
  refine ⟨_, hB, ?_, fun γ hγ hγ1 => Set.disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hψC x hx).2
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨z', r, hw', hz'⟩ := hH γ hγ x.1
    have h1 : point k y = P.hol γ (point k x) := by
      rw [← (hψC y hy).1, ← (hψC x hx).1, ← P.dev_apply]
      exact congrArg P.dev hxy
    obtain rfl : y = (z', x.2 + r) := hinj (h1.trans (hz' x.2))
    have hwx : ∀ z ∈ A, 0 < w z ∧ |Real.log (w z) - Real.log (w x₁.1)| < ε := fun z hz =>
      ⟨(by positivity : 0 ≤ M * Real.exp x₁.2 ^ 2).trans_lt (hball (hbox z hz x₁.2 (by
        rwa [sub_self, abs_zero]))).2.2,
        hlog ((Metric.mem_ball.1 hz).trans_le (min_le_left _ _))⟩
    have hr : |r| < ε := by
      have h2 := hwx x.1 hx.1
      have h3 := (hwx z' hy.1).2
      rw [hw', Real.log_mul (by positivity) h2.1.ne', Real.log_pow, Real.log_exp] at h3
      rw [abs_lt] at h2 h3 ⊢
      push_cast at h3
      constructor <;> linarith [h2.2.1, h2.2.2]
    refine hγ1 (hUγ γ ⟨ψ (z', x₁.2 + r), ⟨ψ (x.1, x₁.2), hψU _ hx.1 _ (by
      rwa [sub_self, abs_zero]), ?_⟩, hψU _ hy.1 _ (by rwa [add_sub_cancel_left])⟩)
    have hux : ∀ u < x₁.2 + ε - max 0 r, (x.1, u) ∈ A ×ˢ Iio (x₁.2 + ε) := fun u hu =>
      ⟨hx.1, show u < x₁.2 + ε by linarith [le_max_left 0 r]⟩
    have huy : ∀ u < x₁.2 + ε - max 0 r, (z', u + r) ∈ A ×ˢ Iio (x₁.2 + ε) := fun u hu =>
      ⟨hy.1, show u + r < x₁.2 + ε by linarith [le_max_right 0 r]⟩
    refine eqOn_of_dev_eqOn (P := P) (isPreconnected_Iio (a := x₁.2 + ε - max 0 r))
      (f₁ := fun u => γ • ψ (x.1, u)) (f₂ := fun u => ψ (z', u + r)) ?_ ?_ (fun u hu => ?_)
      (x := x.2) ?_ hxy.symm ?_
    · exact γ.1.continuous.comp_continuousOn (hψ.comp (by fun_prop) hux)
    · exact hψ.comp (by fun_prop) huy
    · rw [P.dev_apply, (hψC _ (hux u hu)).1, (hψC _ (huy u hu)).1, hz']
    · have h2 : max 0 r < x₁.2 + ε - x.2 := max_lt (sub_pos.2 hx.2) (lt_sub_iff_add_lt'.2 hy.2)
      exact show x.2 < x₁.2 + ε - max 0 r by linarith
    · have h2 := max_lt hε (abs_lt.1 hr).2
      exact show x₁.2 < x₁.2 + ε - max 0 r by linarith
  · rw [Published2.DevelopedVolume.coverMeasure_apply P hB,
      Published2.PullbackMeasure.lintegral_encard_of_injOn volume hψinj, himg]
    · exact volume_image_point_eq_top k Metric.isOpen_ball ⟨_, hA₁⟩ _
    · rw [himg]
      exact ((pointHomeomorph k).isOpenMap _ ho).measurableSet

/-- The isometries of `verticalGroup k w` keep the function `w z / t ^ 2`. -/
theorem div_sq_eq_of_mem_verticalGroup {k : SL(2, ℂ)} {w : ℂ → ℝ}
    {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hf : f ∈ verticalGroup k w)
    (q : Hyperbolic.UpperHalfSpace) :
    w (k⁻¹ • f q).z / (k⁻¹ • f q).t ^ 2 = w (k⁻¹ • q).z / (k⁻¹ • q).t ^ 2 := by
  obtain ⟨x, rfl⟩ := (pointHomeomorph k).surjective q
  obtain ⟨z', r, hw, hz'⟩ := hf x.1
  have e : f (pointHomeomorph k x) = point k (z', x.2 + r) := hz' x.2
  have e' : pointHomeomorph k x = point k x := rfl
  rw [e, e', point, point, inv_smul_smul, inv_smul_smul]
  simp only [mk_z, mk_t]
  rw [hw, Real.exp_add]
  field_simp

/-- Let a hyperbolic structure of finite volume be complete near a cusp. If the squares of the
holonomies of the generators keep a function `w z / t ^ 2`, this function is bounded above on the
developed points near the cusp. -/
theorem exists_forall_le_mul_sq (h : P.IsCompleteNear m l) (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p)
    (hg : ∀ γ ∈ S.Γ, (γ '' horoball g ∩ horoball g).Nonempty → γ ∈ Subgroup.closure
      {(m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
        (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)})
    (hvol : Published2.DevelopedVolume.developedVolume P ≠ ⊤) {w : ℂ → ℝ} (hw : Continuous w)
    (hmw : P.hol m * P.hol m ∈ verticalGroup k w) (hlw : P.hol l * P.hol l ∈ verticalGroup k w) :
    ∃ M ≥ 0, ∀ p, 1 < (g⁻¹ • p).t → ∀ x, P.dev p = point k x → w x.1 ≤ M * Real.exp x.2 ^ 2 := by
  have hk : Continuous fun q : Hyperbolic.UpperHalfSpace => coords (k⁻¹ • q) :=
    continuous_coords.comp (moebius k⁻¹).continuous
  have hsq : ∀ {γ : S.Γ} {z : ℂ}, (∀ p, (γ : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) =
      g • shift z p) → ∀ p, ((γ * γ : S.Γ) : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) =
        g • shift (z + z) p := fun {γ z} hγ p => by
    rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, hγ, hγ]
    exact congrArg (g • ·) (Hyperbolic.UpperHalfSpace.ext (add_assoc _ _ _) rfl)
  have hinv : ∀ γ : S.Γ, P.hol γ * P.hol γ ∈ verticalGroup k w → ∀ p,
      w (k⁻¹ • P.dev (((γ * γ : S.Γ) : Hyperbolic.UpperHalfSpace ≃ᵢ _) p)).z /
        (k⁻¹ • P.dev (((γ * γ : S.Γ) : Hyperbolic.UpperHalfSpace ≃ᵢ _) p)).t ^ 2 =
          w (k⁻¹ • P.dev p).z / (k⁻¹ • P.dev p).t ^ 2 := fun γ hγ p => by
    have e : P.dev (((γ * γ : S.Γ) : Hyperbolic.UpperHalfSpace ≃ᵢ _) p) =
        P.hol (γ * γ) (P.dev p) := P.dev_apply (γ * γ) p
    rw [e, map_mul, div_sq_eq_of_mem_verticalGroup hγ]
  obtain ⟨M, hM⟩ := exists_forall_le_of_invariant
    (f := fun q => w (k⁻¹ • P.dev q).z / (k⁻¹ • P.dev q).t ^ 2) (by
      have h1 := hk.comp P.continuous_dev
      exact (hw.comp (continuous_fst.comp h1)).div ((continuous_snd.comp h1).pow 2) fun q =>
        (pow_pos (Hyperbolic.UpperHalfSpace.t_pos _) 2).ne')
    (a := z₁ + z₁) (b := z₂ + z₂) (by
      refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      have h1 := LinearIndependent.pair_iff.1 hz (2 * s) (2 * t) (by
        rw [← hst]
        module)
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    (hsq hm) (hsq hl) (hinv m hmw) (hinv l hlw) one_pos 1
  have hmem : ∀ p, p ∈ horoball g ↔ 1 < (g⁻¹ • p).t := fun p => mem_smul_set_iff_inv_smul_mem
  refine ⟨max M 0, le_max_right _ _, fun p₁ hp₁ x₁ hx₁ => not_lt.1 fun hlt => ?_⟩
  have hprec : ∀ γ : S.Γ, (γ • horoball g ∩ horoball g).Nonempty → ∃ i j : ℤ, γ = m ^ i * l ^ j :=
    fun γ hγ => by
      obtain ⟨i, j, hij⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow hm hl).1 (hg γ γ.2 hγ)
      exact ⟨i, j, Subtype.ext hij.symm⟩
  have hT : ∀ p, (g⁻¹ • p).t = 1 → ∀ x, P.dev p = point k x →
      w x.1 ≤ max M 0 * Real.exp x.2 ^ 2 := fun p hp x hpx => by
    have h1 := hM p ⟨hp.ge, hp.le⟩
    rw [hpx, point, inv_smul_smul] at h1
    exact (div_le_iff₀ (by positivity)).1 (h1.trans (le_max_left M 0))
  have hmg := image_smul_setOf_t_mem_of_shift hm (Ioi 1)
  have hlg := image_smul_setOf_t_mem_of_shift hl (Ioi 1)
  obtain ⟨C, hC, hCB⟩ := exists_forall_coverMeasure_le (P := P) (m := m) (l := l) (g := g) hmg hlg
    hprec (Subtype.ext (commute_of_shift hm hl).eq) hvol
  obtain ⟨B, hB, hB1, hBd, hBt⟩ := exists_coverMeasure_eq_top h hz hm hl one_pos hw
    (le_max_right M 0) hT
    (H := MulAction.stabilizer S.Γ (horoball g) ⊓ (verticalGroup k w).comap P.hol)
    (fun γ hγ => hγ.2) hp₁ hx₁ hlt
  refine hC (top_unique (hBt.symm.trans_le (hCB _ inf_le_left ⟨mul_mem hmg hmg, ?_⟩
    ⟨mul_mem hlg hlg, ?_⟩ B (fun q hq => (hmem q).2 (hB1 q hq)) hB hBd)))
  · exact (congrArg (· ∈ verticalGroup k w) (map_mul P.hol m m)).mpr hmw
  · exact (congrArg (· ∈ verticalGroup k w) (map_mul P.hol l l)).mpr hlw

/-- A translation along the vertical geodesic over `0` with a rotation about it keeps the function
`|z| ^ 2 / t ^ 2`. -/
theorem mul_self_mem_verticalGroup {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {L : ℂ} (hf : ∀ p, f (f (k • p)) = k • axial L p) :
    f * f ∈ verticalGroup k Complex.normSq := fun z => by
  refine ⟨Complex.exp L * z, L.re, ?_, fun u => ?_⟩
  · rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  · rw [IsometryEquiv.mul_apply, point, hf]
    exact congrArg (k • ·) (Hyperbolic.UpperHalfSpace.ext rfl (by
      rw [mk_t, Real.exp_add, mul_comm]
      rfl))

/-- An isometry that keeps the heights permutes the vertical lines. -/
theorem mem_verticalGroup_one {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hf : ∀ q, (k⁻¹ • f q).t = (k⁻¹ • q).t) : f ∈ verticalGroup k fun _ => 1 := fun z => by
  obtain ⟨L, hL⟩ := exists_forall_apply_eq_mk (σ := moebius k⁻¹ * f * moebius k) fun p => by
    show 1 < (k⁻¹ • f (k • p)).t ↔ _
    rw [hf, inv_smul_smul]
  refine ⟨L z, 0, by simp, fun u => ?_⟩
  rw [add_zero]
  exact inv_smul_eq_iff.1 (hL (mk z (Real.exp u) (Real.exp_pos _)))

end ComparisonTheorems.CompleteEnd
