/-
A crease along a plane removed by a change of coordinates with small support.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.PointSmoothing

/-!
# Removing a crease along a plane

A change of coordinates that fixes a plane and is once differentiable on both closed halves of
space, with the halves kept, is near a point of the plane the restriction of one with small
support whose derivatives stay in any open sets around the segments from the identity to the two
derivatives at the point.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_crease_change`
-/

open Set Filter Metric Function
open scoped Topology ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- Space scaled in the depth. -/
def depthScale {c : ℝ} (hc : c ≠ 0) : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)))

theorem depthScale_apply {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ × ℝ) :
    depthScale hc x = (x.1, x.2.1, c * x.2.2) :=
  rfl

theorem depthScale_symm_apply {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ × ℝ) :
    (depthScale hc).symm x = (x.1, x.2.1, c⁻¹ * x.2.2) :=
  rfl

/-- A linear map that fixes the plane is given by its third column. -/
theorem apply_of_fixed_plane {D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hD : ∀ a b, D (a, b, 0) = (a, b, 0)) (v : ℝ × ℝ × ℝ) :
    D v = (v.1 + v.2.2 * (D (0, 0, 1)).1, v.2.1 + v.2.2 * (D (0, 0, 1)).2.1,
      v.2.2 * (D (0, 0, 1)).2.2) := by
  conv_lhs => rw [show v = (v.1, v.2.1, 0) + v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) by ext <;> simp]
  rw [map_add, map_smul, hD]
  ext <;> simp

/-- A homeomorphism that fixes the plane and is the identity far away keeps the sign of the
depth. -/
theorem depth_pos_of_fixed_plane (H : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ) {ρ : ℝ}
    (hout : ∀ x, ρ < ‖x‖ → H x = x) (hplane : ∀ x, x.2.2 = 0 → H x = x) {x : ℝ × ℝ × ℝ}
    (hx : 0 < x.2.2) : 0 < (H x).2.2 := by
  by_contra hle
  set L := max ρ 0 + 1
  let f : ℝ → ℝ := fun s => (H (x.1, x.2.1, x.2.2 + s)).2.2
  have hf : Continuous f := by
    exact (continuous_snd.comp continuous_snd).comp (H.continuous.comp (by fun_prop))
  have hL : 0 < f L := by
    have h : ρ < ‖((x.1, x.2.1, x.2.2 + L) : ℝ × ℝ × ℝ)‖ :=
      calc ρ < |x.2.2 + L| := by
            rw [abs_of_pos (by positivity)]
            simp only [L]
            linarith [le_max_left ρ 0]
        _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)
    simp only [f, hout _ h]
    positivity
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ L by positivity) hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f 0) (f L) from ⟨by simpa [f] using hle, hL.le⟩)
  have h := H.injective (hplane _ hs0)
  have h' : (H (x.1, x.2.1, x.2.2 + s)).2.2 = x.2.2 + s :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  change (H (x.1, x.2.1, x.2.2 + s)).2.2 = 0 at hs0
  linarith [hs.1]

/-- A map blended with the identity inside a ball is as smooth as it is. -/
theorem contDiffOn_blend {q H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {β : ℝ × ℝ × ℝ → ℝ} {R : ℝ}
    {s : Set (ℝ × ℝ × ℝ)} (hβ : ContDiff ℝ ∞ β) (hβR : tsupport β ⊆ ball 0 R)
    (hq : ContDiffOn ℝ 1 q (ball 0 R ∩ s)) (hH : ∀ x, H x = x + β x • (q x - x)) :
    ContDiffOn ℝ 1 H s := by
  refine ContDiffOn.congr (fun x hx => ?_) fun x _ => hH x
  by_cases h : x ∈ tsupport β
  · refine ((contDiffWithinAt_id.add ((hβ.of_le (by simp)).contDiffWithinAt.smul
      (((hq x ⟨hβR h, hx⟩).sub contDiffWithinAt_id)))).mono_of_mem_nhdsWithin ?_)
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hβR h))) self_mem_nhdsWithin
  · refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ (by simp [image_eq_zero_of_notMem_tsupport h])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (notMem_tsupport_iff_eventuallyEq.1 h)] with y hy
    simp [show β y = 0 from hy]

/-- **A crease removed.**  Let `q` fix the plane near `0` and be once differentiable on both
closed halves, with derivatives at `0` that move the normal to its own side.  Then a
homeomorphism with small support, once differentiable on both halves, is `q` near `0` and has its
derivatives in given open sets around the segments from the identity to those of `q`. -/
theorem exists_crease_change {q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hp : ContDiffOn ℝ 1 q (ball 0 R ∩ {x | 0 ≤ x.2.2}))
    (hm : ContDiffOn ℝ 1 q (ball 0 R ∩ {x | x.2.2 ≤ 0}))
    (hplane : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, x.2.2 = 0 → q x = x)
    {Dp Dm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (hDp : HasFDerivWithinAt q Dp {x | 0 ≤ x.2.2} 0)
    (hDm : HasFDerivWithinAt q Dm {x | x.2.2 ≤ 0} 0)
    (hpfix : ∀ a b, Dp (a, b, 0) = (a, b, 0)) (hmfix : ∀ a b, Dm (a, b, 0) = (a, b, 0))
    (hppos : 0 < (Dp (0, 0, 1)).2.2) (hmpos : 0 < (Dm (0, 0, 1)).2.2)
    {Up Um : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)} (hUp : IsOpen Up) (hUm : IsOpen Um)
    (hsegp : ∀ c ∈ Icc (0 : ℝ) 1, (1 - c) • ContinuousLinearMap.id ℝ _ + c • Dp ∈ Up)
    (hsegm : ∀ c ∈ Icc (0 : ℝ) 1, (1 - c) • ContinuousLinearMap.id ℝ _ + c • Dm ∈ Um)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ H : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), (∀ x, ρ < ‖x‖ → H x = x) ∧
      (∀ x, x.2.2 = 0 → H x = x) ∧ (∀ x, 0 < x.2.2 ↔ 0 < (H x).2.2) ∧
      (∀ᶠ x in 𝓝 0, H x = q x) ∧
      ContDiffOn ℝ 1 H {x | 0 ≤ x.2.2} ∧ ContDiffOn ℝ 1 H {x | x.2.2 ≤ 0} ∧
      (∀ x, 0 ≤ x.2.2 → fderivWithin ℝ H {x | 0 ≤ x.2.2} x ∈ Up) ∧
      ∀ x, x.2.2 ≤ 0 → fderivWithin ℝ H {x | x.2.2 ≤ 0} x ∈ Um := by
  set P : Set (ℝ × ℝ × ℝ) := {x | 0 ≤ x.2.2}
  set M : Set (ℝ × ℝ × ℝ) := {x | x.2.2 ≤ 0}
  have hPc : Convex ℝ P := convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have hMc : Convex ℝ M := convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have hint : ∀ (z : ℝ), z ≠ 0 → ∀ S : Set (ℝ × ℝ × ℝ),
      (∀ y : ℝ × ℝ × ℝ, 0 < y.2.2 / z → y ∈ S) → (interior S).Nonempty := fun z hz S h =>
    ⟨(0, 0, z), mem_interior.2 ⟨{y | 0 < y.2.2 / z}, fun y hy => h y hy,
      isOpen_lt continuous_const (by fun_prop), by simp [div_self hz]⟩⟩
  have hPu : UniqueDiffOn ℝ P := uniqueDiffOn_convex hPc
    (hint 1 one_ne_zero P fun y hy => by
      show 0 ≤ y.2.2
      simp at hy
      linarith)
  have hMu : UniqueDiffOn ℝ M := uniqueDiffOn_convex hMc
    (hint (-1) (by norm_num) M fun y hy => by
      show y.2.2 ≤ 0
      simp [div_neg] at hy
      linarith)
  set ap : ℝ × ℝ × ℝ := Dp (0, 0, 1) with hap
  set am : ℝ × ℝ × ℝ := Dm (0, 0, 1) with ham
  -- the scales
  set μ : ℝ := 1 + ap.2.2 + am.2.2 with hμdef
  have hμ : 0 < μ := by positivity
  set c₀ : ℝ := (1 + 2 * ‖ap‖ + 2 * ‖am‖)⁻¹ with hc₀
  have hc : 0 < c₀ := by positivity
  have hc1 : c₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg ap, norm_nonneg am])
  set S := depthScale hc.ne'
  let conj : ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := fun A =>
    (S.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp (A.comp (S : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ))
  let conj' : ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := fun A =>
    (S : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp (A.comp (S.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ))
  have hSP : ∀ x, (0 ≤ (S x).2.2 ↔ 0 ≤ x.2.2) ∧ (0 ≤ (S.symm x).2.2 ↔ 0 ≤ x.2.2) := fun x => by
    simp [S, depthScale_apply, depthScale_symm_apply, mul_nonneg_iff_of_pos_left, hc]
  have hSM : ∀ x, ((S x).2.2 ≤ 0 ↔ x.2.2 ≤ 0) ∧ ((S.symm x).2.2 ≤ 0 ↔ x.2.2 ≤ 0) := fun x => by
    simp [S, depthScale_apply, depthScale_symm_apply, mul_nonpos_iff, hc.le, hc.not_ge]
  have hSball : ∀ x : ℝ × ℝ × ℝ, ‖S x‖ ≤ ‖x‖ := fun x => by
    rw [depthScale_apply]
    simp only [Prod.norm_def]
    refine max_le_max le_rfl (max_le_max le_rfl ?_)
    rw [norm_mul, Real.norm_of_nonneg hc.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hc1
  set q' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => S.symm (q (S x)) with hq'
  have hq'S : ∀ s : Set (ℝ × ℝ × ℝ), (∀ x ∈ s, S x ∈ s) → ContDiffOn ℝ 1 q (ball 0 R ∩ s) →
      ContDiffOn ℝ 1 q' (ball 0 R ∩ s) := fun s hs h =>
    S.symm.contDiff.comp_contDiffOn (h.comp S.contDiff.contDiffOn fun x hx =>
      ⟨mem_ball_zero_iff.2 ((hSball x).trans_lt (mem_ball_zero_iff.1 hx.1)), hs x hx.2⟩)
  have hp' := hq'S P (fun x hx => (hSP x).1.2 hx) hp
  have hm' := hq'S M (fun x hx => (hSM x).1.2 hx) hm
  have hder : ∀ {s : Set (ℝ × ℝ × ℝ)} {D}, (∀ x ∈ s, S x ∈ s) → HasFDerivWithinAt q D s 0 →
      HasFDerivWithinAt q' (conj D) s 0 := fun {s D} hs h =>
    (S.symm.hasFDerivAt).comp_hasFDerivWithinAt (0 : ℝ × ℝ × ℝ)
      (HasFDerivWithinAt.comp (0 : ℝ × ℝ × ℝ) (g := q) (t := s) (by rwa [map_zero])
        S.hasFDerivAt.hasFDerivWithinAt fun x hx => hs x hx)
  set Ep := fderivWithin ℝ q' (ball 0 R ∩ P)
  set Em := fderivWithin ℝ q' (ball 0 R ∩ M)
  have hball : ∀ {s : Set (ℝ × ℝ × ℝ)}, (0 : ℝ × ℝ × ℝ) ∈ s →
      𝓝[ball (0 : ℝ × ℝ × ℝ) R ∩ s] 0 = 𝓝[s] 0 := fun _ =>
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR))
  have h0P : (0 : ℝ × ℝ × ℝ) ∈ P := le_refl (0 : ℝ)
  have h0M : (0 : ℝ × ℝ × ℝ) ∈ M := le_refl (0 : ℝ)
  have hu : ∀ {s : Set (ℝ × ℝ × ℝ)}, UniqueDiffOn ℝ s → UniqueDiffOn ℝ (ball 0 R ∩ s) :=
    fun {s} h => inter_comm s (ball 0 R) ▸ h.inter isOpen_ball
  have hE0 : Ep 0 = conj Dp ∧ Em 0 = conj Dm :=
    ⟨((hder (fun x hx => (hSP x).1.2 hx) hDp).mono inter_subset_right).fderivWithin
      (hu hPu 0 ⟨mem_ball_self hR, h0P⟩),
    ((hder (fun x hx => (hSM x).1.2 hx) hDm).mono inter_subset_right).fderivWithin
      (hu hMu 0 ⟨mem_ball_self hR, h0M⟩)⟩
  have hEd : ∀ {s : Set (ℝ × ℝ × ℝ)}, ContDiffOn ℝ 1 q' (ball 0 R ∩ s) →
      ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, x ∈ s →
        HasFDerivWithinAt q' (fderivWithin ℝ q' (ball 0 R ∩ s) x) s x := fun {s} h x hx hxs =>
    ((h.differentiableOn one_ne_zero) x ⟨hx, hxs⟩).hasFDerivWithinAt.mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)) self_mem_nhdsWithin)
  have hEc : ∀ {s : Set (ℝ × ℝ × ℝ)}, UniqueDiffOn ℝ s → (0 : ℝ × ℝ × ℝ) ∈ s →
      ContDiffOn ℝ 1 q' (ball 0 R ∩ s) →
        ContinuousWithinAt (fderivWithin ℝ q' (ball 0 R ∩ s)) s 0 := fun {s} hs h0 h => by
    have := h.continuousOn_fderivWithin (hu hs) le_rfl 0
      ⟨mem_ball_self hR, h0⟩
    rwa [ContinuousWithinAt, hball h0] at this
  -- the contraction
  set θ : ℝ := max (1 - 1 / (2 * μ)) (max (1 - ap.2.2 / μ) (1 - am.2.2 / μ))
  have hθ : θ < 1 := by
    rw [max_lt_iff, max_lt_iff, sub_lt_self_iff, sub_lt_self_iff, sub_lt_self_iff]
    exact ⟨by positivity, by positivity, by positivity⟩
  have hμ1 : |1 - μ⁻¹| = 1 - μ⁻¹ :=
    abs_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (by simp only [μ]; linarith)))
  have h1 : |1 - μ⁻¹| ≤ θ := by
    rw [hμ1]
    refine le_max_of_le_left ?_
    rw [one_div, mul_inv]
    linarith [inv_pos.2 hμ]
  have hnorm : ∀ D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, (∀ a b, D (a, b, 0) = (a, b, 0)) →
      0 < (D (0, 0, 1)).2.2 → (D (0, 0, 1)).2.2 ≤ μ → c₀ * ‖D (0, 0, 1)‖ ≤ 1 / 2 →
      1 - (D (0, 0, 1)).2.2 / μ ≤ θ →
      ‖ContinuousLinearMap.id ℝ _ - μ⁻¹ • conj D‖ ≤ θ := by
    intro D hfix hpos hle hsmall hθD
    set a := D (0, 0, 1)
    refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans h1) fun v => ?_
    have e : (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) - μ⁻¹ • conj D) v =
        ((1 - μ⁻¹) * v.1 - μ⁻¹ * (v.2.2 * (c₀ * a.1)),
          (1 - μ⁻¹) * v.2.1 - μ⁻¹ * (v.2.2 * (c₀ * a.2.1)),
          (1 - a.2.2 / μ) * v.2.2) := by
      show v - μ⁻¹ • S.symm (D (S v)) = _
      rw [apply_of_fixed_plane hfix (S v)]
      simp only [S, depthScale_apply, depthScale_symm_apply]
      ext <;> simp [a] <;> field_simp <;> ring
    have hv : ‖v.1‖ ≤ ‖v‖ ∧ ‖v.2.1‖ ≤ ‖v‖ ∧ ‖v.2.2‖ ≤ ‖v‖ :=
      ⟨norm_fst_le v, (norm_fst_le v.2).trans (norm_snd_le v),
        (norm_snd_le v.2).trans (norm_snd_le v)⟩
    have hb : ∀ b w : ℝ, ‖b‖ ≤ ‖a‖ → ‖w‖ ≤ ‖v‖ →
        ‖(1 - μ⁻¹) * w - μ⁻¹ * (v.2.2 * (c₀ * b))‖ ≤ θ * ‖v‖ := by
      intro b w hb hw
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (1 - μ⁻¹), hμ1,
        Real.norm_of_nonneg (inv_pos.2 hμ).le, Real.norm_of_nonneg hc.le]
      calc (1 - μ⁻¹) * ‖w‖ + μ⁻¹ * (‖v.2.2‖ * (c₀ * ‖b‖))
          ≤ (1 - μ⁻¹) * ‖v‖ + μ⁻¹ * (‖v‖ * (1 / 2)) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hw (hμ1 ▸ abs_nonneg _))
              (mul_le_mul_of_nonneg_left (mul_le_mul hv.2.2
                ((mul_le_mul_of_nonneg_left hb hc.le).trans hsmall) (by positivity)
                  (norm_nonneg _)) (inv_pos.2 hμ).le)
        _ = (1 - 1 / (2 * μ)) * ‖v‖ := by field_simp; ring
        _ ≤ θ * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    rw [e, Prod.norm_def, Prod.norm_def]
    refine max_le (hb _ _ (norm_fst_le a) hv.1)
      (max_le (hb _ _ ((norm_fst_le a.2).trans (norm_snd_le a)) hv.2.1) ?_)
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hμ).2 hle))]
    exact mul_le_mul hθD hv.2.2 (norm_nonneg _) ((abs_nonneg _).trans h1)
  have hsmall : ∀ b : ℝ, b ≤ ‖ap‖ + ‖am‖ → c₀ * b ≤ 1 / 2 := fun b hb => by
    rw [hc₀, inv_mul_le_iff₀ (by positivity)]
    linarith
  -- the open sets read in the scale
  have hconj : Continuous conj' := by fun_prop
  obtain ⟨ε, hε, hεp, hεm⟩ : ∃ ε > 0,
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ A, ‖A - ((1 - c) • ContinuousLinearMap.id ℝ _ + c • conj Dp)‖ ≤ ε →
        conj' A ∈ Up) ∧
      ∀ c ∈ Icc (0 : ℝ) 1, ∀ A, ‖A - ((1 - c) • ContinuousLinearMap.id ℝ _ + c • conj Dm)‖ ≤ ε →
        conj' A ∈ Um := by
    have key : ∀ (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (U : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)),
        IsOpen U → (∀ c ∈ Icc (0 : ℝ) 1, (1 - c) • ContinuousLinearMap.id ℝ _ + c • D ∈ U) →
        ∃ ε > 0, ∀ c ∈ Icc (0 : ℝ) 1, ∀ A,
          ‖A - ((1 - c) • ContinuousLinearMap.id ℝ _ + c • conj D)‖ ≤ ε → conj' A ∈ U := by
      intro D U hU hseg
      have hK : IsCompact ((fun c : ℝ => (1 - c) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) +
          c • conj D) '' Icc 0 1) := isCompact_Icc.image (by fun_prop)
      obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open (hU.preimage hconj) (by
        rintro _ ⟨c, hc, rfl⟩
        show conj' _ ∈ U
        convert hseg c hc using 1
        exact ContinuousLinearMap.ext fun v => by simp [conj, conj'])
      refine ⟨ε, hε, fun c hc A hA => hsub ?_⟩
      exact mem_cthickening_of_dist_le A _ ε _ (mem_image_of_mem _ hc) (by rwa [dist_eq_norm])
    obtain ⟨e₁, he₁, h₁⟩ := key Dp Up hUp hsegp
    obtain ⟨e₂, he₂, h₂⟩ := key Dm Um hUm hsegm
    exact ⟨min e₁ e₂, lt_min he₁ he₂, fun c hc A hA => h₁ c hc A (hA.trans (min_le_left _ _)),
      fun c hc A hA => h₂ c hc A (hA.trans (min_le_right _ _))⟩
  have hplane' : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, x.2.2 = 0 → q' x = x := fun x hx h0 => by
    have e : S x = x := by
      rw [depthScale_apply]
      exact Prod.ext rfl (Prod.ext rfl (by rw [h0, mul_zero]))
    simp only [hq', e, hplane x hx h0]
    rw [S.symm_apply_eq, e]
  obtain ⟨H, hout, hfix, hev, ⟨β, hβ, hβR, hH⟩, hHp, hHm⟩ :=
    exists_halves_blend (q := q') (Dp := Ep) (Dm := Em) hR (hEd hp') (hEc hPu h0P hp')
      (hEd hm') (hEc hMu h0M hm') hplane' hμ hθ h1
      (hE0.1 ▸ hnorm Dp hpfix hppos (by linarith [hmpos]) (hsmall _ (by simp [hap]))
        (le_max_of_le_right (le_max_left _ _)))
      (hE0.2 ▸ hnorm Dm hmfix hmpos (by linarith [hppos]) (hsmall _ (by simp [ham]))
        (le_max_of_le_right (le_max_right _ _))) hε hρ
  set K : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
    (S.symm.toHomeomorph.trans H).trans S.toHomeomorph
  have hK : ∀ x, K x = S (H (S.symm x)) := fun x => rfl
  have hK0 : ∀ x, x.2.2 = 0 → K x = x := fun x hx => by
    rw [hK, hfix _ (by simp [S, depthScale_symm_apply, hx]), S.apply_symm_apply]
  have hSn : ∀ x : ℝ × ℝ × ℝ, ‖x‖ ≤ ‖S.symm x‖ := fun x => by
    simpa using hSball (S.symm x)
  have hKout : ∀ x, ρ < ‖x‖ → K x = x := fun x hx => by
    rw [hK, hout _ (hx.trans_le (hSn x)), S.apply_symm_apply]
  refine ⟨K, hKout, hK0, fun x => ⟨depth_pos_of_fixed_plane K hKout hK0, fun h => ?_⟩, ?_, ?_, ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · have h' := depth_pos_of_fixed_plane K.symm (ρ := ρ)
      (fun y hy => K.injective (by rw [K.apply_symm_apply, hKout y hy]))
      (fun y hy => K.injective (by rw [K.apply_symm_apply, hK0 y hy])) h
    rwa [K.symm_apply_apply] at h'
  · have : Tendsto S.symm (𝓝 0) (𝓝 0) := S.symm.continuous.tendsto' 0 0 (map_zero _)
    filter_upwards [this.eventually hev] with x hx
    rw [hK, hx]
    simp [hq']
  · refine (S.contDiff.comp_contDiffOn (((?_ : ContDiffOn ℝ 1 H P)).comp S.symm.contDiff.contDiffOn
      fun x hx => (hSP x).2.2 hx)).congr fun x _ => hK x
    exact contDiffOn_blend hβ hβR hp' hH
  · refine (S.contDiff.comp_contDiffOn (((?_ : ContDiffOn ℝ 1 H M)).comp S.symm.contDiff.contDiffOn
      fun x hx => (hSM x).2.2 hx)).congr fun x _ => hK x
    exact contDiffOn_blend hβ hβR hm' hH
  · obtain ⟨c, hc, A, hA, hle⟩ := hHp (S.symm x) ((hSP x).2.2 hx)
    have hd : HasFDerivWithinAt K (conj' A) P x := by
      refine HasFDerivWithinAt.congr ?_ (fun y _ => hK y) (hK x)
      exact S.hasFDerivAt.comp_hasFDerivWithinAt x
        (hA.comp x S.symm.hasFDerivAt.hasFDerivWithinAt fun y hy => (hSP y).2.2 hy)
    rw [hd.fderivWithin (hPu x hx)]
    exact hεp c hc A (hE0.1 ▸ hle)
  · obtain ⟨c, hc, A, hA, hle⟩ := hHm (S.symm x) ((hSM x).2.2 hx)
    have hd : HasFDerivWithinAt K (conj' A) M x := by
      refine HasFDerivWithinAt.congr ?_ (fun y _ => hK y) (hK x)
      exact S.hasFDerivAt.comp_hasFDerivWithinAt x
        (hA.comp x S.symm.hasFDerivAt.hasFDerivWithinAt fun y hy => (hSM y).2.2 hy)
    rw [hd.fderivWithin (hMu x hx)]
    exact hεm c hc A (hE0.2 ▸ hle)

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
