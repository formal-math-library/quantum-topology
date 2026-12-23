/-
Radial reparametrisations of the normal discs of a parallel of a framed circle.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Transport
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Radial moves across the collar of a framed circle

In a framed circle the collar `(s, ρ) ↦ C (s, ρ)` has the normal coordinate `v`, the point being
`C (s + v.re i, ρ + v.im i)`.  An increasing profile of `[0, r]` fixing the ends is read radially
in the normal discs over the parallel at level `σ` and fades to the identity at distance `δ` from
it along the collar.  The resulting motion of the manifold keeps `s` and `ρ`, fixes the collar
pointwise and is the identity off the box.

## Main results

* `DiscEmbedding.IsTube.exists_homeomorph_radial`: the motion.
-/

open Set Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The multiplication of `v` which changes its norm by the profile `h`. -/
private def radial (h : ℝ → ℝ) (v : ℂ) : ℂ := ((h ‖v‖ / ‖v‖ : ℝ) : ℂ) * v

private theorem norm_radial {h : ℝ → ℝ} (h0 : h 0 = 0) (hh : ∀ x, 0 ≤ x → 0 ≤ h x) (v : ℂ) :
    ‖radial h v‖ = h ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [radial, h0]
  · rw [radial, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hh _ (norm_nonneg v)) (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

private theorem radial_eq_self {h : ℝ → ℝ} {v : ℂ} (hv : h ‖v‖ = ‖v‖) : radial h v = v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [radial]
  · simp [radial, hv, hv0]

private theorem radial_radial {h k : ℝ → ℝ} (h0 : h 0 = 0) (hh : ∀ x, 0 < x → 0 < h x)
    (hkh : ∀ x, 0 ≤ x → k (h x) = x) (v : ℂ) : radial k (radial h v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [radial]
  · have hn := norm_pos_iff.2 hv
    have hpos := hh _ hn
    rw [radial, norm_radial h0 (fun x hx => hx.eq_or_lt.elim (fun e => by rw [← e, h0])
      fun hx => (hh x hx).le), hkh _ hn.le, radial, ← mul_assoc, ← ofReal_mul]
    rw [show ‖v‖ / h ‖v‖ * (h ‖v‖ / ‖v‖) = 1 by field_simp, ofReal_one, one_mul]

/-- A continuous family of profiles fixing `0` gives a continuous family of radial maps. -/
private theorem continuous_radial {X : Type*} [TopologicalSpace X] {h : X → ℝ → ℝ}
    (hc : Continuous (uncurry h)) (h0 : ∀ a, h a 0 = 0) (hh : ∀ a x, 0 ≤ x → 0 ≤ h a x)
    {f : X → ℂ} (hf : Continuous f) : Continuous fun a => radial (h a) (f a) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hcn : Continuous fun a => h a ‖f a‖ := hc.comp (continuous_id.prodMk hf.norm)
  by_cases ha : f a = 0
  · rw [ContinuousAt, show radial (h a) (f a) = 0 by simp [radial, ha]]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_radial (h0 _) (hh _)]
    simpa [ha, h0] using hcn.tendsto a
  · exact ((continuous_ofReal.continuousAt.comp (hcn.continuousAt.div hf.norm.continuousAt
      (norm_ne_zero_iff.2 ha))).mul hf.continuousAt)

/-- An increasing profile of `[0, r]` fixing the ends is the last member of a continuous family of
increasing bijections of the line which are the identity off `[0, r]`. -/
private theorem exists_profile {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 r))
    (hm : StrictMonoOn φ (Icc 0 r)) (h0 : φ 0 = 0) (h1 : φ r = r) :
    ∃ Φ : ℝ → ℝ → ℝ, Continuous (uncurry Φ) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ a, ∀ x, x ∉ Ioo 0 r → Φ a x = x) ∧ (∀ x ∈ Icc 0 r, Φ 1 x = φ x) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, StrictMono (Φ a) ∧ Bijective (Φ a) := by
  let ψ : ℝ → ℝ := fun x => φ (projIcc 0 r hr.le x) + (x - projIcc 0 r hr.le x)
  have hψc : Continuous ψ := (hφ.domRestrict.comp continuous_projIcc).add
    (continuous_id.sub (continuous_subtype_val.comp continuous_projIcc))
  have hψi : ∀ x ∈ Icc 0 r, ψ x = φ x := fun x hx => by simp [ψ, projIcc_of_mem _ hx]
  have hψo : ∀ x, x ∉ Ioo 0 r → ψ x = x := fun x hx => by
    rcases le_or_gt x 0 with h | h
    · simp [ψ, projIcc_of_le_left _ h, h0]
    · simp [ψ, projIcc_of_right_le _ (not_lt.1 fun h' => hx ⟨h, h'⟩), h1]
  have hψm : StrictMono ψ := fun x y hxy => by
    rcases (monotone_projIcc hr.le hxy.le).eq_or_lt with he | hlt
    · simp only [ψ, he]
      linarith
    · have hlt' := hm (Subtype.prop _) (Subtype.prop _) hlt
      have := LipschitzWith.projIcc hr.le |>.dist_le_mul y x
      simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at this
      rw [abs_of_pos (sub_pos.2 hxy), abs_of_pos (sub_pos.2 (Subtype.coe_lt_coe.2 hlt))] at this
      simp only [ψ]
      linarith
  refine ⟨fun a x => x + a * (ψ x - x), ?_, fun x => by simp, fun a x hx => by simp [hψo x hx],
    fun x hx => by simp [hψi x hx], fun a ha => ?_⟩
  · exact continuous_snd.add (continuous_fst.mul ((hψc.comp continuous_snd).sub continuous_snd))
  · have hs : StrictMono fun x => x + a * (ψ x - x) := fun x y hxy => by
      have := hψm hxy
      rcases ha.1.eq_or_lt with he | hpos
      · simpa [← he] using hxy
      · nlinarith [mul_lt_mul_of_pos_left this hpos, mul_le_mul_of_nonneg_left hxy.le
          (sub_nonneg.2 ha.2)]
    refine ⟨hs, hs.injective, (continuous_id.add
      (continuous_const.mul (hψc.sub continuous_id))).surjective ?_ ?_⟩
    · exact tendsto_id.congr' ((eventually_ge_atTop r).mono fun x hx => by
        simp [hψo x fun h => hx.not_gt h.2])
    · exact tendsto_id.congr' ((eventually_le_atBot 0).mono fun x hx => by
        simp [hψo x fun h => hx.not_gt h.1])

/-- **Radial moves of a framed circle.**  A profile of `[0, r]` read radially in the normal discs
over the parallel at level `σ` extends to a motion which keeps `s` and `ρ`, fixes the collar and
fixes all points off the box of radius `r` and half length `δ`. -/
theorem IsTube.exists_homeomorph_radial [T2Space M] [IsManifold J ∞ M] {C : ℂ × ℂ → M}
    (hC : IsTube J circlePeriods C) {σ δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 r)) (hm : StrictMonoOn φ (Icc 0 r)) (h0 : φ 0 = 0)
    (h1 : φ r = r) :
    ∃ g : M ≃ₜ M,
      (∀ y, (∀ (s ρ : ℝ) (v : ℂ), ‖v‖ ≤ r → |ρ - σ| ≤ δ → y ≠ C (⟨s, v.re⟩, ⟨ρ, v.im⟩)) →
        g y = y) ∧
      (∀ (s ρ : ℝ) (v : ℂ), ∃ u : ℂ, g (C (⟨s, v.re⟩, ⟨ρ, v.im⟩)) = C (⟨s, u.re⟩, ⟨ρ, u.im⟩) ∧
        (‖v‖ ≤ r → ‖u‖ ≤ r) ∧ (v = 0 → u = 0)) ∧
      ∀ (s : ℝ) (v : ℂ), ‖v‖ ≤ r →
        g (C (⟨s, v.re⟩, ⟨σ, v.im⟩)) =
          C (⟨s, (((φ ‖v‖ / ‖v‖ : ℝ) : ℂ) * v).re⟩, ⟨σ, (((φ ‖v‖ / ‖v‖ : ℝ) : ℂ) * v).im⟩) := by
  obtain ⟨Φ, hΦc, hΦ0, hΦo, hΦi, hΦb⟩ := exists_profile hr hφ hm h0 h1
  -- the weight, the normal coordinate and the move
  let w : ℂ × ℂ → ℝ := fun p => max 0 (1 - |p.2.re - σ| / δ)
  have hw : ∀ p, w p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
  let v : ℂ × ℂ → ℂ := fun p => ⟨p.1.im, p.2.im⟩
  let put : ℂ × ℂ → ℂ → ℂ × ℂ := fun p u =>
    ((p.1.re : ℂ) + (u.re : ℂ) * I, (p.2.re : ℂ) + (u.im : ℂ) * I)
  have hvput : ∀ p u, v (put p u) = u := fun p u => by apply Complex.ext <;> simp [v, put]
  have hwput : ∀ p u, w (put p u) = w p := fun p u => by simp [w, put]
  have hput : ∀ p, put p (v p) = p := fun p => by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [put, v]
  have hputput : ∀ p u u', put (put p u) u' = put p u' := fun p u u' => by simp [put]
  have hΦz : ∀ a, Φ a 0 = 0 := fun a => hΦo a 0 fun h => h.1.false
  have hΦp : ∀ p x, 0 < x → 0 < Φ (w p) x := fun p x hx => by
    simpa [hΦz] using (hΦb _ (hw p)).1 hx
  have hΦn : ∀ p x, 0 ≤ x → 0 ≤ Φ (w p) x := fun p x hx =>
    hx.eq_or_lt.elim (fun e => by rw [← e, hΦz]) fun hx => (hΦp p x hx).le
  let W : ℂ × ℂ → ℂ × ℂ := fun p => put p (radial (Φ (w p)) (v p))
  have hWid : ∀ p, r ≤ ‖v p‖ ∨ δ ≤ |p.2.re - σ| → W p = p := fun p hp => by
    show put p (radial (Φ (w p)) (v p)) = p
    rw [radial_eq_self, hput]
    rcases hp with hp | hp
    · exact hΦo _ _ fun h => hp.not_gt h.2
    · rw [show w p = 0 from max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 hp)), hΦ0]
  have hbound : ∀ p, ‖v p‖ ≤ r → ‖radial (Φ (w p)) (v p)‖ ≤ r := fun p hp => by
    rw [norm_radial (hΦz _) (hΦn p)]
    calc Φ (w p) ‖v p‖ ≤ Φ (w p) r := (hΦb _ (hw p)).1.monotone hp
      _ = r := hΦo _ _ fun h => h.2.false
  have hvc : Continuous v := equivRealProdCLM.symm.continuous.comp
    ((continuous_im.comp continuous_fst).prodMk (continuous_im.comp continuous_snd))
  have hwc : Continuous w := continuous_const.max (continuous_const.sub
    (((continuous_re.comp continuous_snd).sub continuous_const).abs.div_const δ))
  have hWc : Continuous W := by
    have hu : Continuous fun p => radial (Φ (w p)) (v p) :=
      continuous_radial (h := fun p => Φ (w p))
        (hΦc.comp (f := fun q : (ℂ × ℂ) × ℝ => (w q.1, q.2))
          ((hwc.comp continuous_fst).prodMk continuous_snd)) (fun p => hΦz _) hΦn hvc
    exact ((continuous_ofReal.comp (continuous_re.comp continuous_fst)).add
      ((continuous_ofReal.comp (continuous_re.comp hu)).mul continuous_const)).prodMk
      ((continuous_ofReal.comp (continuous_re.comp continuous_snd)).add
      ((continuous_ofReal.comp (continuous_im.comp hu)).mul continuous_const))
  let e : ℂ × ℂ → ℝ ≃ ℝ := fun p => Equiv.ofBijective _ (hΦb _ (hw p)).2
  let V : ℂ × ℂ → ℂ × ℂ := fun p => put p (radial (e p).symm (v p))
  have hVW : LeftInverse V W := fun p => by
    show put (put p _) (radial (e (put p _)).symm (v (put p _))) = p
    rw [hputput, hvput, show e (put p _) = e p from by simp only [e, hwput],
      radial_radial (hΦz _) (hΦp p) (fun x _ => (e p).symm_apply_apply x), hput]
  have hWV : LeftInverse W V := fun p => by
    show put (put p _) (radial (Φ (w (put p _))) (v (put p _))) = p
    rw [hputput, hvput, hwput, radial_radial (k := Φ (w p)) ?_ ?_
      (fun x _ => (e p).apply_symm_apply x), hput]
    · exact (e p).symm_apply_eq.2 (hΦz _).symm
    · intro x hx
      refine (hΦb _ (hw p)).1.lt_iff_lt.1 ?_
      show Φ (w p) 0 < e p ((e p).symm x)
      rwa [Equiv.apply_symm_apply, hΦz]
  have hprop : IsProperMap W := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hWc, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono' _ (Eventually.of_forall fun p => ?_)
      (tendsto_atTop_add_const_right _ (-(4 * r)) (tendsto_norm_cobounded_atTop))
    show ‖p‖ + -(4 * r) ≤ ‖W p‖
    rcases le_or_gt r ‖v p‖ with h | h
    · rw [hWid p (Or.inl h)]
      linarith
    · have h2 := hbound p h.le
      have hd : ‖p - W p‖ ≤ 4 * r := by
        have hcomp : ∀ a b : ℂ, a.re = b.re → ‖a - b‖ ≤ |a.im| + |b.im| := fun a b hab => by
          calc ‖a - b‖ ≤ |(a - b).re| + |(a - b).im| := norm_le_abs_re_add_abs_im _
            _ ≤ |a.im| + |b.im| := by simpa [hab] using abs_sub a.im b.im
        have hv1 := (abs_re_le_norm (v p)).trans h.le
        have hv2 := (abs_im_le_norm (v p)).trans h.le
        have hu1 := (abs_re_le_norm _).trans h2
        have hu2 := (abs_im_le_norm _).trans h2
        refine max_le ((hcomp _ _ ?_).trans ?_) ((hcomp _ _ ?_).trans ?_) <;>
          simp [W, put] <;> simp [v] at hv1 hv2 <;> linarith
      linarith [norm_le_norm_add_norm_sub' p (W p)]
  let Wh : ℂ × ℂ ≃ₜ ℂ × ℂ :=
    Equiv.toHomeomorphOfContinuousClosed ⟨W, V, hVW, hWV⟩ hWc hprop.isClosedMap
  have hper : ∀ (p : ℂ × ℂ) (n : ℤ), Wh (p.1 + n, p.2) = ((Wh p).1 + n, (Wh p).2) := fun p n => by
    show W (p.1 + n, p.2) = ((W p).1 + n, (W p).2)
    simp [W, v, w, put]
    ring
  obtain ⟨g, hgC, hg⟩ := hC.exists_homeomorph Wh hper (K := r + δ + |σ|) fun p hp => hWid p <| by
    rcases hp with hp | hp
    · exact Or.inl (le_of_lt (lt_of_lt_of_le (by linarith [abs_nonneg σ]) (abs_re_le_norm (v p))))
    · refine or_iff_not_imp_left.2 fun hv => ?_
      have := (abs_im_le_norm (v p)).trans (not_le.1 hv).le
      simp only [v] at this
      linarith [norm_le_abs_re_add_abs_im p.2, abs_sub_abs_le_abs_sub p.2.re σ]
  have hgW : ∀ (s ρ : ℝ) (u : ℂ), g (C (⟨s, u.re⟩, ⟨ρ, u.im⟩)) =
      C (⟨s, (radial (Φ (w (0, ρ))) u).re⟩, ⟨ρ, (radial (Φ (w (0, ρ))) u).im⟩) := fun s ρ u => by
    rw [hgC]
    refine congrArg C ?_
    show W (⟨s, u.re⟩, ⟨ρ, u.im⟩) = _
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [W, put, v, w]
  refine ⟨g, fun y hy => ?_, fun s ρ u => ⟨_, hgW s ρ u, ?_, fun hu => by simp [radial, hu]⟩,
    fun s u hu => ?_⟩
  · by_cases hy' : y ∈ range C
    · obtain ⟨p, rfl⟩ := hy'
      rw [hgC]
      refine congrArg C (hWid p ?_)
      by_contra hcon
      push Not at hcon
      refine hy p.1.re p.2.re (v p) hcon.1.le hcon.2.le ?_
      rfl
    · exact hg y fun h => hy' (image_subset_range _ _ h)
  · intro hu
    simpa [w, v] using hbound (⟨0, u.re⟩, ⟨ρ, u.im⟩) (by simpa [v] using hu)
  · rw [hgW, show w (0, (σ : ℂ)) = 1 by simp [w]]
    simp only [radial, hΦi _ ⟨norm_nonneg u, hu⟩]

end DiscEmbedding
