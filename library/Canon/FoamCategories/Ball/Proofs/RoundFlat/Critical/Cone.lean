/-
Pieces of a birth or a death and sets whose levels shrink to a point.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Diamond
import Canon.Lemmas.FloerLinks.FlatMap.Shapes

/-!
# Cones

A compact set of the plane and time that has one point at an inner time `t₀`, lies between it and
an end, and whose levels in between are carried onto that at the end, has the shape of the cap
over a diamond that a chart takes onto the last level: go along the levels to the end, back by
the chart, and shrink.

## Main results

* `FloerLinks.EventValues.isShaped_of_cone`: **the shape of a cap.**
* `FloerLinks.EventValues.isShaped_of_relHomeomorph`: pieces homeomorphic fixing the rim have
  the same shapes.
-/

noncomputable section

open FoamCat FoamCat.RoundCircle GlFoam Set Filter FloerLinks.FlatMap
open scoped Topology

namespace FloerLinks.EventValues

variable {N : ℕ} {h₀ h₁ g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {Z : Set (ℝ × ℝ)} {T T' : LocalTerm N}
  {S : Set Trace.Space}

/-- Pieces homeomorphic fixing the rim have the same shapes. -/
theorem isShaped_of_relHomeomorph {f f' : Trace.Space → Trace.Space}
    (h : IsShaped h₀ h₁ Z T' S) (hf : IsRelHomeomorph (pieceRim Z) T.support T'.support f f') :
    IsShaped h₀ h₁ Z T S := by
  obtain ⟨a, ha, hai, haS, har, hab⟩ := h
  have himg : f '' T.support = T'.support :=
    hf.mapsTo.image_subset.antisymm fun y hy => ⟨f' y, hf.mapsTo' hy, hf.rightInvOn hy⟩
  refine ⟨a ∘ f, ha.comp hf.continuousOn hf.mapsTo,
    hai.comp hf.leftInvOn.injOn hf.mapsTo, by rw [image_comp, himg, haS], fun x hx => ?_,
    fun x hx hrim => ?_⟩
  · show a (f x) = _
    have e : f x = x := hf.fixes hx
    rw [e, har ⟨e ▸ hf.mapsTo hx.1, hx.2⟩]
  · have hfx : f x ∈ pieceRim Z := hab _ (hf.mapsTo hx) hrim
    have e : f' (f x) = f x := hf.fixes' ⟨hf.mapsTo hx, hfx⟩
    rw [hf.leftInvOn hx] at e
    exact e ▸ hfx

/-- **The shape of a cap.** -/
theorem isShaped_of_cone {c : ℝ × ℝ} {l s t₀ e : ℝ} {p : Trace.Space}
    {q : Trace.Space → ℝ × ℝ} (hl : 0 < l) (hs : 0 < s) (hs8 : s < 1 / 8) (he : e = 0 ∨ e = 1)
    (hsupp : T.support =
      {x | x.2 ∈ uIcc (5 / 8) e ∧ taxi (x.1 - c) = l * min 1 (|x.2 - 5 / 8| / s)})
    (hg : ∀ x, endMap h₀ h₁ (x, e) = (g x, e))
    (hZ : ∀ x, taxi (x - c) ≤ l → x ∉ Z) (hSZ : ∀ y ∈ S, y.1 ∉ h₀ '' Z)
    (hS : IsCompact S) (hp : p ∈ S) (hpt : p.2 = t₀) (ht : t₀ ∈ Ioo (0 : ℝ) 1)
    (hrange : ∀ y ∈ S, y.2 ∈ uIcc t₀ e) (honly : ∀ y ∈ S, y.2 = t₀ → y = p)
    (hq : ContinuousOn q (S \ {p}))
    (hend : ∀ y ∈ S, y.2 = e → q y = y.1)
    (hmem : ∀ y ∈ S, y ≠ p → (q y, e) ∈ S)
    (hinj : ∀ y ∈ S, ∀ y' ∈ S, y ≠ p → y' ≠ p → y.2 = y'.2 → q y = q y' → y = y')
    (hsurj : ∀ τ ∈ uIcc t₀ e, τ ≠ t₀ → ∀ z, (z, e) ∈ S → ∃ y ∈ S, y.2 = τ ∧ q y = z)
    (hC : ∀ z, (z, e) ∈ S ↔ taxi (g.symm z - c) = l) :
    IsShaped h₀ h₁ Z T S := by
  classical
  set k := (e - 5 / 8) / (e - t₀)
  have het : e - t₀ ≠ 0 := by
    rcases he with rfl | rfl <;> [linarith [ht.1]; linarith [ht.2]]
  have hk : 0 < k := by
    simp only [k]
    rcases he with rfl | rfl
    · exact div_pos_of_neg_of_neg (by norm_num) (by linarith [ht.1])
    · exact div_pos (by norm_num) (by linarith [ht.2])
  set θ : ℝ → ℝ := fun τ => 5 / 8 + k * (τ - t₀)
  have hθe : θ e = e := by
    simp only [θ, k]
    field_simp
    ring
  have hθmono : ∀ {σ τ}, θ σ ≤ θ τ ↔ σ ≤ τ := fun {σ τ} => by
    simp only [θ, add_le_add_iff_left, mul_le_mul_iff_right₀ hk, sub_le_sub_iff_right]
  have hθmem : ∀ τ, θ τ ∈ uIcc (5 / 8) e ↔ τ ∈ uIcc t₀ e := fun τ => by
    conv_lhs => rw [show (5 / 8 : ℝ) = θ t₀ by simp [θ], ← hθe]
    simp only [mem_uIcc, hθmono]
  set μ : ℝ → ℝ := fun u => min 1 (|u - 5 / 8| / s)
  have hμ0 : ∀ u, 0 ≤ μ u := fun u => le_min zero_le_one (div_nonneg (abs_nonneg _) hs.le)
  have hμe : μ e = 1 := min_eq_left ((one_le_div hs).2 (by
    rcases he with rfl | rfl <;> norm_num <;> linarith))
  have hμpos : ∀ {τ}, τ ≠ t₀ → 0 < μ (θ τ) := fun {τ} h => lt_min one_pos (div_pos (abs_pos.2
    (by simpa [θ, hk.ne'] using sub_ne_zero.2 h)) hs)
  set dir : Trace.Space → ℝ × ℝ := fun y => g.symm (q y) - c
  have hdir : ∀ y ∈ S, y ≠ p → taxi (dir y) = l := fun y hy hne =>
    (hC _).1 (hmem y hy hne)
  set b : Trace.Space → Trace.Space :=
    fun y => if y = p then (c, 5 / 8) else (c + μ (θ y.2) • dir y, θ y.2)
  have hb2 : ∀ y, (b y).2 = θ y.2 := fun y => by
    by_cases h : y = p
    · simp [b, h, hpt, θ]
    · simp [b, h]
  have hb1 : ∀ y, y ≠ p → (b y).1 = c + μ (θ y.2) • dir y := fun y h => by simp [b, h]
  have hne_time : ∀ y ∈ S, y ≠ p → y.2 ≠ t₀ := fun y hy hne h => hne (honly y hy h)
  have hbmaps : MapsTo b S T.support := by
    intro y hy
    rw [hsupp]
    refine ⟨(hb2 y).symm ▸ (hθmem _).2 (hrange y hy), ?_⟩
    by_cases h : y = p
    · simp [b, h, taxi]
    · rw [hb1 y h, add_sub_cancel_left, taxi_smul (hμ0 _), hdir y hy h, hb2 y, mul_comm]
  have hbsurj : T.support ⊆ b '' S := by
    rintro ⟨x, u⟩ hx
    rw [hsupp] at hx
    obtain ⟨hu, hxl⟩ := hx
    simp only at hu hxl
    obtain ⟨τ, rfl⟩ : ∃ τ, θ τ = u := ⟨t₀ + (u - 5 / 8) / k, by
      simp only [θ]
      field_simp
      ring⟩
    by_cases h : τ = t₀
    · have hxc : x = c := by
        have : taxi (x - c) = 0 := by simpa [h, θ] using hxl
        simp only [taxi] at this
        exact sub_eq_zero.1 (Prod.ext
          (abs_eq_zero.1 (by linarith [abs_nonneg (x - c).1, abs_nonneg (x - c).2]))
          (abs_eq_zero.1 (by linarith [abs_nonneg (x - c).1, abs_nonneg (x - c).2])))
      exact ⟨p, hp, by simp [b, hxc, h, θ]⟩
    · have hμ := hμpos h
      obtain ⟨y, hy, hyt, hyq⟩ := hsurj τ ((hθmem τ).1 hu) h
        (g (c + (μ (θ τ))⁻¹ • (x - c))) ((hC _).2 (by
          rw [g.symm_apply_apply, add_sub_cancel_left, taxi_smul (inv_nonneg.2 hμ.le), hxl]
          show (μ (θ τ))⁻¹ * (l * μ (θ τ)) = l
          field_simp))
      have hyp : y ≠ p := fun e' => h (hyt.symm.trans (e' ▸ hpt))
      refine ⟨y, hy, Prod.ext ?_ (by rw [hb2, hyt])⟩
      simp only [hb1 y hyp, hyt, dir, hyq, g.symm_apply_apply, add_sub_cancel_left, smul_smul,
        mul_inv_cancel₀ hμ.ne', one_smul, add_sub_cancel]
  have himg : b '' S = T.support := hbmaps.image_subset.antisymm hbsurj
  have hbinj : InjOn b S := by
    intro y hy y' hy' hyy
    have ht' : y.2 = y'.2 := by
      have := congrArg Prod.snd hyy
      simpa [hb2, θ, hk.ne'] using this
    by_cases h : y = p
    · exact h.trans (honly y' hy' (ht' ▸ h ▸ hpt)).symm
    by_cases h' : y' = p
    · exact absurd (honly y hy (ht'.trans (h' ▸ hpt))) h
    have e₁ := congrArg Prod.fst hyy
    rw [hb1 y h, hb1 y' h', ← ht'] at e₁
    exact hinj y hy y' hy' h h' ht' (g.symm.injective (sub_left_injective
      (smul_right_injective _ (hμpos (hne_time y hy h)).ne' (add_left_cancel e₁))))
  have hθc : Continuous θ := by simp only [θ]; fun_prop
  have hμc : Continuous fun y : Trace.Space => μ (θ y.2) :=
    continuous_const.min (((hθc.comp continuous_snd).sub continuous_const).abs.div_const _)
  have hbc : ContinuousOn b S := by
    intro y hy
    by_cases h : y = p
    · subst h
      have hby : b y = (c, 5 / 8) := by simp [b]
      have h2 : Tendsto (fun z => (b z).2) (𝓝[S] y) (𝓝 (5 / 8)) := by
        have := ((hθc.comp continuous_snd).continuousWithinAt (s := S) (x := y)).tendsto
        simpa [Function.comp_def, hb2, hpt, θ] using this
      have h1 : Tendsto (fun z => (b z).1) (𝓝[S] y) (𝓝 c) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (g := fun z : Trace.Space => μ (θ z.2) * l)
          (Eventually.of_forall fun z => norm_nonneg _)
          (eventually_nhdsWithin_of_forall fun z hz => ?_) ?_
        · by_cases hzy : z = y
          · simp [hzy, hby, mul_nonneg (hμ0 _) hl.le]
          · rw [hb1 z hzy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hμ0 _)]
            refine mul_le_mul_of_nonneg_left ?_ (hμ0 _)
            rw [← hdir z hz hzy, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
            exact max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)
        · have := (hμc.continuousWithinAt (s := S) (x := y)).tendsto.mul_const l
          simpa [hpt, θ, μ] using this
      show Tendsto b (𝓝[S] y) (𝓝 (b y))
      rw [hby]
      exact h1.prodMk_nhds h2
    · have hopen : S \ {p} ∈ 𝓝[S] y :=
        inter_mem_nhdsWithin S (isOpen_compl_singleton.mem_nhds h)
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hopen
      have hc : ContinuousOn (fun z : Trace.Space => (c + μ (θ z.2) • dir z, θ z.2)) (S \ {p}) :=
        (continuousOn_const.add (hμc.continuousOn.smul
          ((g.symm.continuous.comp_continuousOn hq).sub continuousOn_const))).prodMk
          (hθc.comp continuous_snd).continuousOn
      exact (hc.congr fun z hz => by simp [b, show z ≠ p from hz.2]) y ⟨hy, h⟩
  -- the other way
  set a := Function.invFunOn b S
  have hab : ∀ y ∈ S, a (b y) = y := fun y hy => hbinj.leftInvOn_invFunOn hy
  refine ⟨a, himg ▸ Jordan.continuousOn_invFunOn hS hbc hbinj, ?_, ?_, ?_, ?_⟩
  · rw [← himg]
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
    rw [hab y hy, hab y' hy'] at h
    rw [h]
  · rw [← himg, image_image]
    exact (image_congr hab).trans (image_id _)
  · rintro ⟨x, u⟩ ⟨hx, hrim⟩
    rw [hsupp] at hx
    obtain ⟨hu, hxl⟩ := hx
    simp only at hu hxl
    have hle : taxi (x - c) ≤ l := hxl.trans_le (mul_le_of_le_one_right hl.le (min_le_left _ _))
    rcases hrim with hrim | hrim | hrim
    · exact absurd hrim (hZ x hle)
    all_goals
      obtain rfl : u = e := by
        simp only at hrim
        rcases he with rfl | rfl <;> rw [mem_uIcc] at hu <;> rcases hu with hu | hu <;> linarith
      have hμ1 : min 1 (|u - 5 / 8| / s) = 1 := hμe
      rw [hμ1, mul_one] at hxl
      have hxS : (g x, u) ∈ S := (hC _).2 (by rw [g.symm_apply_apply]; exact hxl)
      have hgp : (g x, u) ≠ p := fun h => by
        rcases he with rfl | rfl <;>
          linarith [show _ = t₀ from (congrArg Prod.snd h).trans hpt, ht.1, ht.2]
      have hb : b (g x, u) = (x, u) := by
        refine Prod.ext ?_ (by rw [hb2, hθe])
        simp only [hb1 _ hgp, hθe, hμe, dir, hend _ hxS rfl, g.symm_apply_apply, one_smul,
          add_sub_cancel]
      rw [hg, ← hb, hab _ hxS]
  · rintro x hx hrim
    obtain ⟨y, hy, rfl⟩ := himg.superset hx
    rw [hab y hy] at hrim
    rcases hrim with hrim | hrim | hrim
    · exact absurd hrim (hSZ y hy)
    all_goals
      have hy2 : y.2 = e := by
        have := hrange y hy
        rcases he with rfl | rfl <;> rw [mem_uIcc] at this <;> rcases this with h | h <;>
          linarith [ht.1, ht.2]
      refine Or.inr (he.imp (fun h => ?_) fun h => ?_) <;> rw [hb2, hy2, hθe, h]

end FloerLinks.EventValues

end
