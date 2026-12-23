/-
Bands crossing a rim smoothly made straight in the slab.
-/
import Canon.Bridge.Proofs.Guts.Straight.Arcs
import Canon.Bridge.Proofs.Guts.Straight.SlabRegular
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.Levels

/-!
# Bands made straight in one slab

Bands that cross a rim along the height, the collar coordinates being smooth there, are moved
without moving the boundary until near the middle disc they are the product of their meeting with
it, which is then a finite set of disjoint arcs and circles: they are made regular in a band of
levels, a product near a regular level, and this level is slid to the middle away from the rim.

## Main results

* `SkeinStructure.Guts.exists_slide`: slides of a slab along its height.
* `SkeinStructure.Guts.exists_straight_slab`
-/

open Set Filter Topology Metric
open scoped ContDiff unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P T : Set X} {m : ℕ} {base : Set ℂ}

/-- A slide of the slab along its height by a multiple, depending on the point of the disc, of a
profile that is one near the middle level. -/
theorem exists_slide {a : closedBall (0 : ℂ) 1 → ℝ} (ha : Continuous a) {w : ℝ} (hw : 0 < w)
    (hbd : ∀ z, |a z| ≤ w / 4) :
    ∃ k : I → SlabModel ≃ₜ SlabModel, Continuous (fun p : I × SlabModel => k p.1 p.2) ∧
      k 0 = Homeomorph.refl SlabModel ∧ (∀ t p, (k t p).1 = p.1) ∧
      (∀ t p, w ≤ |p.2| → k t p = p) ∧ (∀ t p, a p.1 = 0 → k t p = p) ∧
      ∀ p : SlabModel, |p.2| ≤ w / 2 → k 1 p = (p.1, p.2 - a p.1) := by
  set χ : ℝ → ℝ := fun s => max 0 (min 1 (2 - 2 * |s| / w)) with hχ
  have hχc : Continuous χ := by fun_prop
  have hχ0 : ∀ s, w ≤ |s| → χ s = 0 := fun s hs => by
    have : 2 - 2 * |s| / w ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hw]
      linarith
    simp [hχ, min_eq_right (this.trans zero_le_one), max_eq_left this]
  have hχ1 : ∀ s, |s| ≤ w / 2 → χ s = 1 := fun s hs => by
    have : 1 ≤ 2 - 2 * |s| / w := by
      have : 2 * |s| / w ≤ 1 := by rw [div_le_one hw]; linarith
      linarith
    simp [hχ, min_eq_left this]
  have hlip : ∀ s s', |χ s - χ s'| ≤ 2 / w * |s - s'| := fun s s' => by
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; positivity) ?_)
    refine (abs_min_sub_min_le_max 1 _ 1 _).trans (max_le (by simp; positivity) ?_)
    rw [show 2 - 2 * |s| / w - (2 - 2 * |s'| / w) = 2 / w * (|s'| - |s|) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / w)]
    exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub s' s).trans_eq (abs_sub_comm s' s))
      (by positivity)
  set f : I → SlabModel → SlabModel := fun t p => (p.1, p.2 - (t : ℝ) * a p.1 * χ p.2) with hf
  have hfc : Continuous fun p : I × SlabModel => f p.1 p.2 := by fun_prop
  have hmono : ∀ (t : I) z, StrictMono fun s => s - (t : ℝ) * a z * χ s := fun t z s s' hs => by
    have h1 : |(t : ℝ) * a z * (χ s' - χ s)| ≤ w / 4 * (2 / w * |s' - s|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg t.2.1]
      exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans (hbd z)) (hlip s' s)
        (abs_nonneg _) (by positivity)
    rw [show w / 4 * (2 / w * |s' - s|) = |s' - s| / 2 by field_simp; ring,
      abs_of_pos (sub_pos.2 hs)] at h1
    show s - _ < s' - _
    linarith [le_abs_self ((t : ℝ) * a z * (χ s' - χ s))]
  have hout : ∀ t p, w ≤ |p.2| → f t p = p := fun t p hp => by simp [hf, hχ0 _ hp]
  have hbij : ∀ t, Function.Bijective (f t) := fun t => by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      change p.1 = q.1 at h1
      change p.2 - (t : ℝ) * a p.1 * χ p.2 = q.2 - (t : ℝ) * a q.1 * χ q.2 at h2
      rw [← h1] at h2
      exact Prod.ext h1 ((hmono t p.1).injective h2)
    · have hsurj : Function.Surjective fun s => s - (t : ℝ) * a q.1 * χ s := by
        refine (continuous_id.sub (continuous_const.mul hχc)).surjective
          (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
        · filter_upwards [eventually_ge_atTop w] with s hs
          simp [hχ0 s (hs.trans (le_abs_self s))]
        · filter_upwards [eventually_le_atBot (-w)] with s hs
          simp [hχ0 s ((le_neg_of_le_neg hs).trans (neg_le_abs s))]
      obtain ⟨s, hs⟩ := hsurj q.2
      exact ⟨(q.1, s), Prod.ext rfl hs⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hhomeo : ∀ t, ∃ e : SlabModel ≃ₜ SlabModel, ⇑e = f t := fun t => by
    have hct : Continuous (f t) := hfc.comp (Continuous.prodMk_right t)
    have htend : Tendsto (f t) (cocompact SlabModel) (cocompact SlabModel) :=
      tendsto_id.congr' (Filter.mem_of_superset
        (isCompact_univ.prod (isCompact_Icc (a := -w) (b := w))).compl_mem_cocompact fun p hp => by
          refine (hout t p ?_).symm
          by_contra h
          rw [not_le, abs_lt] at h
          exact hp ⟨trivial, h.1.le, h.2.le⟩)
    exact ⟨(Equiv.ofBijective _ (hbij t)).toHomeomorphOfContinuousClosed hct
      ((isProperMap_iff_tendsto_cocompact.2 ⟨hct, htend⟩).isClosedMap), rfl⟩
  choose k hk using hhomeo
  refine ⟨k, by simpa only [hk] using hfc, Homeomorph.ext fun p => ?_, fun t p => by rw [hk],
    fun t p hp => by rw [hk, hout t p hp], fun t p hp => ?_, fun p hp => ?_⟩
  · rw [hk]
    simp [hf]
  · rw [hk]
    simp [hf, hp]
  · rw [hk]
    simp [hf, hχ1 _ hp]

/-- **Bands crossing a rim smoothly made straight in the slab.** -/
theorem exists_straight_slab [T2Space X] (hPc : IsClosed P)
    (hsub : P ⊆ TopManifold.boundary 3 X) (D : DiscSystem P m) (i : Fin m)
    {c : ↥base × ℝ → X} (hc : IsBandChart P T base c)
    (hfin : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ D.slab i (z, 0) ∈ T}.Finite)
    (hrim : ∃ ε > (0 : ℝ), ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ ε →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    (hcross : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → D.slab i (z, 0) ∈ T →
      IsCrossingChart D i z c) {d : ℝ} (hd : 0 < d) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧
      (∀ t, ∀ x ∈ TopManifold.boundary 3 X, h t x = x) ∧
      (∀ t, ∀ x ∉ D.slab i '' {p | |p.2| < d}, h t x = x) ∧
      (∃ ε > (0 : ℝ), ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), |t| ≤ ε →
        (D.slab i (z, t) ∈ h 1 '' T ↔ D.slab i (z, 0) ∈ h 1 '' T)) ∧
      ∃ (a b : ℕ) (α : Fin a → C(I, closedBall (0 : ℂ) 1))
        (γ : Fin b → C(Circle, closedBall (0 : ℂ) 1)),
        (∀ j, IsEmbedding (α j)) ∧ (∀ j, IsEmbedding (γ j)) ∧
        Pairwise (fun j j' => Disjoint (range (α j)) (range (α j'))) ∧
        Pairwise (fun j j' => Disjoint (range (γ j)) (range (γ j'))) ∧
        (∀ j j', Disjoint (range (α j)) (range (γ j'))) ∧
        (∀ j s, ‖((α j s : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) ∧
        (∀ j u, ‖((γ j u : closedBall (0 : ℂ) 1) : ℂ)‖ < 1) ∧
        {z | D.slab i (z, 0) ∈ h 1 '' T} = (⋃ j, range (α j)) ∪ ⋃ j, range (γ j) := by
  obtain ⟨h₁, O, F, η, t₁, w, hK₁, hb₁, hd₁, hη, hw, hwd, ht₁, hO, hF, hTO, hiff, hcollar, hvertT,
    hreg⟩ := exists_slab_regular hPc hsub D i hc hfin hrim hcross hd
  set T₂ := h₁ 1 '' T
  have hT₂c : IsClosed T₂ := by
    refine (h₁ 1).isClosed_image.2 ?_
    rw [← hc.range_zero]
    have := isCompact_iff_compactSpace.1 hc.isCompact
    exact (isCompact_range
      (hc.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hjc := (D.isOpenEmbedding_slab i).continuous
  have ht₁w : |t₁| ≤ w := by linarith [abs_nonneg t₁]
  -- the levels stretched about the regular one
  set b : ℝ := w / 4 with hb
  have hb0 : 0 < b := by positivity
  set A : SlabModel ≃ₜ SlabModel := (Homeomorph.refl _).prodCongr
    ((Homeomorph.mulLeft₀ b hb0.ne').trans (Homeomorph.addLeft t₁)) with hA
  have hAa : ∀ q, A q = (q.1, t₁ + b * q.2) := fun q => rfl
  set T' : Set SlabModel := A ⁻¹' (D.slab i ⁻¹' T₂)
  set O' : Set (ℂ × ℝ) := (fun x : ℂ × ℝ => (x.1, t₁ + b * x.2)) ⁻¹' O
  set F' : ℂ × ℝ → ℝ := fun x => F (x.1, t₁ + b * x.2)
  have haff : ContDiff ℝ ∞ fun x : ℂ × ℝ => (x.1, t₁ + b * x.2) := by fun_prop
  have hF' : ContDiffOn ℝ ∞ F' O' := hF.comp haff.contDiffOn fun x hx => hx
  have hderiv : ∀ x ∈ O', ∀ v : ℂ × ℝ,
      fderiv ℝ F' x v = fderiv ℝ F (x.1, t₁ + b * x.2) (v.1, b * v.2) := fun x hx v => by
    have hA' : HasFDerivAt (fun x : ℂ × ℝ => (x.1, t₁ + b * x.2))
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℂ ℝ)) x :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul b).const_add t₁)
    have hF₀ : HasFDerivAt F (fderiv ℝ F (x.1, t₁ + b * x.2)) (x.1, t₁ + b * x.2) :=
      ((hF.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h : HasFDerivAt F' _ x := hF₀.comp x hA'
    rw [h.fderiv]
    rfl
  obtain ⟨g, hgc, hg0, hgout, hgrim, ε, hε, hprod⟩ := exists_product_of_regular (T := T')
    ((hT₂c.preimage hjc).preimage A.continuous) (hO.preimage haff.continuous) hF'
    (fun z hz => hTO (z, t₁ + b * 0) (by simpa using ht₁w) hz)
    (fun p hp => hiff (A p) hp) hη
    (fun x hx hxη => by
      rw [hderiv x hx]
      have h0 := (hcollar _ hx hxη).1
      rw [show ((0 : ℂ), b * (1 : ℝ)) = b • ((0 : ℂ), (1 : ℝ)) by simp, map_smul, h0, smul_zero])
    (fun z hz => by
      have hz' : D.slab i (z, t₁) ∈ T₂ := by simpa [T', hAa] using hz
      obtain ⟨v, hv⟩ := hreg z hz'
      refine ⟨v, ?_⟩
      rw [hderiv _ (hTO (z, t₁ + b * 0) (by simpa using ht₁w) hz)]
      simpa using hv)
  -- the level slid to the middle, less near the rim
  set cut : ℝ → ℝ := fun ρ => max 0 (min 1 ((1 - ρ) / (η / 2))) with hcut
  have hcut1 : ∀ ρ, ρ ≤ 1 - η / 2 → cut ρ = 1 := fun ρ hρ => by
    have : 1 ≤ (1 - ρ) / (η / 2) := by rw [one_le_div (by positivity)]; linarith
    simp [hcut, min_eq_left this]
  have hcutb : ∀ ρ, |t₁ * cut ρ| ≤ |t₁| := fun ρ => by
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨s, hsc, hs0, hs1, hsout, hsfix, hsmid⟩ := exists_slide
    (a := fun z : closedBall (0 : ℂ) 1 => t₁ * cut ‖(z : ℂ)‖) (by fun_prop) hw
    (fun z => (hcutb _).trans (by linarith))
  set k : I → SlabModel ≃ₜ SlabModel := fun t => ((A.symm.trans (g t)).trans A).trans (s t) with hk
  have hka : ∀ t p, k t p = s t (A (g t (A.symm p))) := fun t p => rfl
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hAs : ∀ p, A.symm p = (p.1, (p.2 - t₁) / b) := fun p => by
    rw [Homeomorph.symm_apply_eq, hAa]
    refine Prod.ext rfl ?_
    show p.2 = t₁ + b * ((p.2 - t₁) / b)
    field_simp
    ring
  have hkout : ∀ t p, p ∉ (univ : Set (closedBall (0 : ℂ) 1)) ×ˢ Icc (-w) w → k t p = p :=
    fun t p hp => by
      have hpw : w < |p.2| := not_le.1 fun h => hp ⟨trivial, abs_le.1 h⟩
      have h1 : g t (A.symm p) = A.symm p := hgout t _ (by
        rw [hAs]
        show 1 ≤ |(p.2 - t₁) / b|
        rw [abs_div, abs_of_pos hb0, one_le_div hb0]
        linarith [abs_sub_abs_le_abs_sub p.2 t₁])
      rw [hka, h1, A.apply_symm_apply, hsout t p hpw.le]
  have hkrim : ∀ t (p : SlabModel), ‖(p.1 : ℂ)‖ = 1 → k t p = p := fun t p hp => by
    have h1 : g t (A.symm p) = A.symm p := hgrim t _ (by
      rw [hAs]
      show 1 - η < ‖(p.1 : ℂ)‖
      linarith)
    rw [hka, h1, A.apply_symm_apply, hsfix t p ?_]
    show t₁ * cut ‖(p.1 : ℂ)‖ = 0
    simp [hcut, hp]
  obtain ⟨H, hHK, hHj, hHout⟩ := DiscSystem.exists_keepsSet_slab hPc hsub i (h := k)
    (hsc.comp (continuous_fst.prodMk (A.continuous.comp (hgc.comp (continuous_fst.prodMk
      (A.symm.continuous.comp continuous_snd))))))
    (Homeomorph.ext fun p => by rw [hka, hg0, hs0]; exact A.apply_symm_apply p)
    (isCompact_univ.prod (isCompact_Icc (a := -w) (b := w))) hkout
    (fun t p hp => by rw [hkrim t p hp.1])
  -- the slide moves only levels in the band, and only within it
  have hHd : ∀ t, ∀ x ∉ D.slab i '' {p | |p.2| < d}, H t x = x := fun t x hx => by
    by_cases hxK : x ∈ D.slab i '' (univ ×ˢ Icc (-w) w)
    · obtain ⟨p, hp, rfl⟩ := hxK
      rw [hHj]
      have hpd : d ≤ |p.2| := not_lt.1 fun h => hx ⟨p, h, rfl⟩
      have hpw : w ≤ |p.2| := hwd.trans hpd
      have h1 : g t (A.symm p) = A.symm p := hgout t _ (by
        rw [hAs]
        show 1 ≤ |(p.2 - t₁) / b|
        rw [abs_div, abs_of_pos hb0, one_le_div hb0]
        linarith [abs_sub_abs_le_abs_sub p.2 t₁])
      rw [hka, h1, A.apply_symm_apply, hsout t p hpw]
    · exact hHout t x hxK
  have hHb : ∀ t, ∀ x ∈ TopManifold.boundary 3 X, H t x = x := fun t x hx => by
    by_cases hxK : x ∈ D.slab i '' (univ ×ˢ Icc (-w) w)
    · obtain ⟨p, -, rfl⟩ := hxK
      rw [hHj, hkrim t p ((D.slab_mem_boundary_iff i p).1 hx)]
    · exact hHout t x hxK
  refine ⟨fun t => (h₁ t).trans (H t), hK₁.trans hHK, fun t x hx => ?_, fun t x hx => ?_, ?_⟩
  · show H t (h₁ t x) = x
    rw [hb₁ t x hx, hHb t x hx]
  · show H t (h₁ t x) = x
    rw [hd₁ t x hx, hHd t x hx]
  -- the trace
  set Z : Set (closedBall (0 : ℂ) 1) := {z | D.slab i (z, t₁) ∈ T₂}
  have himg : ((h₁ 1).trans (H 1)) '' T = H 1 '' T₂ := by
    show (H 1 ∘ h₁ 1) '' T = _
    rw [image_comp]
  have hmem : ∀ q, D.slab i q ∈ H 1 '' T₂ ↔ D.slab i ((k 1).symm q) ∈ T₂ := fun q => by
    have hq : H 1 (D.slab i ((k 1).symm q)) = D.slab i q := by
      rw [hHj, Homeomorph.apply_symm_apply]
    conv_lhs => rw [← hq, (H 1).injective.mem_set_image]
  have hmain : ∀ (z : closedBall (0 : ℂ) 1) (u : ℝ), |u| ≤ min (b * ε) b →
      (D.slab i (z, u) ∈ H 1 '' T₂ ↔ z ∈ Z) := fun z u hu => by
    rw [hmem]
    set az := t₁ * cut ‖(z : ℂ)‖ with haz
    have huw : |u + az| ≤ w / 2 := by
      linarith [abs_add_le u az, hcutb ‖(z : ℂ)‖, hu.trans (min_le_right _ _)]
    have hslide : s 1 (z, u + az) = (z, u) := by
      rw [hsmid (z, u + az) huw]
      simp [haz]
    set v := (g 1).symm (A.symm (z, u + az)) with hv
    have hkv : k 1 (A v) = (z, u) := by
      rw [hka, A.symm_apply_apply, hv, Homeomorph.apply_symm_apply, A.apply_symm_apply, hslide]
    rw [(Homeomorph.symm_apply_eq _).2 hkv.symm]
    show v ∈ T' ↔ _
    have hvT : v ∈ T' ↔ A.symm (z, u + az) ∈ g 1 '' T' := by
      conv_rhs => rw [← (g 1).apply_symm_apply (A.symm (z, u + az))]
      exact ((g 1).injective.mem_set_image).symm
    by_cases hz : ‖(z : ℂ)‖ ≤ 1 - η / 2
    · rw [hvT, hAs]
      have : (u + az - t₁) / b = u / b := by rw [haz, hcut1 _ hz]; ring
      rw [this, (hprod z).2 (u / b) (by
        rw [abs_div, abs_of_pos hb0, div_le_iff₀ hb0]
        linarith [hu.trans (min_le_left _ _)])]
      simp [T', Z, hAa]
    · have hzη : 1 - η < ‖(z : ℂ)‖ := by linarith
      have hfix : v = A.symm (z, u + az) := by
        rw [hv, Homeomorph.symm_apply_eq, hgrim 1 _ (by rw [hAs]; exact hzη)]
      show D.slab i (A v) ∈ T₂ ↔ _
      rw [hfix, A.apply_symm_apply]
      exact ⟨hvertT z _ t₁ hzη (by linarith) ht₁w, hvertT z t₁ _ hzη ht₁w (by linarith)⟩
  refine ⟨⟨min (b * ε) b, lt_min (by positivity) hb0, fun z t ht => ?_⟩, ?_⟩
  · rw [himg, hmain z t ht, hmain z 0 (by simp; constructor <;> positivity)]
  rw [show {z | D.slab i (z, 0) ∈ ((h₁ 1).trans (H 1)) '' T} = Z from ext fun z => by
    show D.slab i (z, 0) ∈ ((h₁ 1).trans (H 1)) '' T ↔ _
    rw [himg, hmain z 0 (by simp; constructor <;> positivity)]]
  have hslice : ContDiff ℝ ∞ fun a : ℂ => (a, t₁) := contDiff_id.prodMk contDiff_const
  have hder : ∀ a, (a, t₁) ∈ O → ∀ v : ℂ,
      fderiv ℝ (fun a : ℂ => F (a, t₁)) a v = fderiv ℝ F (a, t₁) (v, 0) := fun a ha v => by
    have hF₀ : HasFDerivAt F (fderiv ℝ F (a, t₁)) (a, t₁) :=
      ((hF.contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
    have h : HasFDerivAt (fun a : ℂ => F (a, t₁)) _ a :=
      hF₀.comp a (hasFDerivAt_prodMk_left a t₁)
    rw [h.fderiv]
    rfl
  refine exists_arcs_of_regular (F := fun a : ℂ => F (a, t₁))
    ((hT₂c.preimage hjc).preimage (continuous_id.prodMk continuous_const))
    (hO.preimage hslice.continuous) (hF.comp hslice.contDiffOn fun a ha => ha)
    (fun z hz => hTO (z, t₁) ht₁w hz) (fun z hz => hiff (z, t₁) hz) hη
    (fun a ha hη' => ?_) fun z hz => ?_
  · rw [hder a ha]
    exact (hcollar _ ha (by show 1 - η < ‖a‖; linarith [neg_lt_of_abs_lt hη'])).2
  · obtain ⟨v, hv⟩ := hreg z hz
    exact fun h0 => hv (by rw [← hder _ (hTO (z, t₁) ht₁w hz), h0]; rfl)

end SkeinStructure.Guts

end
