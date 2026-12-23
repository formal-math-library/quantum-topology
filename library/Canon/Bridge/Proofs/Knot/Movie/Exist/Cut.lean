import Canon.Bridge.Proofs.Knot.Movie.Exist.SameFrames

/-!
# Cuts where a cobordism is still

A cobordism is still at a time when near it all slices are one link. Such a cobordism is isotopic
to the stack of its parts before and after that time.

## Main definitions

* `Canon.LinkCobordism.IsStillAt`.

## Main results

* `Knot.LinkCobordism.exists_part`: the part between two collars.
* `Knot.LinkCobordism.exists_sameFrames_collar`: where it is still a cobordism may be taken to be
  a collar.
* `Knot.LinkCobordism.exists_cut`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.LinkCobordism

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ} {L : Link}

/-- Near the time `c` all slices of the cobordism are the link `L`. -/
def IsStillAt (T : LinkCobordism L₀ L₁) (c : ℝ) (L : Link) : Prop :=
  ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - c| ≤ δ → T.IsSliceAt τ L

theorem IsStillAt.isSliceAt (h : T.IsStillAt c L) (hc : c ∈ Icc (0 : ℝ) 1) : T.IsSliceAt c L :=
  let ⟨_, hδ, hs⟩ := h
  hs c hc (by simpa using hδ.le)

end Canon.LinkCobordism

namespace Knot.LinkCobordism

open Canon (SpaceTime)

variable {n₀ n₁ n k₀ k₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {K₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k₀}
  {K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k₁}

/-- The part of a cobordism between two times at which it is a collar. -/
theorem exists_part (S : LinkCobordism L₀ L₁) {a b δ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hδ : 0 < δ) (hA : IsCollarOn S.carrier S.coframe (Ioo (a - δ) (a + δ)) K₀)
    (hB : IsCollarOn S.carrier S.coframe (Ioo (b - δ) (b + δ)) K₁) :
    ∃ P : LinkCobordism K₀ K₁, P.toSlab.IsPart S.toSlab a b ∧
      ∃ η > 0, IsPieceOn P.carrier P.coframe (Ioo (-η) (1 + η)) S (b - a) a := by
  have hm : 0 < b - a := sub_pos.2 hab
  obtain ⟨η, hη, hη3, hηδ⟩ : ∃ η > 0, η ≤ 1 / 3 ∧ (b - a) * η < δ := by
    refine ⟨min (1 / 3) (δ / (b - a) / 2), by positivity, min_le_left _ _, ?_⟩
    have := mul_le_mul_of_nonneg_left (min_le_right (1 / 3) (δ / (b - a) / 2)) hm.le
    rw [← mul_div_assoc, mul_div_cancel₀ _ hm.ne'] at this
    linarith
  classical
  let C : Set SpaceTime := {p | if p.2 ≤ 0 then p.1 ∈ K₀.carrier
    else if 1 ≤ p.2 then p.1 ∈ K₁.carrier else (p.1, (b - a) * p.2 + a) ∈ S.carrier}
  let c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ) := fun p =>
    if p.2 ≤ 0 then collarCoframe (K₀.velocityAt p.1)
    else if 1 ≤ p.2 then collarCoframe (K₁.velocityAt p.1)
    else rescaleCoframe (b - a) (S.coframe (p.1, (b - a) * p.2 + a))
  have hinA : ∀ t, -η < t → t < η → (b - a) * t + a ∈ Ioo (a - δ) (a + δ) := fun t h1 h2 =>
    ⟨by nlinarith, by nlinarith⟩
  have hinB : ∀ t, 1 - η < t → t < 1 + η → (b - a) * t + a ∈ Ioo (b - δ) (b + δ) :=
    fun t h1 h2 => ⟨by nlinarith, by nlinarith⟩
  have hpiece : IsPieceOn C c (Ioo (-η) (1 + η)) S (b - a) a := by
    intro t ht x
    simp only [C, c, mem_ofPred_eq]
    split_ifs with h0 h1
    · refine ⟨((hA _ (hinA t ht.1 (by linarith))).1 x).symm, fun hx => ?_⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      rw [(hA _ (hinA t ht.1 (by linarith))).2 i s, K₀.velocityAt_apply,
        rescaleCoframe_collarCoframe hm.ne']
    · refine ⟨((hB _ (hinB t (by linarith) ht.2)).1 x).symm, fun hx => ?_⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      rw [(hB _ (hinB t (by linarith) ht.2)).2 i s, K₁.velocityAt_apply,
        rescaleCoframe_collarCoframe hm.ne']
    · exact ⟨Iff.rfl, fun _ => rfl⟩
  have hbot : IsCollarOn C c (Iio η) K₀ := fun t (ht : t < η) => by
    by_cases h0 : t ≤ 0
    · exact ⟨fun x => by simp [C, h0], fun i s => by simp [c, h0, K₀.velocityAt_apply]⟩
    · exact hpiece.isCollarOn hm.ne' hA t
        ⟨⟨by linarith, by linarith⟩, hinA t (by linarith) ht⟩
  have htop : IsCollarOn C c (Ioi (1 - η)) K₁ := fun t (ht : 1 - η < t) => by
    have h0 : ¬ t ≤ 0 := by linarith
    by_cases h1 : 1 ≤ t
    · exact ⟨fun x => by simp [C, h0, h1], fun i s => by simp [c, h0, h1, K₁.velocityAt_apply]⟩
    · exact hpiece.isCollarOn hm.ne' hB t
        ⟨⟨by linarith, by linarith⟩, hinB t ht (by linarith)⟩
  let P : LinkCobordism K₀ K₁ :=
    { carrier := C
      coframe := c
      exists_chart' := fun p hp =>
        if h0 : p.2 < η then hbot.exists_chart isOpen_Iio hp h0
        else if h1 : 1 - η < p.2 then htop.exists_chart isOpen_Ioi hp h1
        else hpiece.exists_chart isOpen_Ioo hm hp ⟨by linarith, by linarith⟩
      isCompact' := by
        have hS : IsCompact (S.surface ∩ {p | a ≤ p.2 ∧ p.2 ≤ b}) :=
          S.isCompact'.inter_right ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le continuous_snd continuous_const))
        convert hS.image (timeAffine (b - a) a hm.ne').symm.continuous using 1
        ext ⟨x, t⟩
        constructor
        · rintro ⟨hx, h0 : 0 ≤ t, h1 : t ≤ 1⟩
          refine ⟨(x, (b - a) * t + a), ⟨⟨((hpiece t ⟨by linarith, by linarith⟩ x).1).1 hx,
            show 0 ≤ (b - a) * t + a by nlinarith, show (b - a) * t + a ≤ 1 by nlinarith⟩,
            show a ≤ (b - a) * t + a by nlinarith, show (b - a) * t + a ≤ b by nlinarith⟩,
            Prod.ext rfl (affine_cancel_left hm.ne' a t)⟩
        · rintro ⟨⟨y, τ⟩, ⟨⟨hy, -⟩, h2 : a ≤ τ, h3 : τ ≤ b⟩, h⟩
          simp only [timeAffine_symm_apply, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h4 : 0 ≤ (τ - a) / (b - a) := div_nonneg (by linarith) hm.le
          have h5 : (τ - a) / (b - a) ≤ 1 := (div_le_one hm).2 (by linarith)
          refine ⟨((hpiece _ ⟨by linarith, by linarith⟩ y).1).2 ?_, h4, h5⟩
          rw [affine_cancel_right hm.ne']
          exact hy
      bottom' := ⟨η, hη, hbot⟩
      top' := ⟨η, hη, htop⟩ }
  exact ⟨P, IsPieceOn.isPart_toSlab (X := P) hpiece isOpen_Ioo
    (Icc_subset_Ioo (by linarith) (by linarith)) ha hab hb, η, hη, hpiece⟩

/-- Where a cobordism is still it may be taken to be a collar. -/
theorem exists_sameFrames_collar (S : LinkCobordism L₀ L₁) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (h : S.toSlab.IsStillAt c L.toPeriodOne) :
    ∃ (T : LinkCobordism L₀ L₁) (δ : ℝ), 0 < δ ∧ SameFrames S T ∧
      IsCollarOn T.carrier T.coframe (Ioo (c - δ) (c + δ)) L := by
  obtain ⟨δ', hδ', hstill⟩ := h
  obtain ⟨ε₀, hε₀, hbot⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, htop⟩ := S.exists_isCollarOn_top
  obtain ⟨δ, hδ, hδδ, hδc, hδc'⟩ : ∃ δ > 0, δ ≤ δ' ∧ δ ≤ c / 2 ∧ δ ≤ (1 - c) / 2 :=
    ⟨min δ' (min (c / 2) ((1 - c) / 2)),
      lt_min hδ' (lt_min (half_pos hc.1) (half_pos (sub_pos.2 hc.2))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  classical
  let k : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ) := fun p =>
    if p.2 ∈ Ioo (c - δ) (c + δ) then collarCoframe (L.velocityAt p.1) else S.coframe p
  obtain ⟨T, hTc, hTk, hT⟩ := S.exists_sameFrames k
    ⟨min ε₀ (c - δ), lt_min hε₀ (by linarith [hc.1]), fun t (ht : t < _) =>
      ⟨(hbot t (show t < ε₀ from ht.trans_le (min_le_left _ _))).1, fun i s => by
        rw [← (hbot t (show t < ε₀ from ht.trans_le (min_le_left _ _))).2 i s]
        exact if_neg fun hm => (ht.trans_le (min_le_right _ _)).not_gt hm.1⟩⟩
    ⟨min ε₁ (1 - c - δ), lt_min hε₁ (by linarith [hc.2]), fun t (ht : _ < t) =>
      ⟨(htop t (show 1 - ε₁ < t by linarith [min_le_left ε₁ (1 - c - δ)])).1, fun i s => by
        rw [← (htop t (show 1 - ε₁ < t by linarith [min_le_left ε₁ (1 - c - δ)])).2 i s]
        exact if_neg fun (hm : _ ∧ t < c + δ) => by linarith [min_le_right ε₁ (1 - c - δ), hm.2]⟩⟩
    fun V φ hφ q hq => by
      by_cases hqb : (φ q).2 ∈ Ioo (c - δ) (c + δ)
      swap
      · rw [show k (φ q) = S.coframe (φ q) from if_neg hqb]
        exact hφ.wedge_pos hq
      have hI : (φ q).2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hqb.1], by linarith [hqb.2]⟩
      have hs := hstill _ hI (abs_le.2 ⟨by linarith [hqb.1], by linarith [hqb.2]⟩)
      have hp : φ q ∈ S.surface := ⟨hφ.mapsTo hq, hI⟩
      obtain ⟨i, s, his⟩ := L.toPeriodOne.exists_eq_curve
        (hs.1 ▸ (hp : φ q ∈ S.toSlab.carrier) : (φ q).1 ∈ L.toPeriodOne.image)
      obtain ⟨w, hw, hpos⟩ := hs.2 i s
      rw [show ((L.toPeriodOne.curve i s, (φ q).2) : SpaceTime) = φ q from Prod.ext his rfl,
        S.isPositiveFrame_toSlab_iff hφ hq hp] at hpos
      obtain ⟨z, z', hz, hz', hdet⟩ := hpos
      set v := deriv (L.toPeriodOne.curve i) s
      have hv : v = (2 * Real.pi) • L.velocityAt (φ q).1 := by
        rw [← his, show L.toPeriodOne.curve i s = L i (2 * Real.pi * s) from rfl]
        erw [L.velocityAt_apply]
        exact Link.deriv_curve_comp_const_mul (L i) _ s
      have hne : L.velocityAt (φ q).1 ≠ 0 := fun h0 =>
        L.toPeriodOne.deriv_ne_zero i s (show v = 0 by rw [hv, h0, smul_zero])
      have hval : 0 < wedge (collarCoframe (L.velocityAt (φ q).1)) ((v, 0) : SpaceTime) w := by
        rw [hv]
        simp only [wedge, collarCoframe, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
          inner_smul_right, zero_apply, add_zero, zero_add, ContinuousLinearMap.id_apply,
          mul_zero, sub_zero, real_inner_self_eq_norm_sq]
        exact mul_pos (mul_pos (by positivity) (pow_pos (norm_pos_iff.2 hne) 2)) hw
      rw [show k (φ q) = collarCoframe (L.velocityAt (φ q).1) from if_pos hqb]
      rw [hz, hz', wedge_fderiv] at hval
      exact (pos_iff_pos_of_mul_pos hval).1 (by linarith)
  refine ⟨T, δ, hδ, hT, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
  · have hI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hTc, ← L.image_toPeriodOne,
      ← (hstill t hI (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1]
    exact ⟨fun hx => ⟨hx, hI⟩, fun hx => hx.1⟩
  · rw [hTk]
    simp [k, ht.1, ht.2, L.velocityAt_apply]

/-- A cobordism that is still at a time inside the interval is isotopic to the stack of its parts
before and after it. -/
theorem exists_cut (S : LinkCobordism L₀ L₁) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (h : S.toSlab.IsStillAt c L.toPeriodOne) :
    ∃ (S₁ : LinkCobordism L₀ L) (S₂ : LinkCobordism L L₁), S₁.toSlab.IsPart S.toSlab 0 c ∧
      S₂.toSlab.IsPart S.toSlab c 1 ∧ S.IsotopicB (S₁.stack S₂) := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨T, δT, hδT, hST, hband⟩ := S.exists_sameFrames_collar ⟨hc0, hc1⟩ h
  obtain ⟨ε₀, hε₀, hb⟩ := T.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, ht⟩ := T.exists_isCollarOn_top
  have hδ' : 0 < min δT (min ε₀ ε₁) := by positivity
  obtain ⟨S₁, hP₁, η₁, hη₁, hpiece₁⟩ := T.exists_part (a := 0) (b := c) (K₀ := L₀) (K₁ := L)
    le_rfl hc0 hc1.le hδ'
    (fun t ht' => hb t (show t < ε₀ by
      linarith [ht'.2, min_le_left ε₀ ε₁, min_le_right δT (min ε₀ ε₁)]))
    (fun t ht' => hband t ⟨by linarith [ht'.1, min_le_left δT (min ε₀ ε₁)],
      by linarith [ht'.2, min_le_left δT (min ε₀ ε₁)]⟩)
  obtain ⟨S₂, hP₂, η₂, hη₂, hpiece₂⟩ := T.exists_part (a := c) (b := 1) (K₀ := L) (K₁ := L₁)
    hc0.le hc1 le_rfl hδ'
    (fun t ht' => hband t ⟨by linarith [ht'.1, min_le_left δT (min ε₀ ε₁)],
      by linarith [ht'.2, min_le_left δT (min ε₀ ε₁)]⟩)
    (fun t ht' => ht t (show 1 - ε₁ < t by
      linarith [ht'.1, min_le_right ε₀ ε₁, min_le_right δT (min ε₀ ε₁)]))
  refine ⟨S₁, S₂, hP₁.congr_right hc0.le fun p u v _ => (hST p u v).symm,
    hP₂.congr_right hc1.le fun p u v _ => (hST p u v).symm, hST.isotopicB.comp ?_⟩
  set Y := S₁.stack S₂
  obtain ⟨εY, hεY, hYb⟩ := Y.exists_isCollarOn_bottom
  obtain ⟨εY', hεY', hYt⟩ := Y.exists_isCollarOn_top
  obtain ⟨ηY, hηY, hYm⟩ := exists_isCollarOn_stack_middle S₁ S₂
  set m₁ := (2 * c)⁻¹ with hm₁
  set m₂ := (2 * (1 - c))⁻¹ with hm₂
  have hc2 : 0 < 1 - c := sub_pos.2 hc1
  have hm₁' : 0 < m₁ := by positivity
  have hm₂' : 0 < m₂ := by positivity
  have e₁ : m₁ * c = 1 / 2 := by rw [hm₁]; field_simp
  have e₂ : m₂ * (1 - c) = 1 / 2 := by rw [hm₂]; field_simp
  obtain ⟨δ, hδ, hδc, hδc', hδT', hδ0, hδ1, hδa, hδb, hδm, hδm'⟩ : ∃ δ > 0, δ < c / 2 ∧
      δ < (1 - c) / 2 ∧ δ < δT ∧ δ < ε₀ ∧ δ < ε₁ ∧ m₁ * δ < εY ∧ m₂ * δ < εY' ∧
      m₁ * δ < ηY ∧ m₂ * δ < ηY := by
    have hlim : ∀ m : ℝ, Tendsto (fun d : ℝ => m * d) (𝓝[>] 0) (𝓝 0) := fun m => by
      simpa using ((continuous_const_mul m).tendsto 0).mono_left nhdsWithin_le_nhds
    have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and <| (hid.eventually_lt_const (half_pos hc0)).and <|
      (hid.eventually_lt_const (half_pos hc2)).and <| (hid.eventually_lt_const hδT).and <|
      (hid.eventually_lt_const hε₀).and <| (hid.eventually_lt_const hε₁).and <|
      ((hlim m₁).eventually_lt_const hεY).and <| ((hlim m₂).eventually_lt_const hεY').and <|
      ((hlim m₁).eventually_lt_const hηY).and ((hlim m₂).eventually_lt_const hηY)).exists
  have h1δ : 0 < m₁ * δ := mul_pos hm₁' hδ
  have h2δ : 0 < m₂ * δ := mul_pos hm₂' hδ
  obtain ⟨θ₁, hθ₁c, hθ₁', hθ₁a, hθ₁b⟩ := exists_glue_affine (f := id) contDiff_id
    (fun t => by simp) hm₁' 0 (a := 0) (b := δ) hδ (by simp only [id]; linarith)
  obtain ⟨θ₂, hθ₂c, hθ₂', hθ₂a, hθ₂b⟩ := exists_glue_affine hθ₁c hθ₁' hm₂' (1 - m₂)
    (a := c - δ) (b := c + δ) (by linarith)
    (by rw [hθ₁b (c - δ) (by linarith)]; nlinarith)
  obtain ⟨θ, hθc, hθ', hθa, hθb⟩ := exists_glue_affine hθ₂c hθ₂' (m := 1) one_pos 0
    (a := 1 - δ) (b := 1) (by linarith) (by rw [hθ₂b (1 - δ) (by linarith)]; nlinarith)
  have hθl : ∀ s ∈ Icc δ (c - δ), θ s = m₁ * s + 0 := fun s hs => by
    rw [hθa s (by linarith [hs.2]), hθ₂a s hs.2, hθ₁b s hs.1]
  have hθr : ∀ s ∈ Icc (c + δ) (1 - δ), θ s = m₂ * s + (1 - m₂) := fun s hs => by
    rw [hθa s hs.2, hθ₂b s hs.1]
  have hθ0 : ∀ t ≤ 0, θ t = t := fun t ht' => by
    rw [hθa t (by linarith), hθ₂a t (by linarith), hθ₁a t ht', id]
  have hθ1 : ∀ t, 1 ≤ t → θ t = t := fun t ht' => by rw [hθb t ht']; ring
  have hmono : Monotone θ := (strictMono_of_deriv_pos hθ').monotone
  have hYl : IsPieceOn Y.carrier Y.coframe (Iic (1 / 2) ∩ {t | 2 * t + 0 ∈ Ioo (-η₁) (1 + η₁)})
      T (2 * c) 0 := by
    have := (stack_isPieceOn_left S₁ S₂).trans hpiece₁
    simpa only [sub_zero, mul_zero, add_zero, mul_comm c 2] using this
  have hYr : IsPieceOn Y.carrier Y.coframe (Ici (1 / 2) ∩ {t | 2 * t + -1 ∈ Ioo (-η₂) (1 + η₂)})
      T (2 * (1 - c)) (2 * c - 1) := by
    have := (stack_isPieceOn_right S₁ S₂).trans hpiece₂
    convert this using 1 <;> ring
  have key : ∀ t x, ((x, θ t) ∈ Y.carrier ↔ (x, t) ∈ T.carrier) ∧ ((x, t) ∈ T.carrier →
      T.coframe (x, t) = rescaleCoframe (deriv θ t) (Y.coframe (x, θ t))) := by
    intro t x
    rcases le_or_gt t δ with h1 | h1
    · refine hb.timeChange hYb (show t < ε₀ by linarith) ?_ (hθ' t).ne' x
      show θ t < εY
      linarith [hmono h1, hθl δ ⟨le_rfl, by linarith⟩]
    rcases lt_or_ge t (c - δ) with h2 | h2
    · have : m₁ * t ≤ m₁ * c := mul_le_mul_of_nonneg_left (by linarith) hm₁'.le
      refine T.isPieceOn_self.timeChange hYl hθl ⟨h1, h2⟩ (mem_univ t) ⟨?_, ?_, ?_⟩
        (by rw [hm₁]; field_simp) (by ring) x
      · show m₁ * t + 0 ≤ 1 / 2
        linarith
      · linarith [mul_pos hm₁' (hδ.trans h1)]
      · linarith
    rcases le_or_gt t (c + δ) with h3 | h3
    · refine hband.timeChange hYm ⟨by linarith, by linarith⟩ ⟨?_, ?_⟩ (hθ' t).ne' x
      · nlinarith [hmono h2, hθl (c - δ) ⟨by linarith, le_rfl⟩]
      · nlinarith [hmono h3, hθr (c + δ) ⟨le_rfl, by linarith⟩]
    rcases lt_or_ge t (1 - δ) with h4 | h4
    · have hlo : m₂ * c ≤ m₂ * t := mul_le_mul_of_nonneg_left (by linarith) hm₂'.le
      have hhi : m₂ * t ≤ m₂ * 1 := mul_le_mul_of_nonneg_left (by linarith) hm₂'.le
      refine T.isPieceOn_self.timeChange hYr hθr ⟨h3, h4⟩ (mem_univ t) ⟨?_, ?_, ?_⟩
        (by rw [hm₂]; field_simp) (by rw [hm₂]; field_simp; ring) x
      · show 1 / 2 ≤ m₂ * t + (1 - m₂)
        linarith
      · linarith
      · linarith
    · refine ht.timeChange hYt (show 1 - ε₁ < t by linarith) ?_ (hθ' t).ne' x
      show 1 - εY' < θ t
      nlinarith [hmono h4, hθr (1 - δ) ⟨by linarith, le_rfl⟩]
  exact isotopic_of_timeChange θ hθc hθ' hθ0 hθ1 (fun t x => (key t x).1) fun t x => (key t x).2

end Knot.LinkCobordism

end
