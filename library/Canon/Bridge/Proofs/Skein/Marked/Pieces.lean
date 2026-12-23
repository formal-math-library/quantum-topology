/-
Sections of pieces of bands over framed curves.
-/
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Bridge.Proofs.Skein.Marked.Normal

/-!
# Sections of pieces over a framed curve

Pieces of bands are embedded rectangles, each with a set of allowed lengths, such that two
allowed sections which meet are one section up to its direction.  Over a framed curve which runs
along the middle lines of pieces and is nowhere tangent to them in its framing there is then one
section at each parameter, directed so that the velocity, the direction across and the framing
are positive, and near each parameter it runs smoothly along one piece.

## Main definitions and results

* `Skein.MarkedBridge.IsPieceFamily`, `Skein.MarkedBridge.RunsOnPieces`.
* `Skein.MarkedBridge.sectionPoint`: the directed section.
* `Skein.MarkedBridge.RunsOnPieces.exists_chart`: locally it runs along one piece.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {K : Type*}

/-- Embedded rectangles with sets of allowed lengths, such that two allowed sections which meet
are equal up to their directions. -/
structure IsPieceFamily (q : K → ℝ × ℝ → F × ℝ) (D : K → Set ℝ) : Prop where
  subset : ∀ k, D k ⊆ Icc 0 1
  smooth : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (q k) bandRect
  injOn : ∀ k, InjOn (q k) bandRect
  immersion : ∀ k, ∀ p ∈ bandRect,
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (q k) bandRect p)
  agree : ∀ k l, ∀ x ∈ D k, ∀ y ∈ D l, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
    q k (x, s) = q l (y, t) →
      ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ ∀ r ∈ Icc (-1 : ℝ) 1, q k (x, r) = q l (y, δ * r)

/-- The velocity of a curve within an interval of parameters. -/
def velOn (Q : Set ℝ) (γ : ℝ → FramedPoint F) (u : ℝ) : Vec3 :=
  mfderivWithin 𝓘(ℝ) thickeningModel (fun v => (γ v).proj) Q u (1 : ℝ)

/-- A framed curve which runs along middle lines of pieces at allowed lengths, near every
parameter along one piece, and whose framing is transversal to them. -/
structure RunsOnPieces (q : K → ℝ × ℝ → F × ℝ) (D : K → Set ℝ) (Q : Set ℝ)
    (γ : ℝ → FramedPoint F) : Prop where
  dom : Q = univ ∨ Q = Icc 0 1
  smooth : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ Q
  velOn_ne_zero : ∀ u ∈ Q, velOn Q γ u ≠ 0
  cover : ∀ u ∈ Q, ∃ k, ∃ δ > (0 : ℝ), ∀ v ∈ Q, |v - u| ≤ δ →
    ∃ x ∈ D k, q k (x, 0) = (γ v).proj
  transversal : ∀ k, ∀ x ∈ D k, ∀ u ∈ Q, q k (x, 0) = (γ u).proj →
    LinearIndependent ℝ ![bandVel (q k) (x, 0), bandAcross (q k) (x, 0), (γ u).vector]

variable (o : ManifoldOrientation (𝓡∂ 2) F)

/-- The section `z` at the level `s` over a framed point with a velocity: a point of a section
over it, directed so that velocity, direction across and framing are positive. -/
def IsSectionPoint (q : K → ℝ × ℝ → F × ℝ) (D : K → Set ℝ) (y : FramedPoint F) (V : Vec3)
    (s : ℝ) (z : F × ℝ) : Prop :=
  ∃ k, ∃ x ∈ D k, q k (x, 0) = y.proj ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    0 < vol o y.proj.1 V (ε • bandAcross (q k) (x, 0)) y.vector ∧ z = q k (x, ε * s)

/-- The directed section over a framed point with a velocity. -/
def sectionPoint (q : K → ℝ × ℝ → F × ℝ) (D : K → Set ℝ) (y : FramedPoint F) (V : Vec3)
    (s : ℝ) : F × ℝ :=
  @Classical.epsilon _ ⟨y.proj⟩ (IsSectionPoint o q D y V s)

theorem sign_mul_mem_Icc {ε s : ℝ} (hε : ε = 1 ∨ ε = -1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ε * s ∈ Icc (-1 : ℝ) 1 := by
  rcases hε with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of a section read with a factor. -/
theorem mfderivWithin_section {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {x ε : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hε : ε = 1 ∨ ε = -1) :
    (mfderivWithin 𝓘(ℝ) thickeningModel (fun r => g (x, ε * r)) (Icc (-1 : ℝ) 1) 0 (1 : ℝ) :
        Vec3) = ε • bandAcross g (x, 0) := by
  have hd : HasFDerivAt (fun r : ℝ => ((x, ε * r) : ℝ × ℝ))
      ((0 : ℝ →L[ℝ] ℝ).prod (ε • ContinuousLinearMap.id ℝ ℝ)) 0 :=
    (hasFDerivAt_const x 0).prodMk ((hasFDerivAt_id 0).const_mul ε)
  have hm : MapsTo (fun r : ℝ => ((x, ε * r) : ℝ × ℝ)) (Icc (-1 : ℝ) 1) bandRect :=
    fun r hr => ⟨hx, sign_mul_mem_Icc hε hr⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rw [show (fun r => g (x, ε * r)) = g ∘ fun r : ℝ => ((x, ε * r) : ℝ × ℝ) from rfl,
    mfderivWithin_comp 0 ((hg _ (hm h0)).mdifferentiableWithinAt (by simp))
      hd.differentiableAt.differentiableWithinAt.mdifferentiableWithinAt hm
      (uniqueDiffOn_Icc (by norm_num) 0 h0).uniqueMDiffWithinAt,
    mfderivWithin_eq_fderivWithin, hd.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc (by norm_num) 0 h0)]
  show (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect (x, ε * 0) ((0 : ℝ), ε * 1) : Vec3) = _
  rw [band_apply, mul_zero, mul_one, zero_smul, zero_add]

variable {o} {q : K → ℝ × ℝ → F × ℝ} {D : K → Set ℝ} {Q : Set ℝ} {γ : ℝ → FramedPoint F}

/-- **There is one directed section** over a framed point. -/
theorem IsPieceFamily.sectionPoint_eq (hq : IsPieceFamily q D) {y : FramedPoint F} {V : Vec3}
    {k : K} {x : ℝ} (hx : x ∈ D k) (hy : q k (x, 0) = y.proj) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hv : 0 < vol o y.proj.1 V (ε • bandAcross (q k) (x, 0)) y.vector) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : sectionPoint o q D y V s = q k (x, ε * s) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨l, z, hz, hzy, ε', hε', hv', he⟩ :=
    @Classical.epsilon_spec _ (IsSectionPoint o q D y V s) ⟨_, k, x, hx, hy, ε, hε, hv, rfl⟩
  rw [sectionPoint, he]
  obtain ⟨δ, hδ, hagree⟩ := hq.agree l k z hz x hx 0 h0 0 h0 (hzy.trans hy.symm)
  have hA : bandAcross (q l) (z, 0) = δ • bandAcross (q k) (x, 0) := by
    rw [← mfderivWithin_section (hq.smooth k) (hq.subset k hx) hδ, ← one_smul ℝ (bandAcross _ _),
      ← mfderivWithin_section (hq.smooth l) (hq.subset l hz) (.inl rfl)]
    exact congrArg (fun T : ℝ →L[ℝ] Vec3 => T 1) (mfderivWithin_congr
      (fun r hr => by rw [one_mul]; exact hagree r hr)
      (by rw [one_mul]; exact hagree 0 h0))
  rw [hA, smul_smul, vol_smul_middle] at hv'
  rw [vol_smul_middle] at hv
  have hse : ε' * δ = ε := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      first | (norm_num; done) | (exfalso; linarith)
  rw [hagree _ (sign_mul_mem_Icc hε' hs), ← mul_assoc, mul_comm δ ε', hse]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of the curve along a piece. -/
theorem velOn_eq_smul (hq : IsPieceFamily q D) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {x : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x J) {k : K} (hm : ∀ u ∈ J, x u ∈ D k)
    (he : ∀ u ∈ J, q k (x u, 0) = (γ u).proj) {u : ℝ} (hu : u ∈ J) :
    velOn J γ u = derivWithin x J u • bandVel (q k) (x u, 0) := by
  have hmt : MapsTo (fun v => ((x v, 0) : ℝ × ℝ)) J bandRect :=
    fun v hv => ⟨hq.subset k (hm v hv), by norm_num⟩
  have hd : HasFDerivWithinAt (fun v => ((x v, 0) : ℝ × ℝ))
      ((fderivWithin ℝ x J u).prod (0 : ℝ →L[ℝ] ℝ)) J u :=
    ((hx.differentiableOn (by simp) u hu).hasFDerivWithinAt).prodMk
      (hasFDerivWithinAt_const 0 u J)
  have e : mfderivWithin 𝓘(ℝ) thickeningModel (fun v => (γ v).proj) J u =
      mfderivWithin 𝓘(ℝ) thickeningModel (q k ∘ fun v => ((x v, 0) : ℝ × ℝ)) J u :=
    mfderivWithin_congr (fun v hv => (he v hv).symm) (he u hu).symm
  rw [velOn, e, mfderivWithin_comp u ((hq.smooth k _ (hmt hu)).mdifferentiableWithinAt (by simp))
      hd.differentiableWithinAt.mdifferentiableWithinAt hmt (hJ u hu).uniqueMDiffWithinAt,
    mfderivWithin_eq_fderivWithin, hd.fderivWithin (hJ u hu)]
  show (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (q k) bandRect (x u, 0)
    (fderivWithin ℝ x J u 1, (0 : ℝ)) : Vec3) = _
  rw [band_apply, zero_smul, add_zero, ← derivWithin]

/-- **Near every parameter the directed section runs along one piece.** -/
theorem RunsOnPieces.exists_chart [T2Space F] (h : RunsOnPieces q D Q γ) (hq : IsPieceFamily q D)
    {u : ℝ} (hu : u ∈ Q) :
    ∃ k, ∃ δ > (0 : ℝ), ∃ (ε : ℝ) (x : ℝ → ℝ), (ε = 1 ∨ ε = -1) ∧
      ContDiffOn ℝ ∞ x (Q ∩ Icc (u - δ) (u + δ)) ∧
      ∀ v ∈ Q ∩ Icc (u - δ) (u + δ), x v ∈ D k ∧ q k (x v, 0) = (γ v).proj ∧
        derivWithin x (Q ∩ Icc (u - δ) (u + δ)) v ≠ 0 ∧
        velOn Q γ v = derivWithin x (Q ∩ Icc (u - δ) (u + δ)) v • bandVel (q k) (x v, 0) ∧
        0 < vol o (γ v).proj.1 (velOn Q γ v) (ε • bandAcross (q k) (x v, 0)) (γ v).vector ∧
        ∀ s ∈ Icc (-1 : ℝ) 1,
          sectionPoint o q D (γ v) (velOn Q γ v) s = q k (x v, ε * s) := by
  obtain ⟨k, δ, hδ, hcov⟩ := h.cover u hu
  obtain ⟨l, r, hlr, hlu, hJ⟩ : ∃ l r, l < r ∧ u ∈ Icc l r ∧
      Q ∩ Icc (u - δ) (u + δ) = Icc l r := by
    rcases h.dom with hQ | hQ <;> subst hQ
    · exact ⟨u - δ, u + δ, by linarith, ⟨by linarith, by linarith⟩, univ_inter _⟩
    · exact ⟨max 0 (u - δ), min 1 (u + δ),
        max_lt (lt_min zero_lt_one
            (by linarith [hu.1])) (lt_min (by linarith [hu.2]) (by linarith)),
        ⟨max_le hu.1 (by linarith), le_min hu.2 (by linarith)⟩, Icc_inter_Icc⟩
  have hsub : Icc l r ⊆ Q := hJ ▸ inter_subset_left
  have hcovJ : ∀ v ∈ Icc l r, ∃ x ∈ D k, q k (x, 0) = (γ v).proj := fun v hv => by
    rw [← hJ] at hv
    exact hcov v hv.1 (abs_le.2 ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩)
  set A : ℝ → ℝ := fun w => l + (r - l) * w with hA
  have hAm : ∀ w ∈ Icc (0 : ℝ) 1, A w ∈ Icc l r := fun w hw =>
    ⟨by nlinarith [hw.1, hlr.le], by nlinarith [hw.2, hlr.le]⟩
  set f : ℝ × ℝ → F × ℝ := fun p => (γ (A p.1)).proj with hf
  have hfs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ f bandRect :=
    ((Bundle.contMDiff_proj (TangentSpace thickeningModel)).comp_contMDiffOn h.smooth).comp
      (contDiff_const.add (contDiff_const.mul contDiff_fst)).contMDiff.contMDiffOn
      fun p hp => hsub (hAm p.1 hp.1)
  have himg : f '' bandRect ⊆ q k '' bandRect := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx, he⟩ := hcovJ _ (hAm p.1 hp.1)
    exact ⟨(x, 0), ⟨hq.subset k hx, by norm_num⟩, he⟩
  set B : ℝ → ℝ × ℝ := fun v => ((v - l) / (r - l), 0) with hB
  have hBm : MapsTo B (Icc l r) bandRect := fun v hv =>
    ⟨⟨div_nonneg
        (by linarith [hv.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hv.2])⟩,
      by norm_num⟩
  set x : ℝ → ℝ := fun v => (rectTransition (q k) f (B v)).1 with hx
  have hxs : ContDiffOn ℝ ∞ x (Icc l r) :=
    contDiff_fst.comp_contDiffOn ((contDiffOn_rectTransition hfs (hq.smooth k) (hq.injOn k) himg
      (hq.immersion k)).comp (((contDiff_id.sub contDiff_const).div_const _).prodMk
        contDiff_const).contDiffOn hBm)
  have hxv : ∀ v ∈ Icc l r, x v ∈ D k ∧ q k (x v, 0) = (γ v).proj := fun v hv => by
    obtain ⟨z, hz, he⟩ := hcovJ v hv
    have hfv : f (B v) = (γ v).proj := by
      show (γ (A ((v - l) / (r - l)))).proj = _
      rw [hA]
      simp only
      rw [mul_div_cancel₀ _ (by linarith : r - l ≠ 0), add_sub_cancel]
    have ht : rectTransition (q k) f (B v) = (z, 0) :=
      rectTransition_eq (hq.injOn k) ⟨hq.subset k hz, by norm_num⟩ (he.trans hfv.symm)
    rw [show x v = z from congrArg Prod.fst ht]
    exact ⟨hz, he⟩
  have hud := uniqueDiffOn_Icc hlr
  have hvel : ∀ v ∈ Icc l r, velOn Q γ v =
      derivWithin x (Icc l r) v • bandVel (q k) (x v, 0) := fun v hv => by
    have e : velOn (Icc l r) γ v = velOn Q γ v :=
      congrArg (fun T : ℝ →L[ℝ] Vec3 => T 1) ((((Bundle.contMDiff_proj
        (TangentSpace thickeningModel)).comp_contMDiffOn h.smooth v (hsub
            hv)).mdifferentiableWithinAt
          (by simp)).mfderivWithin_mono (hud v hv).uniqueMDiffWithinAt hsub)
    rw [← e]
    exact velOn_eq_smul hq hud hxs (fun w hw => (hxv w hw).1) (fun w hw => (hxv w hw).2) hv
  have hne : ∀ v ∈ Icc l r, derivWithin x (Icc l r) v ≠ 0 := fun v hv h0 =>
    h.velOn_ne_zero v (hsub hv) (by rw [hvel v hv, h0, zero_smul])
  set w : ℝ → ℝ := fun v => vol o (γ v).proj.1 (velOn Q γ v) (bandAcross (q k) (x v, 0))
    (γ v).vector with hw
  have hsign : ∀ v ∈ Icc l r, 0 < w u * w v := by
    have hm : MapsTo (fun v => ((x v, 0) : ℝ × ℝ)) (Icc l r) bandRect :=
      fun v hv => ⟨hq.subset k (hxv v hv).1, by norm_num⟩
    have hc : ContDiffOn ℝ ∞ (fun v => ((x v, 0) : ℝ × ℝ)) (Icc l r) :=
      hxs.prodMk contDiffOn_const
    have hFA := (contMDiffOn_field (hq.smooth k) TangleStack.uniqueMDiffOn_bandRect.uniqueDiffOn hc
      (V := fun v => (derivWithin x (Icc l r) v, (0 : ℝ)))
      ((hxs.derivWithin hud (by simp)).prodMk contDiffOn_const) hm).continuousOn
    have hFB := (contMDiffOn_field (hq.smooth k) TangleStack.uniqueMDiffOn_bandRect.uniqueDiffOn hc
      (V := fun _ => ((0 : ℝ), (1 : ℝ))) contDiffOn_const hm).continuousOn
    intro v hv
    have key := vol_mul_pos_of_isPreconnected o isPreconnected_Icc hFA hFB
      (h.smooth.continuousOn.mono hsub) (fun _ _ => rfl)
      (fun z hz => congrArg Prod.fst (hxv z hz).2.symm) (fun z hz => ?_) hlu hv
    · simp only [band_apply, zero_smul, add_zero, zero_add, one_smul] at key
      simp only [hw, hvel v hv, hvel u hlu, ← (hxv v hv).2, ← (hxv u hlu).2]
      exact key
    · simp only [band_apply, zero_smul, add_zero, zero_add, one_smul]
      exact mul_ne_zero (chartSign_ne_zero o _) ((det3_smul_left _ _ _ _).trans_ne
        (mul_ne_zero (hne z hz) (det3_ne_zero_of_linearIndependent
          (h.transversal k _ (hxv z hz).1 z (hsub hz) (hxv z hz).2))))
  refine ⟨k, δ, hδ, if 0 < w u then 1 else -1, x, by split <;> simp, hJ ▸ hxs, fun v hv => ?_⟩
  rw [hJ] at hv ⊢
  have hpos : 0 < vol o (γ v).proj.1 (velOn Q γ v)
      ((if 0 < w u then (1 : ℝ) else -1) • bandAcross (q k) (x v, 0)) (γ v).vector := by
    rw [vol_smul_middle]
    have := hsign v hv
    split
    · exact mul_pos one_pos ((pos_iff_pos_of_mul_pos this).1 ‹_›)
    · have : w v < 0 := by
        by_contra h'
        exact absurd ((pos_iff_pos_of_mul_pos (hsign v hv)).2
          (lt_of_le_of_ne (not_lt.1 h') fun e =>
              by rw [← e, mul_zero] at this; exact lt_irrefl _ this))
          ‹_›
      simpa [hw] using this
  exact ⟨(hxv v hv).1, (hxv v hv).2, hne v hv, hvel v hv, hpos, fun s hs =>
    hq.sectionPoint_eq (hxv v hv).1 (hxv v hv).2 (by split <;> simp) hpos hs⟩

end Skein.MarkedBridge
