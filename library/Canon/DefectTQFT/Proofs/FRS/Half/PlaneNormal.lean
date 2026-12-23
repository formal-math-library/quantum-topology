/-
The drawing of a strip with a field made normal in the plane.
-/
import Canon.DefectTQFT.Proofs.FRS.Half.LegRise
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Upright

/-!
# A strip with a field in the plane

Squares left of a vertical or across it, and an arc right of it which comes straight from below
and ends at the bottom of one of them, are carried by an isotopy of the open square which keeps
the vertical and its sides onto upright rectangles and an arc which rises all along: first the
square at the end of the arc is straightened, then the others, narrow enough to leave the arc
alone, and then the arc is made to rise around its rectangle.

## Main results

* `DefectTQFT.FRS.exists_isotopy_normal`: the isotopy.
-/

open Set Filter Function
open RibbonGraphB (unitSquare openSquare)
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

/-- Off the support an isotopy is the identity to first order. -/
theorem fderiv_of_notMem_support (ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (t : ℝ)
    {x : ℝ × ℝ} (hx : x ∉ ψ.support) (v : ℝ × ℝ) : fderiv ℝ (ψ.toFun t) x v = v := by
  have h : ψ.toFun t =ᶠ[𝓝 x] id := by
    filter_upwards [ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds hx] with y hy
      using ψ.fixed t y hy
  rw [h.fderiv_eq, fderiv_id]
  rfl

/-- The velocity of an arc moved by an isotopy. -/
theorem derivWithin_isotopy_comp (ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    {γ : ℝ → ℝ × ℝ} {I : Set ℝ} {s : ℝ} (hI : UniqueDiffWithinAt ℝ I s)
    (hγ : DifferentiableWithinAt ℝ γ I s) :
    derivWithin (ψ.toFun 1 ∘ γ) I s = fderiv ℝ (ψ.toFun 1) (γ s) (derivWithin γ I s) :=
  (((ψ.contMDiff 1).contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt s
    hγ.hasDerivWithinAt).derivWithin hI

/-- **The normal position in the plane.** -/
theorem exists_isotopy_normal {ι : Type*} [Finite ι] {g : ι → ℝ × ℝ → ℝ × ℝ}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) unitSquare)
    (hinj : ∀ i j, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, g i q = g j q' → i = j ∧ q = q')
    (hdet : ∀ i, ∀ q ∈ unitSquare, 0 < planeArea (fderivWithin ℝ (g i) unitSquare q (1, 0))
      (fderivWithin ℝ (g i) unitSquare q (0, 1)))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hside : ∀ i, (∀ q ∈ unitSquare, (g i q).1 < ℓ) ∨
      ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesLine (g i) ℓ x₀)
    {e : ℝ} (he : 0 ≤ e) (hgV : ∀ i, g i '' unitSquare ⊆ openSquare ∩ {x | e < x.2})
    {i₀ : ι} {x₀ x : ℝ} (hcr : CrossesLine (g i₀) ℓ x₀) (hx : x ∈ Ioo x₀ 1) (hx₀ : 0 < x₀)
    {γ : ℝ → ℝ × ℝ} {s₀ s₁ : ℝ} (hs₀ : s₀ < s₁) (hs₁ : s₁ < 1)
    (hγ : ContDiffOn ℝ ∞ γ (Icc s₀ 1)) (hγi : InjOn γ (Icc s₁ 1))
    (hreg : ∀ s ∈ Icc s₁ 1, derivWithin γ (Icc s₀ 1) s ≠ 0)
    (hright : ∀ s ∈ Icc s₁ 1, (γ s).1 ∈ Ioo ℓ 1)
    (hlow : ∀ s ∈ Icc s₀ s₁, (γ s).2 ≤ e ∧ 0 < (derivWithin γ (Icc s₀ 1) s).2)
    (hmid : (γ s₁).2 = e) (hhigh : ∀ s ∈ Ioc s₁ 1, (γ s).2 ∈ Ioo e 1)
    (hfree : ∀ s ∈ Ico s₁ 1, ∀ i, γ s ∉ g i '' unitSquare) (hend : γ 1 = g i₀ (x, 0))
    (hatt : ∃ α : ℝ, ∃ β > (0 : ℝ), derivWithin γ (Icc s₀ 1) 1 =
      α • fderivWithin ℝ (g i₀) unitSquare (x, 0) (1, 0) +
        β • fderivWithin ℝ (g i₀) unitSquare (x, 0) (0, 1)) :
    ∃ φ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), φ.support ⊆ openSquare ∧
      (∀ p, SameSide ℓ (φ.toFun 1 p) p) ∧
      (∀ i, ∃ l r b t : ℝ, l < r ∧ b < t ∧
        ∀ q ∈ unitSquare, φ.toFun 1 (g i q) = (l + (r - l) * q.1, b + (t - b) * q.2)) ∧
      ∀ s ∈ Icc s₀ 1, 0 < (derivWithin (φ.toFun 1 ∘ γ) (Icc s₀ 1) s).2 := by
  classical
  cases nonempty_fintype ι
  set V : Set (ℝ × ℝ) := openSquare ∩ {x | e < x.2} with hV
  have hVo : IsOpen V :=
    (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_const continuous_snd)
  have hzero : ∀ y : ℝ, y ∈ Icc (0 : ℝ) 1 → ((y, (0 : ℝ)) : ℝ × ℝ) ∈ unitSquare := fun y hy =>
    ⟨hy, le_rfl, zero_le_one⟩
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨(hx₀.trans hx.1).le, hx.2.le⟩
  -- the square at the end
  obtain ⟨φ₁, hφ₁V, hφ₁B, hφ₁ℓ, hφ₁⟩ := exists_isotopy_upright_sides (ι := PUnit.{1})
    (g := fun _ => g i₀) (fun _ => hg i₀)
    (fun _ _ q hq q' hq' e' => ⟨rfl, (hinj i₀ i₀ q hq q' hq' e').2⟩) (fun _ => hdet i₀)
    (fun _ => hside i₀) (B := ⋃ i : {i // i ≠ i₀}, g i.1 '' unitSquare)
    (isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hg i.1).continuousOn).isClosed)
    (fun _ => disjoint_left.2 fun p hp hpB => by
      obtain ⟨⟨i, hi⟩, q', hq', e'⟩ := mem_iUnion.1 hpB
      obtain ⟨q, hq, rfl⟩ := hp
      exact hi (hinj i i₀ q' hq' q hq e').1)
    hVo (fun _ => hgV i₀) one_pos
  obtain ⟨l, r, b, t, hlr, hbt, -, haff⟩ := hφ₁ PUnit.unit
  have hφ₁inj : Injective (φ₁.toFun 1) := LeftInverse.injective (φ₁.left_inv 1)
  have hother : ∀ i, i ≠ i₀ → ∀ q ∈ unitSquare, φ₁.toFun 1 (g i q) = g i q := fun i hi q hq =>
    hφ₁B 1 _ (mem_iUnion.2 ⟨⟨i, hi⟩, mem_image_of_mem _ hq⟩)
  have hφ₁V' : ∀ p ∈ V, φ₁.toFun 1 p ∈ V := fun p hp => by
    by_cases h : p ∈ φ₁.support
    · exact hφ₁V (φ₁.mapsTo_support 1 h)
    · rwa [φ₁.fixed 1 p h]
  have hcrr : ∀ q ∈ unitSquare, (ℓ < l + (r - l) * q.1 ↔ x₀ < q.1) ∧
      (l + (r - l) * q.1 = ℓ ↔ q.1 = x₀) := fun q hq => by
    have h := hφ₁ℓ 1 (g i₀ q)
    have h' : CrossesLine (φ₁.toFun 1 ∘ g i₀) ℓ x₀ := fun q hq =>
      ⟨(hφ₁ℓ 1 _).1.trans (hcr q hq).1, (hφ₁ℓ 1 _).2.trans (hcr q hq).2⟩
    have e' := haff q hq
    constructor
    · have := h'.lt_iff hq
      rwa [comp_apply, e'] at this
    · have := (h' q hq).2
      rwa [comp_apply, e'] at this
  have hx₀1 : x₀ < 1 := hx.1.trans hx.2
  have hlℓ : l < ℓ := by
    have := (hcrr (x₀, 0) (hzero _ ⟨hx₀.le, hx₀1.le⟩)).2.2 rfl
    simp only at this
    nlinarith [mul_pos (sub_pos.2 hlr) hx₀]
  -- the arc after it
  set γ' := φ₁.toFun 1 ∘ γ with hγ'
  have hγ's : ContDiffOn ℝ ∞ γ' (Icc s₀ 1) := (φ₁.contMDiff 1).contDiff.comp_contDiffOn hγ
  have hu : UniqueDiffOn ℝ (Icc s₀ 1) := uniqueDiffOn_Icc (hs₀.trans hs₁)
  have hsub₁ : Icc s₁ 1 ⊆ Icc s₀ 1 := Icc_subset_Icc_left hs₀.le
  have hD : ∀ s ∈ Icc s₀ 1, derivWithin γ' (Icc s₀ 1) s =
      fderiv ℝ (φ₁.toFun 1) (γ s) (derivWithin γ (Icc s₀ 1) s) := fun s hs =>
    derivWithin_isotopy_comp φ₁ (hu s hs) ((hγ s hs).differentiableWithinAt (by simp))
  have hlowfix : ∀ (ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), ψ.support ⊆ V →
      ∀ s ∈ Icc s₀ s₁, γ s ∉ ψ.support := fun ψ hψ s hs hmem =>
    (show e < (γ s).2 from (hψ hmem).2).not_ge (hlow s hs).1
  have hγ'low : ∀ s ∈ Icc s₀ s₁,
      γ' s = γ s ∧ derivWithin γ' (Icc s₀ 1) s = derivWithin γ (Icc s₀ 1) s := fun s hs => by
    have hns := hlowfix φ₁ hφ₁V s hs
    refine ⟨φ₁.fixed 1 _ hns, ?_⟩
    rw [hD s ⟨hs.1, hs.2.trans hs₁.le⟩, fderiv_of_notMem_support φ₁ 1 hns]
  have hγ'in : ∀ s ∈ Icc s₁ 1, (γ' s).1 ∈ Ioo ℓ 1 := fun s hs => by
    refine ⟨lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => ?_, ?_⟩
    · exact ((hφ₁ℓ 1 _).1.1 h).not_gt (hright s hs).1
    · exact ((hφ₁ℓ 1 _).2.1 h.symm).not_gt (hright s hs).1
    · by_cases h : γ s ∈ φ₁.support
      · exact (hφ₁V (φ₁.mapsTo_support 1 h)).1.1.2
      · rw [hγ', comp_apply, φ₁.fixed 1 _ h]
        exact (hright s hs).2
  have hγ'high : ∀ s ∈ Ioo s₁ 1, (γ' s).2 ∈ Ioo e 1 := fun s hs => by
    by_cases h : γ s ∈ φ₁.support
    · have := hφ₁V (φ₁.mapsTo_support 1 h)
      exact ⟨this.2, this.1.2.2⟩
    · rw [hγ', comp_apply, φ₁.fixed 1 _ h]
      exact hhigh s (Ioo_subset_Ioc_self hs)
  have hγ'1 : γ' 1 = (l + (r - l) * x, b) := by
    rw [hγ', comp_apply, hend, haff _ (hzero x hxI)]
    simp
  have hrise1 : 0 < (derivWithin γ' (Icc s₀ 1) 1).2 := by
    obtain ⟨α, β, hβ, hdv⟩ := hatt
    have hq := hzero x hxI
    have hU := ((uniqueDiffOn_Icc zero_lt_one).prod
      (uniqueDiffOn_Icc (zero_lt_one (α := ℝ)))) (x, 0) hq
    have hA : HasFDerivWithinAt (φ₁.toFun 1 ∘ g i₀)
        ((fderiv ℝ (φ₁.toFun 1) (g i₀ (x, 0))).comp
          (fderivWithin ℝ (g i₀) unitSquare (x, 0))) unitSquare (x, 0) :=
      ((φ₁.contMDiff 1).contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasFDerivWithinAt _
        ((hg i₀).differentiableOn (by simp) _ hq).hasFDerivWithinAt
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((r - l) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((t - b) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hB : HasFDerivWithinAt (φ₁.toFun 1 ∘ g i₀) L unitSquare (x, 0) :=
      ((((hasFDerivAt_fst.const_mul (r - l)).const_add l).prodMk
        ((hasFDerivAt_snd.const_mul (t - b)).const_add b)).hasFDerivWithinAt).congr haff
          (haff _ hq)
    have heq := hU.eq hA hB
    rw [hD 1 (right_mem_Icc.2 (hs₀.trans hs₁).le), hdv, hend, map_add, map_smul, map_smul,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, heq]
    simpa [L] using mul_pos hβ (sub_pos.2 hbt)
  -- the others, narrow
  obtain ⟨z, hz, hzmin⟩ := (isCompact_Icc (a := s₁) (b := (1 : ℝ))).exists_isMinOn
    (nonempty_Icc.2 hs₁.le) (hγ's.continuousOn.fst.mono hsub₁)
  set L := (ℓ + (γ' z).1) / 2 with hL
  have hℓL : ℓ < L := by
    have := (hγ'in z hz).1
    rw [hL]
    linarith
  have hLγ : ∀ s ∈ Icc s₁ 1, L < (γ' s).1 := fun s hs => by
    have h1 : (γ' z).1 ≤ (γ' s).1 := hzmin hs
    have := (hγ'in z hz).1
    rw [hL]
    linarith
  set F : Set (ℝ × ℝ) := (φ₁.toFun 1 ∘ g i₀) '' unitSquare
  have hFc : IsClosed F := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((φ₁.contMDiff 1).contDiff.continuous.comp_continuousOn (hg i₀).continuousOn)).isClosed
  have hAc : IsClosed (γ' '' Icc s₁ 1) :=
    (isCompact_Icc.image_of_continuousOn (hγ's.continuousOn.mono hsub₁)).isClosed
  obtain ⟨φ₂, hφ₂V, hφ₂B, hφ₂ℓ, hφ₂⟩ := exists_isotopy_upright_sides
    (g := fun i : {i // i ≠ i₀} => g i.1) (fun i => hg i.1)
    (fun i j q hq q' hq' e' =>
      ⟨Subtype.ext (hinj i.1 j.1 q hq q' hq' e').1, (hinj i.1 j.1 q hq q' hq' e').2⟩)
    (fun i => hdet i.1) (fun i => hside i.1) (hFc.union hAc)
    (fun i => disjoint_left.2 fun p hp hpB => by
      obtain ⟨q, hq, rfl⟩ := hp
      rcases hpB with ⟨q', hq', e'⟩ | ⟨s, hs, e'⟩
      · exact i.2 (hinj i.1 i₀ q hq q' hq' (hφ₁inj ((hother i.1 i.2 q hq).trans e'.symm))).1
      · have e'' : γ s = g i.1 q := hφ₁inj (e'.trans (hother i.1 i.2 q hq).symm)
        rcases hs.2.eq_or_lt with rfl | hlt
        · exact i.2 (hinj i.1 i₀ q hq _ (hzero x hxI) (e''.symm.trans hend)).1
        · exact hfree s ⟨hs.1, hlt⟩ i.1 ⟨q, hq, e''.symm⟩)
    hVo (fun i => hgV i.1) (sub_pos.2 hℓL)
  -- the leg
  have hcorner : ∀ p ∈ unitSquare,
      (l + (r - l) * p.1, b + (t - b) * p.2) ∈ V := fun p hp =>
    haff p hp ▸ hφ₁V' _ (hgV i₀ (mem_image_of_mem _ hp))
  have hrb := hcorner (1, 0) (hzero 1 ⟨zero_le_one, le_rfl⟩)
  simp only [mul_one, mul_zero, add_zero, add_sub_cancel] at hrb
  have hleg : IsLegArc L r b t e s₀ s₁ γ' := by
    have h1I : (1 : ℝ) ∈ Icc s₁ 1 := right_mem_Icc.2 hs₁.le
    have hlow₁ := hγ'low s₁ (right_mem_Icc.2 hs₀.le)
    refine ⟨hrb.1.1.2, hrb.2, hbt, hs₀, hs₁, hγ's, fun u hu v hv e' => hγi hu hv (hφ₁inj e'),
      fun s hs e' => hreg s hs ?_, ⟨hLγ s₁ (left_mem_Icc.2 hs₁.le),
        (hγ'in s₁ (left_mem_Icc.2 hs₁.le)).2⟩, hlow₁.1.symm ▸ hmid,
      hlow₁.2.symm ▸ (hlow s₁ (right_mem_Icc.2 hs₀.le)).2,
      fun s hs => ⟨⟨⟨hLγ s (Ioo_subset_Icc_self hs), (hγ'in s (Ioo_subset_Icc_self hs)).2⟩,
        hγ'high s hs⟩, fun hmem => ?_⟩, ⟨hLγ 1 h1I, ?_⟩, by rw [hγ'1], hrise1⟩
    · rw [hD s (hsub₁ hs)] at e'
      exact injective_of_planeArea_pos (planeArea_isotopy_pos φ₁ 1 _)
        (e'.trans (map_zero _).symm)
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmem
      have hq : ((((γ' s).1 - l) / (r - l), ((γ' s).2 - b) / (t - b)) : ℝ × ℝ) ∈ unitSquare :=
        ⟨⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩,
          div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      refine hfree s (Ioo_subset_Ico_self hs) i₀ ⟨_, hq, hφ₁inj ?_⟩
      rw [haff _ hq, mul_div_cancel₀ _ (sub_pos.2 hlr).ne',
        mul_div_cancel₀ _ (sub_pos.2 hbt).ne']
      exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
    · rw [hγ'1]
      nlinarith [mul_pos (sub_pos.2 hlr) (sub_pos.2 hx.2)]
  obtain ⟨φ₃, hφ₃V, hφ₃⟩ := hleg.exists_isotopy_rising
  have hφ₃S : φ₃.support ⊆ Ioo L 1 ×ˢ Ioo e 1 := hφ₃V.trans sdiff_subset
  refine ⟨(φ₁.trans φ₂).trans φ₃, ?_, fun p => ?_, fun i => ?_, fun s hs => ?_⟩
  · refine union_subset (union_subset (hφ₁V.trans inter_subset_left)
      (hφ₂V.trans inter_subset_left)) (hφ₃S.trans ?_)
    exact prod_mono (Ioo_subset_Ioo_left (hℓ.trans hℓL).le) (Ioo_subset_Ioo_left he)
  · rw [Clasper.SupportedIsotopy.trans_toFun, Clasper.SupportedIsotopy.trans_toFun]
    refine SameSide.trans ?_ ((hφ₂ℓ 1 _).trans (hφ₁ℓ 1 p))
    by_cases hp : φ₂.toFun 1 (φ₁.toFun 1 p) ∈ φ₃.support
    · have h1 := hℓL.trans (hφ₃S hp).1.1
      have h2 := hℓL.trans (hφ₃S (φ₃.mapsTo_support 1 hp)).1.1
      exact ⟨iff_of_false h2.not_gt h1.not_gt, iff_of_false h2.ne' h1.ne'⟩
    · rw [φ₃.fixed 1 _ hp]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · refine ⟨l, r, b, t, hlr, hbt, fun q hq => ?_⟩
      have hq2 : φ₂.toFun 1 (φ₁.toFun 1 (g i q)) = φ₁.toFun 1 (g i q) :=
        hφ₂B 1 _ (Or.inl ⟨q, hq, rfl⟩)
      rw [Clasper.SupportedIsotopy.trans_toFun, Clasper.SupportedIsotopy.trans_toFun, hq2,
        haff q hq, φ₃.fixed 1 _ fun hmem => ?_]
      have h := hφ₃V hmem
      refine h.2 ⟨⟨h.1.1.1.le, ?_⟩, ?_, ?_⟩
      · nlinarith [mul_nonneg (sub_pos.2 hlr).le (sub_nonneg.2 hq.1.2)]
      · nlinarith [mul_nonneg (sub_pos.2 hbt).le hq.2.1]
      · nlinarith [mul_nonneg (sub_pos.2 hbt).le (sub_nonneg.2 hq.2.2)]
    · obtain ⟨l', r', b', t', hlr', hbt', hsd, haff'⟩ := hφ₂ ⟨i, hi⟩
      refine ⟨l', r', b', t', hlr', hbt', fun q hq => ?_⟩
      rw [Clasper.SupportedIsotopy.trans_toFun, Clasper.SupportedIsotopy.trans_toFun,
        hother i hi q hq, haff' q hq]
      refine φ₃.fixed 1 _ fun hmem => ?_
      have h : L < l' + (r' - l') * q.1 := (hφ₃S hmem).1.1
      have h' := mul_nonneg (sub_pos.2 hlr').le (sub_nonneg.2 hq.1.2)
      rcases hsd with h'' | ⟨-, -, h''⟩ <;> nlinarith
  · have hcong : EqOn (((φ₁.trans φ₂).trans φ₃).toFun 1 ∘ γ) (φ₃.toFun 1 ∘ γ') (Icc s₀ 1) := by
      intro v hv
      rw [comp_apply, comp_apply, Clasper.SupportedIsotopy.trans_toFun,
        Clasper.SupportedIsotopy.trans_toFun]
      congr 1
      rcases le_or_gt v s₁ with hle | hlt
      · rw [show φ₁.toFun 1 (γ v) = γ v from (hγ'low v ⟨hv.1, hle⟩).1,
          φ₂.fixed 1 _ (hlowfix φ₂ hφ₂V v ⟨hv.1, hle⟩)]
        exact ((hγ'low v ⟨hv.1, hle⟩).1).symm
      · exact hφ₂B 1 _ (Or.inr ⟨v, ⟨hlt.le, hv.2⟩, rfl⟩)
    rw [derivWithin_congr hcong (hcong hs)]
    rcases le_or_gt s s₁ with hle | hlt
    · have hns : γ' s ∉ φ₃.support := by
        rw [(hγ'low s ⟨hs.1, hle⟩).1]
        exact fun hmem => (hφ₃S hmem).2.1.not_ge (hlow s ⟨hs.1, hle⟩).1
      rw [derivWithin_isotopy_comp φ₃ (hu s hs) ((hγ's s hs).differentiableWithinAt (by simp)),
        fderiv_of_notMem_support φ₃ 1 hns, (hγ'low s ⟨hs.1, hle⟩).2]
      exact (hlow s ⟨hs.1, hle⟩).2
    · exact hφ₃ s ⟨hlt.le, hs.2⟩

end DefectTQFT.FRS

end
