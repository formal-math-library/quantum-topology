/-
A smooth function that cuts out a set whose complement is a product with the boundary.
-/
import Canon.Homfly.GraphBasis.Proofs.Spine.SmoothProduct
import Canon.Lemmas.Bordism.MorseGluing
import Canon.Lemmas.Manifold.FlatComposite
import Canon.Lemmas.Manifold.OntoComp

/-!
# A function that cuts out a spine

Let `c` be a collar of the boundary of a compact three-manifold `X` over a closed surface `B`, and
let `G` be a closed set which near the boundary consists of the segments over `P`.  If `X ∖ G` is
homeomorphic to `(B ∖ P) × [0, 1)` fixing the boundary, then `G` is the zero set of a smooth
function without other critical points that grows towards the boundary.  In smooth coordinates
`(t, p)` of the product this is `d(p) (1 - t)`, where `d` is a smooth function with zero set `P`,
after a flat change of the values that makes it smooth at the points of `G`.

## Main results

* `DGGPR.exists_function_of_homeomorph_compl`.
-/

open Set Function Manifold Topology Filter SkeinStructure.GraphBasis
open scoped Manifold ContDiff

noncomputable section

namespace DGGPR

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]

/-- The height `d(p) (1 - t)`. -/
private def slant (d : B → ℝ) (y : ℝ × B) : ℝ := d y.2 * (1 - y.1)

private theorem contMDiff_slant {d : B → ℝ} (hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ d) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (slant d) :=
  (hd.comp contMDiff_snd).mul (contMDiff_const.sub contMDiff_fst)

private theorem mfderiv_slant_ne_zero {d : B → ℝ} (hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ d) {y : ℝ × B}
    (hy : d y.2 ≠ 0) : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (slant d) y ≠ 0 := by
  intro h
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (slant d ∘ fun u : ℝ => (u, y.2)) y.1 0 := by
    have h2 := ((contMDiff_slant hd).mdifferentiable (by simp) y).hasMFDerivAt
    rw [h] at h2
    have h3 := (contMDiff_id.prodMk (contMDiff_const (c := y.2)) : ContMDiff 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ fun u : ℝ => (u, y.2)).mdifferentiable (by simp) y.1
    simpa using h2.comp y.1 h3.hasMFDerivAt
  have h4 : HasDerivAt (fun u : ℝ => d y.2 * (1 - u)) (d y.2 * -1) y.1 :=
    ((hasDerivAt_id y.1).const_sub 1).const_mul _
  have h5 : HasFDerivAt (fun u : ℝ => d y.2 * (1 - u)) (0 : ℝ →L[ℝ] ℝ) y.1 := h1.hasFDerivAt
  have h6 := h5.hasDerivAt.unique h4
  simp only [zero_apply, mul_neg, mul_one, zero_eq_neg] at h6
  exact hy h6

/-- A change of values with derivative other than zero gives no new critical points. -/
private theorem mfderiv_comp_ne_zero {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    {f : Y → ℝ} {y : Y} (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f y) (h : mfderiv J 𝓘(ℝ, ℝ) f y ≠ 0)
    {θ : ℝ → ℝ} (hθ : deriv θ (f y) ≠ 0) : mfderiv J 𝓘(ℝ, ℝ) (fun z => θ (f z)) y ≠ 0 := by
  refine fun h0 => h (ContinuousLinearMap.ext fun v => ?_)
  have h1 : HasMFDerivAt J 𝓘(ℝ, ℝ) (θ ∘ f) y
      ((fderiv ℝ θ (f y)).comp (mfderiv J 𝓘(ℝ, ℝ) f y)) :=
    (differentiableAt_of_deriv_ne_zero hθ).hasFDerivAt.hasMFDerivAt.comp y hf.hasMFDerivAt
  have h2 : fderiv ℝ θ (f y) (mfderiv J 𝓘(ℝ, ℝ) f y v) = 0 :=
    congrArg (fun L : E →L[ℝ] ℝ => L v) (h1.mfderiv.symm.trans h0)
  exact (smul_eq_zero.1 ((fderiv_eq_smul_deriv _).symm.trans h2)).resolve_right hθ

/-- A function that is a slanted height in coordinates is smooth and has no critical point. -/
private theorem contMDiffAt_and_mfderiv_ne_zero {f : X → ℝ} {d : B → ℝ}
    (hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ d) {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    {k : Y → X} {y : Y} (hk : IsLocalDiffeomorphAt J (𝓡∂ 3) ∞ k y) {g : Y → ℝ × B}
    (hg : ContMDiffAt J (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ g y)
    (hgs : Surjective (mfderiv J (𝓘(ℝ, ℝ).prod (𝓡 2)) g y)) (hfg : f ∘ k =ᶠ[𝓝 y] slant d ∘ g)
    (hy : d (g y).2 ≠ 0) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f (k y) ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (k y) ≠ 0 := by
  have h1 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f (k y) := hk.contMDiffAt_comp_iff.1
    (((contMDiff_slant hd).contMDiffAt.comp y hg).congr_of_eventuallyEq hfg)
  refine ⟨h1, fun h => mfderiv_slant_ne_zero hd hy ?_⟩
  refine (mfderiv_comp_eq_zero_iff (hg.mdifferentiableAt (by simp)) hgs
    ((contMDiff_slant hd).mdifferentiable (by simp) _) hfg.symm).1 ?_
  exact (mfderiv_comp_eq_zero_iff (hk.mdifferentiableAt (by simp))
    (hk.mfderivToContinuousLinearEquiv (by simp)).surjective (h1.mdifferentiableAt (by simp))
    (EventuallyEq.refl _ _)).2 h

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace B]
  [IsManifold (𝓡 2) ∞ B] {c : EuclideanHalfSpace 1 × B → X} {G : Set X} {P : Set B}

/-- **A function that cuts out a spine.**  A closed set whose complement in a compact three-manifold
is a product with the boundary is the zero set of a smooth function with values in `[0, 1]` without
other critical points, whose restriction to the boundary has no critical values but `0` and `1`.  It
is made from a function `d` on the boundary of the same kind. -/
theorem exists_function_of_homeomorph_compl
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Injective c)
    (hbd : (𝓡∂ 3).boundary X = c '' {q | halfLineCoord q.1 = 0})
    (hGc : IsClosed G) {ε : ℝ} (hε : 0 < ε)
    (hG : ∀ q, halfLineCoord q.1 < ε → (c q ∈ G ↔ q.2 ∈ P))
    (h : {x // x ∉ G} ≃ₜ {p : B // p ∉ P} × Ico (0 : ℝ) 1)
    (h0 : ∀ x p, x.1 = c (halfLineMk 0, p.1) → h x = (p, ⟨0, le_rfl, zero_lt_one⟩))
    {d : B → ℝ} (hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ d) (hd01 : ∀ p, d p ∈ Icc (0 : ℝ) 1)
    (hdz : ∀ p, d p = 0 ↔ p ∈ P) (hdr : ∀ p ∉ P, d p = 1 ∨ mfderiv (𝓡 2) 𝓘(ℝ, ℝ) d p ≠ 0) :
    ∃ r : X → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ r ∧ (∀ x, r x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, r x = 0 ↔ x ∈ G) ∧ (∀ x ∉ G, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) r x ≠ 0) ∧
      ∀ p, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p => r (c (halfLineMk 0, p))) p = 0 →
        r (c (halfLineMk 0, p)) = 0 ∨ r (c (halfLineMk 0, p)) = 1 := by
  have hP : IsClosed P := by
    rw [show P = d ⁻¹' {0} from ext fun p => (hdz p).symm]
    exact isClosed_singleton.preimage hd.continuous
  obtain ⟨s, Φ, hs0, hs1, hsε, hΦ⟩ := exists_diffeomorph_product hc hinj hbd hGc hP hε hG h h0
  have hd0 (p : B) : 0 ≤ d p := (hd01 p).1
  let F : openCompl hGc → ℝ := fun x => slant d (Φ x).1
  let e : B → X := fun p => c (halfLineMk 0, p)
  have he : Injective e := fun p q hpq => (Prod.ext_iff.1 (hinj hpq)).2
  have hmk0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have heb (p : B) : e p ∉ (𝓡∂ 3).interior X := by
    rw [← ModelWithCorners.compl_boundary, hbd, notMem_compl_iff]
    exact ⟨_, hmk0, rfl⟩
  let f : X → ℝ := extend e d (extend Subtype.val F 0)
  have hfe (p : B) : f (e p) = d p := he.extend_apply _ _ _
  have hfF (x : openCompl hGc) : f x = F x := by
    rw [show f x = extend Subtype.val F 0 x from extend_apply' _ _ _ fun ⟨p, hp⟩ =>
      heb p (hp ▸ x.2.1)]
    exact Subtype.val_injective.extend_apply _ _ _
  have hfG (x : X) (hx : x ∈ G) : f x = 0 := by
    by_cases hxe : ∃ p, e p = x
    · obtain ⟨p, rfl⟩ := hxe
      rw [hfe, hdz]
      exact (hG (halfLineMk 0, p) (hmk0.trans_lt hε)).1 hx
    · rw [show f x = extend Subtype.val F 0 x from extend_apply' _ _ _ hxe]
      exact extend_apply' _ _ _ fun ⟨y, hy⟩ => y.2.2 (hy ▸ hx)
  have hfc (q : EuclideanHalfSpace 1 × B) (hq : halfLineCoord q.1 ≤ s) :
      f (c q) = slant d (halfLineCoord q.1, q.2) := by
    by_cases hqP : q.2 ∈ P
    · rw [hfG _ ((hG q (hq.trans_lt hsε)).2 hqP), slant, (hdz _).2 hqP, zero_mul]
    · rcases (halfLineCoord_nonneg q.1).eq_or_lt with hq0 | hq0
      · have : c q = e q.2 := congrArg c (Prod.ext (halfLine_ext (hq0.symm.trans hmk0.symm)) rfl)
        rw [this, hfe, ← hq0, slant, sub_zero, mul_one]
      · have h1 : c q ∈ openCompl hGc := ⟨collar_mem_interior hbd hinj hq0.ne',
          fun hm => hqP ((hG q (hq.trans_lt hsε)).1 hm)⟩
        have h2 : ((halfLineCoord q.1, q.2) : ℝ × B) ∈ openProduct hP :=
          ⟨⟨hq0, hq.trans_lt hs1⟩, hqP⟩
        have h3 := hΦ ⟨_, h2⟩ ⟨_, h1⟩ hq (congrArg c (Prod.ext (halfLineMk_coord _).symm rfl))
        rw [hfF ⟨_, h1⟩]
        exact congrArg (fun y : openProduct hP => slant d y.1) h3
  have hcov (x : X) (hx : x ∉ G) : x ∈ openCompl hGc ∨ ∃ p ∉ P, e p = x := by
    by_cases hxi : x ∈ (𝓡∂ 3).interior X
    · exact Or.inl ⟨hxi, hx⟩
    · rw [← ModelWithCorners.compl_boundary, notMem_compl_iff, hbd] at hxi
      obtain ⟨⟨t, p⟩, ht, rfl⟩ := hxi
      have ht' : halfLineMk 0 = t := halfLine_ext (hmk0.trans ht.symm)
      exact Or.inr ⟨p, fun hp => hx ((hG _ (lt_of_eq_of_lt ht hε)).2 hp), by rw [← ht']⟩
  -- smooth without critical points off the set
  have hreg (x : X) (hx : x ∉ G) :
      0 < f x ∧ ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f x ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    rcases hcov x hx with hx' | ⟨p, hp, rfl⟩
    · have hd1 : 0 < d (Φ ⟨x, hx'⟩).1.2 :=
        (hd0 _).lt_of_ne' fun h => (Φ ⟨x, hx'⟩).2.2 ((hdz _).1 h)
      refine ⟨?_, ?_⟩
      · rw [hfF ⟨x, hx'⟩]
        exact mul_pos hd1 (sub_pos.2 (Φ ⟨x, hx'⟩).2.1.2)
      have hg : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
          (fun x : openCompl hGc => (Φ x).1) ⟨x, hx'⟩ :=
        (Φ.isLocalDiffeomorph ⟨x, hx'⟩).comp (K := 𝓘(ℝ, ℝ).prod (𝓡 2)) (P := ℝ × B)
          (isLocalDiffeomorph_subtype_val (openProduct hP) _)
      exact contMDiffAt_and_mfderiv_ne_zero hd
        (isLocalDiffeomorph_subtype_val (openCompl hGc) ⟨x, hx'⟩) hg.contMDiffAt
        (hg.mfderivToContinuousLinearEquiv (by simp)).surjective
        (Eventually.of_forall hfF) hd1.ne'
    · have hd1 : 0 < d p := (hd0 _).lt_of_ne' fun h => hp ((hdz _).1 h)
      refine ⟨by rwa [hfe], contMDiffAt_and_mfderiv_ne_zero hd (k := c) (hc (halfLineMk 0, p))
        (g := Prod.map halfLineCoord id)
        (contMDiff_halfLineCoord.prodMap contMDiff_id).contMDiffAt
        (bijective_mfderiv_prodMap_halfLineCoord _).surjective ?_ hd1.ne'⟩
      have hq0 : halfLineCoord (halfLineMk 0) < s := by rwa [hmk0]
      filter_upwards [(continuous_halfLineCoord.comp
        continuous_fst).continuousAt.eventually_lt_const hq0] with q hq
      exact hfc q hq.le
  have hf0 (x : X) : 0 ≤ f x := by
    by_cases hx : x ∈ G
    exacts [(hfG x hx).ge, (hreg x hx).1.le]
  have hcont : Continuous f := by
    have hsl : Continuous (slant d) := (contMDiff_slant hd).continuous
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ G
    swap
    · exact (hreg x hx).2.1.continuousAt
    rw [ContinuousAt, hfG x hx]
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun y => ha.trans_le (hf0 y),
      fun a ha => ?_⟩
    -- the points where the function is not small form a compact set
    let K₁ : Set (EuclideanHalfSpace 1 × B) :=
      (halfLineMk '' Icc 0 s) ×ˢ univ ∩ {q | a ≤ slant d (halfLineCoord q.1, q.2)}
    let K₂ : Set (openProduct hP) := {y | s ≤ y.1.1 ∧ a ≤ slant d y.1}
    have hK₁ : IsCompact K₁ := ((isCompact_Icc.image continuous_halfLineMk).prod
      isCompact_univ).inter_right (isClosed_le continuous_const (hsl.comp
        ((continuous_halfLineCoord.comp continuous_fst).prodMk continuous_snd)))
    have hK₂ : IsCompact K₂ := by
      have e : Subtype.val '' K₂ = (Icc s 1 ×ˢ univ) ∩ {y : ℝ × B | a ≤ slant d y} := by
        ext y
        refine ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ ⟨⟨⟨hz.1, z.2.1.2.le⟩, mem_univ _⟩, hz.2⟩,
          fun ⟨hy, hya⟩ => ?_⟩
        have h1 : 0 < d y.2 * (1 - y.1) := ha.trans_le hya
        have h2 : 0 < d y.2 := (hd0 _).lt_of_ne' fun h => by simp [h] at h1
        exact ⟨⟨y, ⟨hs0.trans_le hy.1.1, sub_pos.1 (pos_of_mul_pos_right h1 h2.le)⟩,
          fun h => h2.ne' ((hdz _).2 h)⟩, ⟨hy.1.1, hya⟩, rfl⟩
      exact Subtype.isCompact_iff.2 (e ▸ (isCompact_Icc.prod isCompact_univ).inter_right
        (isClosed_le continuous_const hsl))
    have hK : IsClosed (c '' K₁ ∪ (fun y => (Φ.symm y : X)) '' K₂) :=
      ((hK₁.image hc.contMDiff.continuous).union
        (hK₂.image (continuous_subtype_val.comp Φ.symm.continuous))).isClosed
    have hle (q : EuclideanHalfSpace 1 × B) (hq : q ∈ K₁) : halfLineCoord q.1 ≤ s := by
      obtain ⟨t, ht, h⟩ := hq.1.1
      rw [← h, halfLineCoord_mk_of_nonneg ht.1]
      exact ht.2
    have hxK : x ∉ c '' K₁ ∪ (fun y => (Φ.symm y : X)) '' K₂ := by
      rintro (⟨q, hq, rfl⟩ | ⟨y, -, rfl⟩)
      · have h1 : a ≤ slant d (halfLineCoord q.1, q.2) := hq.2
        rw [← hfc q (hle q hq), hfG _ hx] at h1
        exact h1.not_gt ha
      · exact (Φ.symm y).2.2 hx
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    by_contra! hya
    have hmem (q : EuclideanHalfSpace 1 × B) (hq : halfLineCoord q.1 ≤ s) (hqy : c q = y) : False :=
      hy (Or.inl ⟨q, ⟨⟨⟨_, ⟨halfLineCoord_nonneg _, hq⟩, halfLineMk_coord _⟩, mem_univ _⟩,
        (hqy ▸ hya : a ≤ f (c q)).trans_eq (hfc q hq)⟩, hqy⟩)
    rcases hcov y fun hyG => (ha.trans_le hya).ne' (hfG y hyG) with hyo | ⟨p, -, hp⟩
    · rcases lt_or_ge (Φ ⟨y, hyo⟩).1.1 s with hlt | hge
      · set z := Φ ⟨y, hyo⟩ with hz
        have hz0 : halfLineCoord (halfLineMk z.1.1) = z.1.1 := halfLineCoord_mk_of_nonneg z.2.1.1.le
        have hzo : c (halfLineMk z.1.1, z.1.2) ∈ openCompl hGc :=
          ⟨collar_mem_interior hbd hinj (hz0.trans_ne z.2.1.1.ne'), fun hm =>
            z.2.2 ((hG _ (hz0.trans_lt (hlt.trans hsε))).1 hm)⟩
        exact hmem _ (hz0.trans_le hlt.le) (congrArg Subtype.val
          (Φ.injective (hΦ z ⟨_, hzo⟩ hlt.le rfl) : (⟨_, hzo⟩ : openCompl hGc) = ⟨y, hyo⟩))
      · exact hy (Or.inr ⟨Φ ⟨y, hyo⟩, ⟨hge, hya.trans_eq (hfF ⟨y, hyo⟩)⟩,
          congrArg Subtype.val (Φ.symm_apply_apply _)⟩)
    · exact hmem (halfLineMk 0, p) (hmk0.trans_le hs0.le) hp
  have hf1 (x : X) : f x ≤ 1 := by
    by_cases hx : x ∈ G
    · exact (hfG x hx).trans_le zero_le_one
    rcases hcov x hx with hx' | ⟨p, -, rfl⟩
    · rw [hfF ⟨x, hx'⟩]
      exact mul_le_one₀ (hd01 _).2 (sub_nonneg.2 (Φ ⟨x, hx'⟩).2.1.2.le)
        (sub_le_self _ (Φ ⟨x, hx'⟩).2.1.1.le)
    · exact (hfe p).trans_le (hd01 p).2
  obtain ⟨θ, -, hθ0, hθ1, hθm, hθd, hθf⟩ := exists_flat_comp_contMDiff (I := 𝓡∂ 3) hcont
    fun x hx => (hreg x fun hxG => hx.ne' (hfG x hxG)).2.1
  refine ⟨fun x => θ (f x), hθf, fun x => ⟨?_, ?_⟩, fun x => ?_, fun x hx => ?_, fun p hp => ?_⟩
  · exact hθ0.ge.trans (hθm.monotoneOn self_mem_Ici (hf0 x) (hf0 x))
  · exact (hθm.monotoneOn (hf0 x) (mem_Ici.2 zero_le_one) (hf1 x)).trans_eq hθ1
  · refine ⟨fun hx => by_contra fun hxG => ?_, fun hx => (congrArg θ (hfG x hx)).trans hθ0⟩
    exact (hθ0.symm.trans_lt (hθm self_mem_Ici (hf0 x) (hreg x hxG).1)).ne' hx
  · obtain ⟨h1, h2, h3⟩ := hreg x hx
    exact mfderiv_comp_ne_zero (h2.mdifferentiableAt (by simp)) h3 (hθd _ h1).ne'
  · have e : (fun p => θ (f (c (halfLineMk 0, p)))) = fun p => θ (d p) :=
      funext fun p => congrArg θ (hfe p)
    rw [e] at hp
    refine (em (p ∈ P)).imp (fun h => ?_) fun h => ?_
    · exact (congrFun e p).trans ((congrArg θ ((hdz p).2 h)).trans hθ0)
    · refine (congrFun e p).trans ((congrArg θ ((hdr p h).resolve_right fun h' => ?_)).trans hθ1)
      exact mfderiv_comp_ne_zero (hd.mdifferentiable (by simp) p) h'
        (hθd _ ((hd0 p).lt_of_ne' fun h0 => h ((hdz p).1 h0))).ne' hp

end DGGPR
