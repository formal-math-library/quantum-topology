/-
Two-forms on a punctured surface have primitives that vanish on given curves.
-/
import Canon.Lemmas.FloerAnalysis.CPT.SquarePrimitive
import Canon.Lemmas.FloerAnalysis.CPT.SurfaceForms
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Primitives on a surface relative to curves

Let finitely many disjoint closed subsets `C i` of a closed surface be straight in coordinates
near each of their points, and let an open set `U` meet every component of the complement of
their union.  Then every smooth two-form is, off `U`, the exterior derivative of a smooth
one-form that vanishes on the `C i`: on a square off the curves a form moves by an exact one into
any smaller square, so the squares with exact forms fill each component, and a square across a
curve moves its form into the two halves.

## Main result

* `FloerAnalysis.CPT.isExactOff_of_forall_component`: the primitive.
-/

open Set Filter
open scoped Topology Manifold ContDiff

noncomputable section

namespace FloerAnalysis.CPT

/-- The closed square of centre `z` and half side `δ`. -/
def closedSquare (z : ℂ) (δ : ℝ) : Set ℂ :=
  Icc (z.re - δ) (z.re + δ) ×ℂ Icc (z.im - δ) (z.im + δ)

/-- A closed square is compact. -/
theorem isCompact_closedSquare (z : ℂ) (δ : ℝ) : IsCompact (closedSquare z δ) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- Small closed squares lie in a neighbourhood of their centre and are neighbourhoods of it. -/
theorem exists_closedSquare_subset {W : Set ℂ} {z : ℂ} (hW : W ∈ 𝓝 z) :
    ∃ δ > 0, closedSquare z δ ⊆ W ∧ closedSquare z δ ∈ 𝓝 z := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨ε / 3, by positivity, fun w hw => hball ?_, ?_⟩
  · have h1 : |(w - z).re| ≤ ε / 3 := by
      rw [abs_le]; simp only [Complex.sub_re]; constructor <;> linarith [hw.1.1, hw.1.2]
    have h2 : |(w - z).im| ≤ ε / 3 := by
      rw [abs_le]; simp only [Complex.sub_im]; constructor <;> linarith [hw.2.1, hw.2.2]
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [Complex.norm_le_abs_re_add_abs_im (w - z)]
  · refine Filter.mem_of_superset (Metric.ball_mem_nhds z (by positivity : 0 < ε / 3)) ?_
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := (Complex.abs_re_le_norm (w - z)).trans hw.le
    have h2 := (Complex.abs_im_le_norm (w - z)).trans hw.le
    simp only [Complex.sub_re, Complex.sub_im, abs_le] at h1 h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : Type*} {C : ι → Set S} {U : Set S} {c : S → ℝ} {φ : OpenPartialHomeomorph S ℂ}

/-- All smooth two-forms with compact support in `N` are exact off `U`. -/
def IsGoodSet (C : ι → Set S) (U N : Set S) : Prop :=
  ∀ c : S → ℝ, IsSmoothDensity c → ∀ K, IsCompact K → K ⊆ N → (∀ p ∉ K, c p = 0) →
    IsExactOff C U c

/-- The product of a smooth two-form with a smooth function is smooth. -/
theorem IsSmoothDensity.mul {χ : S → ℝ} (hc : IsSmoothDensity c)
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) : IsSmoothDensity fun p => χ p * c p := by
  intro e he
  refine ((contMDiffOn_iff_contDiffOn.1
    (hχ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))).mul (hc e he)).congr ?_
  intro z _
  simp [densityPullback, mul_assoc]

/-- A smooth two-form with compact support in a chart is the local form of its coefficient. -/
theorem exists_eq_localDensity [T2Space S] (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hc : IsSmoothDensity c) {K : Set S} (hK : IsCompact K) (hKφ : K ⊆ φ.source)
    (h0 : ∀ p ∉ K, c p = 0) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ (∀ w ∉ φ '' K, f w = 0) ∧ c = localDensity φ f := by
  set f := φ.target.indicator (densityPullback c φ.symm) with hf
  have hK' : IsClosed (φ '' K) :=
    (hK.image_of_continuousOn (φ.continuousOn.mono hKφ)).isClosed
  have hz : ∀ w ∉ φ '' K, f w = 0 := by
    intro w hw
    by_cases hwt : w ∈ φ.target
    · rw [hf, indicator_of_mem hwt, densityPullback,
        h0 _ fun h => hw ⟨_, h, φ.right_inv hwt⟩, zero_mul]
    · rw [hf, indicator_of_notMem hwt]
  refine ⟨f, contDiff_iff_contDiffAt.2 fun w => ?_, hz, funext fun p => ?_⟩
  · by_cases hwt : w ∈ φ.target
    · refine ((hc φ hφ).contDiffAt (φ.open_target.mem_nhds hwt)).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds hwt] with v hv
      rw [hf, indicator_of_mem hv]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hwK : w ∉ φ '' K := fun ⟨p, hp, hpw⟩ => hwt (hpw ▸ φ.map_source (hKφ hp))
      filter_upwards [hK'.isOpen_compl.mem_nhds hwK] with v hv using hz v hv
  · by_cases hp : p ∈ φ.source
    · rw [localDensity, indicator_of_mem hp, hf, indicator_of_mem (φ.map_source hp),
        densityPullback, φ.left_inv hp, mul_assoc, ← planeDet_comp, mapJac_comp_funJac hφ hp,
        planeDet_id, mul_one]
    · rw [localDensity, indicator_of_notMem hp, h0 p fun h => hp (hKφ h)]

/-- Local two-forms are additive in their coefficient. -/
theorem localDensity_eq_add {f g₁ g₂ : ℂ → ℝ} (h : ∀ w, f w = g₁ w + g₂ w) :
    localDensity φ f = localDensity φ g₁ + localDensity φ g₂ := by
  funext p
  by_cases hp : p ∈ φ.source
  · simp [localDensity, indicator_of_mem hp, h, add_mul]
  · simp [localDensity, indicator_of_notMem hp]

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]

/-- A two-form supported in a compact set covered by good open sets is exact. -/
theorem isExactOff_of_forall_good [CompactSpace S] {K : Set S} (hK : IsCompact K)
    (hgood : ∀ p ∈ K, ∃ N, IsOpen N ∧ p ∈ N ∧ IsGoodSet C U N)
    (hc : IsSmoothDensity c) (h0 : ∀ p ∉ K, c p = 0) : IsExactOff C U c := by
  choose N hN hmem hgoodN using hgood
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : K => N p p.2) (fun p => hN p p.2)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hmem p hp⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) hK.isClosed
    (fun i : t => N i.1 i.1.2) (fun i => hN i.1 i.1.2) (ht.trans fun p hp => by
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hp
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hpi⟩)
  have hsum : c = ∑ i : t, fun p => ρ i p * c p := by
    funext p
    rw [Finset.sum_apply, ← Finset.sum_mul]
    by_cases hp : p ∈ K
    · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hp, one_mul]
    · simp [h0 p hp]
  rw [hsum]
  refine IsExactOff.sum _ fun i _ => hgoodN i.1 i.1.2 _ (hc.mul (ρ i).contMDiff)
    (tsupport (ρ i) ∩ K) (hK.inter_left (isClosed_tsupport _))
    (fun p hp => hρ i hp.1) fun p hp => ?_
  by_cases hpK : p ∈ K
  · have : p ∉ Function.support (ρ i) := fun h => hp ⟨subset_tsupport _ h, hpK⟩
    rw [Function.notMem_support] at this
    simp [this]
  · simp [h0 p hpK]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- On a rectangle in a chart off the curves, all forms are exact once one product bump is. -/
theorem isGoodSet_of_bump (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hoff : ∀ i, ∀ q ∈ φ.source, q ∉ C i) {x₀ x₁ y₀ y₁ : ℝ}
    (hR : Icc x₀ x₁ ×ℂ Icc y₀ y₁ ⊆ φ.target) {σ ρ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hρ : ContDiff ℝ ∞ ρ)
    (hσ0 : ∀ t ∉ Icc x₀ x₁, σ t = 0) (hρ0 : ∀ t ∉ Icc y₀ y₁, ρ t = 0)
    (hσ1 : ∫ t in x₀..x₁, σ t = 1) (hρ1 : ∫ t in y₀..y₁, ρ t = 1)
    (hb : IsExactOff C U (localDensity φ fun z => σ z.re * ρ z.im)) :
    IsGoodSet C U (φ.source ∩ φ ⁻¹' (Icc x₀ x₁ ×ℂ Icc y₀ y₁)) := by
  intro c hc K hK hKN h0
  obtain ⟨f, hf, hf0, rfl⟩ := exists_eq_localDensity hφ hc hK (fun p hp => (hKN hp).1) h0
  have hf0' : ∀ w ∉ Icc x₀ x₁ ×ℂ Icc y₀ y₁, f w = 0 := fun w hw =>
    hf0 w fun ⟨p, hp, hpw⟩ => hw (hpw ▸ (hKN hp).2)
  obtain ⟨L, a, hL, hL0, heq⟩ := exists_eq_planarCurl_add_bump hσ hρ hσ0 hρ0 hσ1 hρ1 hf hf0'
  rw [localDensity_eq_add heq]
  refine (isExactOff_localDensity_curl U hφ (isCompact_Icc.reProdIm isCompact_Icc) hR hL hL0
    fun i q hq hqi => absurd hqi (hoff i q hq)).add ((hb.smul a).congr fun p _ => ?_)
  by_cases hp : p ∈ φ.source
  · simp [localDensity, indicator_of_mem hp, mul_assoc]
  · simp [localDensity, indicator_of_notMem hp]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] in
/-- Two-forms supported in `U` are exact off `U`. -/
theorem isGoodSet_of_subset : IsGoodSet C U U := by
  intro c _ K _ hKU h0
  refine IsExactOff.zero.congr fun p hp => ?_
  rw [h0 p fun h => hp (hKU h)]
  rfl

/-- Every point off the curves has a good neighbourhood. -/
theorem exists_isGoodSet_of_notMem [Finite ι] (hclosed : ∀ i, IsClosed (C i)) (hU : IsOpen U)
    (hcomp : ∀ p ∉ ⋃ i, C i, (connectedComponentIn (⋃ i, C i)ᶜ p ∩ U).Nonempty)
    {p : S} (hp : p ∉ ⋃ i, C i) : ∃ N, IsOpen N ∧ p ∈ N ∧ IsGoodSet C U N := by
  set X : Set S := (⋃ i, C i)ᶜ with hX
  have hXo : IsOpen X := (isClosed_iUnion_of_finite hclosed).isOpen_compl
  set A : Set S := {q | ∃ N, IsOpen N ∧ q ∈ N ∧ IsGoodSet C U N} with hA
  have hAo : IsOpen A := isOpen_iff_forall_mem_open.2 fun q ⟨N, hN, hq, hg⟩ =>
    ⟨N, fun r hr => ⟨N, hN, hr, hg⟩, hN, hq⟩
  set Q := connectedComponentIn X p
  suffices hQA : Q ⊆ A from hQA (mem_connectedComponentIn hp)
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hAo ?_ ?_
  · obtain ⟨q, hqQ, hqU⟩ := hcomp p hp
    exact ⟨q, hqQ, U, hU, hqU, isGoodSet_of_subset⟩
  rintro q ⟨hqA, hqQ⟩
  have hqX : q ∈ X := connectedComponentIn_subset X p hqQ
  set φ := (chartAt ℂ q).restr X with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S :=
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas q) hXo
  have hsrc : φ.source = (chartAt ℂ q).source ∩ X := by
    rw [hφd, OpenPartialHomeomorph.restr_source, hXo.interior_eq]
  have hq : q ∈ φ.source := by rw [hsrc]; exact ⟨mem_chart_source ℂ q, hqX⟩
  have hoff : ∀ i, ∀ r ∈ φ.source, r ∉ C i := fun i r hr hri => by
    rw [hsrc] at hr
    exact hr.2 (mem_iUnion.2 ⟨i, hri⟩)
  obtain ⟨δ, -, hsub, hnhds⟩ :=
    exists_closedSquare_subset (φ.open_target.mem_nhds (φ.map_source hq))
  set N := φ.source ∩ φ ⁻¹' interior (closedSquare (φ q) δ) with hNd
  have hNo : IsOpen N := φ.isOpen_inter_preimage isOpen_interior
  have hqN : q ∈ N := ⟨hq, mem_interior_iff_mem_nhds.2 hnhds⟩
  obtain ⟨r, hrN, N', hN', hrN', hgood⟩ := mem_closure_iff.1 hqA N hNo hqN
  have himg : φ '' (N ∩ N') ∈ 𝓝 (φ r) :=
    (φ.isOpen_image_of_subset_source (hNo.inter hN') fun x hx => hx.1.1).mem_nhds
      ⟨r, ⟨hrN, hrN'⟩, rfl⟩
  obtain ⟨δ', hδ', hsub', -⟩ := exists_closedSquare_subset himg
  have hsub'' : closedSquare (φ r) δ' ⊆ closedSquare (φ q) δ := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := hsub' hw
    exact interior_subset hx.1.2
  obtain ⟨σ, hσ, hσ0, hσ1⟩ := exists_bump ((φ r).re - δ') ((φ r).re + δ') (by linarith)
  obtain ⟨ρ, hρ, hρ0, hρ1⟩ := exists_bump ((φ r).im - δ') ((φ r).im + δ') (by linarith)
  have hlo : (⟨(φ r).re - δ', (φ r).im - δ'⟩ : ℂ) ∈ closedSquare (φ r) δ' :=
    ⟨⟨le_rfl, show (φ r).re - δ' ≤ _ by linarith⟩, ⟨le_rfl, show (φ r).im - δ' ≤ _ by linarith⟩⟩
  have hhi : (⟨(φ r).re + δ', (φ r).im + δ'⟩ : ℂ) ∈ closedSquare (φ r) δ' :=
    ⟨⟨show _ ≤ (φ r).re + δ' by linarith, le_rfl⟩, ⟨show _ ≤ (φ r).im + δ' by linarith, le_rfl⟩⟩
  have hle₀ := hsub'' hlo
  have hle₁ := hsub'' hhi
  have hb0 : ∀ w ∉ closedSquare (φ r) δ', σ w.re * ρ w.im = 0 := fun w hw => by
    rcases not_and_or.1 (mt Complex.mem_reProdIm.2 hw) with h | h
    · simp [hσ0 _ h]
    · simp [hρ0 _ h]
  have hKsub : φ.symm '' closedSquare (φ r) δ' ⊆ N' := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hsub' hw
    rw [φ.left_inv hx.1.1]
    exact hx.2
  have hbump : IsExactOff C U (localDensity φ fun w => σ w.re * ρ w.im) :=
    hgood _ (isSmoothDensity_localDensity hφ (isCompact_closedSquare _ _)
        (hsub''.trans hsub)
        ((hσ.comp Complex.reCLM.contDiff).mul (hρ.comp Complex.imCLM.contDiff)) hb0)
      _ ((isCompact_closedSquare _ _).image_of_continuousOn
        (φ.continuousOn_symm.mono (hsub''.trans hsub))) hKsub
      fun x hx => localDensity_eq_zero hb0 hx
  have hG := isGoodSet_of_bump (C := C) (U := U) hφ hoff hsub hσ hρ
    (fun t ht => hσ0 t fun h => ht ⟨hle₀.1.1.trans h.1, h.2.trans hle₁.1.2⟩)
    (fun t ht => hρ0 t fun h => ht ⟨hle₀.2.1.trans h.1, h.2.trans hle₁.2.2⟩)
    (hσ1 _ _ hle₀.1.1 hle₁.1.2) (hρ1 _ _ hle₀.2.1 hle₁.2.2) hbump
  exact ⟨N, hNo, hqN, fun c hc K hK hKN => hG c hc K hK fun x hx =>
    ⟨(hKN hx).1, (interior_subset (s := closedSquare (φ q) δ) (hKN hx).2 :)⟩⟩

/-- **Primitives relative to curves.** Let finitely many disjoint closed sets `C i` of a closed
surface be straight in coordinates near each of their points and let the open set `U` meet every
component of the complement of their union.  Then every smooth two-form is, off `U`, the exterior
derivative of a smooth one-form that vanishes on every `C i`. -/
theorem isExactOff_of_forall_component [CompactSpace S] [Finite ι]
    (hclosed : ∀ i, IsClosed (C i)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hC : ∀ i, ∀ p ∈ C i, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S,
      p ∈ φ.source ∧ φ p = 0 ∧ ∀ q ∈ φ.source, q ∈ C i ↔ (φ q).im = 0)
    (hU : IsOpen U)
    (hcomp : ∀ p ∉ ⋃ i, C i, (connectedComponentIn (⋃ i, C i)ᶜ p ∩ U).Nonempty)
    (hc : IsSmoothDensity c) : IsExactOff C U c := by
  refine isExactOff_of_forall_good isCompact_univ (fun p _ => ?_) hc
    fun p hp => absurd (mem_univ p) hp
  by_cases hp : p ∈ ⋃ i, C i
  swap
  · exact exists_isGoodSet_of_notMem hclosed hU hcomp hp
  obtain ⟨i, hpi⟩ := mem_iUnion.1 hp
  obtain ⟨φ₀, hφ₀, hp₀, hzero, hline⟩ := hC i p hpi
  set O : Set S := (⋃ j : {j // j ≠ i}, C j)ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hclosed j.1).isOpen_compl
  have hpO : p ∈ O := by
    rintro ⟨-, ⟨⟨j, hj⟩, rfl⟩, hpj⟩
    exact Set.disjoint_left.1 (hdisj hj) hpj hpi
  set φ := φ₀.restr O with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := restr_mem_maximalAtlas _ hφ₀ hOo
  have hsrc : φ.source = φ₀.source ∩ O := by
    rw [hφd, OpenPartialHomeomorph.restr_source, hOo.interior_eq]
  have hpφ : p ∈ φ.source := by rw [hsrc]; exact ⟨hp₀, hpO⟩
  have hline' : ∀ j, ∀ q ∈ φ.source, q ∈ C j → (φ q).im = 0 := by
    intro j q hq hqj
    rw [hsrc] at hq
    rcases eq_or_ne j i with rfl | hne
    · exact (hline q hq.1).1 hqj
    · exact absurd (mem_iUnion.2 ⟨⟨j, hne⟩, hqj⟩) hq.2
  have h00 : φ p = 0 := hzero
  obtain ⟨δ, hδ, hsub, hnhds⟩ :=
    exists_closedSquare_subset (φ.open_target.mem_nhds (φ.map_source hpφ))
  rw [h00] at hsub hnhds
  refine ⟨φ.source ∩ φ ⁻¹' interior (closedSquare 0 δ), φ.isOpen_inter_preimage isOpen_interior,
    ⟨hpφ, by rw [mem_preimage, h00]; exact mem_interior_iff_mem_nhds.2 hnhds⟩,
    fun c hc K hK hKN h0 => ?_⟩
  obtain ⟨f, hf, hf0, rfl⟩ := exists_eq_localDensity hφ hc hK (fun q hq => (hKN hq).1) h0
  have hsq : closedSquare 0 δ = Icc (-δ) δ ×ℂ Icc (-δ) δ := by simp [closedSquare]
  have hf0' : ∀ w ∉ Icc (-δ) δ ×ℂ Icc (-δ) δ, f w = 0 := fun w hw =>
    hf0 w fun ⟨q, hq, hqw⟩ => hw (hsq ▸ hqw ▸ interior_subset (hKN hq).2)
  obtain ⟨L, g, hL, hg, hL0, hLaxis, hg0, heq⟩ :=
    exists_eq_planarCurl_add_halves (neg_lt_zero.2 hδ) hδ hf hf0'
  rw [localDensity_eq_add heq]
  refine (isExactOff_localDensity_curl U hφ (isCompact_Icc.reProdIm isCompact_Icc)
    (hsq ▸ hsub) hL hL0 fun j q hq hqj =>
      ⟨hline' j q hq hqj, hLaxis _ (hline' j q hq hqj)⟩).add ?_
  set K' := Icc (-δ) δ ×ℂ (Icc (2 * -δ / 3) (-δ / 3) ∪ Icc (δ / 3) (2 * δ / 3))
  have hK'c : IsCompact K' := isCompact_Icc.reProdIm (isCompact_Icc.union isCompact_Icc)
  have hK't : K' ⊆ φ.target := fun w hw => hsub <| hsq ▸ ⟨hw.1, by
    rcases hw.2 with h | h <;> constructor <;> linarith [h.1, h.2]⟩
  refine isExactOff_of_forall_good (hK'c.image_of_continuousOn (φ.continuousOn_symm.mono hK't))
    ?_ (isSmoothDensity_localDensity hφ hK'c hK't hg hg0) fun q hq => localDensity_eq_zero hg0 hq
  rintro _ ⟨w, hw, rfl⟩
  refine exists_isGoodSet_of_notMem hclosed hU hcomp fun hmem => ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
  have him := hline' j _ (φ.map_target (hK't hw)) hj
  rw [φ.right_inv (hK't hw)] at him
  rcases hw.2 with h | h <;> linarith [h.1, h.2]

end FloerAnalysis.CPT
