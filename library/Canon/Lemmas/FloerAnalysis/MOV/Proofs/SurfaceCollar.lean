/-
The bicollar of a smoothly embedded Heegaard surface.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.HeegaardEmbedding
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Other.Proofs.Lemmas.Manifold.LevelDomain
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The bicollar of a smooth Heegaard surface

A Heegaard splitting, whose pieces are only topological handlebodies, whose surface is smoothly
embedded is cut out by a smooth function which is regular on the surface: in a slice chart the two
half boxes lie on opposite sides, since otherwise a point of the surface would be interior to one
piece, and the signed heights are glued by a partition of unity. The collar of this level is a
bicollar with the two pieces on its two sides.

## Main results

* `FloerAnalysis.MOV.interior_fst_eq`: the interior of a piece is the complement of the other.
* `FloerAnalysis.MOV.exists_sideFunction`: the function.
* `FloerAnalysis.MOV.exists_surfaceCollar`: the bicollar.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The interior of one piece of a Heegaard splitting is the complement of the other. -/
theorem interior_fst_eq (h : IsHeegaardSplitting g H₁ H₂) : interior H₁ = H₂ᶜ := by
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  have r₁ : range (Subtype.val ∘ e₁.symm) = H₁ := by simp [range_comp]
  have r₂ : range (Subtype.val ∘ e₂.symm) = H₂ := by simp [range_comp]
  have := IsHeegaardSplitting.interior_range_of_isEmbedding (φ₁ := Subtype.val ∘ e₁.symm)
    (φ₂ := Subtype.val ∘ e₂.symm) (IsEmbedding.subtypeVal.comp e₂.symm.isEmbedding)
    (by rw [r₁, r₂, h.union_eq_univ]) fun x => by
      rw [r₁, Function.comp_apply, he₂, e₂.apply_symm_apply]
  rwa [r₁, r₂] at this

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] {ι : S → M}

/-- The signed height of an open set `W` over the two pieces. -/
structure IsSideHeight (H₁ H₂ W : Set M) (f : M → ℝ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen W
  /-- The height is smooth on it. -/
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f W
  /-- The first piece is the non-positive side. -/
  mem_fst : ∀ y ∈ W, y ∈ H₁ ↔ f y ≤ 0
  /-- The second piece is the non-negative side. -/
  mem_snd : ∀ y ∈ W, y ∈ H₂ ↔ 0 ≤ f y
  /-- Through every zero runs a curve along which it grows. -/
  exists_curve : ∀ y ∈ W, f y = 0 → ∃ c : ℝ → M, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 ∧ c 0 = y ∧
    HasDerivAt (f ∘ c) 1 0

/-- Near every point the pieces are the two sides of a signed height. -/
theorem exists_isSideHeight (h : IsHeegaardSplitting g H₁ H₂) (hfin : finrank ℝ E = 2)
    (hι : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ ι) (hemb : IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, E) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂) (x : M) :
    ∃ (W : Set M) (f : M → ℝ), x ∈ W ∧ IsSideHeight H₁ H₂ W f := by
  have hcover : ∀ y, y ∈ H₁ ∨ y ∈ H₂ := fun y => h.union_eq_univ.ge (mem_univ y)
  by_cases hx₂ : x ∈ H₂
  swap
  · exact ⟨H₂ᶜ, fun _ => -1, hx₂, h.isClosed_snd.isOpen_compl, contMDiffOn_const,
      fun y hy => iff_of_true ((hcover y).resolve_right hy) (by norm_num),
      fun y hy => iff_of_false hy (by norm_num), fun y hy h0 => by norm_num at h0⟩
  by_cases hx₁ : x ∈ H₁
  swap
  · exact ⟨H₁ᶜ, fun _ => 1, hx₁, h.isClosed_fst.isOpen_compl, contMDiffOn_const,
      fun y hy => iff_of_false hy (by norm_num),
      fun y hy => iff_of_true ((hcover y).resolve_left hy) (by norm_num),
      fun y hy h0 => by norm_num at h0⟩
  obtain ⟨p, rfl⟩ := hrange.ge ⟨hx₁, hx₂⟩
  have him : Manifold.IsImmersionAt 𝓘(ℝ, E) (𝓡 3) ∞ ι p :=
    Manifold.isImmersionAt_of_injective_mfderiv (by simp) univ_mem hι.contMDiffOn (hd p)
  set φ := him.domChart
  set ψ := him.codChart
  let L := him.equiv
  have hφp : p ∈ φ.source := him.mem_domChart_source
  have hψp : ι p ∈ ψ.source := him.mem_codChart_source
  have hwr : ∀ q ∈ φ.source, ψ (ι q) = L (φ q, 0) := fun q hq => by
    have hu : φ q ∈ (φ.extend 𝓘(ℝ, E)).target := by simpa using φ.map_source hq
    simpa [φ, ψ, L, φ.left_inv hq] using him.writtenInCharts hu
  have : FiniteDimensional ℝ (E × him.complement) := L.toLinearEquiv.symm.finiteDimensional
  have : FiniteDimensional ℝ him.complement :=
    Module.Finite.of_surjective (LinearMap.snd ℝ E him.complement) LinearMap.snd_surjective
  have hdim : finrank ℝ him.complement = 1 := by
    have := L.toLinearEquiv.finrank_eq
    rw [finrank_prod, finrank_euclideanSpace_fin, hfin] at this
    omega
  let R : him.complement ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])
  -- the height and the box
  let ht : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
    (R : him.complement →L[ℝ] ℝ).comp ((ContinuousLinearMap.snd ℝ E _).comp
      (L.symm : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] E × him.complement))
  let v : (EuclideanSpace ℝ (Fin 3)) := L (0, R.symm 1)
  have hv : ht v = 1 := by simp [ht, v]
  obtain ⟨O, hO, hOι⟩ := hemb.isInducing.isOpen_iff.1 φ.open_source
  have hT : IsOpen (ψ '' (ψ.source ∩ O)) := ψ.isOpen_image_source_inter hO
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hT (ψ (ι p))
    ⟨ι p, ⟨hψp, (hOι.symm ▸ hφp : p ∈ ι ⁻¹' O)⟩, rfl⟩
  set B := Metric.ball (ψ (ι p)) r
  have hBt : B ⊆ ψ.target := fun b hb => by
    obtain ⟨y, hy, rfl⟩ := hball hb
    exact ψ.map_source hy.1
  set W := ψ.source ∩ ψ ⁻¹' B
  have hW : IsOpen W := ψ.isOpen_inter_preimage Metric.isOpen_ball
  have hWp : ι p ∈ W := ⟨hψp, Metric.mem_ball_self hr⟩
  have hp0 : ht (ψ (ι p)) = 0 := by simp [ht, hwr p hφp]
  have hBO : ∀ y ∈ W, y ∈ O := fun y hy => by
    obtain ⟨y', hy', he⟩ := hball hy.2
    exact ψ.injOn hy.1 hy'.1 he.symm ▸ hy'.2
  -- the surface is the zero set of the height in the box
  have hsurf : ∀ y ∈ W, y ∈ H₁ ∩ H₂ → ht (ψ y) = 0 := fun y hy hy' => by
    obtain ⟨q, rfl⟩ := hrange.ge hy'
    have hq : q ∈ φ.source := hOι ▸ (hBO _ hy : q ∈ ι ⁻¹' O)
    simp [ht, hwr q hq]
  have hside : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), s ⊆ B → (∀ b ∈ s, ht b ≠ 0) → IsPreconnected
      s →
      ψ.symm '' s ⊆ H₂ᶜ ∨ ψ.symm '' s ⊆ H₁ᶜ := fun s hs h0 hc => by
    refine isPreconnected_iff_subset_of_disjoint.1
      (hc.image _ (ψ.continuousOn_symm.mono (hs.trans hBt))) _ _ h.isClosed_snd.isOpen_compl
      h.isClosed_fst.isOpen_compl ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      by_contra hall
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hall
      have hb' := hBt (hs hb)
      refine h0 b hb ?_
      rw [← ψ.right_inv hb']
      exact hsurf _ ⟨ψ.map_target hb', by rw [mem_preimage, ψ.right_inv hb']; exact hs hb⟩
        ⟨hall.2, hall.1⟩
    · refine eq_empty_of_forall_notMem fun y hy => ?_
      exact (hcover y).elim hy.2.2 hy.2.1
  set Bp := B ∩ {b | 0 < ht b}
  set Bn := B ∩ {b | ht b < 0}
  have hBpc : IsPreconnected Bp :=
    ((convex_ball _ _).inter (convex_halfSpace_gt ht.toLinearMap.isLinear 0)).isPreconnected
  have hBnc : IsPreconnected Bn :=
    ((convex_ball _ _).inter (convex_halfSpace_lt ht.toLinearMap.isLinear 0)).isPreconnected
  have hmemp : ∀ y ∈ W, 0 < ht (ψ y) → y ∈ ψ.symm '' Bp := fun y hy h0 =>
    ⟨ψ y, ⟨hy.2, h0⟩, ψ.left_inv hy.1⟩
  have hmemn : ∀ y ∈ W, ht (ψ y) < 0 → y ∈ ψ.symm '' Bn := fun y hy h0 =>
    ⟨ψ y, ⟨hy.2, h0⟩, ψ.left_inv hy.1⟩
  -- a curve through a point along which the height grows
  have hline : ∀ y ∈ W, ∀ σ : ℝ, ∃ c : ℝ → M, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 ∧ c 0 = y ∧
      (∀ᶠ t in 𝓝 0, c t ∈ W ∧ ht (ψ (c t)) = ht (ψ y) + σ * t) := fun y hy σ => by
    refine ⟨fun t => ψ.symm (ψ y + (σ * t) • v), ?_, by simp [ψ.left_inv hy.1], ?_⟩
    · have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t : ℝ => ψ y + (σ * t) • v) 0 :=
        (contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)).contMDiff
          |>.contMDiffAt
      exact (((contMDiffOn_symm_of_mem_maximalAtlas him.codChart_mem_maximalAtlas).contMDiffAt
        (ψ.open_target.mem_nhds (by simpa using ψ.map_source hy.1))).comp 0 h1).mdifferentiableAt
        (by simp)
    · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ψ y + (σ * t) • v ∈ B :=
        (by fun_prop : Continuous fun t : ℝ => ψ y + (σ * t) • v).tendsto' 0 (ψ y) (by simp)
          |>.eventually (Metric.isOpen_ball.mem_nhds hy.2)
      filter_upwards [hev] with t ht'
      refine ⟨⟨ψ.map_target (hBt ht'), by rw [mem_preimage, ψ.right_inv (hBt ht')]; exact ht'⟩, ?_⟩
      rw [ψ.right_inv (hBt ht'), map_add, map_smul, hv, smul_eq_mul, mul_one]
  -- a zero of the height is not interior to a piece
  have hzero : ∀ y ∈ W, ht (ψ y) = 0 → y ∈ H₁ ∩ H₂ → ∀ A, (A = H₁ ∨ A = H₂) →
      ψ.symm '' Bp ⊆ A → ψ.symm '' Bn ⊆ A → False := fun y hy h0 hyH A hA hp hn => by
    have hsub : W ⊆ A := fun z hz => by
      rcases lt_trichotomy (ht (ψ z)) 0 with hlt | heq | hgt
      · exact hn (hmemn z hz hlt)
      · obtain ⟨c, hc, hc0, hcev⟩ := hline z hz 1
        have hAc : IsClosed A := hA.elim (fun e => e ▸ h.isClosed_fst) fun e => e ▸ h.isClosed_snd
        refine hAc.mem_of_tendsto (b := 𝓝[>] (0 : ℝ))
          ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) ?_ |> (hc0 ▸ ·)
        filter_upwards [hcev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht' htp
        exact hp (hmemp _ ht'.1 (by rw [ht'.2, heq]; simpa using htp))
      · exact hp (hmemp z hz hgt)
    have hint : y ∈ interior A := interior_maximal hsub hW hy
    rcases hA with rfl | rfl
    · rw [interior_fst_eq h] at hint
      exact hint hyH.2
    · rw [interior_fst_eq h.symm] at hint
      exact hint hyH.1
  obtain ⟨hp1, hp2⟩ : (∀ b ∈ Bp, ht b ≠ 0) ∧ ∀ b ∈ Bn, ht b ≠ 0 :=
    ⟨fun b hb => hb.2.ne', fun b hb => hb.2.ne⟩
  have hsub₁ : H₂ᶜ ⊆ H₁ := fun y hy => (hcover y).resolve_right hy
  have hsub₂ : H₁ᶜ ⊆ H₂ := fun y hy => (hcover y).resolve_left hy
  obtain ⟨σ, hσ, hP, hN⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ y ∈ W, 0 < σ * ht (ψ y) → y ∉ H₁) ∧ ∀ y ∈ W, σ * ht (ψ y) < 0 → y ∉ H₂ := by
    have hpos := hside Bp inter_subset_left hp1 hBpc
    have hneg := hside Bn inter_subset_left hp2 hBnc
    rcases hpos with hpos | hpos <;> rcases hneg with hneg | hneg
    · exact (hzero _ hWp hp0 ⟨hx₁, hx₂⟩ H₁ (.inl rfl) (hpos.trans hsub₁)
        (hneg.trans hsub₁)).elim
    · exact ⟨-1, .inr rfl, fun y hy h0 => hneg (hmemn y hy (by linarith)),
        fun y hy h0 => hpos (hmemp y hy (by linarith))⟩
    · exact ⟨1, .inl rfl, fun y hy h0 => hpos (hmemp y hy (by linarith)),
        fun y hy h0 => hneg (hmemn y hy (by linarith))⟩
    · exact (hzero _ hWp hp0 ⟨hx₁, hx₂⟩ H₂ (.inr rfl) (hpos.trans hsub₂)
        (hneg.trans hsub₂)).elim
  have hon : ∀ y ∈ W, ht (ψ y) = 0 → y ∈ H₁ ∩ H₂ := fun y hy h0 => by
    have hlim : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ A : Set M, IsClosed A →
        (∀ z ∈ W, 0 < τ * ht (ψ z) → z ∈ A) → y ∈ A := fun τ hτ A hAc hA => by
      obtain ⟨c, hc, hc0, hcev⟩ := hline y hy τ
      refine hAc.mem_of_tendsto (b := 𝓝[>] (0 : ℝ))
        ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) ?_ |> (hc0 ▸ ·)
      filter_upwards [hcev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht' htp
      refine hA _ ht'.1 ?_
      rw [ht'.2, h0, zero_add, ← mul_assoc]
      rcases hτ with rfl | rfl <;> simpa using htp
    refine ⟨hlim (-σ) (by rcases hσ with rfl | rfl <;> simp) H₁ h.isClosed_fst fun z hz h' =>
      hsub₁ (hN z hz (by linarith)),
      hlim σ hσ H₂ h.isClosed_snd fun z hz h' => hsub₂ (hP z hz h')⟩
  refine ⟨W, fun y => σ * ht (ψ y), hWp, hW, ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy h0 => ?_⟩
  · exact ((contDiff_const.mul ht.contDiff).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas him.codChart_mem_maximalAtlas)).mono inter_subset_left
  · refine ⟨fun hy₁ => not_lt.1 fun hlt => hP y hy hlt hy₁, fun hle => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact hsub₁ (hN y hy hlt)
    · exact (hon y hy (by rcases hσ with rfl | rfl <;> linarith)).1
  · refine ⟨fun hy₂ => not_lt.1 fun hlt => hN y hy hlt hy₂, fun hle => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact hsub₂ (hP y hy hlt)
    · exact (hon y hy (by rcases hσ with rfl | rfl <;> linarith)).2
  · obtain ⟨c, hc, hc0, hcev⟩ := hline y hy σ
    refine ⟨c, hc, hc0, (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_⟩
    filter_upwards [hcev] with t ht'
    show σ * ht (ψ (c t)) = id t
    rw [ht'.2, id, mul_add, h0, zero_add, ← mul_assoc]
    rcases hσ with rfl | rfl <;> simp

/-- A smooth function which is negative exactly off one piece, positive exactly off the other
and regular on the surface. -/
theorem exists_sideFunction [CompactSpace M] (h : IsHeegaardSplitting g H₁ H₂)
    (hfin : finrank ℝ E = 2) (hι : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ ι) (hemb : IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, E) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y, y ∈ H₁ ↔ f y ≤ 0) ∧
      (∀ y, y ∈ H₂ ↔ 0 ≤ f y) ∧ ∀ y, f y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y ≠ 0 := by
  classical
  choose W f hxW hWf using exists_isSideHeight h hfin hι hemb hd hrange
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W (fun x => (hWf x).isOpen)
    fun x _ => mem_iUnion.2 ⟨x, hxW x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ
    (fun i : t => W i) (fun i => (hWf i).isOpen) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  have hsm : ∀ i : t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ρ i y * f i y := fun i =>
    contMDiff_of_tsupport fun y hy => by
      have hyW : y ∈ W i := hρ i (tsupport_mul_subset_left hy)
      exact (ρ i).contMDiff.contMDiffAt.mul
        ((hWf i).contMDiffOn.contMDiffAt ((hWf i).isOpen.mem_nhds hyW))
  set F : M → ℝ := fun y => ∑ i : t, ρ i y * f i y
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := contMDiff_finsetSum fun i _ => hsm i
  have hone : ∀ y, ∑ i : t, ρ i y = 1 := fun y => by
    simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ y)
  have hmem : ∀ (i : t) y, ρ i y ≠ 0 → y ∈ W i := fun i y hy => hρ i (subset_tsupport _ hy)
  have hex : ∀ y, ∃ i : t, 0 < ρ i y := fun y => by
    by_contra! hall
    have := Finset.sum_nonpos (s := Finset.univ) fun (i : t) _ => hall i
    linarith [hone y]
  have h₁ : ∀ y, y ∈ H₁ ↔ F y ≤ 0 := fun y => by
    refine ⟨fun hy => Finset.sum_nonpos fun i _ => ?_, fun hle => by_contra fun hy => ?_⟩
    · by_cases h0 : ρ i y = 0
      · simp [h0]
      · exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg i y)
          (((hWf i).mem_fst y (hmem i y h0)).1 hy)
    · obtain ⟨i, hi⟩ := hex y
      have : 0 < F y := Finset.sum_pos' (fun j _ => by
        by_cases h0 : ρ j y = 0
        · simp [h0]
        · exact mul_nonneg (ρ.nonneg j y)
            (not_le.1 fun hl => hy (((hWf j).mem_fst y (hmem j y h0)).2 hl)).le)
        ⟨i, Finset.mem_univ i, mul_pos hi
          (not_le.1 fun hl => hy (((hWf i).mem_fst y (hmem i y hi.ne')).2 hl))⟩
      exact absurd hle this.not_ge
  have h₂ : ∀ y, y ∈ H₂ ↔ 0 ≤ F y := fun y => by
    refine ⟨fun hy => Finset.sum_nonneg fun i _ => ?_, fun hle => by_contra fun hy => ?_⟩
    · by_cases h0 : ρ i y = 0
      · simp [h0]
      · exact mul_nonneg (ρ.nonneg i y) (((hWf i).mem_snd y (hmem i y h0)).1 hy)
    · obtain ⟨i, hi⟩ := hex y
      have : F y < 0 := Finset.sum_neg' (fun j _ => by
        by_cases h0 : ρ j y = 0
        · simp [h0]
        · exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg j y)
            (not_le.1 fun hl => hy (((hWf j).mem_snd y (hmem j y h0)).2 hl)).le)
        ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi
          (not_le.1 fun hl => hy (((hWf i).mem_snd y (hmem i y hi.ne')).2 hl))⟩
      exact absurd hle this.not_ge
  refine ⟨F, hF, h₁, h₂, fun y hy0 hzero => ?_⟩
  have hyH : y ∈ H₁ ∩ H₂ := ⟨(h₁ y).2 hy0.le, (h₂ y).2 hy0.ge⟩
  have hval : ∀ i : t, y ∈ W i → f i y = 0 := fun i hi =>
    le_antisymm (((hWf i).mem_fst y hi).1 hyH.1) (((hWf i).mem_snd y hi).1 hyH.2)
  obtain ⟨i₀, hi₀⟩ := hex y
  obtain ⟨c, hc, hc0, hder⟩ := (hWf i₀).exists_curve y (hmem i₀ y hi₀.ne')
    (hval i₀ (hmem i₀ y hi₀.ne'))
  have hc' : ∀ i : t, y ∈ W i → ∃ d : ℝ, 0 ≤ d ∧ (i = i₀ → d = 1) ∧ HasDerivAt (f i ∘ c) d 0 :=
    fun i hi => by
    have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (f i) (c 0) := hc0 ▸
      ((hWf i).contMDiffOn.contMDiffAt ((hWf i).isOpen.mem_nhds hi)).mdifferentiableAt (by simp)
    have hd : HasDerivAt (f i ∘ c) (deriv (f i ∘ c) 0) 0 :=
      (hfd.comp 0 hc).differentiableAt.hasDerivAt
    refine ⟨_, ?_, fun e => hd.unique (e ▸ hder), hd⟩
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t ht => ne_of_gt ht)) ?_
    have hev₀ : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f i₀ (c s) := by
      have := ((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t ht => ne_of_gt ht)).eventually_const_lt one_pos
      filter_upwards [this, self_mem_nhdsWithin] with s hs (hsp : (0 : ℝ) < s)
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hc0,
        hval i₀ (hmem i₀ y hi₀.ne'), sub_zero, sub_zero] at hs
      exact (div_pos_iff_of_pos_right hsp).1 hs
    have hWev : ∀ (j : t), y ∈ W j → ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ W j := fun j hj =>
      (hc.continuousAt.eventually ((hWf j).isOpen.mem_nhds (hc0.symm ▸ hj))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hev₀, hWev i₀ (hmem i₀ y hi₀.ne'), hWev i hi, self_mem_nhdsWithin]
      with s hs hs₀ hsi (hsp : (0 : ℝ) < s)
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hc0, hval i hi, sub_zero,
      sub_zero]
    refine div_nonneg (not_lt.1 fun hlt => ?_) hsp.le
    exact hs.not_ge (((hWf i₀).mem_fst _ hs₀).1 (((hWf i).mem_fst _ hsi).2 hlt.le))
  have hterm : ∀ i : t, ∃ d : ℝ, 0 ≤ d ∧ (i = i₀ → 0 < d) ∧
      HasDerivAt (fun s => ρ i (c s) * f i (c s)) d 0 := fun i => by
    by_cases hi : y ∈ W i
    · obtain ⟨d, hd0, hd1, hd⟩ := hc' i hi
      have hρd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (ρ i) (c 0) :=
        (ρ i).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      refine ⟨ρ i y * d, mul_nonneg (ρ.nonneg i y) hd0,
        fun e => by rw [hd1 e, mul_one, e]; exact hi₀, ?_⟩
      refine ((hρd.comp 0 hc).differentiableAt.hasDerivAt.mul hd).congr_deriv ?_
      simp [hc0, hval i hi]
    · refine ⟨0, le_rfl, fun e => absurd (hmem i₀ y hi₀.ne') (e ▸ hi), ?_⟩
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      have hout : y ∈ (tsupport (ρ i))ᶜ := fun hs => hi (hρ i hs)
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds (hc0.symm ▸ hout))] with s hs
      rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
  choose d hd0 hd1 hd using hterm
  have hFd : HasDerivAt (F ∘ c) (∑ i, d i) 0 := HasDerivAt.fun_sum fun i _ => hd i
  have hpos : 0 < ∑ i, d i :=
    Finset.sum_pos' (fun i _ => hd0 i) ⟨i₀, Finset.mem_univ _, hd1 i₀ rfl⟩
  have hcomp := mfderiv_comp (0 : ℝ) (hF.contMDiffAt.mdifferentiableAt (by simp)) hc
  rw [hc0, hzero, mfderiv_eq_fderiv] at hcomp
  have := DFunLike.congr_fun hcomp (1 : ℝ)
  rw [hFd.hasFDerivAt.fderiv] at this
  refine hpos.ne' ?_
  exact ((one_smul ℝ (∑ i, d i)).symm.trans this).trans rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smoothly embedded Heegaard surface has a bicollar with the pieces on its two sides. -/
theorem exists_surfaceCollar {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace
    (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {H₁ H₂ : Set M} (h : IsHeegaardSplitting g H₁ H₂)
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {ι : S → M} (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) (hemb : IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv (𝓡 2) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂) :
    ∃ u : S × ℝ → M, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧ Injective u ∧
      (∀ p, u (p, 0) = ι p) ∧ (∀ p t, u (p, t) ∈ H₁ ↔ t ≤ 0) ∧
      ∀ p t, u (p, t) ∈ H₂ ↔ 0 ≤ t := by
  have := h.compactSpace
  obtain ⟨f, hf, h₁, h₂, hreg⟩ :=
    exists_sideFunction h finrank_euclideanSpace_fin hι hemb hd hrange
  have hlevel : range ι = f ⁻¹' {0} := by
    ext y
    simp [hrange, h₁, h₂, le_antisymm_iff]
  obtain ⟨δ, hδ, u, hu, hui, hu0, hh⟩ := Canon.exists_levelCollar hf hι hemb.injective hd hlevel
    fun p => hreg _ (hlevel.le (mem_range_self p) :)
  exact ⟨u, hu, hui, hu0, fun p t => by rw [h₁, hh, Canon.collarHeight_nonpos_iff hδ],
    fun p t => by rw [h₂, hh, Canon.collarHeight_nonneg_iff hδ]⟩

end FloerAnalysis.MOV

end
