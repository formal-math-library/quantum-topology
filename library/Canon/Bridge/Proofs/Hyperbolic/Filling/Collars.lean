import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FilledSpace

/-!
# Collared boundary tori and cusps

Let the quotient of a horoball truncation be the complement, in a compact space, of finitely many
tori with disjoint collars. Then the collars and the cusps correspond: a deep enough end of a cusp
lies in the collar of one torus, and a thin enough collar of this torus lies in any given end of
this cusp.

## Main results

* `Canon.IsCuspEnds.exists_equiv_collars`: the correspondence;
* `Canon.IsCuspEnds.isClosed_end_union_torus`: an end and its torus make up a closed set.
-/

noncomputable section

open Set Topology Function
open scoped MatrixGroups

namespace Canon

variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [CompactSpace M]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  {η : ι → ℝ} {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

section Ends

variable (hE : IsCuspEnds g h a b j e η E)

omit [Finite ι] [TopologicalSpace M] [CompactSpace M] in
include hE in
/-- The coordinates of an end are continuous above the margin. -/
theorem IsCuspEnds.continuousOn_end (i : ι) : ContinuousOn (E i) {p | η i < p.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hE.isOpenEmbedding.continuous.comp continuous_sigmaMk

omit [Finite ι] [TopologicalSpace M] [CompactSpace M] in
include hE in
/-- The end of a cusp above a height is open. -/
theorem IsCuspEnds.isOpen_end {i : ι} {c : ℝ} (hc : η i ≤ c) :
    IsOpen (E i '' {p | c < p.2}) := by
  have he := hE.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk (i := i))
  convert he.isOpenMap (Subtype.val ⁻¹' {p : Torus × ℝ | c < p.2})
    ((isOpen_lt continuous_const continuous_snd).preimage continuous_subtype_val) using 1
  ext x
  exact ⟨fun ⟨p, hp, e⟩ => ⟨⟨p, hc.trans_lt hp⟩, hp, e⟩, fun ⟨p, hp, e⟩ => ⟨p.1, hp, e⟩⟩

omit [Finite ι] [CompactSpace M] in
include hE in
/-- The ends of different cusps are disjoint. -/
theorem IsCuspEnds.eq_of_mem_ends {i k : ι} {c c' : ℝ} (hc : η i ≤ c) (hc' : η k ≤ c')
    {x : MulAction.orbitRel.Quotient Γ UpperHalfSpace3} (hx : x ∈ E i '' {p | c < p.2})
    (hx' : x ∈ E k '' {p | c' < p.2}) : i = k := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact ((hE.mem_image_iff (hc.trans_lt hp) fun q hq => hc'.trans_lt hq).1 hx').1

include hE in
/-- The truncation at any greater heights is compact. -/
theorem IsCuspEnds.isCompact_compl_ends (hj : Continuous j) {c : ι → ℝ} (hc : ∀ i, h i ≤ c i) :
    IsCompact (⋃ i, E i '' {p | c i < p.2})ᶜ := by
  have hp : Continuous fun p : (i : ι) × (Torus × Icc (h i) (c i)) => E p.1 (p.2.1, p.2.2) :=
    continuous_sigma fun i => (hE.continuousOn_end i).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun x =>
      (hE.eta_lt i).trans_le x.2.2.1
  have hcl : IsClosed (⋃ i, E i '' {p | c i < p.2})ᶜ :=
    (isOpen_iUnion fun i => hE.isOpen_end ((hE.eta_lt i).le.trans (hc i))).isClosed_compl
  have hK : IsCompact (range j ∪
      range fun p : (i : ι) × (Torus × Icc (h i) (c i)) => E p.1 (p.2.1, p.2.2)) := by
    exact (isCompact_range hj).union (isCompact_range hp)
  refine hK.of_isClosed_subset hcl fun x hx => ?_
  by_cases hxj : x ∈ range j
  · exact Or.inl hxj
  · rw [hE.range_eq, notMem_compl_iff, mem_iUnion] at hxj
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := hxj
    exact Or.inr ⟨⟨i, z, t, le_of_lt ht,
      not_lt.1 fun hlt => hx (mem_iUnion.2 ⟨i, (z, t), hlt, rfl⟩)⟩, rfl⟩

end Ends

section Collared

variable {κ N : Type*} [Finite κ] [TopologicalSpace N] [T2Space N] [CompactSpace N]
  {f : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N} (hf : IsOpenEmbedding f)
  {col : κ → Torus × Ico (0 : ℝ) 1 → N} (hcol : ∀ k, IsOpenEmbedding (col k))
  (hdisj : Pairwise fun k k' => Disjoint (range (col k)) (range (col k')))
  (hrange : range f = (⋃ k, range fun z => col k (z, ⟨0, left_mem_Ico.2 one_pos⟩))ᶜ)

omit [Finite κ] [T2Space N] [CompactSpace N] in
include hcol hdisj hrange in
/-- A point of a collar is in the quotient exactly off its torus. -/
theorem mem_range_iff_collar_pos (k : κ) (q : Torus × Ico (0 : ℝ) 1) :
    col k q ∈ range f ↔ (q.2 : ℝ) ≠ 0 := by
  rw [hrange, mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun H h0 => H k ⟨q.1, congrArg (col k) (Prod.ext rfl (Subtype.ext h0.symm))⟩, ?_⟩
  rintro h0 k' ⟨z, hz⟩
  obtain rfl : k' = k := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) ⟨_, hz⟩ ⟨q, rfl⟩
  exact h0 (by rw [← (hcol k').injective hz])

variable (hE : IsCuspEnds g h a b j e η E) (hj : Continuous j)

omit [Finite κ] [T2Space N] [CompactSpace N] in
/-- An open set that contains a torus contains its collar up to some depth. -/
theorem exists_depth_of_subset {k : κ} (hc : Continuous (col k)) {U : Set N} (hU : IsOpen U)
    (hk : ∀ z, col k (z, ⟨0, left_mem_Ico.2 one_pos⟩) ∈ U) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ q : Torus × Ico (0 : ℝ) 1, (q.2 : ℝ) < δ → col k q ∈ U := by
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := Torus))
    (isCompact_singleton (x := (⟨0, left_mem_Ico.2 one_pos⟩ : Ico (0 : ℝ) 1)))
    (hU.preimage hc) (by rintro ⟨z, t⟩ ⟨-, rfl⟩; exact hk z)
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB _ (hB0 rfl)
  refine ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, fun q hq => hAB ⟨hA trivial, hεB ?_⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg q.2.2.1]
  exact hq.trans_le (min_le_left _ _)

omit [CompactSpace N] in
include hf hcol hdisj hrange hE hj in
/-- A thin enough collar lies in an end of a cusp above given heights. -/
theorem IsCuspEnds.exists_depth_subset_end {c : ι → ℝ} (hc : ∀ i, h i ≤ c i) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ k, ∃ i, ∀ q : Torus × Ico (0 : ℝ) 1, 0 < (q.2 : ℝ) →
      (q.2 : ℝ) < δ → col k q ∈ f '' (E i '' {p | c i < p.2}) := by
  have := Fintype.ofFinite κ
  set K := (⋃ i, E i '' {p | c i < p.2})ᶜ with hK
  have hKc : IsClosed (f '' K) :=
    ((hE.isCompact_compl_ends hj hc).image hf.continuous).isClosed
  have hdep : ∀ k, ∃ δ ∈ Ioc (0 : ℝ) 1,
      ∀ q : Torus × Ico (0 : ℝ) 1, (q.2 : ℝ) < δ → col k q ∈ (f '' K)ᶜ := fun k =>
    exists_depth_of_subset (hcol k).continuous hKc.isOpen_compl fun z hz =>
      (mem_range_iff_collar_pos hcol hdisj hrange k _).1 (image_subset_range _ _ hz) rfl
  choose δ hδ hδK using hdep
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ ∈ Ioc (0 : ℝ) 1, ∀ k, δ₀ ≤ δ k := by
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨1, ⟨one_pos, le_rfl⟩, isEmptyElim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ,
        ⟨(Finset.lt_inf'_iff _).2 fun k _ => (hδ k).1,
          (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary κ))).trans (hδ _).2⟩,
        fun k => Finset.inf'_le _ (Finset.mem_univ k)⟩
  refine ⟨δ₀, hδ₀, fun k => ?_⟩
  let A : Set (Torus × Ico (0 : ℝ) 1) := univ ×ˢ (Subtype.val ⁻¹' Ioo 0 δ₀)
  have hA : IsPreconnected (col k '' A) := by
    refine IsPreconnected.image (isPreconnected_univ.prod ?_) _ (hcol k).continuous.continuousOn
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2
      (show Ioo (0 : ℝ) δ₀ ⊆ Ico 0 1 from fun t ht => ⟨ht.1.le, ht.2.trans_le hδ₀.2⟩)]
    exact isPreconnected_Ioo
  let U : ι → Set N := fun i => f '' (E i '' {p | c i < p.2})
  have hU : col k '' A ⊆ ⋃ i, U i := by
    rintro _ ⟨q, ⟨-, h0, hq⟩, rfl⟩
    obtain ⟨x, hx⟩ := (mem_range_iff_collar_pos hcol hdisj hrange k q).2 (ne_of_gt h0)
    have hxK : x ∉ K := fun hxK => hδK k q (hq.trans_le (hle k)) ⟨x, hxK, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (notMem_compl_iff.1 hxK)
    exact mem_iUnion.2 ⟨i, x, hi, hx⟩
  have hne : (col k '' A).Nonempty :=
    ⟨_, mem_image_of_mem _ (show ((1, 1), ⟨δ₀ / 2, (half_pos hδ₀.1).le, by linarith [hδ₀.2]⟩) ∈ A
      from ⟨trivial, half_pos hδ₀.1, half_lt_self hδ₀.1⟩)⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hU hx)
  refine ⟨i, fun q h0 hq => ?_⟩
  by_contra hn
  have hUi : ∀ i, IsOpen (U i) := fun i =>
    hf.isOpenMap _ (hE.isOpen_end ((hE.eta_lt i).le.trans (hc i)))
  obtain ⟨y, -, hyi, hyo⟩ := hA (U i) (⋃ l ∈ {l | l ≠ i}, U l) (hUi i)
    (isOpen_biUnion fun l _ => hUi l) (fun y hy => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hU hy)
      by_cases hli : l = i
      · exact Or.inl (hli ▸ hl)
      · exact Or.inr (mem_biUnion hli hl))
    ⟨x, hx, hi⟩ ⟨col k q, mem_image_of_mem _ (show q ∈ A from ⟨trivial, h0, hq⟩), by
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hU (mem_image_of_mem _ (show q ∈ A from ⟨trivial, h0, hq⟩)))
      exact mem_biUnion (show l ≠ i from fun hli => hn (hli ▸ hl)) hl⟩
  obtain ⟨l, hli, hyl⟩ := mem_iUnion₂.1 hyo
  obtain ⟨u, hu, rfl⟩ := hyi
  obtain ⟨v, hv, hvu⟩ := hyl
  exact hli (hE.eq_of_mem_ends ((hE.eta_lt l).le.trans (hc l)) ((hE.eta_lt i).le.trans (hc i))
    (hf.injective hvu ▸ hv) hu)

omit [CompactSpace M] [Finite κ] [T2Space N] in
include hf hcol hdisj hrange hE in
/-- A deep enough end of a cusp lies in a collar up to a given depth. -/
theorem IsCuspEnds.exists_height_subset_collar {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ι → ℝ, (∀ i, h i ≤ R i) ∧ ∀ i, ∃ k, ∀ p : Torus × ℝ, R i ≤ p.2 →
      ∃ q : Torus × Ico (0 : ℝ) 1, 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < δ ∧ col k q = f (E i p) := by
  have := Fintype.ofFinite ι
  let V : κ → Set N := fun k => col k '' {q | (q.2 : ℝ) < δ}
  have hV : ∀ k, IsOpen (V k) := fun k => (hcol k).isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hVc : (⋃ k, V k)ᶜ ⊆ range f := by
    rw [hrange, compl_subset_compl]
    exact iUnion_subset fun k => subset_iUnion_of_subset k (range_subset_iff.2 fun z =>
      mem_image_of_mem _ (show ((0 : ℝ) < δ) from hδ))
  have hK : IsCompact (f ⁻¹' (⋃ k, V k)ᶜ) := hf.isEmbedding.isInducing.isCompact_preimage'
    (isOpen_iUnion hV).isClosed_compl.isCompact hVc
  let O : ℝ → Set (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) := fun R =>
    (⋃ i, E i '' {p | max R (h i) ≤ p.2})ᶜ
  have hO : ∀ R, IsOpen (O R) := fun R => (isClosed_iUnion_of_finite fun i =>
    hE.isClosed_image i _ ((hE.eta_lt i).trans_le (le_max_right _ _))).isOpen_compl
  have hOm : Monotone O := fun R R' hR => compl_subset_compl.2 (iUnion_mono fun i =>
    image_mono fun p hp => (max_le_max hR le_rfl).trans hp)
  have hOc : f ⁻¹' (⋃ k, V k)ᶜ ⊆ ⋃ R, O R := fun x _ => by
    by_cases hx : ∃ i p, h i ≤ p.2 ∧ E i p = x
    · obtain ⟨i, p, hp, rfl⟩ := hx
      refine mem_iUnion.2 ⟨p.2 + 1, fun hm => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      obtain ⟨rfl, hle⟩ := (hE.mem_image_iff ((hE.eta_lt i).trans_le hp) fun q hq =>
        (hE.eta_lt l).trans_le ((le_max_right _ _).trans hq)).1 hl
      have : p.2 + 1 ≤ p.2 := (le_max_left _ _).trans hle
      linarith
    · refine mem_iUnion.2 ⟨0, fun hm => ?_⟩
      obtain ⟨l, p, hp, hpx⟩ := mem_iUnion.1 hm
      exact hx ⟨l, p, (le_max_right _ _).trans hp, hpx⟩
  obtain ⟨R, hR⟩ := hK.elim_directed_cover O hO hOc hOm.directed_le
  refine ⟨fun i => max R (h i), fun i => le_max_right _ _, fun i => ?_⟩
  have hend : ∀ p : Torus × ℝ, max R (h i) ≤ p.2 → f (E i p) ∈ ⋃ k, V k := fun p hp =>
    by_contra fun hn => hR hn (mem_iUnion.2 ⟨i, mem_image_of_mem _ hp⟩)
  have hc : IsPreconnected ((fun p => f (E i p)) '' (univ ×ˢ Ici (max R (h i)))) :=
    (isPreconnected_univ.prod isPreconnected_Ici).image _
      (hf.continuous.comp_continuousOn ((hE.continuousOn_end i).mono fun p hp =>
        (hE.eta_lt i).trans_le ((le_max_right _ _).trans hp.2)))
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hend ((1, 1), max R (h i)) le_rfl)
  refine ⟨k, fun p hp => ?_⟩
  have hin : f (E i p) ∈ V k := by
    by_contra hn
    obtain ⟨y, -, hyk, hyo⟩ := hc (V k) (⋃ l ∈ {l | l ≠ k}, V l) (hV k)
      (isOpen_biUnion fun l _ => hV l) (by
        rintro _ ⟨p', hp', rfl⟩
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hend p' hp'.2)
        by_cases hlk : l = k
        · exact Or.inl (hlk ▸ hl)
        · exact Or.inr (mem_biUnion hlk hl))
      ⟨_, mem_image_of_mem _ ⟨trivial, self_mem_Ici⟩, hk⟩
      ⟨_, mem_image_of_mem _ ⟨trivial, hp⟩, by
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hend p hp)
        exact mem_biUnion (show l ≠ k from fun hlk => hn (hlk ▸ hl)) hl⟩
    obtain ⟨l, hlk, hyl⟩ := mem_iUnion₂.1 hyo
    exact Set.disjoint_left.1 (hdisj hlk) (image_subset_range _ _ hyl) (image_subset_range _ _ hyk)
  obtain ⟨q, hq, hqp⟩ := hin
  exact ⟨q, q.2.2.1.lt_of_ne' ((mem_range_iff_collar_pos hcol hdisj hrange k q).1
    (hqp ▸ mem_range_self _)), hq, hqp⟩

include hf hcol hdisj hrange hE hj in
/-- Each collared torus has its cusp: a deep end of the cusp lies in the collar, and thin collars
lie in any end of the cusp. -/
theorem IsCuspEnds.exists_equiv_collars :
    ∃ (σ : κ ≃ ι) (R : ι → ℝ), (∀ i, h i ≤ R i) ∧
      (∀ k (p : Torus × ℝ), R (σ k) ≤ p.2 → f (E (σ k) p) ∈ range (col k)) ∧
      ∀ c : ι → ℝ, (∀ i, h i ≤ c i) → ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ k (q : Torus × Ico (0 : ℝ) 1),
        0 < (q.2 : ℝ) → (q.2 : ℝ) < δ → col k q ∈ f '' (E (σ k) '' {p | c (σ k) < p.2}) := by
  obtain ⟨R, hR, hτ⟩ := hE.exists_height_subset_collar hf hcol hdisj hrange one_pos
  choose τ hτ using hτ
  have key : ∀ c : ι → ℝ, (∀ i, h i ≤ c i) → ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ k, ∃ i, τ i = k ∧
      ∀ q : Torus × Ico (0 : ℝ) 1, 0 < (q.2 : ℝ) → (q.2 : ℝ) < δ →
        col k q ∈ f '' (E i '' {p | c i < p.2}) := fun c hc => by
    obtain ⟨δ, hδ, hsub⟩ := hE.exists_depth_subset_end hf hcol hdisj hrange hj
      (c := fun i => max (c i) (R i)) fun i => (hc i).trans (le_max_left _ _)
    refine ⟨δ, hδ, fun k => ?_⟩
    obtain ⟨i, hi⟩ := hsub k
    refine ⟨i, ?_, fun q h0 hq => image_mono (image_mono (f := E i)
      (s := {p | max (c i) (R i) < p.2}) (t := {p | c i < p.2}) fun p hp =>
      (le_max_left (c i) (R i)).trans_lt hp) (hi q h0 hq)⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := hi ((1, 1), ⟨δ / 2, (half_pos hδ.1).le, by linarith [hδ.2]⟩)
      (half_pos hδ.1) (half_lt_self hδ.1)
    obtain ⟨q, -, -, hq⟩ := hτ i p ((le_max_right _ _).trans hp.le)
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) ⟨q, hq⟩ ⟨_, he.symm⟩
  -- the torus of a cusp determines it
  obtain ⟨δ, hδ, hsub⟩ := key h fun _ => le_rfl
  choose σ hσ hσsub using hsub
  have hinv : ∀ i, σ (τ i) = i := fun i => by
    obtain ⟨R', hR', hτ'⟩ := hE.exists_height_subset_collar hf hcol hdisj hrange hδ.1
    obtain ⟨k, hk⟩ := hτ' i
    let p : Torus × ℝ := ((1, 1), max (R i) (R' i) + 1)
    have hpR : R i ≤ p.2 := by linarith [le_max_left (R i) (R' i), show p.2 = _ from rfl]
    have hpR' : R' i ≤ p.2 := by linarith [le_max_right (R i) (R' i), show p.2 = _ from rfl]
    obtain ⟨q, h0, hqδ, hq⟩ := hk p hpR'
    obtain ⟨q', -, -, hq'⟩ := hτ i p hpR
    obtain rfl : k = τ i := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) ⟨q, hq⟩ ⟨q', hq'⟩
    obtain ⟨x, hx, hxe⟩ := hσsub (τ i) q h0 hqδ
    refine (hE.eq_of_mem_ends (hE.eta_lt i).le (hE.eta_lt _).le ?_ hx).symm
    rw [hf.injective (hxe.trans hq)]
    refine mem_image_of_mem _ (show h i < p.2 from ?_)
    linarith [hR i, le_max_left (R i) (R' i), show p.2 = _ from rfl]
  refine ⟨⟨σ, τ, hσ, hinv⟩, R, hR, fun k p hp => ?_, fun c hc => ?_⟩
  · obtain ⟨q, -, -, hq⟩ := hτ (σ k) p hp
    exact ⟨q, (congrArg (col · q) (hσ k)).symm.trans hq⟩
  · obtain ⟨δ', hδ', hsub'⟩ := key c hc
    refine ⟨δ', hδ', fun k => ?_⟩
    obtain ⟨i, hi, hisub⟩ := hsub' k
    obtain rfl : σ k = i := by rw [← hi, hinv]
    exact hisub

omit [Finite ι] [Finite κ] [CompactSpace M] [T2Space N] [CompactSpace N] in
include hf hcol hdisj hrange hE in
/-- An end above the truncation and the torus of its cusp make up a closed set. -/
theorem IsCuspEnds.isClosed_end_union_torus {σ : κ ≃ ι} {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ k (q : Torus × Ico (0 : ℝ) 1), 0 < (q.2 : ℝ) → (q.2 : ℝ) < δ →
      col k q ∈ f '' (E (σ k) '' {p | h (σ k) < p.2})) (k : κ) :
    IsClosed (f '' (E (σ k) '' {p | h (σ k) ≤ p.2}) ∪
      range fun z => col k (z, ⟨0, left_mem_Ico.2 one_pos⟩)) := by
  refine closure_subset_iff_isClosed.1 fun x hx => ?_
  by_cases hxf : x ∈ range f
  · obtain ⟨y, rfl⟩ := hxf
    have hy : y ∈ f ⁻¹' closure (f '' (E (σ k) '' {p | h (σ k) ≤ p.2}) ∪
      range fun z => col k (z, ⟨0, left_mem_Ico.2 one_pos⟩)) := hx
    rw [hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous, preimage_union,
      hf.injective.preimage_image, preimage_eq_empty (Set.disjoint_left.2 ?_), union_empty,
      (hE.isClosed_image _ _ (hE.eta_lt _)).closure_eq] at hy
    · exact Or.inl ⟨y, hy, rfl⟩
    · rintro _ ⟨z, rfl⟩ hm
      exact (mem_range_iff_collar_pos hcol hdisj hrange k _).1 hm rfl
  · rw [hrange, notMem_compl_iff, mem_iUnion] at hxf
    obtain ⟨k', z, rfl⟩ := hxf
    refine Or.inr ?_
    suffices k' = k by subst this; exact ⟨z, rfl⟩
    by_contra hne
    obtain ⟨_, ⟨q, hq, rfl⟩, hqS⟩ := mem_closure_iff.1 hx (col k' '' {q | (q.2 : ℝ) < δ})
      ((hcol k').isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd)
        continuous_const)) (mem_image_of_mem _ (show (0 : ℝ) < δ from hδ))
    rcases hqS with ⟨_, ⟨p, hp, rfl⟩, hpq⟩ | ⟨z', hz'⟩
    · have h0 := (mem_range_iff_collar_pos hcol hdisj hrange k' q).1 (hpq ▸ mem_range_self _)
      obtain ⟨y, hy, hyq⟩ := hsub k' q (q.2.2.1.lt_of_ne' h0) hq
      rw [hf.injective (hyq.trans hpq.symm)] at hy
      exact hne (σ.injective ((hE.mem_image_iff ((hE.eta_lt _).trans_le hp) fun r hr =>
        (hE.eta_lt _).trans hr).1 hy).1.symm)
    · exact Set.disjoint_left.1 (hdisj hne) ⟨q, rfl⟩ ⟨_, hz'⟩

omit [Finite κ] [T2Space N] [CompactSpace N] in
include hcol in
/-- A torus is in the closure of any set that contains its thin collar. -/
theorem subset_closure_of_collar_mem {k : κ} {δ : ℝ} (hδ : 0 < δ) {A : Set N}
    (hsub : ∀ q : Torus × Ico (0 : ℝ) 1, 0 < (q.2 : ℝ) → (q.2 : ℝ) < δ → col k q ∈ A) (z : Torus) :
    col k (z, ⟨0, left_mem_Ico.2 one_pos⟩) ∈ closure A := by
  let t : ℕ → Ico (0 : ℝ) 1 := fun n => ⟨min δ 1 / (n + 2), by positivity, by
    rw [div_lt_one (by positivity)]
    linarith [min_le_right δ 1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have ht : Filter.Tendsto t Filter.atTop (𝓝 ⟨0, left_mem_Ico.2 one_pos⟩) := by
    rw [tendsto_subtype_rng]
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  refine mem_closure_of_tendsto (((hcol k).continuous.comp
    (Continuous.prodMk continuous_const continuous_id)).continuousAt.tendsto.comp ht)
    (Filter.Eventually.of_forall fun n => hsub _ (by show 0 < min δ 1 / _; positivity) ?_)
  show min δ 1 / _ < δ
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [min_le_left δ 1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end Collared

end Canon

end
