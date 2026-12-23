/-
The Whitney embedding theorem for σ-compact manifolds.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.ProperFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# The Whitney embedding theorem

Every σ-compact Hausdorff smooth manifold, with or without boundary, has a closed smooth embedding
in a Euclidean space.

A compact part of an `m`-dimensional manifold is embedded in some `ℝ^N` by bump functions and
charts.  If `N > 2m + 1`, some line of `ℝ^N` is parallel to no chord and to no tangent vector, and
the projection along it gives an embedding in `ℝ^(N - 1)`; so `2m + 1` dimensions suffice for every
compact part.  With a proper function `f` the parts over the intervals `[k, k + 1]` are then put
together, those with even and those with odd `k` in coordinates of their own.

## Main results

* `Checks.WhitneyEmbedding.exists_injOn_of_isCompact`: compact parts embed in `ℝ^(2m + 1)`.
* `Checks.WhitneyEmbedding.exists_embedding_euclidean_of_sigmaCompact`: the embedding.
-/

open Set Function Module Filter Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.WhitneyEmbedding

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] in
/-- A map with an immersive linear image is immersive. -/
theorem injective_mfderiv_of_comp (L : V →L[ℝ] W) {g : M → V} {h : M → W} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, V) g x) (hL : L ∘ g =ᶠ[𝓝 x] h)
    (hh : Injective (mfderiv I 𝓘(ℝ, W) h x)) : Injective (mfderiv I 𝓘(ℝ, V) g x) := by
  have hc : mfderiv I 𝓘(ℝ, W) h x = L.comp (mfderiv I 𝓘(ℝ, V) g x) := by
    rw [← hL.mfderiv_eq, mfderiv_comp x L.differentiableAt.mdifferentiableAt hg, mfderiv_eq_fderiv,
      L.fderiv]
    rfl
  rw [hc] at hh
  exact Injective.of_comp hh

variable [IsManifold I ∞ M] [T2Space M]

/-- Some finite-dimensional space has a smooth map from the manifold that is injective and
immersive on a given compact set. -/
theorem exists_injOn_of_isCompact_aux {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (g : M → EuclideanSpace ℝ (Fin N)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g ∧ InjOn g K ∧
        ∀ x ∈ K, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) g x) := by
  let b : ∀ x : M, SmoothBumpFunction I x := fun x => Classical.arbitrary _
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {y | b x =ᶠ[𝓝 y] 1})
    fun x _ => (b x).eventuallyEq_one.eventuallyEq_nhds
  let g : M → t → E × ℝ := fun y i => (b i y • extChartAt I (i : M) y, b i y)
  have hg : ContMDiff I 𝓘(ℝ, t → E × ℝ) ∞ g := contMDiff_pi_space.2 fun i =>
    ((b i).contMDiff_smul contMDiffOn_extChartAt).prodMk_space (b i).contMDiff
  have hsource : ∀ (i : t) y, b i y = 1 → y ∈ (extChartAt I (i : M)).source := fun i y h => by
    rw [extChartAt_source]
    exact (b i).support_subset_source (by rw [mem_support, h]; exact one_ne_zero)
  let A : (t → E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (t → E × ℝ))) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  refine ⟨_, A ∘ g, A.contDiff.contMDiff.comp hg, fun x hx y _ h => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    have h1 : b i x = 1 := hxi.self_of_nhds
    obtain ⟨h2, h3⟩ := Prod.mk.inj (congrFun (A.injective h) ⟨i, hi⟩)
    have h4 : b i y = 1 := h3.symm.trans h1
    rw [h1, h4, one_smul, one_smul] at h2
    exact (extChartAt I i).injOn (hsource ⟨i, hi⟩ x h1) (hsource ⟨i, hi⟩ y h4) h2
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    refine injective_mfderiv_of_comp (h := extChartAt I i)
      ((ContinuousLinearMap.fst ℝ E ℝ).comp ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : t => E × ℝ) ⟨i, hi⟩).comp (A.symm : _ →L[ℝ] (t → E × ℝ))))
      ((A.contDiff.contMDiff.comp hg).mdifferentiable (by simp) x) ?_
      (isInvertible_mfderiv_extChartAt (hsource ⟨i, hi⟩ x hxi.self_of_nhds)).injective
    filter_upwards [hxi] with y hy
    simp [g, hy]

variable [SigmaCompactSpace M]

/-- The complement of a σ-compact set is a countable intersection of open sets. -/
theorem isGδ_compl_of_isSigmaCompact {X : Type*} [TopologicalSpace X] [T2Space X] {s : Set X}
    (hs : IsSigmaCompact s) : IsGδ sᶜ := by
  obtain ⟨K, hK, rfl⟩ := hs
  rw [compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n => (hK n).isClosed.isOpen_compl

omit [T2Space M] in
/-- Some line is parallel to no chord and to no tangent vector of the image of a smooth map into a
space of dimension greater than `2m + 1`. -/
theorem exists_notMem_chords [FiniteDimensional ℝ V] {g : M → V} (hg : ContMDiff I 𝓘(ℝ, V) ∞ g)
    (hdim : 2 * finrank ℝ E + 1 < finrank ℝ V) :
    ∃ v : V, (∀ (t : ℝ) (x y : M), t • (g x - g y) ≠ v) ∧
      ∀ (x : M) (w : TangentSpace I x), mfderiv I 𝓘(ℝ, V) g x w ≠ v := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace (ModelProd H E) := inferInstanceAs (LocallyCompactSpace (H × E))
  have : SecondCountableTopology (ModelProd H E) :=
    inferInstanceAs (SecondCountableTopology (H × E))
  have : LocallyCompactSpace (TangentBundle I M) :=
    ChartedSpace.locallyCompactSpace (ModelProd H E) _
  have : SecondCountableTopology (TangentBundle I M) := by
    obtain ⟨s, hsc, hs⟩ := countable_cover_nhds_of_sigmaCompact fun x : M =>
      chart_source_mem_nhds H x
    refine ChartedSpace.secondCountable_of_countable_cover (ModelProd H E)
      (s := (fun x : M => (⟨x, 0⟩ : TangentBundle I M)) '' s) ?_ (hsc.image _)
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 (hs.ge (mem_univ p.1))
    exact mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hx, (TangentBundle.mem_chart_source_iff _ _).2 hp⟩
  let f₁ : ℝ × M × M → V := fun q => q.1 • (g q.2.1 - g q.2.2)
  have hf₁ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, V) ∞ f₁ :=
    contMDiff_fst.smul ((hg.comp (contMDiff_fst.comp contMDiff_snd)).sub
      (hg.comp (contMDiff_snd.comp contMDiff_snd)))
  let f₂ : TangentBundle I M → V := fun p => (tangentMap I 𝓘(ℝ, V) g p).2
  have hf₂ : ContMDiff I.tangent 𝓘(ℝ, V) 1 f₂ :=
    (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V)).comp
      (hg.contMDiff_tangentMap (WithTop.coe_le_coe.2 le_top))
  have h₁ : Dense (range f₁)ᶜ := by
    rw [← image_univ]
    refine dense_compl_image_of_contMDiffOn isOpen_univ (hf₁.of_le (by norm_num)).contMDiffOn ?_
    simp only [finrank_prod, finrank_self]
    omega
  have h₂ : Dense (range f₂)ᶜ := by
    rw [← image_univ]
    refine dense_compl_image_of_contMDiffOn isOpen_univ hf₂.contMDiffOn ?_
    simp only [finrank_prod]
    omega
  obtain ⟨v, hv₁, hv₂⟩ := (Dense.inter_of_Gδ
    (isGδ_compl_of_isSigmaCompact (isSigmaCompact_range hf₁.continuous))
    (isGδ_compl_of_isSigmaCompact (isSigmaCompact_range hf₂.continuous)) h₁ h₂).nonempty
  exact ⟨v, fun t x y h => hv₁ ⟨(t, x, y), h⟩, fun x w h => hv₂ ⟨⟨x, w⟩, h⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A linear map that kills no chord and no tangent vector keeps a map injective and immersive. -/
theorem injOn_comp_and_injective_mfderiv (L : V →L[ℝ] W) {g : M → V} (hg : ContMDiff I 𝓘(ℝ, V) ∞ g)
    {K : Set M} (hinj : InjOn g K) (himm : ∀ x ∈ K, Injective (mfderiv I 𝓘(ℝ, V) g x))
    (h₁ : ∀ x y, L (g x - g y) = 0 → g x - g y = 0)
    (h₂ : ∀ (x : M) (w : TangentSpace I x), L (mfderiv I 𝓘(ℝ, V) g x w) = 0 →
      mfderiv I 𝓘(ℝ, V) g x w = 0) :
    InjOn (L ∘ g) K ∧ ∀ x ∈ K, Injective (mfderiv I 𝓘(ℝ, W) (L ∘ g) x) := by
  refine ⟨fun x hx y hy h => hinj hx hy (sub_eq_zero.1 (h₁ x y ?_)), fun x hx => ?_⟩
  · rw [map_sub]
    exact sub_eq_zero.2 h
  · have hc : mfderiv I 𝓘(ℝ, W) (L ∘ g) x = L.comp (mfderiv I 𝓘(ℝ, V) g x) := by
      rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (hg.mdifferentiable (by simp) x),
        mfderiv_eq_fderiv, L.fderiv]
      rfl
    rw [hc]
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    exact (injective_iff_map_eq_zero _).1 (himm x hx) w (h₂ x w hw)

/-- Every compact part of an `m`-dimensional manifold has a smooth map from the manifold to
`ℝ^(2m + 1)` that is injective and immersive on it. -/
theorem exists_injOn_of_isCompact {K : Set M} (hK : IsCompact K) :
    ∃ g : M → EuclideanSpace ℝ (Fin (2 * finrank ℝ E + 1)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * finrank ℝ E + 1))) ∞ g ∧ InjOn g K ∧
        ∀ x ∈ K, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * finrank ℝ E + 1))) g x) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, contMDiff_const, fun x => hM.elim x, fun x => hM.elim x⟩
  classical
  have hP := exists_injOn_of_isCompact_aux (I := I) hK
  obtain ⟨g, hg, hinj, himm⟩ := Nat.find_spec hP
  have hN : Nat.find hP ≤ 2 * finrank ℝ E + 1 := by
    by_contra! h
    obtain ⟨v, hv₁, hv₂⟩ := exists_notMem_chords hg (by rwa [finrank_euclideanSpace_fin])
    have hv : v ≠ 0 := fun h0 => hv₁ 0 x₀ x₀ (by rw [zero_smul, h0])
    have hq := (ℝ ∙ v).finrank_quotient_add_finrank
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at hq
    let A : (_ ⧸ ℝ ∙ v) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Nat.find hP - 1)) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin]; omega)
    let L := (A.toLinearMap ∘ₗ (ℝ ∙ v).mkQ).toContinuousLinearMap
    have hL : ∀ u, L u = 0 → u = 0 ∨ ∃ c : ℝ, c • u = v := fun u hu => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
        ((Submodule.Quotient.mk_eq_zero _).1 (A.map_eq_zero_iff.1 hu))
      rcases eq_or_ne c 0 with rfl | hc
      · exact Or.inl (zero_smul _ _)
      · exact Or.inr ⟨c⁻¹, inv_smul_smul₀ hc v⟩
    refine Nat.find_min hP (m := Nat.find hP - 1) (by omega) ⟨L ∘ g, L.contDiff.contMDiff.comp hg,
      injOn_comp_and_injective_mfderiv L hg hinj himm (fun x y hxy => ?_) fun x w hw => ?_⟩
    · exact (hL _ hxy).resolve_right fun ⟨c, hc⟩ => hv₁ c x y hc
    · exact (hL _ hw).resolve_right fun ⟨c, hc⟩ => hv₂ x (c • w) (by rw [map_smul]; exact hc)
  obtain ⟨L, hL⟩ := (finrank_le_iff_exists_linearMap (R := ℝ)
    (M := EuclideanSpace ℝ (Fin (Nat.find hP)))
    (M' := EuclideanSpace ℝ (Fin (2 * finrank ℝ E + 1)))).1 (by simpa using hN)
  have h0 := (injective_iff_map_eq_zero L).1 hL
  exact ⟨L ∘ g, L.toContinuousLinearMap.contDiff.contMDiff.comp hg,
    injOn_comp_and_injective_mfderiv L.toContinuousLinearMap hg hinj himm
      (fun x y hxy => h0 _ hxy) fun x w hw => h0 _ hw⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- Given smooth maps `g k` for all integers `k`, there is a smooth map that equals `g k` near the
part where a given function `f` lies in `[k, k + 1]`, for all `k` of a given parity. -/
theorem exists_contMDiff_eq_of_mem_Ioo {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {g : ℤ → M → V}
    (hg : ∀ k, ContMDiff I 𝓘(ℝ, V) ∞ (g k)) (c : ℤ) :
    ∃ G : M → V, ContMDiff I 𝓘(ℝ, V) ∞ G ∧
      ∀ k : ℤ, k % 2 = c → ∀ x, f x ∈ Ioo (k - 1 / 4 : ℝ) (k + 5 / 4) → G x = g k x := by
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  let h : ℤ → M → V := fun k x => φ (f x - (2 * k + c)) • g (2 * k + c) x
  have hφ : ∀ {t : ℝ}, φ t ≠ 0 → t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := fun {t} ht => by
    have h1 : t ∈ support φ := ht
    rw [φ.support_eq, Real.ball_eq_Ioo] at h1
    norm_num [φ] at h1 ⊢
    exact h1
  have hfin : LocallyFinite fun k => support (h k) := fun x => by
    refine ⟨_, hf.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (sub_one_lt (f x)) (lt_add_one (f x))), (finite_Icc (⌊(f x - c - 3) / 2⌋) ⌈(f x - c + 3) / 2⌉
      ).subset ?_⟩
    rintro k ⟨y, hy, hy₁, hy₂⟩
    obtain ⟨h1, h2⟩ := hφ (left_ne_zero_of_smul hy)
    exact ⟨Int.cast_le.1 ((Int.floor_le _).trans (by linarith : _ ≤ (k : ℝ))),
      Int.cast_le.1 ((by linarith : (k : ℝ) ≤ _).trans (Int.le_ceil _))⟩
  refine ⟨fun x => ∑ᶠ k, h k x, contMDiff_finsum (fun k => ?_) hfin, fun k hk x hx => ?_⟩
  · exact (φ.contDiff.contMDiff.comp (hf.sub contMDiff_const)).smul (hg _)
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + c := ⟨k / 2, by omega⟩
    push_cast at hx
    have h1 : φ (f x - (2 * j + c)) = 1 := φ.one_of_mem_closedBall (by
      rw [Real.closedBall_eq_Icc]
      norm_num [φ]
      constructor <;> linarith [hx.1, hx.2])
    refine (finsum_eq_single _ j fun i hi => ?_).trans (by simp only [h, h1, one_smul])
    by_contra h0
    obtain ⟨h2, h3⟩ := hφ (left_ne_zero_of_smul h0)
    have h4 : (i : ℝ) < j + 1 := by linarith [hx.2]
    have h5 : (j : ℝ) < i + 1 := by linarith [hx.1]
    norm_cast at h4 h5
    omega

variable (I M) in
/-- **The Whitney embedding theorem**: a σ-compact Hausdorff smooth manifold has a closed smooth
embedding in a Euclidean space. -/
theorem exists_embedding_euclidean_of_sigmaCompact :
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧ IsClosedEmbedding e ∧
        ∀ x, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x) := by
  obtain ⟨f, hf, hc⟩ := exists_contMDiff_isCompact_preimage_Iic I M
  choose g hg hinj himm using fun k : ℤ => exists_injOn_of_isCompact (I := I)
    ((hc (k + 1)).of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Iic_self : Icc (k : ℝ) (k + 1) ⊆ _)))
  choose G hG hGg using fun c : Fin 2 => exists_contMDiff_eq_of_mem_Ioo hf hg (c : ℕ)
  let F : M → ℝ × (Fin 2 → EuclideanSpace ℝ (Fin (2 * finrank ℝ E + 1))) :=
    fun x => (f x, fun c => G c x)
  have hF : ContMDiff I 𝓘(ℝ, ℝ × (Fin 2 → EuclideanSpace ℝ (Fin (2 * finrank ℝ E + 1)))) ∞ F :=
    hf.prodMk_space (contMDiff_pi_space.2 hG)
  have hpart : ∀ x, ∃ (k : ℤ) (c : Fin 2), f x ∈ Ico (k : ℝ) (k + 1) ∧
      ∀ y, f y ∈ Ioo (k - 1 / 4 : ℝ) (k + 5 / 4) → G c y = g k y := fun x => by
    exact ⟨⌊f x⌋, ⟨(⌊f x⌋ % 2).toNat, by omega⟩, ⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
      hGg _ _ (Int.toNat_of_nonneg (by omega)).symm⟩
  have hFinj : Injective F := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨k, c, hk, hG⟩ := hpart x
    have hy : f y ∈ Ico (k : ℝ) (k + 1) := h1 ▸ hk
    refine hinj k (Ico_subset_Icc_self hk) (Ico_subset_Icc_self hy) ?_
    rw [← hG x ⟨by linarith [hk.1], by linarith [hk.2]⟩,
      ← hG y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
    exact congrFun h2 c
  have hFimm : ∀ x, Injective (mfderiv I 𝓘(ℝ, ℝ × (Fin 2 → EuclideanSpace ℝ
      (Fin (2 * finrank ℝ E + 1)))) F x) := fun x => by
    obtain ⟨k, c, hk, hG⟩ := hpart x
    refine injective_mfderiv_of_comp ((ContinuousLinearMap.proj c).comp
      (ContinuousLinearMap.snd ℝ ℝ _)) (hF.mdifferentiable (by simp) x) ?_
      (himm k x (Ico_subset_Icc_self hk))
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith [hk.1] : (k - 1 / 4 : ℝ) < f x)
        (by linarith [hk.2] : f x < k + 5 / 4))] with y hy
    exact hG y hy
  have hFproper : IsProperMap F := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hF.continuous, fun C hC => ?_⟩
    obtain ⟨b, hb⟩ := (hC.image continuous_fst).bddAbove
    exact (hc b).of_isClosed_subset (hC.isClosed.preimage hF.continuous)
      fun x hx => hb ⟨F x, hx, rfl⟩
  let A : (ℝ × (Fin 2 → EuclideanSpace ℝ (Fin (2 * finrank ℝ E + 1)))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ (ℝ × (Fin 2 → EuclideanSpace ℝ
        (Fin (2 * finrank ℝ E + 1)))))) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  refine ⟨_, A ∘ F, A.contDiff.contMDiff.comp hF, A.toHomeomorph.isClosedEmbedding.comp
    (.of_continuous_injective_isClosedMap hF.continuous hFinj hFproper.isClosedMap), fun x => ?_⟩
  refine injective_mfderiv_of_comp (A.symm : _ →L[ℝ] _)
    ((A.contDiff.contMDiff.comp hF).mdifferentiable (by simp) x) (.of_forall fun y => ?_) (hFimm x)
  exact A.symm_apply_apply _

end Checks.WhitneyEmbedding
