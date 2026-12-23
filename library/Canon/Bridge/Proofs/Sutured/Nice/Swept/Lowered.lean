/-
A surface in normal position lowered over a compact set off one kind of edge.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.MoveSurface
import Canon.Bridge.Proofs.Sutured.Nice.Swept.PushDown
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.BoundaryMotion

/-!
# Lowering a surface over a compact set

Near an edge the interior of the region is connected, so near an edge whose trajectories begin at
the surface the crossings are below the level.  Hence over a compact set that misses the other
edges those above form a compact set, and the surface is moved along the field, with the boundary
fixed, so that all crossings over the compact set are below the level.  The same holds with the
field reversed.

## Main results

* `Sutured.Nice.exists_nhds_isPreconnected_inter_interior`: the region near an edge.
* `Sutured.Nice.CrossedOnce.exists_lowered`: the move.
* `Sutured.Nice.exists_lowered_of_isAdaptedTo`, `Sutured.Nice.exists_raised_of_isAdaptedTo`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A point of the plane at which a function is regular has a small neighbourhood in which the
positive set of the function is connected. -/
theorem exists_nhds_isPreconnected_pos {φ : ℂ → ℝ} {z : ℂ} {L : ℂ →L[ℝ] ℝ}
    (hφ : HasStrictFDerivAt φ L z) (hL : L ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    ∃ V ∈ 𝓝 z, V ⊆ U ∧ IsPreconnected (V ∩ {x | 0 < φ x}) := by
  set a := L 1
  set b := L Complex.I
  set k : ℂ →L[ℝ] ℝ := b • Complex.reCLM - a • Complex.imCLM
  set Φ' : ℂ →L[ℝ] ℝ × ℝ := L.prod k
  have hab : ∀ x : ℂ, L x = x.re * a + x.im * b := fun x => by
    have : x = x.re • (1 : ℂ) + x.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    rfl
  have hne : a * a + b * b ≠ 0 := fun h => hL (ContinuousLinearMap.ext fun x => by
    have ha : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have hb : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    simp [hab x, ha, hb])
  have hinj : Injective Φ' := by
    refine (injective_iff_map_eq_zero Φ').2 fun x hx => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hx
    have h1' : L x = 0 := h1
    rw [hab] at h1'
    have h2' : b * x.re - a * x.im = 0 := by simpa [k] using h2
    have hre : x.re * (a * a + b * b) = 0 := by linear_combination a * h1' + b * h2'
    have him : x.im * (a * a + b * b) = 0 := by linear_combination b * h1' - a * h2'
    exact Complex.ext ((mul_eq_zero.1 hre).resolve_right hne) ((mul_eq_zero.1 him).resolve_right hne)
  let e : ℂ ≃L[ℝ] ℝ × ℝ := (LinearMap.linearEquivOfInjective (Φ' : ℂ →ₗ[ℝ] ℝ × ℝ) hinj
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hΦ : HasStrictFDerivAt (fun x => (φ x, k x)) (e : ℂ →L[ℝ] ℝ × ℝ) z :=
    hφ.prodMk (k.hasStrictFDerivAt)
  set T := hΦ.toOpenPartialHomeomorph (fun x => (φ x, k x))
  have hzT : z ∈ T.source := hΦ.mem_toOpenPartialHomeomorph_source
  have hT : ∀ x, T x = (φ x, k x) := fun x => by
    rw [show T x = _ from congrFun (hΦ.toOpenPartialHomeomorph_coe) x]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1
    (inter_mem (T.open_target.mem_nhds (T.map_source hzT))
      ((T.continuousAt_symm (T.map_source hzT)).preimage_mem_nhds
        (show U ∈ 𝓝 (T.symm (T z)) by rw [T.left_inv hzT]; exact hU)))
  refine ⟨T.source ∩ T ⁻¹' Metric.ball (T z) r, inter_mem (T.open_source.mem_nhds hzT)
    ((T.continuousAt hzT).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), fun x hx => ?_, ?_⟩
  · have := (hball hx.2).2
    rwa [mem_preimage, T.left_inv hx.1] at this
  · have heq : T.source ∩ T ⁻¹' Metric.ball (T z) r ∩ {x | 0 < φ x} =
        T.symm '' (Metric.ball (T z) r ∩ {y | 0 < y.1}) := by
      ext x
      constructor
      · rintro ⟨⟨hx, hxb⟩, hpos⟩
        exact ⟨T x, ⟨hxb, by rw [mem_ofPred_eq, hT]; exact hpos⟩, T.left_inv hx⟩
      · rintro ⟨y, ⟨hyb, hy⟩, rfl⟩
        have hyt : y ∈ T.target := (hball hyb).1
        refine ⟨⟨T.map_target hyt, by rw [mem_preimage, T.right_inv hyt]; exact hyb⟩, ?_⟩
        have h1 := hT (T.symm y)
        rw [T.right_inv hyt] at h1
        rw [h1] at hy
        exact hy
    rw [heq]
    refine (((convex_ball _ r).inter ((convex_Ioi (0 : ℝ)).linear_preimage
      (LinearMap.fst ℝ ℝ ℝ))).isPreconnected).image _ (T.continuousOn_symm.mono fun y hy => ?_)
    exact (hball hy.1).1

/-- A decomposing surface is closed in the manifold. -/
theorem isClosed_carrier (S : DecomposingSurface γ) : IsClosed S.carrier := by
  have h : S.carrier = range fun x => S.tube (x, 0) := by
    ext y
    exact ⟨fun ⟨⟨x, t⟩, ht, he⟩ => ⟨x, by obtain rfl : t = 0 := ht; exact he⟩,
      fun ⟨x, he⟩ => ⟨(x, 0), rfl, he⟩⟩
  rw [h]
  exact (isCompact_range
    (S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const))).isClosed

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}

/-- Near a point of an edge the interior of the region is connected. -/
theorem exists_nhds_isPreconnected_inter_interior (ha : D.IsAdaptedTo C S) {E : Set D.Surface}
    (hE : E = C.edgeA ∨ E = C.edgeB) {p : D.Surface} (hp : p ∈ E) {U : Set D.Surface}
    (hU : U ∈ 𝓝 p) : ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (V ∩ interior C.region) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨O, φ, v, hO, hpO, hφ, hiff, hhv, -, hφv⟩ :=
    ha.edge_smooth E hE (D.inclusion p) (subset_closure (mem_image_of_mem _ hp))
  have hEf : E ⊆ frontier C.region := by
    rcases hE with rfl | rfl <;> rw [ha.frontier_eq]
    exacts [subset_union_left, subset_union_right]
  set ψ := φ ∘ D.inclusion
  set z := chartAt ℂ p p
  have hφd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (D.inclusion p) :=
    (hφ.contMDiffAt (hO.mem_nhds hpO)).mdifferentiableAt (by simp)
  have hψ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ p :=
    (hφ.contMDiffAt (hO.mem_nhds hpO)).comp p (D.contMDiff p)
  have hrange : ∃ u : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion p u = v := by
    set A : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion p : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap
    set B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.inclusion p) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
    have hle : LinearMap.range A ≤ LinearMap.ker B := by
      rintro _ ⟨u, rfl⟩
      have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓡∂ 3) (I'' := 𝓘(ℝ, ℝ)) p
        ((D.isGradientLike.2.1 (D.inclusion p)).mdifferentiableAt (by simp))
        ((D.contMDiff p).mdifferentiableAt (by simp))
      rw [show D.height ∘ D.inclusion = fun _ => (0 : ℝ) from
        funext fun x => (D.range_inclusion.subset (mem_range_self x)).2, mfderiv_const] at h1
      exact (DFunLike.congr_fun h1 u).symm
    have hB : LinearMap.range B = ⊤ := by
      refine LinearMap.range_eq_top.2 (LinearMap.surjective fun h0 => ?_)
      exact ((isHeightField_diagram D).mfderiv_pos_of_level
        ((isLevel_diagram D).height_eq p)).ne' (DFunLike.congr_fun h0 (D.field (D.inclusion p)))
    have h1 := LinearMap.finrank_range_add_finrank_ker B
    rw [hB, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h1
    have h2 := LinearMap.finrank_range_of_inj (f := A) (D.injective_mfderiv p)
    rw [Complex.finrank_real_complex] at h2
    have hvk : v ∈ LinearMap.ker B := hhv
    rw [← Submodule.eq_of_le_of_finrank_eq hle (by omega)] at hvk
    exact hvk
  obtain ⟨u, hu⟩ := hrange
  have hψd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ p u ≠ 0 := by
    rw [mfderiv_comp p hφd ((D.contMDiff p).mdifferentiableAt (by simp))]
    show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (D.inclusion p)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion p u) ≠ 0
    rw [hu]
    exact hφv.ne'
  set ψ' : ℂ → ℝ := fun x => ψ ((chartAt ℂ p).symm x)
  have hψ's : ContDiffAt ℝ ∞ ψ' z := by
    have h1 := (contMDiffAt_iff.1 hψ).2
    simpa [ψ', z, Function.comp_def, chartAt_self_eq, contDiffWithinAt_univ] using h1
  have hstrict := hψ's.hasStrictFDerivAt (by simp)
  have hL : fderiv ℝ ψ' z ≠ 0 := fun h0 => hψd <| by
    rw [(hψ.mdifferentiableAt (by simp)).mfderiv]
    show fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) p ψ) (range 𝓘(ℝ, ℂ))
      (extChartAt 𝓘(ℝ, ℂ) p p) u = 0
    simp only [mfld_simps, chartAt_self_eq, fderivWithin_univ]
    rw [show ((ψ : D.Surface → ℝ) ∘ (chartAt ℂ p).symm) = ψ' from rfl, h0]
    rfl
  obtain ⟨W, hW, hWsub, hWc⟩ := exists_nhds_isPreconnected_pos hstrict hL
    (U := (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' (U ∩ D.inclusion ⁻¹' O))
    (inter_mem ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
      (((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)).preimage_mem_nhds (by
        rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
        exact inter_mem hU ((hO.preimage D.isEmbedding.continuous).mem_nhds hpO))))
  have hmem : ∀ x, D.inclusion x ∈ O → (x ∈ interior C.region ↔ 0 < φ (D.inclusion x)) := by
    intro x hx
    refine ⟨fun hxi => lt_of_le_of_ne ((hiff x hx).2.1 (interior_subset hxi)) fun h0 =>
      (hEf ((hiff x hx).1.2 h0.symm)).2 hxi, fun hpos => mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [(hO.preimage D.isEmbedding.continuous).mem_nhds hx,
      (((hφ.continuousOn.continuousAt (hO.mem_nhds hx)).comp
        (D.isEmbedding.continuous.continuousAt (x := x))).eventually (eventually_gt_nhds hpos))]
      with y hy hy'
    exact (hiff y hy).2.2 hy'.le
  refine ⟨(chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' W, inter_mem (chart_source_mem_nhds ℂ p)
    (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds hW), fun x hx => ?_, ?_⟩
  · have := (hWsub hx.2).2.1
    rwa [(chartAt ℂ p).left_inv hx.1] at this
  · have heq : (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' W ∩ interior C.region =
        (chartAt ℂ p).symm '' (W ∩ {x | 0 < ψ' x}) := by
      ext x
      constructor
      · rintro ⟨⟨hx, hxW⟩, hxi⟩
        have hxO : D.inclusion x ∈ O := by
          have := (hWsub hxW).2.2
          rwa [(chartAt ℂ p).left_inv hx] at this
        refine ⟨chartAt ℂ p x, ⟨hxW, ?_⟩, (chartAt ℂ p).left_inv hx⟩
        show 0 < φ (D.inclusion ((chartAt ℂ p).symm (chartAt ℂ p x)))
        rw [(chartAt ℂ p).left_inv hx]
        exact (hmem x hxO).1 hxi
      · rintro ⟨y, ⟨hyW, hy⟩, rfl⟩
        exact ⟨⟨(chartAt ℂ p).map_target (hWsub hyW).1, by
          rw [mem_preimage, (chartAt ℂ p).right_inv (hWsub hyW).1]; exact hyW⟩,
          (hmem _ (hWsub hyW).2.2).2 hy⟩
    rw [heq]
    exact hWc.image _ ((chartAt ℂ p).continuousOn_symm.mono fun y hy => (hWsub hy.1).1)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {ι : X → M} {P : Set X}

/-- **A surface crossed once is lowered below the level over a compact set**, when the crossings
near the other points of the set are below the level already. -/
theorem CrossedOnce.exists_lowered (H : CrossedOnce w f ι S P) {K₀ : Set X} (hK₀ : IsCompact K₀)
    (hout : ∀ p ∈ K₀, p ∉ P → ∀ᶠ p' in 𝓝 p, p' ∈ P → ∀ t q, (t, q) ∈ path w ι p' →
      q ∈ S.carrier ∩ (𝓡∂ 3).interior M → t < 0) :
    ∃ G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => G a.1 a.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => (G a.1).symm a.2) ∧
      (∀ z, G 0 z = z) ∧ (∀ u, MovesAlong w (G u)) ∧
      ∀ p ∈ P ∩ K₀, ∀ t q, (t, q) ∈ path w ι p → (G 1).symm q ∈ S.carrier →
        q ∈ (𝓡∂ 3).interior M → t < 0 := by
  classical
  have hι := H.level
  have h := H.field
  set A := {p | p ∈ K₀ ∧ p ∈ P ∧ ∃ t q, (t, q) ∈ path w ι p ∧
    q ∈ S.carrier ∩ (𝓡∂ 3).interior M ∧ 0 ≤ t}
  have hAc : IsCompact A := by
    have hopen : IsOpen {p | ∀ᶠ p' in 𝓝 p, p' ∈ P → ∀ t q, (t, q) ∈ path w ι p' →
        q ∈ S.carrier ∩ (𝓡∂ 3).interior M → t < 0} := isOpen_setOfPred_eventually_nhds
    have heq : A = K₀ \ {p | ∀ᶠ p' in 𝓝 p, p' ∈ P → ∀ t q, (t, q) ∈ path w ι p' →
        q ∈ S.carrier ∩ (𝓡∂ 3).interior M → t < 0} := by
      ext p
      constructor
      · rintro ⟨hpK, hpP, t, q, hpath, hq, ht⟩
        exact ⟨hpK, fun hev => (hev.self_of_nhds hpP t q hpath hq).not_ge ht⟩
      · rintro ⟨hpK, hn⟩
        have hpP : p ∈ P := by_contra fun hpP => hn (hout p hpK hpP)
        obtain ⟨⟨t, q⟩, ⟨hpath, hq⟩, -⟩ := H.existsUnique p hpP
        refine ⟨hpK, hpP, t, q, hpath, hq, not_lt.1 fun ht => hn ?_⟩
        filter_upwards [H.eventually_crossing hpath hq univ_mem (neg_pos.2 ht)]
          with p' hp' _ t' q' hpath' hq'
        linarith [(abs_lt.1 (hp' t' q' hpath' hq').2).2]
    rw [heq]
    exact hK₀.diff hopen
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ => Diffeomorph.refl (𝓡∂ 3) M ∞, contMDiff_snd, contMDiff_snd, fun z => rfl,
      fun u => ⟨fun z => isEmptyElim z, fun z => isEmptyElim z, fun z => isEmptyElim z⟩,
      fun p _ t q => isEmptyElim q⟩
  have hcross : ∀ p ∈ A, ∃ q, ∃ t, (t, q) ∈ path w ι p ∧ q ∈ S.carrier ∩ (𝓡∂ 3).interior M ∧
      0 ≤ t := fun p ⟨_, _, t, q, h1, h2, h3⟩ => ⟨q, t, h1, h2, h3⟩
  choose! Q τ hpath hQ hτ using hcross
  have hQc : ContinuousOn Q A := fun p hp U hU => by
    show ∀ᶠ p' in 𝓝[A] p, Q p' ∈ U
    filter_upwards [mem_nhdsWithin_of_mem_nhds (H.eventually_crossing (hpath p hp) (hQ p hp) hU
      one_pos), self_mem_nhdsWithin] with p' hp' hp'A
    exact (hp' _ _ (hpath p' hp'A) (hQ p' hp'A)).1
  obtain ⟨G, hG, hG', hG0, hGa, hdown⟩ := hι.exists_pushBelow h (hAc.image_of_continuousOn hQc)
    (by rintro _ ⟨p, hp, rfl⟩; exact (hQ p hp).2)
    (by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨?_, τ p, p, hpath p hp⟩
      rcases (hτ p hp).lt_or_eq with h1 | h1
      · exact (hι.height_pos h (hpath p hp) h1).le
      · obtain ⟨c, -, hc0, hc1⟩ := hpath p hp
        rw [← show c (τ p) = Q p from hc1, ← h1, hc0, hι.height_eq])
  refine ⟨G, hG, hG', hG0, hGa, fun p ⟨hpP, hpK⟩ t q hq hqS hqi => ?_⟩
  obtain ⟨t₀, ht₀⟩ := (hGa 1).symm.mem_path_image h hq
  have hq₀ : (G 1).symm q ∈ S.carrier ∩ (𝓡∂ 3).interior M :=
    ⟨hqS, ((hGa 1).symm.mem_interior_iff q).2 hqi⟩
  have hlow : (G 1).symm q ∈ Q '' A ∨ f ((G 1).symm q) < 0 := by
    rcases lt_or_ge t₀ 0 with hneg | hnn
    · exact Or.inr (hι.height_neg h ht₀ hneg)
    · have hpA : p ∈ A := ⟨hpK, hpP, t₀, _, ht₀, hq₀, hnn⟩
      exact Or.inl ⟨p, hpA, congrArg Prod.snd ((H.existsUnique p hpP).unique
        (y₁ := (τ p, Q p)) (y₂ := (t₀, _)) ⟨hpath p hpA, hQ p hpA⟩ ⟨ht₀, hq₀⟩)⟩
  have := hdown _ hlow
  rw [(G 1).apply_symm_apply] at this
  exact (hι.time_neg_iff h hq).2 this

/-- **A surface in normal position lowered over a compact set off the first edges.** -/
theorem exists_lowered_of_isAdaptedTo (ha : D.IsAdaptedTo C S) {K₀ : Set D.Surface}
    (hK₀ : IsCompact K₀) (hA : Disjoint K₀ C.edgeA) :
    ∃ (G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) (h : IsDecomposingTube γ fun p => G 1 (S.tube p)),
      γ.IsPreservingIsotopy G ∧ D.IsAdaptedTo C (S.withTube _ h) ∧
      ∀ p ∈ interior C.region ∩ K₀, ∀ a ∈ D.trajectory p,
        a.2 ∈ (S.withTube _ h).carrier ∩ (𝓡∂ 3).interior M → a.1 < 0 := by
  have H := crossedOnce_of_isAdaptedTo ha
  obtain ⟨G, hG, hG', hG0, hGa, hneg⟩ := H.exists_lowered hK₀ fun p hp hpP => by
    by_cases hpr : p ∈ C.region
    · have hpB : p ∈ C.edgeB := by
        rcases ha.frontier_eq.subset ⟨subset_closure hpr, hpP⟩ with hpA | hpB
        · exact absurd hpA (disjoint_left.1 hA hp)
        · exact hpB
      obtain ⟨⟨tb, qb⟩, hqb, htb, hqS, -⟩ := ha.begins_edgeB p hpB
      refine H.eventually_time_neg (qb := qb) htb hqb hqS (carrier_subset_closure S) ?_
        fun U hU => exists_nhds_isPreconnected_inter_interior ha (Or.inr rfl) hpB hU
      exact isClosed_carrier S
    · filter_upwards [C.isClosed_region.isOpen_compl.mem_nhds hpr] with p' hp' hp'P
      exact absurd (interior_subset hp'P) hp'
  have hT := D.tori_eq_empty
  refine ⟨G, isDecomposingTube_comp hT (hGa 1).eq_of_boundary,
    γ.isPreservingIsotopy_of_boundary hG hG' hG0 fun u x hx => ?_,
    (hGa 1).isAdaptedTo ha _, fun p hp a hat ha' => ?_⟩
  · rw [(hGa u).eq_of_boundary x hx]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · obtain ⟨⟨x, hx, hxe⟩, hai⟩ := ha'
    refine hneg p hp a.1 a.2 hat ?_ hai
    rw [← hxe]
    show (G 1).symm (G 1 (S.tube x)) ∈ S.carrier
    rw [(G 1).symm_apply_apply]
    exact ⟨x, hx, rfl⟩

/-- **A surface in normal position raised over a compact set off the second edges.** -/
theorem exists_raised_of_isAdaptedTo (ha : D.IsAdaptedTo C S) {K₀ : Set D.Surface}
    (hK₀ : IsCompact K₀) (hB : Disjoint K₀ C.edgeB) :
    ∃ (G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) (h : IsDecomposingTube γ fun p => G 1 (S.tube p)),
      γ.IsPreservingIsotopy G ∧ D.IsAdaptedTo C (S.withTube _ h) ∧
      ∀ p ∈ interior C.region ∩ K₀, ∀ a ∈ D.trajectory p,
        a.2 ∈ (S.withTube _ h).carrier ∩ (𝓡∂ 3).interior M → 0 < a.1 := by
  have H := (crossedOnce_of_isAdaptedTo ha).neg
  obtain ⟨G, hG, hG', hG0, hGa, hneg⟩ := H.exists_lowered hK₀ fun p hp hpP => by
    by_cases hpr : p ∈ C.region
    · have hpA : p ∈ C.edgeA := by
        rcases ha.frontier_eq.subset ⟨subset_closure hpr, hpP⟩ with hpA | hpB
        · exact hpA
        · exact absurd hpB (disjoint_left.1 hB hp)
      obtain ⟨⟨tb, qb⟩, hqb, htb, hqS, -⟩ := ha.ends_edgeA p hpA
      refine H.eventually_time_neg (qb := qb) (neg_lt_zero.2 htb)
        (mem_path_neg.2 (by rw [neg_neg]; exact hqb)) hqS (carrier_subset_closure S) ?_
        fun U hU => exists_nhds_isPreconnected_inter_interior ha (Or.inl rfl) hpA hU
      exact isClosed_carrier S
    · filter_upwards [C.isClosed_region.isOpen_compl.mem_nhds hpr] with p' hp' hp'P
      exact absurd (interior_subset hp'P) hp'
  have hT := D.tori_eq_empty
  refine ⟨G, isDecomposingTube_comp hT (hGa 1).eq_of_boundary,
    γ.isPreservingIsotopy_of_boundary hG hG' hG0 fun u x hx => ?_,
    (hGa 1).of_neg.isAdaptedTo ha _, fun p hp a hat ha' => ?_⟩
  · rw [(hGa u).eq_of_boundary x hx]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · obtain ⟨⟨x, hx, hxe⟩, hai⟩ := ha'
    refine neg_lt_zero.1 (hneg p hp (-a.1) a.2 (mem_path_neg.2 (by rw [neg_neg]; exact hat)) ?_ hai)
    rw [← hxe]
    show (G 1).symm (G 1 (S.tube x)) ∈ S.carrier
    rw [(G 1).symm_apply_apply]
    exact ⟨x, hx, rfl⟩

end Sutured.Nice
