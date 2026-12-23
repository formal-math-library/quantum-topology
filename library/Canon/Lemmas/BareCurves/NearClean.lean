/-
Curves near a clean curve, and before and after a node, are clean.
-/
import Canon.Lemmas.BareCurves.EdgeDirections
import Canon.Lemmas.BareCurves.NearMaps

/-!
# Curves near clean curves

A clean curve is embedded and meets the threefold at its boundary only.  The curves near it are
clean too, and a curve that moves through a node is clean before and after.

## Main results

* `BareCurves.ChainSystem.isClosed_range`: the threefold is closed.
* `BareCurves.ChainSystem.eventually_isClean`: curves near a clean curve are clean.
* `BareCurves.ChainSystem.eventually_isClean_of_isHyperbolic`,
  `BareCurves.ChainSystem.eventually_isClean_of_isElliptic`: the curves before and after a node.
-/

open Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

section Surfaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {κ : Type*} {l : Filter κ} {f' : κ → S → X} {f : S → X}

/-- A surface that leaves the threefold at its boundary meets it only there, and so do the surfaces
near it. -/
private theorem eventually_mem_boundary [IsManifold (𝓡∂ 2) ∞ S]
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (h : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l f' f univ) (hf' : ∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f' k))
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) (hb : ∀ k, MapsTo (f' k) ((𝓡∂ 2).boundary S) (range i))
    {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {m : M} (hm : i m = f p)
    (he : ∀ η, (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m η) ≠
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ)))) :
    ∀ᶠ q in l ×ˢ 𝓝 p, f' q.1 q.2 ∈ range i → q.2 ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨g, hg, hg'⟩ := exists_contMDiff_mfderiv_eq_id (E' := E) (f p)
  have hgi := hg.comp hi.contMDiff
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (g ∘ f) p = mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p := by
    rw [mfderiv_comp p (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) p), hg']
    rfl
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, E) (g ∘ i) m = mfderiv (𝓡 3) 𝓘(ℝ, E) i m := by
    rw [← hm] at hg'
    rw [mfderiv_comp m (hg.mdifferentiable (by simp) _) (hi.contMDiff.mdifferentiable (by simp) m),
      hg']
    rfl
  set A := (show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m)
  set a := (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ)))
  -- the tangent space and the direction of the surface
  have h3 : Function.Injective (A.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight a)) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    have h4 : A q.1 + q.2 • a = 0 := hq
    rcases eq_or_ne q.2 0 with h5 | h5
    · rw [h5, zero_smul, add_zero] at h4
      exact Prod.ext (hi.isImmersion.injective_mfderiv (by simp) m (h4.trans (map_zero A).symm)) h5
    · refine (he (-q.2⁻¹ • q.1) ?_).elim
      refine (map_smul A _ _).trans ?_
      rw [eq_neg_of_add_eq_zero_left h4, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ h5]
  obtain ⟨c, hc, hc'⟩ := LinearMap.exists_antilipschitzWith
    (A.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight a)).toLinearMap (LinearMap.ker_eq_bot.2 h3)
  have hc0 : (0 : ℝ) < c := hc
  have hε : 0 < (4 * c : ℝ)⁻¹ := by positivity
  have h4 : TendsC1 (𝓡 3) 𝓘(ℝ, E) (pure ()) (fun _ => g ∘ i) (g ∘ i) univ := fun ξ _ =>
    ((hgi.continuous_tangentMap (by simp)).tendsto ξ).comp tendsto_snd
  have h5 := h4.eventually_norm_sub_le (fun _ => hgi.mdifferentiable (by simp)) (mem_univ m) hε
  rw [pure_prod, eventually_map, nhds_prod_eq] at h5
  obtain ⟨O, hO, hiO⟩ := mem_prod_self_iff.1 h5
  obtain ⟨O', hO', hiO'⟩ : ∃ O' ∈ 𝓝 (i m), i ⁻¹' O' ⊆ O := by
    rwa [hi.isEmbedding.isInducing.nhds_eq_comap m] at hO
  have h6 : Tendsto (fun q : κ × S => f' q.1 q.2) (l ×ˢ 𝓝 p) (𝓝 (f p)) := h.tendsto (mem_univ p)
  have h7 := (h.comp (hg.of_le (by simp)) (fun k => (hf' k).mdifferentiable (by simp))
    (hf.mdifferentiable (by simp))).eventually_exists_foot isOpen_univ
      (fun k => (hg.comp (hf' k)).contMDiffOn) (mem_univ p) hp (h6.eventually (hm ▸ hO')) hε
  filter_upwards [h7, h6.eventually (hm ▸ hO')] with q ⟨b, hb', y, hy, hyb, hbO, hby⟩ hqO hq
  obtain ⟨m', hm'⟩ := hq
  obtain ⟨m'', hm''⟩ := hb q.1 hb'
  have h8 := hiO (mk_mem_prod (hiO' (mem_preimage.2 (hm' ▸ hqO)))
    (hiO' (mem_preimage.2 (hm'' ▸ hbO))))
  simp only [Set.mem_ofPred_eq, h2, Function.comp_apply, hm', hm''] at h8
  rw [Function.comp_apply, Function.comp_apply, h1] at hby
  set τ := (extChartAt (𝓡 3) m m' - extChartAt (𝓡 3) m m'' : R3)
  have h9 := norm_sub_le_of_le hby h8
  rw [sub_sub_sub_cancel_left] at h9
  have h10 := hc'.le_mul_dist (τ, -y) 0
  rw [map_zero, dist_zero_right, dist_zero_right, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, neg_smul, ← sub_eq_add_neg] at h10
  have h11 := norm_fst_le (τ, -y)
  have h12 := norm_snd_le (τ, -y)
  have h13 := h10.trans (mul_le_mul_of_nonneg_left h9 hc0.le)
  rw [← mul_add, mul_inv, ← mul_assoc, mul_left_comm, mul_inv_cancel₀ hc0.ne'] at h13
  rw [norm_neg, Real.norm_of_nonneg hy] at h12
  exact hyb (by linarith) ▸ hb'

/-- Surfaces near an immersed surface `f` are immersed.  In a closed set where `f` is injective and
meets the threefold at its boundary only they do so too, and also if `f` has nodes there, if these
are not there for the surfaces near it. -/
theorem eventually_injOn_and_forall_mem_boundary [BorderedRiemannSurface S] [CompactSpace S]
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hic : IsClosed (range i))
    (h : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l f' f univ)
    (hf' : ∀ᶠ k in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f' k) ∧
      MapsTo (f' k) ((𝓡∂ 2).boundary S) (range i))
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) (hfb : MapsTo f ((𝓡∂ 2).boundary S) (range i))
    (hfd : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p))
    (he : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = f p → ∀ η,
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m η) ≠
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ))))
    {K : Set S} (hK : IsClosed K)
    (h1 : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → f p = f q →
      ∀ᶠ r in l ×ˢ 𝓝 (p, q), f' r.1 r.2.1 ≠ f' r.1 r.2.2)
    (h2 : ∀ p ∈ K, p ∈ (𝓡∂ 2).interior S → f p ∈ range i →
      ∀ᶠ r in l ×ˢ 𝓝 p, f' r.1 r.2 ∉ range i) :
    ∀ᶠ k in l, InjOn (f' k) K ∧ (∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f' k) p)) ∧
      ∀ p ∈ K, f' k p ∈ range i → p ∈ (𝓡∂ 2).boundary S := by
  let U := {k | ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f' k) ∧ MapsTo (f' k) ((𝓡∂ 2).boundary S) (range i)}
  let l' := comap (Subtype.val : U → κ) l
  have hl : ∀ {Y : Type} (n : Filter Y),
      Tendsto (Prod.map (Subtype.val : U → κ) id) (l' ×ˢ n) (l ×ˢ n) :=
    fun n => tendsto_comap.prodMap tendsto_id
  have hg : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l' (fun k : U => f' k) f univ := fun ξ hξ =>
    (h ξ hξ).comp (hl _)
  have hgd : ∀ k : U, MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) (f' k) := fun k =>
    k.2.1.mdifferentiable (by simp)
  have hfd' := hf.mdifferentiable (n := ∞) (by simp)
  have key : ∀ {Y : Type} [TopologicalSpace Y] {Q : Set Y} {P : U → Y → Prop}, IsCompact Q →
      (∀ y ∈ Q, ∀ᶠ q in l' ×ˢ 𝓝 y, P q.1 q.2) → ∀ᶠ k in l', ∀ y ∈ Q, P k y :=
    fun {Y} _ Q P hQ hP => (show ∀ᶠ q in l' ×ˢ 𝓝ˢ Q, P q.1 q.2 from
      hQ.mem_prod_nhdsSet_of_forall hP).curry.mono fun _ hk _ hy => hk.self_of_nhdsSet _ hy
  have h3 : ∀ᶠ k : U in l', ∀ r ∈ K ×ˢ K, f' k r.1 = f' k r.2 → r.1 = r.2 :=
    key (hK.isCompact.prod hK.isCompact) fun r hr => by
      obtain ⟨p, q⟩ := r
      by_cases hpq : p = q
      · subst hpq
        exact hg.eventually_eq_of_eq hgd hfd' (mem_univ p) (hfd p)
      by_cases hfpq : f p = f q
      · exact ((hl _).eventually (h1 p hr.1 q hr.2 hpq hfpq)).mono fun r hr hr' => (hr hr').elim
      · have h6 := ((hg.tendsto (mem_univ p)).comp (tendsto_fst.prodMk
          ((continuous_fst.tendsto (p, q)).comp tendsto_snd))).prodMk_nhds
            ((hg.tendsto (mem_univ q)).comp (tendsto_fst.prodMk
              ((continuous_snd.tendsto (p, q)).comp tendsto_snd)))
        exact (h6.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hfpq)).mono
          fun r hr hr' => (hr hr').elim
  have h4 : ∀ᶠ k : U in l', ∀ p ∈ univ, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f' k) p) :=
    key isCompact_univ fun p _ => hg.eventually_injective hgd hfd' (mem_univ p) (hfd p)
  have h5 : ∀ᶠ k : U in l', ∀ p ∈ K, f' k p ∈ range i → p ∈ (𝓡∂ 2).boundary S :=
    key hK.isCompact fun p hpK => by
      by_cases hp : p ∈ (𝓡∂ 2).boundary S
      · obtain ⟨m, hm⟩ := hfb hp
        exact eventually_mem_boundary hi hg (fun k => k.2.1) hf (fun k => k.2.2) hp hm
          (he p hp m hm)
      by_cases hfp : f p ∈ range i
      · exact ((hl _).eventually (h2 p hpK ((𝓡∂ 2).compl_boundary (M := S) ▸ hp) hfp)).mono
          fun r hr hr' => (hr hr').elim
      · exact ((hg.tendsto (mem_univ p)).eventually (hic.isOpen_compl.mem_nhds hfp)).mono
          fun r hr hr' => (hr hr').elim
  filter_upwards [eventually_comap.1 (h3.and (h4.and h5)), hf'] with k hk hk'
  obtain ⟨h3, h4, h5⟩ := hk ⟨k, hk'⟩ rfl
  exact ⟨fun p hp q hq => h3 (p, q) ⟨hp, hq⟩, fun p => h4 p (mem_univ p), h5⟩

/-- Surfaces near an embedded surface `f` that meets the threefold at its boundary only are of the
same kind, and also if `f` has nodes, if these are not there for the surfaces near it. -/
private theorem eventually_forall_isClean [BorderedRiemannSurface S] [CompactSpace S]
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hic : IsClosed (range i))
    (h : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l f' f univ)
    (hf' : ∀ᶠ k in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f' k) ∧
      MapsTo (f' k) ((𝓡∂ 2).boundary S) (range i))
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) (hfb : MapsTo f ((𝓡∂ 2).boundary S) (range i))
    (hfd : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p))
    (he : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = f p → ∀ η,
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m η) ≠
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ))))
    (h1 : ∀ p q, p ≠ q → f p = f q → ∀ᶠ r in l ×ˢ 𝓝 (p, q), f' r.1 r.2.1 ≠ f' r.1 r.2.2)
    (h2 : ∀ p ∈ (𝓡∂ 2).interior S, f p ∈ range i → ∀ᶠ r in l ×ˢ 𝓝 p, f' r.1 r.2 ∉ range i) :
    ∀ᶠ k in l, ∀ (v : BareMap (range i)) (e : S → v.carrier), IsOrientedDiffeo e →
      v.toFun ∘ e = f' k → IsClean E v := by
  filter_upwards [eventually_injOn_and_forall_mem_boundary hi hic h hf' hf hfb hfd he isClosed_univ
    (fun p _ q _ => h1 p q) fun p _ => h2 p, hf'] with k ⟨h3, h4, h5⟩ hk' v e he hv
  obtain ⟨⟨Φ, rfl⟩, -⟩ := he
  have hv' : v.toFun = f' k ∘ Φ.symm := by
    rw [← hv]
    ext x
    simp
  refine ⟨hv' ▸ hk'.1.comp Φ.symm.contMDiff, ?_, fun p => ?_, fun p hp hpi => ?_⟩
  · rw [hv']
    exact (injOn_univ.1 h3).comp Φ.symm.injective
  · rw [hv', mfderiv_comp p (hk'.1.mdifferentiable (by simp) _)
      (Φ.symm.mdifferentiable (by simp) p)]
    exact (h4 _).comp (Φ.symm.mfderivToContinuousLinearEquiv (by simp) p).injective
  · have h6 := h5 (Φ.symm p) (mem_univ _) (by rwa [← Function.comp_apply (f := f' k), ← hv'])
    rw [← (𝓡∂ 2).compl_boundary] at hp
    exact hp ((Set.ext_iff.1 (Φ.symm.isLocalDiffeomorph.preimage_boundary (by simp)) p).1 h6)

end Surfaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {F : Set ℂ} {ι : Type} {part : R3 → ι}
  {J : ℝ → EndoField E X} {i : thickening F → X}

/-- The threefold of a system of chains is closed. -/
theorem ChainSystem.isClosed_range [Finite ι] (C : ChainSystem part J i) : IsClosed (range i) := by
  have := ChartedSpace.locallyCompactSpace E X
  have h0 : (0 : R3) ∈ ball 0 1 := mem_ball_self one_pos
  have h1 : range i = ⋃ k, C.room ⁻¹' (C.toFun k (0, 0) '' (𝓡∂ 4).boundary (C.carrier k)) := by
    ext x
    simp only [mem_range, mem_iUnion, mem_preimage, mem_image]
    constructor
    · rintro ⟨m, rfl⟩
      have hm := (C.mem_piece_iff m m.2 _).2 rfl
      refine ⟨part m, C.edge _ 0 (.inl ⟨m, hm⟩), ?_, (C.isWall _ 0 0 h0).apply_edge _⟩
      exact (C.isWall _ 0 0 h0).isBoundary.2.2.1 ▸ mem_range_self _
    · rintro ⟨k, w, hw, hx⟩
      obtain ⟨m, rfl⟩ := (C.isWall k 0 0 h0).isBoundary.2.2.1.symm ▸ hw
      rw [(C.isWall _ 0 0 h0).apply_edge] at hx
      exact ⟨_, C.isOpenEmbedding_room.injective hx⟩
  rw [h1]
  refine isClosed_iUnion_of_finite fun k => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨Z, hZ, hxZ⟩ := exists_compact_mem_nhds x
  obtain ⟨Y, hY, hYZ⟩ := C.exists_isCompact k {0} isCompact_singleton (C.room '' Z)
    (image_subset_range _ _) (hZ.image C.isOpenEmbedding_room.continuous)
  have h2 : IsClosed (C.room ⁻¹' (C.toFun k (0, 0) '' (Y ∩ (𝓡∂ 4).boundary (C.carrier k)))) :=
    (((hY.inter_right ((𝓡∂ 4).isClosed_boundary (n := ∞) (by simp))).image
      (C.isWall k 0 0 h0).contMDiff.continuous).isClosed).preimage C.isOpenEmbedding_room.continuous
  refine preimage_mono (image_mono inter_subset_right) (h2.mem_of_frequently_of_tendsto
    (((mem_closure_iff_frequently.1 hx).and_eventually hxZ).mono ?_) tendsto_id)
  rintro y ⟨⟨w, hw, hy⟩, hyZ⟩
  exact ⟨w, ⟨hYZ 0 rfl 0 h0 w (hy ▸ mem_image_of_mem _ hyZ), hw⟩, hy⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Two boundary points that pass each other meet at one time only. -/
private theorem ChainSystem.eventually_ne_of_velocity
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i) {t₀ : ℝ}
    {u : BareMap (range i)} {w : ℝ → u.carrier → X} (hw : IsEdgeMotion J t₀ u w) {p q : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) (hq : q ∈ (𝓡∂ 2).boundary u.carrier)
    (hpq : u.toFun p = u.toFun q) (h : LinearIndependent ℝ ![
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ))),
      velocity E (fun t => w t p) t₀ - velocity E (fun t => w t q) t₀]) :
    ∀ᶠ r in 𝓝[≠] t₀ ×ˢ 𝓝 (p, q), w r.1 r.2.1 ≠ w r.1 r.2.2 := by
  have := C.isOpenEmbedding_room.isEmbedding.t2Space
  obtain ⟨hws, hw0, hwd, hwv⟩ := hw
  obtain ⟨v, -, hv, ⟨⟨Φ, rfl⟩, -⟩, hvw⟩ := hwv.self_of_nhds
  obtain ⟨m, hm⟩ := u.mapsTo_boundary hp
  have hu : v.toFun ∘ Φ = u.toFun := hvw.trans hw0
  -- the boundary stays on the threefold
  have hL : ∀ a ∈ (𝓡∂ 2).boundary u.carrier, ∀ᶠ t in 𝓝 t₀, w t a ∈ range i := fun a ha => by
    filter_upwards [hwv] with t ht
    obtain ⟨v', _, -, ⟨⟨Ψ, rfl⟩, -⟩, hv'⟩ := ht
    rw [← hv']
    exact v'.mapsTo_boundary
      ((Set.ext_iff.1 (Ψ.isLocalDiffeomorph.preimage_boundary (by simp)) a).2 ha)
  have hwp : ∀ a, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t => w t a := fun a =>
    hws.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨ζ, hζ⟩ := exists_mfderiv_eq_velocity hi (hwp p).contMDiffAt (hL p hp)
    (hm.trans (congrFun hw0.symm p))
  obtain ⟨ζ', hζ'⟩ := exists_mfderiv_eq_velocity hi (hwp q).contMDiffAt (hL q hq)
    (hm.trans (hpq.trans (congrFun hw0.symm q)))
  obtain ⟨τ, σ, μ, -, hμ, h1, h2⟩ := C.exists_edge hi hv Φ (hu ▸ hwd) hp
    (hm.trans (congrFun hu.symm p))
  obtain ⟨τ', σ', μ', -, hμ', h1', h2'⟩ := C.exists_edge hi hv Φ (hu ▸ hwd) hq
    (hm.trans (hpq.trans (congrFun hu.symm q)))
  let K := 𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod (𝓡∂ 2))
  let z : ℝ × u.carrier × u.carrier := (t₀, p, q)
  have hWd := hws.mdifferentiable (n := ∞) (by simp)
  have h3 : HasMFDerivAt K 𝓘(ℝ, E) (fun r : ℝ × u.carrier × u.carrier => w r.1 r.2.1) z _ :=
    (hWd (t₀, p)).hasMFDerivAt.comp z
      ((hasMFDerivAt_fst z).prodMk ((hasMFDerivAt_fst z.2).comp z (hasMFDerivAt_snd z)))
  have h4 : HasMFDerivAt K 𝓘(ℝ, E) (fun r : ℝ × u.carrier × u.carrier => w r.1 r.2.2) z _ :=
    (hWd (t₀, q)).hasMFDerivAt.comp z
      ((hasMFDerivAt_fst z).prodMk ((hasMFDerivAt_snd z.2).comp z (hasMFDerivAt_snd z)))
  have h5 := eventually_eq_of_mfderiv_eq h3.mdifferentiableAt h4.mdifferentiableAt
    (by
      change w t₀ p = w t₀ q
      rw [hw0, hpq]) fun x hx => ?_
  · rw [nhds_prod_eq] at h5
    filter_upwards [h5.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl),
      tendsto_fst.eventually eventually_mem_nhdsWithin] with r hr hr0 hr1
      using hr0 (congrArg Prod.fst (hr hr1))
  rw [h3.mfderiv, h4.mfderiv] at hx
  have h6 := (mfderiv_motion hws t₀ p (x.1, x.2.1)).symm.trans
    (hx.trans (mfderiv_motion hws t₀ q (x.1, x.2.2)))
  let D := (show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m)
  let Q := (show E →L[ℝ] E from J t₀ (i m))
  -- the derivative of the curve at the two points
  rw [← hu] at h
  have h7 : ∀ (a : u.carrier) (τ σ : R3) (μ : ℝ),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v.toFun ∘ Φ) a (EuclideanSpace.single 1 (1 : ℝ))) =
        D τ →
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v.toFun ∘ Φ) a (EuclideanSpace.single 0 (1 : ℝ))) =
        D σ + μ • Q (D τ) → ∀ y : EuclideanSpace ℝ (Fin 2),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (w t₀) a y) =
        D (y 0 • σ + y 1 • τ) + Q (D ((y 0 * μ) • τ)) := fun a τ σ μ h1 h2 y => by
    let V := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v.toFun ∘ Φ) a)
    have h8 : y = y 0 • EuclideanSpace.single 0 (1 : ℝ) +
        y 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext j
      fin_cases j <;> simp
    rw [← hvw]
    refine (congrArg V h8).trans ((map_add V _ _).trans ((congrArg₂ (· + ·)
      ((map_smul V _ _).trans (congrArg _ h2)) ((map_smul V _ _).trans (congrArg _ h1))).trans ?_))
    simp only [map_add, map_smul, smul_add, mul_smul]
    abel
  rw [h7 p τ σ μ h1 h2, h7 q τ' σ' μ' h1' h2', ← hζ, ← hζ'] at h6
  have h8 : D (x.1 • (ζ - ζ') + x.2.1 0 • σ + x.2.1 1 • τ - x.2.2 0 • σ' - x.2.2 1 • τ') =
      Q (D ((x.2.2 0 * μ') • τ' - (x.2.1 0 * μ) • τ)) := by
    have h9 : x.1 • D ζ + _ = x.1 • D ζ' + _ := h6
    rw [← sub_eq_zero] at h9 ⊢
    refine Eq.trans ?_ h9
    simp only [map_add, map_sub, map_smul]
    module
  obtain ⟨h9, h10⟩ := C.eq_zero_of_eq hi.contMDiff t₀ m h8
  rw [h1, h1', ← hζ, ← hζ'] at h
  have h11 : ∀ a b c : ℝ, D (a • τ + b • τ' + c • (ζ - ζ')) = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h0
    have h12 := Fintype.linearIndependent_iff.1 h ![a, b, c] (by
      rw [Fin.sum_univ_three]
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_sub] at h0
      exact h0)
    exact ⟨h12 0, h12 1, h12 2⟩
  obtain ⟨h12, h13, -⟩ := h11 (-(x.2.1 0 * μ)) (x.2.2 0 * μ') 0 (by
    rw [zero_smul, add_zero, neg_smul, neg_add_eq_sub, h10, map_zero])
  have h14 : x.2.1 0 = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h12)).resolve_right hμ
  have h15 : x.2.2 0 = 0 := (mul_eq_zero.1 h13).resolve_right hμ'
  obtain ⟨h16, h17, h18⟩ := h11 (x.2.1 1) (-x.2.2 1) x.1 (by
    rw [← map_zero D, ← h9, h14, h15]
    congr 1
    module)
  refine Prod.ext h18 (Prod.ext ?_ ?_)
  · ext j
    fin_cases j
    exacts [h14, h16]
  · ext j
    fin_cases j
    exacts [h15, neg_eq_zero.1 h17]

/-- An interior point that passes the threefold meets it at one time only. -/
private theorem eventually_notMem_of_velocity [T2Space X]
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {t₀ : ℝ} {u : BareMap (range i)}
    {w : ℝ → u.carrier → X}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ fun q : ℝ × u.carrier => w q.1 q.2)
    (hw0 : w t₀ = u.toFun) {p : u.carrier} {m : thickening F} (hm : i m = u.toFun p)
    (h : LinearIndependent ℝ ![
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (EuclideanSpace.single 0 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (EuclideanSpace.single 2 (1 : ℝ))),
      velocity E (fun t => w t p) t₀]) :
    ∀ᶠ r in 𝓝[≠] t₀ ×ˢ 𝓝 p, w r.1 r.2 ∉ range i := by
  let K := (𝓘(ℝ, ℝ).prod (𝓡∂ 2)).prod (𝓡 3)
  let z : (ℝ × u.carrier) × thickening F := ((t₀, p), m)
  have h1 : HasMFDerivAt K 𝓘(ℝ, E) (fun r : (ℝ × u.carrier) × thickening F => w r.1.1 r.1.2) z _ :=
    (hw.mdifferentiable (by simp) (t₀, p)).hasMFDerivAt.comp z (hasMFDerivAt_fst z)
  have h2 : HasMFDerivAt K 𝓘(ℝ, E) (fun r : (ℝ × u.carrier) × thickening F => i r.2) z _ :=
    (hi.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt.comp z (hasMFDerivAt_snd z)
  have h3 := eventually_eq_of_mfderiv_eq h1.mdifferentiableAt h2.mdifferentiableAt
    (by
      change w t₀ p = i m
      rw [hw0, hm]) fun x hx => ?_
  · rw [nhds_prod_eq] at h3
    obtain ⟨O, hO, V, hV, hOV⟩ := eventually_prod_iff.1 h3
    obtain ⟨O', hO', hiO'⟩ : ∃ O' ∈ 𝓝 (i m), i ⁻¹' O' ⊆ {m | V m} := by
      rwa [hi.isEmbedding.isInducing.nhds_eq_comap m] at hV
    have h4 : ∀ᶠ r in 𝓝 (t₀, p), w r.1 r.2 ∈ O' :=
      hw.continuous.continuousAt.eventually_mem (by
        change O' ∈ 𝓝 (w t₀ p)
        rwa [hw0, ← hm])
    rw [nhds_prod_eq] at hO h4
    filter_upwards [hO.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl),
      h4.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl),
      tendsto_fst.eventually eventually_mem_nhdsWithin] with r hr hrO hr0 hri
    obtain ⟨m', hm'⟩ := hri
    exact hr0 (congrArg (fun y : (ℝ × u.carrier) × thickening F => y.1.1)
      (hOV hr (hiO' (mem_preimage.2 (hm' ▸ hrO))) hm'.symm))
  rw [h1.mfderiv, h2.mfderiv] at hx
  rw [← hw0] at h
  let V := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (w t₀) p)
  let D := (show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m)
  have h4 : x.1.1 • velocity E (fun t => w t p) t₀ + V x.1.2 = D x.2 :=
    (mfderiv_motion hw t₀ p x.1).symm.trans hx
  have h5 := Fintype.linearIndependent_iff.1 h
    ![x.1.2 0, x.1.2 1, -x.2 0, -x.2 1, -x.2 2, x.1.1] (by
      have h6 : V x.1.2 = x.1.2 0 • V (EuclideanSpace.single 0 1) +
          x.1.2 1 • V (EuclideanSpace.single 1 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        ext j
        fin_cases j <;> simp
      have h7 : D x.2 = x.2 0 • D (EuclideanSpace.single 0 1) +
          x.2 1 • D (EuclideanSpace.single 1 1) + x.2 2 • D (EuclideanSpace.single 2 1) := by
        rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
        congr 1
        ext j
        fin_cases j <;> simp
      rw [h6, h7, ← sub_eq_zero] at h4
      rw [Fin.sum_univ_six]
      refine Eq.trans ?_ h4
      change x.1.2 0 • V _ + x.1.2 1 • V _ + -x.2 0 • D _ + -x.2 1 • D _ + -x.2 2 • D _ +
        x.1.1 • velocity E (fun t => w t p) t₀ = _
      module)
  refine Prod.ext (Prod.ext (h5 5) ?_) ?_
  · ext j
    fin_cases j
    exacts [h5 0, h5 1]
  · ext j
    fin_cases j
    exacts [neg_eq_zero.1 (h5 2), neg_eq_zero.1 (h5 3), neg_eq_zero.1 (h5 4)]

variable [Finite ι] (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i)

include hi C

/-- **Curves close to a clean curve are clean.** -/
theorem ChainSystem.eventually_isClean {t : ℝ} {u : BareMap (range i)} (hu : IsClean E u)
    (hu' : IsEdgeHolomorphic (J t) u.toFun) {κ : Type*} {l : Filter κ} {v : κ → BareMap (range i)}
    {e : ∀ k, u.carrier → (v k).carrier}
    (he : ∀ᶠ k in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (v k).toFun ∧ IsOrientedDiffeo (e k))
    (h : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l (fun k => (v k).toFun ∘ e k) u.toFun univ) :
    ∀ᶠ k in l, IsClean E (v k) := by
  have := C.isOpenEmbedding_room.isEmbedding.t2Space
  have h1 := eventually_forall_isClean hi C.isClosed_range h (he.mono fun k hk => by
    obtain ⟨hk, ⟨Φ, hΦ⟩, -⟩ := hk
    rw [← hΦ]
    exact ⟨hk.comp Φ.contMDiff, fun p hp => (v k).mapsTo_boundary
      ((Set.ext_iff.1 (Φ.isLocalDiffeomorph.preimage_boundary (by simp)) p).2 hp)⟩) hu.1
    u.mapsTo_boundary hu.2.2.1 (C.ne_edge hi hu' (Diffeomorph.refl _ _ _) rfl hu.2.2.1)
    (fun p q hpq hfpq => (hpq (hu.2.1 hfpq)).elim) fun p hp hfp => (hu.2.2.2 p hp hfp).elim
  filter_upwards [h1, he] with k hk hk' using hk (v k) (e k) hk'.2 rfl

/-- A moving curve is clean before and after the time `t₀` if its nodes disappear. -/
private theorem ChainSystem.eventually_isClean_of_isEdgeMotion {t₀ : ℝ} {u : BareMap (range i)}
    {w : ℝ → u.carrier → X} (hw : IsEdgeMotion J t₀ u w)
    (h1 : ∀ p q, p ≠ q → u.toFun p = u.toFun q →
      ∀ᶠ r in 𝓝[≠] t₀ ×ˢ 𝓝 (p, q), w r.1 r.2.1 ≠ w r.1 r.2.2)
    (h2 : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∈ range i →
      ∀ᶠ r in 𝓝[≠] t₀ ×ˢ 𝓝 p, w r.1 r.2 ∉ range i) :
    ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
      IsOrientedDiffeo e → v.toFun ∘ e = w t → IsClean E v := by
  have := C.isOpenEmbedding_room.isEmbedding.t2Space
  obtain ⟨hws, hw0, hwd, hwv⟩ := hw
  obtain ⟨v, -, hv, ⟨⟨Φ, rfl⟩, -⟩, hvw⟩ := hwv.self_of_nhds
  have h3 : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) (𝓝[≠] t₀) w u.toFun univ := fun ξ hξ => by
    rw [← hw0]
    exact (tendsC1_of_contMDiff (hws.of_le (by simp)) t₀ ξ hξ).mono_left
      (prod_mono nhdsWithin_le_nhds le_rfl)
  refine eventually_forall_isClean hi C.isClosed_range h3 ?_
    (hw0 ▸ hws.comp (contMDiff_const.prodMk contMDiff_id)) u.mapsTo_boundary hwd
    (C.ne_edge hi hv Φ (hvw.trans hw0) hwd) h1 h2
  filter_upwards [nhdsWithin_le_nhds hwv] with t ht
  obtain ⟨v', _, hv', ⟨⟨Ψ, rfl⟩, -⟩, hvt⟩ := ht
  rw [← hvt]
  exact ⟨hv'.1.comp Ψ.contMDiff, fun a ha => v'.mapsTo_boundary
    ((Set.ext_iff.1 (Ψ.isLocalDiffeomorph.preimage_boundary (by simp)) a).2 ha)⟩

/-- **While a curve moves through a hyperbolic node, it is clean before and after.** -/
theorem ChainSystem.eventually_isClean_of_isHyperbolic {t₀ : ℝ} {u : BareMap (range i)}
    {w : ℝ → u.carrier → X} (hw : IsEdgeMotion J t₀ u w) (h : IsHyperbolic E t₀ u w) :
    ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
      IsOrientedDiffeo e → v.toFun ∘ e = w t → IsClean E v := by
  obtain ⟨h0, p, hp, q, hq, -, hpq, hli⟩ := h
  have h1 := C.eventually_ne_of_velocity hi hw hp hq ((hpq p q).2 (Or.inr rfl)) hli
  refine C.eventually_isClean_of_isEdgeMotion hi hw (fun a b hab huab => ?_)
    fun a ha hai => (h0 a ha hai).elim
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 (((hpq a b).1 huab).resolve_left hab)
  · exact h1
  · exact ((tendsto_id.prodMap (continuous_swap.tendsto (a, b))).eventually h1).mono
      fun r hr => hr.symm

/-- **While a curve moves through an elliptic node, it is clean before and after.** -/
theorem ChainSystem.eventually_isClean_of_isElliptic {t₀ : ℝ} {u : BareMap (range i)}
    {w : ℝ → u.carrier → X} (hw : IsEdgeMotion J t₀ u w) (h : IsElliptic E t₀ u w) :
    ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
      IsOrientedDiffeo e → v.toFun ∘ e = w t → IsClean E v := by
  have := C.isOpenEmbedding_room.isEmbedding.t2Space
  obtain ⟨h0, p, hp, hpi, hli⟩ := h
  refine C.eventually_isClean_of_isEdgeMotion hi hw (fun a b hab huab => (hab (h0 huab)).elim)
    fun a ha hai => ?_
  obtain rfl := (hpi a ha).1 hai
  obtain ⟨m, hm⟩ := hai
  exact eventually_notMem_of_velocity hi hw.1 hw.2.1 hm (hli m hm)

end BareCurves
