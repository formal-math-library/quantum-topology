import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.Bordism.Higher.Tangent
import Mathlib.Geometry.Manifold.Submersion

/-!
# Submersive linear maps on embedded manifolds are submersions

A linear map is submersive at a point of an embedded manifold, in the sense of
`HigherBord.IsSubmersiveOnAt`, exactly when its restriction to the manifold is a submersion there
in the sense of Mathlib, that is, a linear projection in suitable charts.  For a subspace as target
the restriction is read as a map to the translate of the subspace that contains its values.

## Main results

* `Checks.isSubmersionAt_iff_surjective_mfderiv`: a smooth map from a manifold of finite dimension
  is a submersion exactly where its differential is onto.
* `Checks.isSubmersiveOnAt_range_iff_isSubmersionAt`,
  `Checks.isSubmersiveOnAt_range_iff_isSubmersionAt_translate`
-/

open Set Filter Topology Function HigherBord
open scoped Manifold ContDiff

namespace Checks

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth map from a manifold of finite dimension without boundary to a normed space is a
submersion at a point exactly when its differential there is onto. -/
theorem isSubmersionAt_iff_surjective_mfderiv {f : M → G} (hf : ContMDiff I 𝓘(ℝ, G) ∞ f) {x : M} :
    Manifold.IsSubmersionAt I 𝓘(ℝ, G) ∞ f x ↔ Surjective (mfderiv I 𝓘(ℝ, G) f x) := by
  have : CompleteSpace E₀ := FiniteDimensional.complete ℝ E₀
  constructor
  · rintro ⟨F, _, _, h⟩
    set φ := h.domChart.extend I
    set ψ := h.codChart.extend 𝓘(ℝ, G)
    set c := h.equiv (φ x)
    have hφs : φ.source = h.domChart.source := h.domChart.extend_source
    have hψs : ψ.source = h.codChart.source := h.codChart.extend_source
    have hxφ : x ∈ φ.source := hφs ▸ h.mem_domChart_source
    have hw : ∀ y ∈ φ.source, ψ (f y) = (h.equiv (φ y)).1 := by
      intro y hy
      have h1 : ψ (f (φ.symm (φ y))) = (h.equiv (φ y)).1 := h.writtenInCharts (φ.map_source hy)
      rwa [φ.left_inv hy] at h1
    have hc : h.equiv.symm (ψ (f x), c.2) = φ x := by
      rw [hw x hxφ]
      exact h.equiv.symm_apply_apply _
    -- a section of `f` near `f x` through `x`
    let σ : G → M := fun w => φ.symm (h.equiv.symm (ψ w, c.2))
    have hσx : σ (f x) = x := (congrArg φ.symm hc).trans (φ.left_inv hxφ)
    have hψ : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, G) ∞ ψ (f x) :=
      h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas h.mem_codChart_source
    have haff : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, E₀) ∞ (fun w => h.equiv.symm (ψ w, c.2)) (f x) :=
      h.equiv.symm.contDiff.contMDiff.contMDiffAt.comp (f x) (hψ.prodMk_space contMDiffAt_const)
    have htarget : φ.target ∈ 𝓝 (h.equiv.symm (ψ (f x), c.2)) := by
      rw [hc]
      exact h.domChart.isOpen_extend_target.mem_nhds (φ.map_source hxφ)
    have hσ : ContMDiffAt 𝓘(ℝ, G) I ∞ σ (f x) := by
      refine ContMDiffAt.comp (f x) (g := φ.symm) ?_ haff
      refine (contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).contMDiffAt ?_
      rwa [← h.domChart.extend_target']
    have hid : f ∘ σ =ᶠ[𝓝 (f x)] id := by
      filter_upwards [h.codChart.open_source.mem_nhds h.mem_codChart_source,
        haff.continuousAt.preimage_mem_nhds htarget] with w hw1 hw2
      have h1 : σ w ∈ φ.source := φ.map_target hw2
      refine ψ.injOn ?_ (hψs.symm ▸ hw1) ?_
      · exact hψs.symm ▸ h.mapsto_domChart_source_codChart_source (hφs ▸ h1)
      · refine (hw _ h1).trans ?_
        change (h.equiv (φ (φ.symm (h.equiv.symm (ψ w, c.2))))).1 = ψ w
        rw [φ.right_inv hw2, h.equiv.apply_symm_apply]
    intro w
    have hd := hid.mfderiv_eq (I := 𝓘(ℝ, G)) (I' := 𝓘(ℝ, G))
    rw [mfderiv_comp (f x) (by rw [hσx]; exact (hf x).mdifferentiableAt (by simp))
      (hσ.mdifferentiableAt (by simp)), mfderiv_id] at hd
    have hd' := DFunLike.congr_fun hd w
    rw [hσx] at hd'
    exact ⟨_, hd'⟩
  · intro h
    let D : E₀ →L[ℝ] G := mfderiv I 𝓘(ℝ, G) f x
    obtain ⟨k, hk⟩ := D.ker_closedComplemented_of_finiteDimensional_range
    have hbij : Bijective (D.prod k) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro v hv
        have h1 : D v = 0 := congrArg Prod.fst hv
        have h2 : k v = 0 := congrArg Prod.snd hv
        have := hk ⟨v, h1⟩
        rw [h2] at this
        exact (congrArg Subtype.val this).symm
      · rintro ⟨g, w⟩
        obtain ⟨v, hv⟩ : ∃ v : E₀, D v = g := h g
        have h0 : D (k v : E₀) = 0 := (k v).2
        have h1 : D (w : E₀) = 0 := w.2
        refine ⟨v - k v + w, Prod.ext ?_ ?_⟩
        · change D (v - k v + w) = g
          rw [map_add, map_sub, h0, h1, sub_zero, add_zero, hv]
        · change k (v - k v + w) = w
          rw [map_add, map_sub, hk, hk, sub_self, zero_add]
    let B : E₀ ≃L[ℝ] G × D.ker :=
      (LinearEquiv.ofBijective (D.prod k).toLinearMap hbij).toContinuousLinearEquiv
    have hB : ∀ v, B v = (D v, k v) := fun _ => rfl
    let ψ : M → E₀ := fun y => B.symm (f y, k (extChartAt I x y))
    have hψ : ∀ y ∈ (chartAt H x).source, ContMDiffAt I 𝓘(ℝ, E₀) ∞ ψ y := fun y hy =>
      B.symm.contDiff.contMDiff.contMDiffAt.comp y ((hf y).prodMk_space
        (k.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy)))
    have hψx := (hψ x (mem_chart_source H x)).mdifferentiableAt (by simp)
    have hder : ∀ v, mfderiv I 𝓘(ℝ, E₀) ψ x v = v := by
      intro v
      have hfst : f = (ContinuousLinearMap.fst ℝ G D.ker ∘L (B : E₀ →L[ℝ] G × D.ker)) ∘ ψ :=
        funext fun y => (congrArg Prod.fst (B.apply_symm_apply (f y, k (extChartAt I x y)))).symm
      have hsnd : k ∘ extChartAt I x =
          (ContinuousLinearMap.snd ℝ G D.ker ∘L (B : E₀ →L[ℝ] G × D.ker)) ∘ ψ :=
        funext fun y => (congrArg Prod.snd (B.apply_symm_apply (f y, k (extChartAt I x y)))).symm
      have h1 : D v = (B (mfderiv I 𝓘(ℝ, E₀) ψ x v)).1 := by
        change mfderiv I 𝓘(ℝ, G) f x v = _
        rw [hfst, mfderiv_comp x (ContinuousLinearMap.mdifferentiableAt _) hψx,
          ContinuousLinearMap.mfderiv_eq]
        rfl
      have h2 : k v = (B (mfderiv I 𝓘(ℝ, E₀) ψ x v)).2 := by
        have h3 : mfderiv I 𝓘(ℝ, D.ker) (k ∘ extChartAt I x) x v = k v := by
          rw [mfderiv_comp x (ContinuousLinearMap.mdifferentiableAt _)
            (contMDiffAt_extChartAt.mdifferentiableAt one_ne_zero), ContinuousLinearMap.mfderiv_eq,
            mfderiv_extChartAt_self]
          rfl
        rw [← h3, hsnd, mfderiv_comp x (ContinuousLinearMap.mdifferentiableAt _) hψx,
          ContinuousLinearMap.mfderiv_eq]
        rfl
      exact B.injective (Prod.ext h1.symm h2.symm)
    obtain ⟨Φ, hxΦ, hΦ⟩ : IsLocalDiffeomorphAt I 𝓘(ℝ, E₀) ∞ ψ x := by
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint ?_
        ⟨fun v w hvw => by rwa [hder, hder] at hvw, fun v => ⟨v, hder v⟩⟩
      filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
      exact hψ y hy
    let φ : OpenPartialHomeomorph M H :=
      Φ.toOpenPartialHomeomorph.trans I.toHomeomorph.symm.toOpenPartialHomeomorph
    have hφs : φ.source = Φ.source := by simp [φ]
    refine Manifold.IsSubmersionAt.mk_of_charts B φ (OpenPartialHomeomorph.refl G) (hφs ▸ hxΦ)
      trivial (φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_)
      (IsManifold.subset_maximalAtlas (mem_singleton _)) (fun _ _ => trivial) fun u hu => ?_
    · exact I.contMDiffOn_symm.comp (Φ.contMDiffOn_toFun.mono hφs.le)
        fun y _ => by simp [I.range_eq_univ]
    · refine Φ.contMDiffOn_invFun.comp I.contMDiff.contMDiffOn fun u hu => ?_
      simpa [φ] using hu
    · have hI : I (I.symm u) = u := I.right_inv (I.range_eq_univ ▸ mem_univ u)
      have hu' : u ∈ Φ.target := by
        rw [OpenPartialHomeomorph.extend_target] at hu
        have h1 : I (I.symm u) ∈ Φ.target := by simpa [φ] using hu.1
        rwa [hI] at h1
      have h1 : Φ.invFun u ∈ Φ.source := Φ.map_target hu'
      have h2 : B.symm (f (Φ.invFun u), k (extChartAt I x (Φ.invFun u))) = u :=
        (hΦ h1).trans (Φ.right_inv hu')
      have h3 := congrArg (fun v => (B v).1) h2
      simp only [B.apply_symm_apply] at h3
      change f (Φ.invFun (I (I.symm u))) = (B u).1
      rw [hI, h3]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : M → E}

/-- A linear map is submersive at a point of an embedded manifold onto the image of the tangent
space of the manifold, and onto no other subspace. -/
theorem isSubmersiveOnAt_range_iff (he : ContMDiff I 𝓘(ℝ, E) ∞ e)
    (hemb : Topology.IsClosedEmbedding e) (hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) e x)) (x : M)
    {G : Type*} [AddCommGroup G] [Module ℝ G] (p : E →ₗ[ℝ] G) (T : Submodule ℝ G) :
    IsSubmersiveOnAt (Module.finrank ℝ E₀) (range e) p T (e x) ↔
      (∀ u, p (mfderiv I 𝓘(ℝ, E) e x u) ∈ T) ∧ ∀ w ∈ T, ∃ u, p (mfderiv I 𝓘(ℝ, E) e x u) = w := by
  have hker : ∀ {c : ℕ} {F : E → Fin c → ℝ}, c + Module.finrank ℝ E₀ = Module.finrank ℝ E →
      IsLocalEquation (range e) (e x) F → ∀ v, fderiv ℝ F (e x) v = 0 ↔
        ∃ u, mfderiv I 𝓘(ℝ, E) e x u = v := by
    intro c F hc hF v
    let D : E₀ →ₗ[ℝ] E := (mfderiv I 𝓘(ℝ, E) e x).toLinearMap
    have hle : LinearMap.range D ≤ LinearMap.ker (fderiv ℝ F (e x) : E →ₗ[ℝ] Fin c → ℝ) := by
      rintro _ ⟨u, rfl⟩
      have h0 : F ∘ e =ᶠ[𝓝 x] fun _ => 0 :=
        hF.eventually_eq_zero he.continuous.continuousAt (Eventually.of_forall mem_range_self)
      have h1 := h0.mfderiv_eq (I := I) (I' := 𝓘(ℝ, Fin c → ℝ))
      rw [mfderiv_comp x (hF.differentiableAt _).mdifferentiableAt
        ((he x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, mfderiv_const] at h1
      exact DFunLike.congr_fun h1 u
    have h := hF.ker_eq_of_le hc (LinearMap.range D)
      (LinearMap.finrank_range_of_inj (f := D) (hd x)) hle
    exact Iff.of_eq (congrArg (fun W : Submodule ℝ E => v ∈ W) h)
  constructor
  · rintro ⟨-, c, F, hc, hF, h1, h2⟩
    refine ⟨fun u => h1 _ ((hker hc hF _).2 ⟨u, rfl⟩), fun w hw => ?_⟩
    obtain ⟨v, hv, hpv⟩ := h2 w hw
    obtain ⟨u, rfl⟩ := (hker hc hF v).1 hv
    exact ⟨u, hpv⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨c, F, hc, hF⟩ := exists_isLocalEquation_range_of_isInteriorPoint he hemb hd
      (x := x) BoundarylessManifold.isInteriorPoint
    refine ⟨mem_range_self x, c, F, hc, hF, fun v hv => ?_, fun w hw => ?_⟩
    · obtain ⟨u, rfl⟩ := (hker hc hF v).1 hv
      exact h1 u
    · obtain ⟨u, hu⟩ := h2 w hw
      exact ⟨_, (hker hc hF _).2 ⟨u, rfl⟩, hu⟩

/-- A linear map is submersive at a point of an embedded manifold, onto its whole target, exactly
when its restriction to the manifold is a submersion there. -/
theorem isSubmersiveOnAt_range_iff_isSubmersionAt (he : ContMDiff I 𝓘(ℝ, E) ∞ e)
    (hemb : Topology.IsClosedEmbedding e) (hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) e x))
    (p : E →L[ℝ] G) (x : M) :
    IsSubmersiveOnAt (Module.finrank ℝ E₀) (range e) (p : E →ₗ[ℝ] G) ⊤ (e x) ↔
      Manifold.IsSubmersionAt I 𝓘(ℝ, G) ∞ (p ∘ e) x := by
  rw [isSubmersiveOnAt_range_iff he hemb hd x,
    isSubmersionAt_iff_surjective_mfderiv (p.contMDiff.comp he),
    mfderiv_comp x p.mdifferentiableAt ((he x).mdifferentiableAt (by simp)), p.mfderiv_eq]
  exact ⟨fun h w => h.2 w trivial, fun h => ⟨fun _ => trivial, fun w _ => h w⟩⟩

/-- A linear map that sends an embedded manifold into a translate of a subspace is submersive at a
point onto that subspace exactly when its restriction, as a map to the translate, is a submersion
there. -/
theorem isSubmersiveOnAt_range_iff_isSubmersionAt_translate [FiniteDimensional ℝ G]
    (he : ContMDiff I 𝓘(ℝ, E) ∞ e)
    (hemb : Topology.IsClosedEmbedding e) (hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) e x))
    (p : E →L[ℝ] G) (T : Submodule ℝ G) (a : G) (h : ∀ y, p (e y) - a ∈ T) (x : M) :
    IsSubmersiveOnAt (Module.finrank ℝ E₀) (range e) (p : E →ₗ[ℝ] G) T (e x) ↔
      Manifold.IsSubmersionAt I 𝓘(ℝ, T) ∞ (fun y => (⟨p (e y) - a, h y⟩ : T)) x := by
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient (𝕜 := ℝ) (p := T)
    T.closed_of_finiteDimensional
  let g : M → T := fun y => ⟨p (e y) - a, h y⟩
  have hg : ContMDiff I 𝓘(ℝ, T) ∞ g := by
    have h1 : ContDiff ℝ ∞ fun w => π (p w - a) := π.contDiff.comp (p.contDiff.sub contDiff_const)
    have h2 : g = (fun w => π (p w - a)) ∘ e := funext fun y => (hπ (g y)).symm
    exact h2 ▸ h1.contMDiff.comp he
  let dg : E₀ →L[ℝ] T := mfderiv I 𝓘(ℝ, T) g x
  have hder : ∀ u, (dg u : G) = p (mfderiv I 𝓘(ℝ, E) e x u) := by
    intro u
    have h1 : mfderiv I 𝓘(ℝ, G) (T.subtypeL ∘ g) x u = (dg u : G) := by
      rw [mfderiv_comp x T.subtypeL.mdifferentiableAt ((hg x).mdifferentiableAt (by simp)),
        ContinuousLinearMap.mfderiv_eq]
      rfl
    have h2 : T.subtypeL ∘ g = (fun w => p w - a) ∘ e := rfl
    rw [← h1, h2, mfderiv_comp x
      ((p.differentiableAt.sub_const a).mdifferentiableAt) ((he x).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, fderiv_clm_sub_const]
    rfl
  refine (isSubmersiveOnAt_range_iff he hemb hd x _ T).trans
    (Iff.trans ?_ (isSubmersionAt_iff_surjective_mfderiv hg).symm)
  refine ⟨fun h' (w : T) => ?_, fun h' => ⟨fun u => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨u, hu⟩ := h'.2 w w.2
    exact ⟨u, Subtype.ext ((hder u).trans hu)⟩
  · exact (hder u).symm ▸ (dg u).2
  · obtain ⟨u, hu⟩ := h' ⟨w, hw⟩
    exact ⟨u, (hder u).symm.trans (congrArg Subtype.val hu)⟩

end Checks
