/-
The steps inside the manifold that make a surface of an action simpler.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.Compression
import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regions
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Compressions and deletions inside the manifold

The property that the labels on the two sides of a surface are equal or adjacent survives a
compression inside the manifold, the deletion of a sphere with its ball and the deletion of a
component with the product between it and the boundary.

## Main results

* `Manifold3.CyclicSurgery.exists_sidesNear_compressed`
* `Manifold3.CyclicSurgery.exists_sidesNear_diff_ball`
* `Manifold3.CyclicSurgery.exists_sidesNear_diff_product`
-/

noncomputable section

open Set Metric Topology Filter Path
open scoped Manifold ContDiff unitInterval

namespace Manifold3.CyclicSurgery

open Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V} {S : Set M}

/-- A compression inside the manifold keeps labels on the two sides equal or adjacent. -/
theorem exists_sidesNear_compressed
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M} (he : IsCompressionChart S e)
    {L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ} (hL : SidesNear T L) :
    ∃ L' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (compressed S e)ᶜ,
      SidesNear T L' := by
  set B : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p ∈ e.source | ‖p.1‖ < 1}
  have hB : B = ball 0 1 ×ˢ Ioo (-1) 1 := by
    ext p
    simp only [B, he.source_eq, mem_prod, mem_ofPred_eq, mem_ball_zero_iff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans one_lt_two, h.2⟩, h.1⟩⟩
  have hBs : B ⊆ e.source := fun p hp => hp.1
  have hBc : Convex ℝ B := hB ▸ (convex_ball 0 1).prod (convex_Ioo (-1) 1)
  have hBne : B.Nonempty := ⟨(0, 0), he.mem_source (by simp) (by simp), by simp⟩
  let r : C(↥(∅ : Set M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨L', hL', -⟩ := exists_labelling_compressed_sidesNear (j := ContinuousMap.id M)
    (C := (∅ : Set M)) (r := r) (S₀ := S) (e := e) IsEmbedding.id (fun _ h => h) (fun _ _ => rfl)
    (fun _ => Iff.rfl) he (ρ := 1 / 2) (by norm_num) (by norm_num) (fun p _ _ => mem_range_self _)
    (fun p hp h1 _ hS => h1.ne ((he.mem_iff p hp).1 hS))
    (by
      rw [sdiff_empty]
      exact (hBc.isPathConnected hBne).image' (e.continuousOn.mono hBs))
    L hL fun a ha haA η hη p w _ => by
      obtain ⟨γ, hγ⟩ := hη
      have hηB : ∀ t, η t ∈ e '' B := fun t => by
        obtain ⟨h1, _, h2⟩ := hγ t
        exact h2 ▸ h1
      -- the loop is the image of a loop in a convex set
      have hpre : ∀ t, e.symm (η t) ∈ B := fun t => by
        obtain ⟨q, hq, hqe⟩ := hηB t
        rwa [← hqe, e.left_inv (hBs hq)]
      have hat : ∀ t, η t ∈ e.target := fun t => by
        obtain ⟨q, hq, hqe⟩ := hηB t
        exact hqe ▸ e.map_source (hBs hq)
      have : ContractibleSpace B := hBc.contractibleSpace hBne
      let f : C(B, M) := ⟨fun q => e q, (e.continuousOn.mono hBs).comp_continuous
        continuous_subtype_val fun q => q.2⟩
      let a' : B := ⟨e.symm a, by simpa using hpre 0⟩
      let η' : Path a' a' := ⟨⟨fun t => ⟨e.symm (η t), hpre t⟩,
        (e.continuousOn_symm.comp_continuous η.continuous hat).subtype_mk _⟩,
        Subtype.ext (by simp [a']), Subtype.ext (by simp [a'])⟩
      have hfa : f a' = a := e.right_inv (by simpa using hat 0)
      have h1 : η = ((η'.map f.continuous).cast hfa.symm hfa.symm) :=
        Path.ext (funext fun t => (e.right_inv (hat t)).symm)
      have h2 : η.Homotopic (Path.refl a) := by
        rw [h1]
        have h3 : ((η'.map f.continuous).cast hfa.symm hfa.symm).Homotopic
            (((Path.refl a').map f.continuous).cast hfa.symm hfa.symm) := by
          obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic η' (Path.refl a')).map f
          exact ⟨F.pathCast hfa.symm hfa.symm⟩
        refine h3.trans
          (Eq.subst (motive := fun q => Path.Homotopic _ q) ?_ (Path.Homotopic.refl _))
        exact Path.ext (funext fun t => hfa)
      rw [Homotopic.Quotient.eq.2 h2, Homotopic.Quotient.mk_refl,
        Homotopic.Quotient.trans_refl, Homotopic.Quotient.trans_symm]
      exact one_smul _ w
  exact ⟨L', hL'⟩

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]

omit [MulAction (FundamentalGroup M x₀) V] in
/-- A component of a surface has a collar that meets the surface only in it. -/
theorem exists_componentCollar (hS : IsSmoothTwoSidedSurface S) (x : M) :
    ∃ c : connectedComponentIn S x × ℝ → M, IsOpenEmbedding c ∧
      (∀ u : connectedComponentIn S x, c (u, 0) = u) ∧
      range c ∩ S ⊆ connectedComponentIn S x := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨-, hrest⟩ := hS.isClosed_component x
  refine hS.isTwoSided.exists_collar (connectedComponentIn_subset S x) ?_
  have : (Subtype.val ⁻¹' connectedComponentIn S x : Set S) =
      (Subtype.val ⁻¹' (S \ connectedComponentIn S x))ᶜ := by
    ext y; simp
  rw [this]
  exact (hrest.preimage continuous_subtype_val).isOpen_compl

/-- A sphere component with its ball may be deleted. -/
theorem exists_sidesNear_diff_ball (hS : IsSmoothTwoSidedSurface S)
    {L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ} (hL : SidesNear T L)
    {x : M} (hsphere : Nonempty (connectedComponentIn S x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hball : BoundsBall (connectedComponentIn S x)) :
    ∃ K : Set M, IsClosed K ∧ IsOpen (K \ connectedComponentIn S x) ∧
      connectedComponentIn S x ⊆ K ∧
      ∃ L' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (S \ K)ᶜ,
        SidesNear T L' := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨c, hc, hc₀, hcS⟩ := exists_componentCollar hS x
  obtain ⟨f, hf, hfC⟩ := hball
  obtain ⟨hK, hKC, hCK, -, L', hL'⟩ := exists_labelling_of_ball
    isTopologicalManifoldWithBoundary_of_chartedSpace hS.1 hc hc₀ hcS hsphere hf hfC L
  exact ⟨_, hK, hKC, hCK, L', hL.of_agree L' hK subset_rfl (fun y hy hyK h => hy ⟨h, hyK⟩)
    fun y hy' hy hyK p => hL' y hy' hy hyK p⟩

/-- A component parallel to the boundary may be deleted with the product. -/
theorem exists_sidesNear_diff_product [ConnectedSpace M] (hS : IsSmoothTwoSidedSurface S)
    {L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ} (hL : SidesNear T L)
    {x : M} (hx : x ∈ S) (hpar : Canon.IsBoundaryParallel (connectedComponentIn S x)) :
    ∃ K : Set M, IsClosed K ∧ IsOpen (K \ connectedComponentIn S x) ∧
      connectedComponentIn S x ⊆ K ∧
      ∃ L' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (S \ K)ᶜ,
        SidesNear T L' := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  set C := connectedComponentIn S x with hC
  obtain ⟨k, hk, h0, h1, hbd⟩ := hpar
  obtain ⟨c, hc, hc₀, hcS⟩ := exists_componentCollar hS x
  have hCs := hS.component x
  have hCm := hCs.isTopologicalManifoldWithBoundary
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.2 hx
  obtain ⟨hK, hW, hCK, -⟩ := nonempty_labelling_of_product
    isTopologicalManifoldWithBoundary_of_chartedSpace hS.1 hc hc₀ hcS hCm hCc hk h0 h1 hbd L
  have hlevel : ∀ (u : C) (t : I), k (u, t) ∈ C → t = 0 := fun u t ht =>
    (congrArg Prod.snd (hk.injective (show k (⟨_, ht⟩, 0) = k (u, t) from h0 _))).symm
  -- a point inside the component is outside the boundary
  obtain ⟨u, hu⟩ : (manifoldInterior 2 C).Nonempty := by
    have : Nonempty C := ⟨⟨x, mem_connectedComponentIn hx⟩⟩
    exact hCm.dense_manifoldInterior.nonempty
  have huM : (u : M) ∉ manifoldBoundary 3 M := fun h => (hCs.mem_boundary_iff u).2 h hu
  suffices key : ∃ L' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
      (S \ range k)ᶜ, ∀ (y : M) (hy' : y ∈ (S \ range k)ᶜ) (hy : y ∈ Sᶜ), y ∉ range k →
        ∀ p, L'.toFun y hy' p = L.toFun y hy p by
    obtain ⟨L', hL'⟩ := key
    exact ⟨_, hK, hW, hCK, L', hL.of_agree L' hK subset_rfl (fun y hy hyK h => hy ⟨h, hyK⟩) hL'⟩
  refine exists_labelling_of_region hc hc₀ L hK hS.1 hCK hW hcS ?_ ?_ hCc.isPreconnected ?_ ?_
  · intro y hy
    set t : ℕ → I := fun n => ⟨1 / (n + 1 : ℝ), by positivity,
      (div_le_one (by positivity)).2 (le_add_of_nonneg_left n.cast_nonneg)⟩
    have ht : Tendsto t atTop (𝓝 0) :=
      tendsto_subtype_rng.2 (by simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim : Tendsto (fun n => k (⟨y, hy⟩, t n)) atTop (𝓝 (k (⟨y, hy⟩, 0))) :=
      (hk.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ht)
    rw [h0] at hlim
    refine mem_closure_of_tendsto hlim
      (Eventually.of_forall fun n => ⟨mem_range_self _, fun hn => ?_⟩)
    have := congrArg Subtype.val (hlevel _ _ hn)
    exact absurd this (by simp [t]; positivity)
  · intro hint
    -- otherwise the product is the whole manifold and has the component in its boundary
    have hopen : IsOpen (range k) := isOpen_iff_mem_nhds.2 fun y hy => by
      by_cases hyC : y ∈ C
      · exact mem_interior_iff_mem_nhds.1 (hint hyC)
      · exact mem_of_superset (hW.mem_nhds ⟨hy, hyC⟩) sdiff_subset
    have huniv : range k = univ :=
      IsClopen.eq_univ ⟨hK, hopen⟩ ⟨_, hCK u.2⟩
    let φ : C × I ≃ₜ M := hk.isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ M))
    set A : Set C := manifoldInterior 2 C
    have hA : manifoldInterior 2 A = univ := by
      ext a
      simp only [mem_univ, iff_true]
      refine not_not.1 fun ha =>
        (mem_manifoldBoundary_subtype_iff isOpen_manifoldInterior a).1 ha ?_
      exact a.2
    let i : A × I → C × I := Prod.map Subtype.val id
    have hi : IsOpenEmbedding i :=
      isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    have hu0 := (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi (⟨u, hu⟩, 0)).2
      ((mem_manifoldBoundary_prod_interval_iff hA _).2 (Or.inl rfl))
    refine huM ?_
    rw [← image_manifoldBoundary φ]
    exact ⟨_, hu0, h0 u⟩
  · rintro _ ⟨⟨v, t⟩, rfl⟩
    exact ⟨v, v.2, (((Path.mk ⟨fun s => (v, t * σ s), by fun_prop⟩ (by simp) (by simp) :
      Path (v, t) (v, (0 : I)))).map hk.continuous).cast rfl (h0 v).symm,
      fun s => mem_range_self _⟩
  · intro a b ha hb ζ hζ
    choose q hq using hζ
    have hqc : Continuous q :=
      hk.isEmbedding.continuous_iff.2 (by simpa [Function.comp_def, hq] using ζ.continuous)
    have q0 : q 0 = (⟨a, ha⟩, 0) := hk.injective (by rw [hq, ζ.source, h0])
    have q1 : q 1 = (⟨b, hb⟩, 0) := hk.injective (by rw [hq, ζ.target, h0])
    refine ⟨⟨⟨fun s => ((q s).1 : M), continuous_subtype_val.comp hqc.fst⟩, by simp [q0],
      by simp [q1]⟩, fun s => (q s).1.2, ?_⟩
    refine homotopic_of_square (fun l s => k ((q s).1, (q s).2 * σ l))
      (hk.continuous.comp ((hqc.fst.comp continuous_snd).prodMk (by fun_prop)))
      (fun s => by simp [hq]) (fun s => ?_) (fun l => ?_) fun l => ?_
    · simp [h0]
    · simp [q0, h0]
    · simp [q1, h0]

end Manifold3.CyclicSurgery

end
