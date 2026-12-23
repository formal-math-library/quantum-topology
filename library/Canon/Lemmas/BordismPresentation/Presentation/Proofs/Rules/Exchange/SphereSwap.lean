/-
A handle between two spheres is unchanged when they are exchanged.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Configuration
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HomotopicClass
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.NullBelt
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# Exchanging two spheres

Two sphere components of a closed surface are exchanged by a diffeomorphism which fixes all other
points.  If a handle of index one has its feet on these two, the exchange extends over the handle;
it exchanges the two sides of the belt, so the merged component is a union of two discs, a sphere,
and the class of the handle is unchanged.

## Main results

* `BordismPresentation.exists_exchange_spheres`: the exchange.
* `BordismPresentation.Surgery.IsBelt.exists_exchange`: it fixes the class of the handle.
* `BordismPresentation.Surgery.IsBelt.isOfType_zero_of_spheres`: two spheres join to a sphere.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle BordismPresentation.Surgery

noncomputable section

namespace BordismPresentation

variable {L M : ClosedOrientedManifold 2}

/-- **Exchanging two spheres.** -/
theorem exists_exchange_spheres {z z' : L.carrier}
    (hz : Surface.IsOfType (connectedComponent z) 0 0 0)
    (hz' : Surface.IsOfType (connectedComponent z') 0 0 0) (hne : z' ∉ connectedComponent z) :
    ∃ τ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier, L.orientation.Preserves L.orientation τ ∧
      τ z ∈ connectedComponent z' ∧ τ z' ∈ connectedComponent z ∧
      ∀ y, y ∉ connectedComponent z → y ∉ connectedComponent z' → τ y = y := by
  classical
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  let U : TopologicalSpace.Opens L.carrier := ⟨connectedComponent z, isOpen_connectedComponent⟩
  let V : TopologicalSpace.Opens L.carrier := ⟨connectedComponent z', isOpen_connectedComponent⟩
  obtain ⟨a, ha⟩ := Surface.exists_diffeomorph_of_isOfType
    (L.orientation.restrictOpens U) (L.orientation.restrictOpens V)
    (show Surface.IsOfType U 0 0 0 from hz) (show Surface.IsOfType V 0 0 0 from hz')
  have hd : ∀ y, y ∈ U → y ∉ V := fun y hy hy' =>
    hne (connectedComponent_eq (show y ∈ connectedComponent z from hy) ▸
      connectedComponent_eq (show y ∈ connectedComponent z' from hy') ▸ mem_connectedComponent)
  let t : L.carrier → L.carrier := fun y =>
    if hy : y ∈ U then (a ⟨y, hy⟩).1 else if hy' : y ∈ V then (a.symm ⟨y, hy'⟩).1 else y
  have tU : ∀ (y) (hy : y ∈ U), t y = (a ⟨y, hy⟩).1 := fun y hy => dif_pos hy
  have tV : ∀ (y) (hy : y ∈ V), t y = (a.symm ⟨y, hy⟩).1 := fun y hy =>
    (dif_neg fun h => hd y h hy).trans (dif_pos hy)
  have tO : ∀ y, y ∉ U → y ∉ V → t y = y := fun y h h' => (dif_neg h).trans (dif_neg h')
  have htt : ∀ y, t (t y) = y := fun y => by
    by_cases hy : y ∈ U
    · rw [tU y hy, tV _ (a ⟨y, hy⟩).2]
      exact congrArg Subtype.val (a.symm_apply_apply ⟨y, hy⟩)
    · by_cases hy' : y ∈ V
      · rw [tV y hy', tU _ (a.symm ⟨y, hy'⟩).2]
        exact congrArg Subtype.val (a.apply_symm_apply ⟨y, hy'⟩)
      · rw [tO y hy hy', tO y hy hy']
  have hC : IsClosed ((U : Set L.carrier) ∪ V) :=
    isClosed_connectedComponent.union isClosed_connectedComponent
  have hout : ∀ y, y ∉ U → y ∉ V → t =ᶠ[𝓝 y] id := fun y hy hy' =>
    Filter.eventually_of_mem (hC.isOpen_compl.mem_nhds fun h => h.elim hy hy') fun w hw =>
      tO w (fun h => hw (.inl h)) fun h => hw (.inr h)
  have hts : ContMDiff (𝓡 2) (𝓡 2) ∞ t := fun y => by
    by_cases hy : y ∈ U
    · refine (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).1 ?_
      refine ((contMDiff_subtype_val.comp a.contMDiff) ⟨y, hy⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => ?_)
      exact tU w.1 w.2
    · by_cases hy' : y ∈ V
      · refine (contMDiffAt_subtype_iff (U := V) (x := ⟨y, hy'⟩)).1 ?_
        refine ((contMDiff_subtype_val.comp a.symm.contMDiff) ⟨y, hy'⟩).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => ?_)
        exact tV w.1 w.2
      · exact contMDiffAt_id.congr_of_eventuallyEq (hout y hy hy')
  let τ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier :=
    { toFun := t, invFun := t, left_inv := htt, right_inv := htt
      contMDiff_toFun := hts, contMDiff_invFun := hts }
  have hpres : ∀ (U' V' : TopologicalSpace.Opens L.carrier) (b : U' ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ V'),
      (L.orientation.restrictOpens U').Preserves (L.orientation.restrictOpens V') b →
      (∀ (y) (hy : y ∈ U'), t y = (b ⟨y, hy⟩).1) → ∀ y ∈ U',
        L.orientation.PreservesAt L.orientation t y := fun U' V' b hb hbt y hy => by
    have h1 : (L.orientation.restrictOpens U').Preserves L.orientation (Subtype.val ∘ b) :=
      (L.orientation.restrictOpens_preserves V').comp hb
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
        (b.mdifferentiable (by simp))
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : U' → L.carrier))
      (L.orientation.restrictOpens_preserves U' ⟨y, hy⟩)
      ((h1 ⟨y, hy⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => (hbt w.1 w.2).symm))
      (hts.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
  refine ⟨τ, fun y => ?_, ?_, ?_, fun y hy hy' => tO y hy hy'⟩
  · change L.orientation.PreservesAt L.orientation t y
    by_cases hy : y ∈ U
    · exact hpres U V a ha tU y hy
    · by_cases hy' : y ∈ V
      · exact hpres V U a.symm ha.diffeomorph_symm tV y hy'
      · exact (Manifold.Orientation.Preserves.id L.orientation y).congr_of_eventuallyEq
          (hout y hy hy').symm
  · change t z ∈ connectedComponent z'
    rw [tU z mem_connectedComponent]
    exact (a _).2
  · change t z' ∈ connectedComponent z
    rw [tV z' mem_connectedComponent]
    exact (a.symm _).2

/-- A map which on each component is a map of a sphere or homotopic to the identity acts through
tracks. -/
theorem actsThroughTracks_of_forall {g : C(L.carrier, L.carrier)}
    (h : ∀ x, Surface.IsOfType (connectedComponent x) 0 0 0 ∨
      ∃ H : C(I × L.carrier, L.carrier), ∀ y ∈ connectedComponent x,
        H (0, y) = g y ∧ H (1, y) = y) : ActsThroughTracks g := by
  intro x₀
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  have hpc : pathComponent x₀ = connectedComponent x₀ := pathComponent_eq_connectedComponent x₀
  obtain ⟨u, hu, hu'⟩ := exists_componentRetraction L x₀
  let ρ : C(L.carrier, L.carrier) :=
    ⟨fun y => (u y : L.carrier), continuous_subtype_val.comp u.continuous⟩
  have hρ : ∀ y ∈ pathComponent x₀, ρ y = y := fun y hy => congrArg Subtype.val (hu ⟨y, hy⟩)
  refine ⟨ρ, hρ, hu', ?_⟩
  have hg : ρ (g x₀) ∈ pathComponent x₀ := (u (g x₀)).2
  rcases h x₀ with hs | ⟨H, hH⟩
  · let q : Path x₀ (ρ (g x₀)) := (show Joined x₀ (ρ (g x₀)) from hg).somePath
    refine ⟨q, fun γ => ?_⟩
    have hnull : ∀ {a : L.carrier}, a ∈ connectedComponent x₀ → ∀ p : Path a a,
        p.Homotopic (Path.refl a) := fun {a} ha p =>
      homotopic_refl_of_isOfType_zero (connectedComponent_eq ha ▸ hs) p
    refine (hnull (a := (ρ.comp g) x₀) (hpc ▸ hg) _).trans (hnull (hpc ▸ hg) _).symm
  · have hγ : ∀ (γ : Path x₀ x₀) t, γ t ∈ connectedComponent x₀ := fun γ t =>
      (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩ ⟨t, rfl⟩
    let side : Path (ρ (g x₀)) x₀ :=
      ⟨⟨fun t => ρ (H (t, x₀)), ρ.continuous.comp (H.continuous.comp (Continuous.prodMk_left x₀))⟩,
        congrArg ρ (hH x₀ mem_connectedComponent).1,
        (congrArg ρ (hH x₀ mem_connectedComponent).2).trans (hρ x₀ (mem_pathComponent_self x₀))⟩
    refine ⟨side.symm, fun γ => ?_⟩
    rw [Path.symm_symm]
    refine homotopic_of_square ⟨fun p => ρ (H (p.1, γ p.2)), ρ.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))⟩ ?_ ?_
      (γ.map (ρ.comp g).continuous) side γ (fun s => ?_) (fun t => ?_) (fun t => ?_) fun s => ?_
    · change ρ (H (0, γ 0)) = ρ (g x₀)
      rw [γ.source, (hH x₀ mem_connectedComponent).1]
    · change ρ (H (0, γ 1)) = ρ (g x₀)
      rw [γ.target, (hH x₀ mem_connectedComponent).1]
    · exact congrArg ρ (hH _ (hγ γ s)).1.symm
    · exact congrArg (fun a => ρ (H (t, a))) γ.source.symm
    · exact congrArg (fun a => ρ (H (t, a))) γ.target.symm
    · change γ s = ρ (H (1, γ s))
      rw [(hH _ (hγ γ s)).2, hρ _ (hpc ▸ hγ γ s)]

namespace Handle.IsHandlePieces

variable {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
  {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  (H : IsHandlePieces W d e h) {b : C(Circle, M.carrier)}
include H

/-- When a homeomorphism of the outgoing surface exchanges the two tops, the component of a null
belt is a sphere. -/
theorem isOfType_zero_of_exchange
    (hb : ∀ u, W.outEnd (b u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u))
    (hn : b.Nullhomotopic) (θ : M.carrier ≃ₜ M.carrier) (hθb : θ '' range b = range b)
    (hθT : ∀ i, ∀ w ∈ footTop W d e i, θ w ∈ footTop W d e (!i)) :
    Surface.IsOfType (connectedComponent (b 1)) 0 0 0 := by
  have hMl : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.carrier
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.carrier
  obtain ⟨P, hP, hbP⟩ := exists_plane_of_nullhomotopic (isEmbedding_of_belt H hb) hn
  obtain ⟨⟨i, hiU⟩, k, hkO⟩ := H.exists_footTop_subset hb hP hbP
  have hne : ∀ j, (footTop W d e j).Nonempty := fun j => by
    obtain ⟨z, hz, hzf⟩ := exists_notMem_feet H.disc (d j 0)
    obtain ⟨T, -, hTe, -⟩ := H.exists_topMap
    exact ⟨T ⟨z, hzf⟩, z, hz, hzf, hTe _⟩
  obtain rfl : k = !i := by
    obtain ⟨w, hw⟩ := hne i
    by_contra hki
    obtain rfl : k = i := by cases i <;> cases k <;> simp_all
    exact hkO hw (image_mono ball_subset_closedBall (hiU hw))
  set C := connectedComponent (b 1)
  set U := P '' ball 0 1
  set O := C \ P '' closedBall 0 1 with hO
  have hUo : IsOpen U := hP.isOpenMap _ isOpen_ball
  have hrC : range P ⊆ C := by
    obtain ⟨v, -, hvb⟩ : b 1 ∈ P '' sphere 0 1 := hbP ▸ mem_range_self 1
    exact (isPreconnected_range hP.continuous).subset_connectedComponent ⟨v, hvb⟩
  have hCp : IsPathConnected C :=
    (isOpen_connectedComponent).isConnected_iff_isPathConnected.1 isConnected_connectedComponent
  have hOp : IsPathConnected O :=
    (exists_path_avoid_disc isOpen_connectedComponent hCp hP hrC).1
  have hOo : IsOpen O := isOpen_connectedComponent.sdiff
    ((isCompact_closedBall _ _).image hP.continuous).isClosed
  have hUp : IsPreconnected U := (convex_ball _ _).isPreconnected.image P hP.continuous.continuousOn
  -- the exchange carries the inside onto the outside
  have hθC : ∀ y ∈ C, θ y ∈ C := fun y hy => by
    have h1 := θ.continuous.image_connectedComponent_subset (b 1) ⟨y, hy, rfl⟩
    obtain ⟨u, hu⟩ : θ (b 1) ∈ range b := hθb ▸ mem_image_of_mem θ (mem_range_self 1)
    rwa [← connectedComponent_eq (show θ (b 1) ∈ connectedComponent (b 1) from hu ▸
      (isPreconnected_range b.continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨u, rfl⟩)] at h1
  have hsplit : ∀ S : Set M.carrier, IsPreconnected S → S ⊆ C → Disjoint S (range b) →
      S ⊆ U ∨ S ⊆ O := fun S hS hSC hd =>
    hS.subset_or_subset hUo hOo (disjoint_left.2 fun y hy hy' =>
      hy'.2 (image_mono ball_subset_closedBall hy)) fun y hy => by
        by_cases hy' : y ∈ P '' closedBall 0 1
        · obtain ⟨v, hv, rfl⟩ := hy'
          refine .inl ⟨v, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).lt_of_ne fun he =>
            disjoint_left.1 hd hy (hbP ▸ ⟨v, mem_sphere_zero_iff_norm.2 he, rfl⟩)), rfl⟩
        · exact .inr ⟨hSC hy, hy'⟩
  have hdisj : ∀ S : Set M.carrier, Disjoint S (range b) → Disjoint (θ '' S) (range b) :=
    fun S hS => hθb ▸ (disjoint_image_iff θ.injective).2 hS
  have hUb : Disjoint U (range b) := hbP ▸ (disjoint_image_iff hP.injective).2
    (disjoint_left.2 fun v hv hv' => (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 hv'))
  have hOb : Disjoint O (range b) := disjoint_left.2 fun y hy hy' =>
    hy.2 (image_mono sphere_subset_closedBall (hbP ▸ hy' :))
  have hb' : IsBelt (Hom.mk W : L ⟶ M) b :=
    ⟨W, d, e, h, rfl, H.disc, H.cylinder, H.continuous, H.injective, H.cover,
      H.apply_end false, H.apply_end true, H.meet, hb⟩
  have hAC : ∀ j, ∀ w ∈ footTop W d e j, w ∈ C := fun j w hw => by
    obtain ⟨z, hz, -, hze⟩ := hw
    have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    have h1 : Linked (Hom.mk W : L ⟶ M) (d j 0) w := by
      refine ⟨W, rfl, ?_⟩
      rw [hze, connectedComponent_eq (H.cylinder.inEnd_mem_connectedComponent (z, 1))]
      exact W.inEnd.continuous.image_connectedComponent_subset z
        ⟨_, connectedComponent_eq hz ▸ mem_connectedComponent, rfl⟩
    have h2 : Linked (Hom.mk W : L ⟶ M) (d j 0) (b 1) := by
      refine ⟨W, rfl, ?_⟩
      rw [connectedComponent_eq ((isPreconnected_range H.continuous).subset_connectedComponent
        ⟨_, (hb 1).symm⟩ ⟨(endPoint j, ⟨0, by simp⟩), rfl⟩), H.apply_end]
      exact H.cylinder.inEnd_mem_connectedComponent (d j 0, 1)
    exact h2.mem hb'.separated h1
  have hθC' : ∀ y ∈ C, θ.symm y ∈ C := fun y hy => by
    have h1 : θ (b 1) ∈ C := hθC _ mem_connectedComponent
    have h2 := θ.symm.continuous.image_connectedComponent_subset (θ (b 1))
      ⟨y, connectedComponent_eq h1 ▸ hy, rfl⟩
    rwa [θ.symm_apply_apply] at h2
  obtain ⟨w, hw⟩ := hne i
  obtain ⟨w', hw'⟩ := hne (!i)
  have hU' : θ '' U ⊆ O := by
    refine (hsplit _ (hUp.image θ θ.continuous.continuousOn) ?_ (hdisj U hUb)).resolve_left
      fun hUU => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hθC y (hrC (image_subset_range _ _ hy))
    · exact hkO (hθT i w hw) (image_mono ball_subset_closedBall (hUU ⟨w, hiU hw, rfl⟩))
  have hO' : θ '' O ⊆ U := by
    refine (hsplit _ (hOp.isConnected.isPreconnected.image θ θ.continuous.continuousOn) ?_
      (hdisj O hOb)).resolve_right fun hOO => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hθC y hy.1
    · have hwi : θ w' ∈ footTop W d e i := Bool.not_not i ▸ hθT (!i) w' hw'
      exact (hOO ⟨w', ⟨hAC _ _ hw', hkO hw'⟩, rfl⟩).2
        (image_mono ball_subset_closedBall (hiU hwi))
  have hUO : θ '' U = O := by
    refine hU'.antisymm fun y hy => ?_
    have hyb : θ.symm y ∉ range b := fun hm =>
      disjoint_left.1 hOb hy (hθb ▸ ⟨_, hm, θ.apply_symm_apply y⟩)
    rcases hsplit {θ.symm y} isPreconnected_singleton (singleton_subset_iff.2 (hθC' y hy.1))
        (disjoint_singleton_left.2 hyb) with h' | h'
    · exact ⟨_, h' rfl, θ.apply_symm_apply y⟩
    · have hyU : y ∈ U := hO' ⟨_, h' rfl, θ.apply_symm_apply y⟩
      exact absurd (image_mono ball_subset_closedBall hyU) hy.2
  -- two discs
  have hcover : C = range P ∪ θ '' U := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset hrC (hUO ▸ sdiff_subset))
    by_cases hy' : y ∈ P '' closedBall 0 1
    · exact .inl (image_subset_range _ _ hy')
    · exact .inr (hUO.symm ▸ (⟨hy, hy'⟩ : y ∈ O))
  have hball : IsSimplyConnected (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace ⟨0, by simp⟩
    exact SimplyConnectedSpace.ofContractible _
  have huniv : IsSimplyConnected (univ : Set (EuclideanSpace ℝ (Fin 2))) := by
    have := (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).contractibleSpace univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  have hinter : IsPathConnected (range P ∩ θ '' U) := by
    have hexp : {v : EuclideanSpace ℝ (Fin 2) | 1 < ‖v‖} =
        (fun p : ℝ × Circle => p.1 • (discBoundary p.2 : EuclideanSpace ℝ (Fin 2))) ''
          (Ioi 1 ×ˢ univ) := by
      ext v
      constructor
      · intro (hv : 1 < ‖v‖)
        refine ⟨(‖v‖, ⟨Complex.orthonormalBasisOneI.repr.symm (‖v‖⁻¹ • v),
          mem_sphere_zero_iff_norm.2 ?_⟩), ⟨hv, trivial⟩, ?_⟩
        · rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (by linarith)]
        · change ‖v‖ • Complex.orthonormalBasisOneI.repr
            (Complex.orthonormalBasisOneI.repr.symm (‖v‖⁻¹ • v)) = v
          rw [LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ (by linarith)]
      · rintro ⟨⟨r, u⟩, ⟨hr : 1 < r, -⟩, rfl⟩
        change 1 < ‖r • (discBoundary u : EuclideanSpace ℝ (Fin 2))‖
        rw [norm_smul, show ‖(discBoundary u : EuclideanSpace ℝ (Fin 2))‖ = 1 from
          (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u), mul_one,
          Real.norm_of_nonneg (by linarith)]
        exact hr
    have heq : range P ∩ θ '' U = P '' {v | 1 < ‖v‖} := by
      rw [hUO]
      ext y
      constructor
      · rintro ⟨⟨v, rfl⟩, -, hv⟩
        exact ⟨v, not_le.1 fun hle => hv ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨mem_range_self v, hrC (mem_range_self v), fun ⟨v', hv', hvv⟩ => ?_⟩
        rw [hP.injective hvv] at hv'
        exact absurd (mem_closedBall_zero_iff.1 hv') (not_le.2 hv)
    rw [heq, hexp]
    refine IsPathConnected.image (IsPathConnected.image
      (((convex_Ioi (1 : ℝ)).isPathConnected ⟨2, by norm_num⟩).prod isPathConnected_univ) ?_)
      hP.continuous
    exact continuous_fst.smul ((Complex.orthonormalBasisOneI.repr.continuous.comp
      continuous_subtype_val).comp continuous_snd)
  have hsc : IsSimplyConnected C := by
    rw [hcover]
    exact isSimplyConnected_union hP.isOpen_range (θ.isOpenMap _ hUo)
      (image_univ ▸ hP.isEmbedding.isSimplyConnected_image.2 huniv)
      (θ.isEmbedding.isSimplyConnected_image.2 (hP.isEmbedding.isSimplyConnected_image.2 hball))
      hinter
  refine isOfType_zero_of_loops fun γ => ?_
  obtain ⟨F, -⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 hsc).2 (b 1) γ
    fun t => (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩ ⟨t, rfl⟩
  exact ⟨F⟩

end Handle.IsHandlePieces

namespace Surgery

/-- A handle of index one between two spheres has a sphere over it, and an exchange of the two
fixes it. -/
theorem IsBelt.isOfType_zero_and_exists_exchange {x : L ⟶ M} {γ : C(Circle, M.carrier)}
    (hx : IsBelt x γ)
    {z z' : L.carrier} {w : M.carrier} (hzw : Linked x z w) (hz'w : Linked x z' w)
    (hne : z' ∉ connectedComponent z) (hz : Surface.IsOfType (connectedComponent z) 0 0 0)
    (hz' : Surface.IsOfType (connectedComponent z') 0 0 0) :
    Surface.IsOfType (connectedComponent (γ 1)) 0 0 0 ∧
    ∃ (τ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hτ : L.orientation.Preserves L.orientation τ),
      τ z ∈ connectedComponent z' ∧ τ z' ∈ connectedComponent z ∧
        (∀ y, y ∉ connectedComponent z → y ∉ connectedComponent z' → τ y = y) ∧
        (Hom.ofDiffeo τ hτ : L ⟶ L) ≫ x = x := by
  classical
  obtain ⟨W, d, e, h, rfl, H, hγ, -, hfib⟩ := hx.exists_feet
  obtain ⟨i₀, hi₀, hi₀'⟩ := hfib hzw hz'w hne
  have hLl : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  have hAB : ∀ i, (connectedComponent (d i 0) = connectedComponent z ∧
      connectedComponent (d (!i) 0) = connectedComponent z') ∨
      (connectedComponent (d i 0) = connectedComponent z' ∧
      connectedComponent (d (!i) 0) = connectedComponent z) := fun i => by
    obtain rfl | rfl : i = i₀ ∨ i = !i₀ := by cases i <;> cases i₀ <;> simp
    · exact .inl ⟨(connectedComponent_eq hi₀).symm, (connectedComponent_eq hi₀').symm⟩
    · exact .inr ⟨(connectedComponent_eq hi₀').symm,
        (Bool.not_not i₀).symm ▸ (connectedComponent_eq hi₀).symm⟩
  have hsph : ∀ i, Surface.IsOfType (connectedComponent (d i 0)) 0 0 0 := fun i => by
    rcases hAB i with h' | h' <;> rw [h'.1] <;> assumption
  have hsep : ∀ i, d (!i) 0 ∉ connectedComponent (d i 0) := fun i hm => hne <| by
    have := connectedComponent_eq hm
    rcases hAB i with h' | h' <;> rw [h'.1, h'.2] at this <;>
      exact this ▸ mem_connectedComponent
  obtain ⟨τ₀, hτ₀, hτz, hτz', hτfix⟩ := exists_exchange_spheres hz hz' hne
  have hτ₀d : ∀ i, d (!i) 0 ∈ connectedComponent (τ₀ (d i 0)) := fun i => by
    have key : ∀ {a a' b : L.carrier}, connectedComponent (d i 0) = connectedComponent a →
        connectedComponent (d (!i) 0) = connectedComponent a' → τ₀ a ∈ connectedComponent a' →
        d (!i) 0 ∈ connectedComponent (τ₀ (d i 0)) := fun {a a' b} h₁ h₂ hm => by
      have h3 : τ₀ (d i 0) ∈ connectedComponent (τ₀ a) :=
        τ₀.toHomeomorph.continuous.image_connectedComponent_subset a
          ⟨d i 0, h₁ ▸ mem_connectedComponent, rfl⟩
      rw [← connectedComponent_eq h3]
      show d (!i) 0 ∈ connectedComponent (τ₀ a)
      rw [← connectedComponent_eq hm, ← h₂]
      exact mem_connectedComponent
    rcases hAB i with h' | h'
    exacts [key (b := z) h'.1 h'.2 hτz, key (b := z) h'.1 h'.2 hτz']
  obtain ⟨f₀, R, hf₀, hf₀c, hR, hf₀d⟩ := exists_diffeomorph_eqOn_discs_reflect
    H.disc.isLocalDiffeomorph H.disc.injective H.swap.disc.isLocalDiffeomorph H.swap.disc.injective
    τ₀ hτ₀ hτ₀d
  -- the exchange which is the identity off the two spheres
  set S := connectedComponent z ∪ connectedComponent z' with hS
  have hcomp : ∀ y, f₀ y ∈ S ↔ y ∈ S := fun y => by
    have hc : connectedComponent (f₀ y) = connectedComponent (τ₀ y) :=
      (connectedComponent_eq (hf₀c y)).symm
    have hmem : ∀ {a b : L.carrier}, a ∈ connectedComponent b → τ₀ a ∈ connectedComponent (τ₀ b) :=
      fun {a b} ha => τ₀.toHomeomorph.continuous.image_connectedComponent_subset b ⟨a, ha, rfl⟩
    simp only [hS, mem_union, ← connectedComponent_eq_iff_mem, hc]
    constructor
    · intro hy
      by_contra hno
      push Not at hno
      have hfix : τ₀ y = y := hτfix y (fun hm => hno.1 (connectedComponent_eq hm).symm)
        fun hm => hno.2 (connectedComponent_eq hm).symm
      rw [hfix] at hy
      exact hy.elim hno.1 hno.2
    · rintro (hy | hy)
      · exact .inr ((connectedComponent_eq (hmem (hy ▸ mem_connectedComponent :
          y ∈ connectedComponent z))).symm.trans (connectedComponent_eq hτz).symm)
      · exact .inl ((connectedComponent_eq (hmem (hy ▸ mem_connectedComponent :
          y ∈ connectedComponent z'))).symm.trans (connectedComponent_eq hτz').symm)
  have hSc : IsClopen S := IsClopen.union ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let t : (L.carrier → L.carrier) → L.carrier → L.carrier := fun f y => if y ∈ S then f y else y
  have hts : ∀ f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier,
      ContMDiff (𝓡 2) (𝓡 2) ∞ (t f) := fun f y => by
    by_cases hy : y ∈ S
    · exact f.contMDiff.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hSc.isOpen.mem_nhds hy) fun w hw => if_pos hw)
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hSc.compl.isOpen.mem_nhds hy) fun w hw => if_neg hw)
  let τ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier :=
    { toFun := t f₀
      invFun := t f₀.symm
      left_inv := fun y => by
        by_cases hy : y ∈ S
        · simp only [t, if_pos hy, if_pos ((hcomp y).2 hy), f₀.symm_apply_apply]
        · simp only [t, if_neg hy]
      right_inv := fun y => by
        by_cases hy : y ∈ S
        · have hy' : f₀.symm y ∈ S := (hcomp _).1 (by rwa [f₀.apply_symm_apply])
          simp only [t, if_pos hy, if_pos hy', f₀.apply_symm_apply]
        · simp only [t, if_neg hy]
      contMDiff_toFun := hts f₀
      contMDiff_invFun := hts f₀.symm }
  have hτS : ∀ y ∈ S, τ y = f₀ y := fun y hy => if_pos hy
  have hτout : ∀ y, y ∉ S → τ y = y := fun y hy => if_neg hy
  have hτ : L.orientation.Preserves L.orientation τ := fun y => by
    show L.orientation.PreservesAt L.orientation (t f₀) y
    by_cases hy : y ∈ S
    · exact (hf₀ y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hSc.isOpen.mem_nhds hy) fun w hw => (if_pos hw).symm)
    · exact (Manifold.Orientation.Preserves.id L.orientation y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hSc.compl.isOpen.mem_nhds hy) fun w hw => (if_neg hw).symm)
  have hdS : ∀ i v, d i v ∈ S := fun i v => by
    have hm : d i v ∈ connectedComponent (d i 0) :=
      (isPreconnected_range (H.disc.isLocalDiffeomorph i).contMDiff.continuous
        ).subset_connectedComponent ⟨0, rfl⟩ ⟨v, rfl⟩
    rcases hAB i with h' | h' <;> rw [h'.1] at hm
    exacts [.inl hm, .inr hm]
  have hR1 : R true = R false := reflect_eq_of_homeomorphPreserves H.isOneHandle H.swap.isOneHandle
    ((ModularFunctor.preserves_iff_homeomorphPreserves f₀).1 hf₀) hR hf₀d
  let r : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    discHomeomorph (R false) (norm_apply_of_refl_or_reflect (hR _))
  have hτd : ∀ i (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      τ (d i v) = d (!i) (r v) := fun i v => by
    rw [hτS _ (hdS i v), hf₀d i v v.2]
    cases i
    · rfl
    · exact congrArg (fun A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        d false (A v)) hR1
  obtain ⟨Θ, hΘin, hΘe, hΘh⟩ := H.feetParts.exists_homeomorph (H.swap.feetParts.reparam r)
    τ.toHomeomorph fun i v => (hτd i v).symm
  obtain ⟨θ, hθ, hθg⟩ := exists_comm_of_homeomorph Θ hΘin
    H.feetParts.exists_inEnd_mem_connectedComponent hτ
    ⟨Homeomorph.refl I |>.prodCongr τ.toHomeomorph, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨g, hgi⟩ := Canon.exists_diffeomorph_areIsotopic θ
  obtain ⟨hg, heq⟩ := hθg g hgi
  -- the belt and the two tops under the exchange
  have hinj := injective_outEnd W
  have hhalf : σ (⟨1 / 2, by norm_num, by norm_num⟩ : I) = ⟨1 / 2, by norm_num, by norm_num⟩ :=
    Subtype.ext (by norm_num [unitInterval.coe_symm_eq])
  have hθγ : θ '' range γ = range γ := by
    have hr : ∀ u : Circle, ∃ u' : Circle, r (discBoundary u) = discBoundary u' := fun u => by
      rcases hR false with h' | h'
      · exact ⟨u, Subtype.ext (show (R false) _ = _ by rw [h']; rfl)⟩
      · exact ⟨u⁻¹, Subtype.ext (show (R false) _ = _ by
          rw [h']; exact IsBeltAt.reflectPlane_discBoundary u)⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨u', hu'⟩ := hr u
      refine ⟨u', hinj ?_⟩
      rw [← hθ, hγ, hγ, hΘh, hu', hhalf]
    · rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := r.surjective (discBoundary u)
      have hvn : ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [← norm_apply_of_refl_or_reflect (hR false) (v : EuclideanSpace ℝ (Fin 2))]
        exact (congrArg (fun q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
          ‖(q : EuclideanSpace ℝ (Fin 2))‖) hv).trans
            ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u))
      let v₀ : Circle := ⟨Complex.orthonormalBasisOneI.repr.symm (v : EuclideanSpace ℝ (Fin 2)),
        mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans hvn)⟩
      have hv₀ : discBoundary v₀ = v :=
        Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)
      refine ⟨γ v₀, mem_range_self _, hinj ?_⟩
      rw [← hθ, hγ, hγ, hΘh, hv₀, hv, hhalf]
  have hθtop : ∀ i, ∀ w' ∈ footTop W d e i, θ w' ∈ footTop W d e (!i) := by
    rintro i w' ⟨y, hy, hyf, he⟩
    refine ⟨τ y, ?_, fun hm => hyf ?_, ?_⟩
    · have h1 := τ.toHomeomorph.continuous.image_connectedComponent_subset (d i 0) ⟨y, hy, rfl⟩
      have h2 : τ (d i 0) = d (!i) (r ⟨0, by simp⟩) := hτd i ⟨0, by simp⟩
      rw [show τ.toHomeomorph (d i 0) = τ (d i 0) from rfl, h2, show
        ((r ⟨0, by simp⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
          EuclideanSpace ℝ (Fin 2)) = 0 from map_zero (R false)] at h1
      exact h1
    · obtain ⟨j, v, hv, hv'⟩ := mem_iUnion.1 hm
      refine mem_iUnion.2 ⟨!j, r.symm ⟨v, hv⟩, (r.symm ⟨v, hv⟩).2, τ.injective ?_⟩
      show τ (d (!j) (r.symm ⟨v, hv⟩)) = τ y
      rw [hτd, Bool.not_not, r.apply_symm_apply]
      exact hv'
    · rw [← hθ, he, hΘe]
      rfl
  have hγn : γ.Nullhomotopic := H.nullhomotopic_belt hγ (hsph false) (hsep false)
  have hC := H.isOfType_zero_of_exchange hγ hγn θ hθγ hθtop
  -- off the sphere of the belt the top map is the identity
  have hfixθ : ∀ w' : M.carrier, w' ∉ connectedComponent (γ 1) → θ w' = w' := fun w' hw' => by
    have hb' : IsBelt (Hom.mk W : L ⟶ M) γ := hx
    have hball : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    have hbelt : ∀ i, Linked (Hom.mk W : L ⟶ M) (d i 0) (γ 1) := fun i => by
      refine ⟨W, rfl, ?_⟩
      rw [connectedComponent_eq ((isPreconnected_range H.continuous).subset_connectedComponent
        ⟨_, (hγ 1).symm⟩ ⟨(endPoint i, ⟨0, by simp⟩), rfl⟩), H.apply_end]
      exact H.cylinder.inEnd_mem_connectedComponent (d i 0, 1)
    rcases (H.cover.symm ▸ mem_univ (W.outEnd w') : W.outEnd w' ∈ range e ∪ range h) with
      ⟨⟨y, s⟩, hp⟩ | ⟨q, hq⟩
    · obtain rfl : s = 1 := H.eq_one_of_outEnd hp.symm
      have hy : y ∉ S := fun hm => hw' <| by
        have hl : Linked (Hom.mk W : L ⟶ M) y w' := by
          refine ⟨W, rfl, ?_⟩
          rw [← hp]
          exact H.cylinder.inEnd_mem_connectedComponent (y, 1)
        obtain ⟨i, hi⟩ : ∃ i, d i 0 ∈ connectedComponent y := by
          rcases hm with hm | hm
          · exact ⟨i₀, connectedComponent_eq hm ▸ hi₀⟩
          · exact ⟨!i₀, connectedComponent_eq hm ▸ hi₀'⟩
        exact (hbelt i).mem hb'.separated (hl.congr hi mem_connectedComponent)
      refine hinj ?_
      rw [← hθ, ← hp, hΘe]
      exact congrArg (fun a => e (a, 1)) (hτout y hy)
    · refine absurd ?_ hw'
      have hin : W.outEnd w' ∈ connectedComponent (W.outEnd (γ 1)) :=
        (isPreconnected_range H.continuous).subset_connectedComponent ⟨_, (hγ 1).symm⟩ ⟨q, hq⟩
      refine (hbelt false).mem hb'.separated ⟨W, rfl, ?_⟩
      rw [← connectedComponent_eq hin]
      exact (hbelt false).mem_rep rfl
  have hkeep : ∀ w', g w' ∈ connectedComponent w' := fun w' => by
    obtain ⟨Q, hQ, hQ0, hQ1⟩ := exists_family_of_areIsotopic hgi
    have h1 : g w' ∈ connectedComponent (θ w') :=
      (isPreconnected_range (f := fun s : I => Q s w')
        (hQ.comp (Continuous.prodMk_left w'))).subset_connectedComponent
          ⟨0, by simp [hQ0]⟩ ⟨1, by simp [hQ1]⟩
    by_cases hw' : w' ∈ connectedComponent (γ 1)
    · have h2 := θ.continuous.image_connectedComponent_subset (γ 1) ⟨w', hw', rfl⟩
      obtain ⟨u, hu⟩ : θ (γ 1) ∈ range γ := hθγ ▸ mem_image_of_mem θ (mem_range_self 1)
      rw [← connectedComponent_eq (show θ (γ 1) ∈ connectedComponent (γ 1) from hu ▸
        (isPreconnected_range γ.continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨u, rfl⟩)] at h2
      rw [← connectedComponent_eq hw', connectedComponent_eq h2]
      exact h1
    · rwa [hfixθ w' hw'] at h1
  have hgid : (g.toHomeomorph : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id _) := by
    refine (actsThroughTracks_of_forall fun w' => ?_).homotopic_id hg hkeep
    by_cases hw' : w' ∈ connectedComponent (γ 1)
    · exact .inl (connectedComponent_eq hw' ▸ hC)
    · obtain ⟨Q, hQ, hQ0, hQ1⟩ := exists_family_of_areIsotopic hgi
      refine .inr ⟨⟨fun p => Q (σ p.1) p.2, hQ.comp ((unitInterval.continuous_symm.comp
        continuous_fst).prodMk continuous_snd)⟩, fun y hy => ?_⟩
      have hy' : y ∉ connectedComponent (γ 1) := fun hm => hw' <| by
        rw [connectedComponent_eq hm, ← connectedComponent_eq hy]
        exact mem_connectedComponent
      exact ⟨by simp [hQ1], by simp [hQ0, hfixθ y hy']⟩
  have e' : (Hom.ofDiffeo g hg : M ⟶ M) = 𝟙 M := ofDiffeo_eq_id_of_homotopic hg hgid
  refine ⟨hC, τ, hτ, ?_, ?_, fun y hy hy' => hτout y (fun hm => hm.elim hy hy'),
    (heq.symm.trans (by rw [e']; exact Category.comp_id (X := L) (Y := M) (Hom.mk W)))⟩
  · rw [hτS z (.inl mem_connectedComponent), connectedComponent_eq hτz]
    exact hf₀c z
  · rw [hτS z' (.inr mem_connectedComponent), connectedComponent_eq hτz']
    exact hf₀c z'

/-- **An exchange fixes the handle.**  A handle of index one which links points of two sphere
components to one point is unchanged by an exchange of the two spheres. -/
theorem IsBelt.exists_exchange {x : L ⟶ M} {γ : C(Circle, M.carrier)} (hx : IsBelt x γ)
    {z z' : L.carrier} {w : M.carrier} (hzw : Linked x z w) (hz'w : Linked x z' w)
    (hne : z' ∉ connectedComponent z) (hz : Surface.IsOfType (connectedComponent z) 0 0 0)
    (hz' : Surface.IsOfType (connectedComponent z') 0 0 0) :
    ∃ (τ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hτ : L.orientation.Preserves L.orientation τ),
      τ z ∈ connectedComponent z' ∧ τ z' ∈ connectedComponent z ∧
        (∀ y, y ∉ connectedComponent z → y ∉ connectedComponent z' → τ y = y) ∧
        (Hom.ofDiffeo τ hτ : L ⟶ L) ≫ x = x :=
  (hx.isOfType_zero_and_exists_exchange hzw hz'w hne hz hz').2

/-- **Two spheres join to a sphere.** -/
theorem IsBelt.isOfType_zero_of_spheres {x : L ⟶ M} {γ : C(Circle, M.carrier)} (hx : IsBelt x γ)
    {z z' : L.carrier} (hzw : Linked x z (γ 1)) (hz'w : Linked x z' (γ 1))
    (hne : z' ∉ connectedComponent z) (hz : Surface.IsOfType (connectedComponent z) 0 0 0)
    (hz' : Surface.IsOfType (connectedComponent z') 0 0 0) :
    Surface.IsOfType (connectedComponent (γ 1)) 0 0 0 :=
  (hx.isOfType_zero_and_exists_exchange hzw hz'w hne hz hz').1

end Surgery

end BordismPresentation
