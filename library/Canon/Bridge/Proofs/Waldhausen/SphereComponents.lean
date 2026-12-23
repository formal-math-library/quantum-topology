import Canon.Bridge.Proofs.Waldhausen.LevelDiscs
import Canon.Bridge.Proofs.Waldhausen.SphereDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComplementaryDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.Plane.CrosscutHalves

/-!
# Null circles and sphere components of a closed level surface

A simple closed curve null in a regular level bounds an embedded disc there, open in the level.
Taking the insides of such discs out of a connected level keeps it connected.  A component of a
compact regular level in which all loops are null is a sphere, in which each disc has a
complementary one.

* `WaldhausenSphere.exists_isDiscMap_level`: the embedded disc of a null circle.
* `WaldhausenSphere.isPreconnected_diff_insides`: connectedness outside discs.
* `WaldhausenSphere.nonempty_homeomorph_component_sphere`: the sphere.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- A loop in an embedded disc bounds a singular disc in it. -/
theorem exists_disc_of_mapsTo_disc {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℂ → X}
    (hg : IsDiscMap g) {a : ℂ → X} (ha : ContinuousOn a (sphere 0 1))
    (hm : MapsTo a (sphere 0 1) (g '' closedBall 0 1)) :
    ∃ F : ℂ → X, ContinuousOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) (g '' closedBall 0 1) ∧ EqOn F a (sphere 0 1) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have := hg.contractibleSpace_image (isCompact_closedBall 0 1) subset_rfl
  let γ : C(Circle, {x // x ∈ g '' closedBall (0 : ℂ) 1}) :=
    ⟨fun u => ⟨a u, hm (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))⟩,
      (ha.comp_continuous continuous_subtype_val fun u =>
        mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)).subtype_mk _⟩
  obtain ⟨F, hF, hFA, hFγ⟩ :=
    (nullhomotopic_iff_exists_disc γ).1 ((id_nullhomotopic _).comp_left γ)
  exact ⟨F, hF, hFA, fun z hz => hFγ ⟨z, hz⟩⟩

/-- Taking the insides of closed discs with disjoint connected rims out of a connected closed set
keeps it connected, when some point is in none of the discs. -/
theorem isPreconnected_diff_insides {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {ι : Type*} [Finite ι] {r E : ι → Set X}
    (hr : ∀ i, IsPreconnected (r i)) (hE : ∀ i, IsClosed (E i)) (hrE : ∀ i, r i ⊆ E i)
    (hES : ∀ i, E i ⊆ S) (hopen : ∀ i, ∃ O, IsOpen O ∧ O ∩ S = E i \ r i)
    (hd : Pairwise (Disjoint on r)) {a : X} (ha : a ∈ S) (haE : ∀ i, a ∉ E i) :
    IsPreconnected (S \ ⋃ i, (E i \ r i)) := by
  classical
  choose O hO hOS using hopen
  have hmem : ∀ i x, x ∈ S → (x ∈ O i ↔ x ∈ E i \ r i) := fun i x hx =>
    ⟨fun h => (hOS i).le ⟨h, hx⟩, fun h => ((hOS i).ge h).1⟩
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, IsPreconnected (S \ ⋃ i ∈ s, (E i \ r i)) by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hS
  | @insert i s hi ih =>
    set Y := S \ ⋃ j ∈ s, (E j \ r j)
    have hYS : Y ⊆ S := sdiff_subset
    have hnew : S \ ⋃ j ∈ insert i s, (E j \ r j) = Y \ (E i \ r i) := by
      rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    rw [hnew]
    have haY : a ∈ Y := ⟨ha, fun h => by
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 h
      exact haE j hj.1⟩
    by_cases hmeet : (r i ∩ Y).Nonempty
    · -- the rim stays, so the part on its side is everything
      have hsub : r i ⊆ Y := by
        intro x hx
        refine ⟨hES i (hrE i hx), fun hin => ?_⟩
        obtain ⟨y, hyr, hyS, hyn⟩ := hmeet
        have hcov : r i ⊆ (⋃ j ∈ s, E j)ᶜ ∪ ⋃ j ∈ s, O j := fun w hw => by
          by_cases hwE : w ∈ ⋃ j ∈ s, E j
          · obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 hwE
            exact Or.inr (mem_iUnion₂.2 ⟨j, hj, (hmem j w (hES i (hrE i hw))).2
              ⟨hwj, fun hrj => disjoint_left.1 (hd (ne_of_mem_of_not_mem hj hi)) hrj hw⟩⟩)
          · exact Or.inl hwE
        obtain ⟨w, hw, hw1, hw2⟩ := hr i _ _
          (s.finite_toSet.isClosed_biUnion fun j _ => hE j).isOpen_compl
          (isOpen_biUnion fun j _ => hO j) hcov
          ⟨y, hyr, fun hyE => by
            obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyE
            exact hyn (mem_iUnion₂.2 ⟨j, hj, hyj,
              fun hrj => disjoint_left.1 (hd (ne_of_mem_of_not_mem hj hi)) hrj hyr⟩)⟩
          ⟨x, hx, by
            obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hin
            exact mem_iUnion₂.2 ⟨j, hj, (hmem j x (hES i (hrE i hx))).2 hxj⟩⟩
        obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 hw2
        exact hw1 (mem_iUnion₂.2 ⟨j, hj, ((hmem j w (hES i (hrE i hw))).1 hwj).1⟩)
      refine isPreconnected_closed_iff.2 fun A B hA hB hcov hAn hBn => ?_
      by_contra hne
      -- the rim lies in one of the two
      wlog hrB : Disjoint (r i) B generalizing A B
      · refine this B A hB hA (hcov.trans_eq (union_comm A B)) hBn hAn
          (by rwa [inter_comm B A]) (disjoint_left.2 fun x hx hxA => ?_)
        obtain ⟨y, hyr, hyB⟩ := not_disjoint_iff.1 hrB
        obtain ⟨w, hw, hw'⟩ := isPreconnected_closed_iff.1 (hr i) A B hA hB
          (fun z hz => hcov ⟨hsub hz, fun h => h.2 hz⟩) ⟨x, hx, hxA⟩ ⟨y, hyr, hyB⟩
        exact hne ⟨w, ⟨hsub hw, fun h => h.2 hw⟩, hw'⟩
      obtain ⟨b, hbY, hbB⟩ := hBn
      obtain ⟨a', ha', ha'A⟩ := hAn
      obtain ⟨y, hyY, hy1, hy2, hy3⟩ := isPreconnected_closed_iff.1 ih (A ∪ E i) (B \ O i)
        (hA.union (hE i)) (hB.sdiff (hO i))
        (fun y hy => by
          by_cases hyE : y ∈ E i \ r i
          · exact Or.inl (Or.inr hyE.1)
          · exact (hcov ⟨hy, hyE⟩).imp Or.inl
              fun h => ⟨h, fun hyO => hyE ((hmem i y (hYS hy)).1 hyO)⟩)
        ⟨a', ha'.1, Or.inl ha'A⟩
        ⟨b, hbY.1, hbB, fun hbO => hbY.2 ((hmem i b (hYS hbY.1)).1 hbO)⟩
      have hyn : y ∉ E i \ r i := fun h => hy3 ((hmem i y (hYS hyY)).2 h)
      rcases hy1 with hyA | hyE
      · exact hne ⟨y, ⟨hyY, hyn⟩, hyA, hy2⟩
      · exact disjoint_left.1 hrB (by_contra fun h => hyn ⟨hyE, h⟩) hy2
    · -- otherwise the disc misses this part
      have hdisj : Disjoint Y (E i \ r i) := disjoint_left.2 fun y hy hyE => by
        obtain ⟨w, hw, hw1, hw2⟩ := ih (O i) (E i)ᶜ (hO i) (hE i).isOpen_compl
          (fun z hz => by
            by_cases hzE : z ∈ E i
            · exact Or.inl ((hmem i z (hYS hz)).2 ⟨hzE, fun hzr => hmeet ⟨z, hzr, hz⟩⟩)
            · exact Or.inr hzE)
          ⟨y, hy, (hmem i y (hYS hy)).2 hyE⟩ ⟨a, haY, haE i⟩
        exact hw2 ((hmem i w (hYS hw)).1 hw1).1
      rwa [hdisj.sdiff_eq_left]

variable {N : Type*} [TopologicalSpace N] {T : Set N}

/-- A plane domain embedded in a set with plane charts is open in it. -/
theorem exists_isOpen_inter_eq_image (hT : HasPlaneCharts {x // x ∈ T}) {U : Set ℂ}
    (hU : IsOpen U) {c : ℂ → N} (hc : ContinuousOn c U) (hi : InjOn c U) (hm : MapsTo c U T) :
    ∃ O, IsOpen O ∧ O ∩ T = c '' U := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨∅, isOpen_empty, by simp⟩
  let f : ℂ → {x // x ∈ T} := fun z => if h : c z ∈ T then ⟨c z, h⟩ else ⟨c u, hm hu⟩
  have hf : ∀ z ∈ U, (f z : N) = c z := fun z hz => by
    simp only [f]
    rw [dif_pos (hm hz)]
  obtain ⟨O, hO, hOf⟩ := isOpen_induced_iff.1 (isOpen_image_of_planeCharts hasPlaneCharts_plane hT
    hU (IsInducing.subtypeVal.continuousOn_iff.2 (hc.congr hf))
    fun a ha b hb e => hi ha hb (by rw [← hf a ha, ← hf b hb, e]))
  refine ⟨O, hO, Subset.antisymm (fun x hx => ?_) ?_⟩
  · obtain ⟨z, hz, he⟩ := hOf.le (show (⟨x, hx.2⟩ : {x // x ∈ T}) ∈ Subtype.val ⁻¹' O from hx.1)
    exact ⟨z, hz, by rw [← hf z hz, he]⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, hm hz⟩
    have h1 : (f z : N) ∈ O := hOf.ge (mem_image_of_mem f hz)
    rwa [hf z hz] at h1

variable [T2Space N]

/-- A simple closed curve null in a set with plane charts bounds an embedded disc there, open in
the set off its rim. -/
theorem exists_isDiscMap_level (hT : HasPlaneCharts {x // x ∈ T}) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hFT : MapsTo F (closedBall 0 1) T)
    (hi : InjOn F (sphere 0 1)) :
    ∃ G : ℂ → N, IsDiscMap G ∧ MapsTo G (closedBall 0 1) T ∧
      G '' sphere 0 1 = F '' sphere 0 1 ∧
      ∃ O, IsOpen O ∧ O ∩ T = G '' closedBall 0 1 \ G '' sphere 0 1 := by
  classical
  let f : ℂ → {x // x ∈ T} := fun z =>
    if h : F z ∈ T then ⟨F z, h⟩ else ⟨F 0, hFT (mem_closedBall_self zero_le_one)⟩
  have hf : ∀ z ∈ closedBall (0 : ℂ) 1, (f z : N) = F z := fun z hz => by
    simp only [f]
    rw [dif_pos (hFT hz)]
  obtain ⟨G, hG, hGF⟩ := exists_isDiscMap_of_injOn_sphere hT
    (IsInducing.subtypeVal.continuousOn_iff.2 (hF.congr hf)) fun a ha b hb e => hi ha hb (by
      rw [← hf a (sphere_subset_closedBall ha), e, hf b (sphere_subset_closedBall hb)])
  have hG' : IsDiscMap (Subtype.val ∘ G) :=
    ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
      Subtype.val_injective.comp_injOn hG.injOn⟩
  refine ⟨Subtype.val ∘ G, hG', fun z _ => (G z).2, ?_, ?_⟩
  · rw [image_comp, hGF, image_image]
    exact image_congr fun z hz => hf z (sphere_subset_closedBall hz)
  obtain ⟨O, hO, hOG⟩ := exists_isOpen_inter_eq_image hT isOpen_ball
    (hG'.continuousOn.mono ball_subset_closedBall) (hG'.injOn.mono ball_subset_closedBall)
    fun z _ => (G z).2
  refine ⟨O, hO, hOG.trans ?_⟩
  rw [← hG'.injOn.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]

omit [T2Space N] in
/-- A disc of a sphere has a complementary disc with the same rim. -/
theorem exists_compl_disc {K : Set N} (φ : K ≃ₜ TwoSphere) {g : ℂ → N} (hg : IsDiscMap g)
    (hgK : MapsTo g (closedBall 0 1) K) :
    ∃ G : ℂ → N, IsDiscMap G ∧ G '' sphere 0 1 = g '' sphere 0 1 ∧
      G '' ball 0 1 = K \ g '' closedBall 0 1 := by
  obtain ⟨π, ψ, hπ, hψ, hπψ, hψπ⟩ :=
    exists_maps_sphere ⟨g 0, hgK (mem_closedBall_self zero_le_one)⟩ φ
  have hi : InjOn π K := fun x hx y hy e => by rw [← hψπ x hx, e, hψπ y hy]
  obtain ⟨G, hG, hGs, hGb⟩ :=
    IsDiscMap.exists_compl ⟨hπ.comp hg.continuousOn hgK, hi.comp hg.injOn hgK⟩
  refine ⟨ψ ∘ G, ⟨hψ.comp_continuousOn hG.continuousOn, fun a ha b hb e => hG.injOn ha hb ?_⟩,
    ?_, ?_⟩
  · rw [← (hπψ (G a)).2, show ψ (G a) = ψ (G b) from e, (hπψ (G b)).2]
  · rw [image_comp, hGs, image_comp, image_image, image_image]
    exact image_congr fun z hz => hψπ _ (hgK (sphere_subset_closedBall hz))
  · rw [image_comp, hGb]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hπψ y).1, fun ⟨z, hz, he⟩ => hy ⟨z, hz, by rw [comp_apply, he, (hπψ y).2]⟩⟩
    · rintro ⟨hx, hn⟩
      exact ⟨π x, fun ⟨z, hz, he⟩ => hn ⟨z, hz, hi (hgK hz) hx he⟩, hψπ x hx⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {g : N → ℝ}

omit [T2Space N] in
/-- A regular level has plane charts. -/
theorem hasPlaneCharts_regularLevel (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) :
    HasPlaneCharts {x // x ∈ {y | g y = 0}} :=
  hasPlaneCharts_of_manifoldInterior_eq_univ
    (compl_empty_iff.1 (manifoldBoundary_zeros_eq_empty hg hreg))

variable [CompactSpace N]

/-- A component of a compact regular level is open in it. -/
theorem exists_isOpen_component (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) {x : N} (hx : g x = 0) :
    ∃ O, IsOpen O ∧ O ∩ {y | g y = 0} = connectedComponentIn {y | g y = 0} x := by
  have := (isTopologicalManifoldWithBoundary_zeros hg hreg
    (isClosed_eq hg.continuous continuous_const).isCompact).locallyPathConnectedSpace
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
    (isOpen_connectedComponent (x := (⟨x, hx⟩ : {y | g y = 0})))
  exact ⟨O, hO, by rw [connectedComponentIn_eq_image (show x ∈ {y | g y = 0} from hx), ← hOe,
    Subtype.image_preimage_coe,
    inter_comm]⟩

/-- A component of a compact regular level in which every loop is null is a sphere. -/
theorem nonempty_homeomorph_component_sphere (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hnull : ∀ γ : C(Circle, {x // g x = 0}), γ.Nullhomotopic) {x : N} (hx : g x = 0) :
    Nonempty (connectedComponentIn {y | g y = 0} x ≃ₜ TwoSphere) := by
  set Z := {y | g y = 0}
  set K := connectedComponentIn Z x
  have hKZ : K ⊆ Z := connectedComponentIn_subset Z x
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have hZc : IsCompact Z := (isClosed_eq hg.continuous continuous_const).isCompact
  have := isCompact_iff_compactSpace.1 hZc
  have hKc : IsCompact K := by
    rw [show K = _ from connectedComponentIn_eq_image (show x ∈ Z from hx)]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  obtain ⟨O, hO, hOK⟩ := exists_isOpen_component hg hreg hx
  have hi : IsOpenEmbedding (inclusion hKZ) := by
    refine ⟨IsEmbedding.inclusion hKZ, ?_⟩
    rw [range_inclusion]
    refine isOpen_induced_iff.2 ⟨O, hO, ?_⟩
    ext y
    exact ⟨fun h => hOK.le ⟨h, y.2⟩, fun h => (hOK.ge h).1⟩
  have hZ := isTopologicalManifoldWithBoundary_zeros hg hreg hZc
  have hK := hZ.of_isOpenEmbedding hi
  have hKb : manifoldInterior 2 K = univ := compl_empty_iff.1 <| by
    ext y
    rw [← manifoldBoundary, ← mem_manifoldBoundary_iff_of_isOpenEmbedding hi,
      show manifoldBoundary 2 Z = ∅ from manifoldBoundary_zeros_eq_empty hg hreg]
    simp
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : ConnectedSpace K :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 (show x ∈ Z from hx))
  have := hK.locallyPathConnectedSpace
  have : PathConnectedSpace K := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SimplyConnectedSpace K := simply_connected_iff_loops_nullhomotopic.2
    ⟨inferInstance, fun a p => homotopic_refl_of_nullhomotopic_circleCurve <| by
      obtain ⟨F, hF, hFZ, hFp⟩ := (nullhomotopic_iff_exists_disc (Z := Z)
        ⟨fun u => ⟨(p.circleCurve u : N), hKZ (p.circleCurve u).2⟩,
          (continuous_subtype_val.comp p.circleCurve.continuous).subtype_mk _⟩).1 (hnull _)
      refine (nullhomotopic_iff_exists_disc (Z := K) p.circleCurve).2
        ⟨F, hF, mapsTo_iff_image_subset.2 ?_, hFp⟩
      have h1 : F (1 : ℂ) ∈ F '' closedBall 0 1 := mem_image_of_mem F (by simp)
      have h2 : F (1 : ℂ) ∈ K := by
        have h := hFp 1
        rw [Circle.coe_one] at h
        rw [h]
        exact (p.circleCurve 1).2
      rw [show K = connectedComponentIn Z (F 1) from connectedComponentIn_eq h2]
      exact ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hF).subset_connectedComponentIn
        h1 hFZ.image_subset⟩
  exact nonempty_homeomorph_sphere_of_simplyConnected hKb

end WaldhausenSphere
