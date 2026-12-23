/-
The surfaces of a piece behind an inner torus, seen in the manifold.
-/
import Canon.Bridge.Proofs.SmithConjecture.Downstairs.SmoothSide
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces
import Canon.Manifold3.TorusDecomposition.Proofs.Setup

/-!
# Surfaces of pieces

A closed connected set `C` with an inner torus as its frontier is injective on fundamental groups:
it can be pushed along a collar of the torus into its inside, which is relatively clopen in the
complement of the torus, and that complement is injective.  So a closed two-sided injective surface
inside `C` is one in the manifold.

## Main results

* `SmithConjecture.isPi1Injective_piece`: the piece is injective on fundamental groups.
* `SmithConjecture.piece_surface_image`: its surfaces are surfaces of the manifold.
-/

open Set Function Filter Topology NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace SmithConjecture

/-- Pushing along a collar of a closed set keeps a set on one side of it homotopic to its part off
the closed set. -/
theorem exists_push {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] {c : Y × ℝ → X} (hc : IsOpenEmbedding c) {C F : Set X} {s : ℝ}
    (hs : s * s = 1) (hside : ∀ p, c p ∈ C ↔ 0 ≤ s * p.2) (hF : (range fun y => c (y, 0)) = F) :
    ∃ ψ : C(C, ↥(C \ F)), (ContinuousMap.id C).Homotopic
      ((⟨fun z => ⟨z.1, z.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(C \ F), C)).comp ψ) := by
  subst hF
  let b : ℝ → ℝ := fun t => max 0 (1 - |t|) / 2
  let step : ℝ × Y × ℝ → X := fun q => c (q.2.1, q.2.2 + s * q.1 * b q.2.2)
  let h : ℝ × X → X := extend (Prod.map id c) step Prod.snd
  have hce : IsOpenEmbedding (Prod.map id c : ℝ × Y × ℝ → ℝ × X) :=
    IsOpenEmbedding.id.prodMap hc
  have hon : ∀ (u : ℝ) p, h (u, c p) = c (p.1, p.2 + s * u * b p.2) := fun u p =>
    hce.injective.extend_apply step Prod.snd (u, p)
  have hband : IsClosed (c '' {p | |p.2| ≤ 1}) := by
    rw [show {p : Y × ℝ | |p.2| ≤ 1} = univ ×ˢ Icc (-1 : ℝ) 1 by ext p; simp [abs_le]]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hoff : ∀ u x, x ∉ c '' {p | |p.2| ≤ 1} → h (u, x) = x := fun u x hx => by
    by_cases hxc : x ∈ range c
    · obtain ⟨p, rfl⟩ := hxc
      have : (1 : ℝ) < |p.2| := not_le.1 fun e => hx ⟨p, e, rfl⟩
      rw [hon, show b p.2 = 0 by simp [b, this.le]]
      simp
    · exact extend_apply' step Prod.snd _ fun ⟨q, e⟩ => hxc ⟨q.2, congrArg Prod.snd e⟩
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun ⟨u, x⟩ => by
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [show (u, c p) = Prod.map id c (u, p) from rfl, ← hce.continuousAt_iff,
        show h ∘ Prod.map id c = step from funext fun q => hce.injective.extend_apply _ _ q]
      exact (hc.continuous.comp (by fun_prop)).continuousAt
    · exact continuousAt_snd.congr (eventually_of_mem
        ((hband.isOpen_compl.preimage continuous_snd).mem_nhds
          fun hx' => hx (image_subset_range _ _ hx')) fun q hq => (hoff q.1 q.2 hq).symm)
  have hb : ∀ t, 0 ≤ b t := fun t => by positivity
  have hstay : ∀ u : ℝ, 0 ≤ u → ∀ x ∈ C, h (u, x) ∈ C := fun u hu x hx => by
    by_cases hxc : x ∈ range c
    · obtain ⟨p, rfl⟩ := hxc
      rw [hon, hside, show s * (p.2 + s * u * b p.2) = s * p.2 + u * b p.2 * (s * s) by ring, hs]
      nlinarith [(hside p).1 hx, mul_nonneg hu (hb p.2)]
    · rwa [hoff u x fun hx' => hxc (image_subset_range _ _ hx')]
  have hend : ∀ x ∈ C, h (1, x) ∈ C \ range fun y => c (y, 0) := fun x hx => by
    refine ⟨hstay 1 zero_le_one x hx, ?_⟩
    rintro ⟨y, hy : c (y, 0) = h (1, x)⟩
    by_cases hxc : x ∈ range c
    · obtain ⟨p, rfl⟩ := hxc
      rw [hon] at hy
      have h0 : 0 = s * (p.2 + s * 1 * b p.2) := by
        have h2 := congrArg Prod.snd (hc.injective hy)
        simp only at h2
        rw [← h2]
        simp
      rw [show s * (p.2 + s * 1 * b p.2) = s * p.2 + b p.2 * (s * s) by ring, hs] at h0
      have hp := (hside p).1 hx
      have hpb : b p.2 = 0 := by linarith [hb p.2]
      have ht : s * p.2 = 0 := by linarith
      have hs0 : s ≠ 0 := fun e => by simp [e] at hs
      simp [b, (mul_eq_zero.1 ht).resolve_left hs0] at hpb
    · rw [hoff 1 x fun hx' => hxc (image_subset_range _ _ hx')] at hy
      exact hxc ⟨_, hy⟩
  refine ⟨⟨fun z => ⟨h (1, z.1), hend z.1 z.2⟩,
    (hcont.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩, ⟨{
      toFun := fun q => ⟨h ((q.1 : ℝ), q.2.1), hstay _ q.1.2.1 _ q.2.2⟩
      continuous_toFun := (hcont.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun z => Subtype.ext ?_
      map_one_left := fun z => Subtype.ext ?_ }⟩⟩
  · show h (((0 : I) : ℝ), z.1) = z.1
    by_cases hzc : z.1 ∈ range c
    · obtain ⟨p, hp⟩ := hzc
      rw [← hp, hon]
      simp
    · exact hoff _ _ fun hz' => hzc (image_subset_range _ _ hz')
  · show h (((1 : I) : ℝ), z.1) = h (1, z.1)
    simp

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {F C : Set M}

/-- **A piece behind an inner torus is injective on fundamental groups.** -/
theorem isPi1Injective_piece (hF : IsInnerTorus F) (hC : IsClosed C) (hCp : IsPreconnected C)
    (hfr : frontier C = F) : Canon.IsPi1Injective C := by
  obtain ⟨⟨c, hc, -, hcF⟩, hinj⟩ := hF
  have hFC : F ⊆ C := hfr ▸ hC.frontier_subset
  have hFcl : IsClosed F := hfr ▸ isClosed_frontier
  have hint : C \ F = interior C := by rw [← hfr, self_sdiff_frontier]
  have hmem : ∀ (y : Circle × Circle) t, c (y, t) ∈ F ↔ t = 0 := fun y t => by
    rw [← hcF]
    exact ⟨fun ⟨y', e⟩ => (congrArg Prod.snd (hc.injective e)).symm, fun e => e ▸ mem_range_self y⟩
  -- the inside is relatively clopen off the torus
  have hclopen : IsClopen (Subtype.val ⁻¹' C : Set ↥Fᶜ) := by
    refine ⟨hC.preimage continuous_subtype_val, ?_⟩
    convert isOpen_interior.preimage (continuous_subtype_val (p := (· ∈ Fᶜ))) using 1
    ext z
    rw [mem_preimage, mem_preimage, ← hint]
    exact ⟨fun hz => ⟨hz, z.2⟩, And.left⟩
  -- the piece is the torus, or lies on one side of the collar
  obtain he | hne := (interior C).eq_empty_or_nonempty
  · rwa [← hC.closure_eq, closure_eq_interior_union_frontier, he, empty_union, hfr]
  obtain ⟨s, hs, hsC⟩ := exists_band_sign hc hcF hC hCp hfr hne
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hside : ∀ p, c p ∈ C ↔ 0 ≤ s * p.2 := fun p => hsC p.1 p.2
  obtain ⟨ψ, hψ⟩ := exists_push hc hss hside hcF
  -- the inside is injective
  let φ : Circle × Circle ≃ₜ F :=
    ((hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph).trans
      (Homeomorph.setCongr hcF)
  have hk : IsOpenEmbedding fun p : (univ : Set (F × ℝ)) => c (φ.symm p.1.1, p.1.2) :=
    hc.comp ((φ.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id).comp
      isOpen_univ.isOpenEmbedding_subtypeVal)
  have hcompl := Canon.injective_map_compl_of_collar hFcl
    (fun y O hO => (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
      (n := 3)).exists_simplyConnected_nhds_of_isOpenEmbedding IsOpenEmbedding.id y O hO)
    hinj isOpen_univ (fun _ => trivial) (fun _ _ _ _ => trivial) hk
    (fun z => congrArg Subtype.val (φ.apply_symm_apply z))
  let inside : C(↥(C \ F), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let L : Set ↥Fᶜ := Subtype.val ⁻¹' C
  let k : C(↥(C \ F), L) := ⟨fun w => ⟨⟨w.1, w.2.2⟩, w.2.1⟩, by fun_prop⟩
  let k' : C(L, ↥(C \ F)) := ⟨fun w => ⟨w.1.1, w.2, w.1.2⟩, by fun_prop⟩
  have hinside : ∀ z, Injective (FundamentalGroup.map inside z) := fun z => by
    intro u v huv
    refine (Canon.fundamentalGroup_map_injective_of_comp (g := k')
      (Canon.fundamentalGroup_map_id_injective _) : Injective (FundamentalGroup.map k z)) ?_
    refine (Canon.bijective_map_val_of_connectedComponent_subset (L := L) (x := (k z).1) (k z).2
      (hclopen.connectedComponent_subset (k z).2)).1 (hcompl (k z).1 ?_)
    let valF : C(↥Fᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let valL : C(L, ↥Fᶜ) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := fun q => (Canon.fundamentalGroup_map_comp_apply (valF.comp valL) k z q).trans
      (Canon.fundamentalGroup_map_comp_apply valF valL (k z) _)
    exact (he u).symm.trans (huv.trans (he v))
  let val : C(C, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let incl : C(↥(C \ F), C) := ⟨fun z => ⟨z.1, z.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  intro x
  have hψinj : Injective (FundamentalGroup.map ψ x) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := incl)
      (Canon.fundamentalGroup_map_injective_of_homotopic hψ
        (Canon.fundamentalGroup_map_id_injective x))
  refine Canon.fundamentalGroup_map_injective_of_homotopic
    (show (inside.comp ψ).Homotopic val from ?_) fun u v huv => ?_
  · exact ((ContinuousMap.Homotopic.refl val).comp hψ).symm
  · rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv
    exact hψinj (hinside _ huv)

variable [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) C]
  [IsManifold (𝓡∂ 3) ∞ C]

/-- **The surfaces of a piece are surfaces of the manifold.** A closed two-sided injective surface
in the interior of a piece behind an inner torus is one in the manifold. -/
theorem piece_surface_image (hF : IsInnerTorus F) (hC : IsClosed C) (hCp : IsPreconnected C)
    (hfr : frontier C = F) (hbd : Canon.manifoldBoundary 3 C = Subtype.val ⁻¹' F)
    (hCb : Disjoint C (Canon.manifoldBoundary 3 M))
    (hvs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (Subtype.val : C → M))
    (hvb : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : C → M) x)) {S : Set C}
    (hS : Canon.IsSmoothTwoSidedSurface S) (hSb : S ∩ Canon.manifoldBoundary 3 C = ∅)
    (hSi : Canon.IsPi1Injective S) :
    Canon.IsSmoothTwoSidedSurface (Subtype.val '' S) ∧
      Canon.IsPi1Injective (Subtype.val '' S : Set M) ∧
        Subtype.val '' S ∩ Canon.manifoldBoundary 3 M = ∅ := by
  classical
  refine ⟨?_, ?_, disjoint_iff_inter_eq_empty.1
    (hCb.mono_left (Subtype.coe_image_subset C S))⟩
  · obtain ⟨hScl, U, f, hU, hf, hSeq, hreg⟩ := hS
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
    have hint : interior C = C \ F := by rw [← hfr, self_sdiff_frontier]
    let g : M → ℝ := fun y => if hy : y ∈ C then f ⟨y, hy⟩ else 0
    have hg : ∀ z : C, g z = f z := fun z => dif_pos z.2
    have hzint : ∀ z : C, (z : M) ∈ interior C → (𝓡∂ 3).IsInteriorPoint z := fun z hz => by
      refine not_not.1 fun hnot => ?_
      have hzb : z ∈ Canon.manifoldBoundary 3 C := by
        rw [Canon.manifoldBoundary_eq_boundary]
        exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint z).2 hnot
      rw [hbd] at hzb
      rw [hint] at hz
      exact hz.2 hzb
    have hW : IsOpen (O ∩ interior C) := hO.inter isOpen_interior
    have hsmooth : ∀ z : C, z ∈ U → (z : M) ∈ interior C →
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g z := fun z hz hzi => by
      have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        (hzint z hzi) (Eventually.of_forall fun w => hvs w) (hvb z)
      have hz' : hloc.localInverse (z : M) = z := hloc.localInverse_left_inv hloc.localInverse_mem_target
      have h1 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (f ∘ hloc.localInverse) (z : M) := by
        refine ContMDiffAt.comp (I' := 𝓡∂ 3) (z : M) ?_ hloc.localInverse_contMDiffAt
        rw [hz']
        exact hf.contMDiffAt (hU.mem_nhds hz)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hloc.localInverse_eventuallyEq_right] with w hw
      show g w = f (hloc.localInverse w)
      conv_lhs => rw [← show (hloc.localInverse w : M) = w from hw]
      exact hg _
    refine ⟨hC.isClosedEmbedding_subtypeVal.isClosedMap S hScl, O ∩ interior C, g, hW,
      fun y hy => ?_, ?_, ?_⟩
    · have hyC : y ∈ C := interior_subset hy.2
      exact (hsmooth ⟨y, hyC⟩ (hOU ▸ hy.1) hy.2).contMDiffWithinAt
    · ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hSeq] at hz
        refine ⟨⟨hOU.symm.subset hz.1, ?_⟩, (hg z).trans hz.2⟩
        rw [hint]
        exact ⟨z.2, fun hzF => eq_empty_iff_forall_notMem.1 hSb z
          ⟨hSeq ▸ hz, hbd ▸ hzF⟩⟩
      · rintro ⟨hy, hy0⟩
        refine ⟨⟨y, interior_subset hy.2⟩, ?_, rfl⟩
        rw [hSeq]
        exact ⟨hOU ▸ hy.1, (hg ⟨y, interior_subset hy.2⟩).symm.trans hy0⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v, -, hv0⟩ := hreg z hz
      rw [hSeq] at hz
      have hzi : (z : M) ∈ interior C := by
        rw [hint]
        exact ⟨z.2, fun hzF => eq_empty_iff_forall_notMem.1 hSb z ⟨hSeq ▸ hz, hbd ▸ hzF⟩⟩
      refine ⟨mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : C → M) z v, fun hb => ?_, fun h0 => hv0 ?_⟩
      · refine absurd ?_ (disjoint_left.1 hCb z.2)
        rwa [Canon.manifoldBoundary_eq_boundary]
      · rw [show f = g ∘ (Subtype.val : C → M) from funext fun w => (hg w).symm,
          mfderiv_comp z ((hsmooth z hz.1 hzi).mdifferentiableAt (by simp))
            ((hvs z).mdifferentiableAt (by simp))]
        exact h0
  · let e : S ≃ₜ ↥(Subtype.val '' S : Set M) := IsEmbedding.subtypeVal.homeomorphImage S
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    intro u v huv
    obtain ⟨u, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e z).2 u
    obtain ⟨v, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e z).2 v
    refine congrArg _ (hSi z (isPi1Injective_piece hF hC hCp hfr z.1 ?_))
    have he := fun q => ((Canon.fundamentalGroup_map_comp_apply
        (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M))
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S, C)) z q).symm.trans
      (Canon.fundamentalGroup_map_comp_apply
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Subtype.val '' S : Set M), M))
        (e : C(S, ↥(Subtype.val '' S : Set M))) z q))
    exact (he u).trans (huv.trans (he v).symm)

end SmithConjecture

end
