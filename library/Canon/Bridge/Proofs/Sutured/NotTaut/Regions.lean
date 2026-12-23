/-
Euler characteristics of the regions of a function with regular zeros on the boundary.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.CutSurfaceComplexity
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Bridge.Proofs.Sutured.NotTaut.Splice
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.LevelSplit

/-!
# Regions of the boundary

The region `v ≤ 0` of a function with regular zeros on the boundary is, up to homotopy, the zero
level of a regular height that is straight with values `v` and positive deeper down.  So it has
an Euler characteristic, and a connected region with two circles in its frontier has one that is
not positive.  Cutting along regular zeros adds Euler characteristics.

## Main results

* `Sutured.NotTaut.IsCollar.exists_hasEulerChar_sublevel`: the regions have Euler
  characteristics.
* `Sutured.NotTaut.IsCollar.exists_hasEulerChar_nonpos`: two frontier circles make it nonpositive.
* `Sutured.NotTaut.IsCollar.hasEulerChar_add`: additivity along regular zeros.
-/

open Set Filter Function Manifold Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- A part closed and open in a closed set with an Euler characteristic has one. -/
theorem exists_hasEulerChar_of_isClopen {X : Type} [TopologicalSpace X] {S U : Set X}
    (hUS : U ⊆ S) (hU : IsClopen (Subtype.val ⁻¹' U : Set S)) {a : ℤ}
    (ha : Canon.HasEulerChar S a) : ∃ χ, Canon.HasEulerChar U χ := by
  have : IsEmpty ↥((Subtype.val ⁻¹' U : Set S) ∩ (Subtype.val ⁻¹' U)ᶜ) :=
    (isEmpty_subtype _).2 fun x hx => hx.2 hx.1
  obtain ⟨χ, hχ⟩ := ha.exists_of_cover hU.isOpen hU.compl.isOpen (union_compl_self _)
    Canon.hasEulerChar_of_isEmpty
  exact ⟨χ, hχ.of_homeomorph ((Canon.interSubtypeHomeomorph S U).trans
    (Homeomorph.setCongr (inter_eq_right.2 hUS)))⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {v : (𝓡∂ 3).boundary M → ℝ}

/-- A regular height whose zero level stands for the region `v ≤ 0`. -/
theorem IsCollar.exists_regionHeight (hc : IsCollar c) (o : Manifold.Orientation (𝓡∂ 3) M)
    (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v)
    (hreg : ∀ y, v y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) v y ≠ 0) :
    ∃ H : M → ℝ, IsRegularHeight H ∧ (∀ y : (𝓡∂ 3).boundary M, H y = v y) ∧
      ∀ U ⊆ H ⁻¹' {0}, IsClopen (Subtype.val ⁻¹' U : Set ↥(H ⁻¹' {0})) →
        ∃ (V : Set ((𝓡∂ 3).boundary M)) (χ : ℤ), V ⊆ {y | v y ≤ 0} ∧
          IsClopen (Subtype.val ⁻¹' V : Set {y | v y ≤ 0}) ∧
          (∀ y, v y = 0 → (y ∈ V ↔ (y : M) ∈ U)) ∧ Canon.HasEulerChar V χ ∧
          Canon.HasEulerChar U χ := by
  have hG : IsRegularHeight (fun _ : M => (1 : ℝ)) :=
    ⟨contMDiff_const, fun _ h => absurd h one_ne_zero⟩
  obtain ⟨H, hH, hHv, hsplit⟩ := hc.exists_splice o hG (u := fun _ => 1)
    ⟨1, one_pos, fun _ _ => rfl⟩ hv hreg fun _ h => absurd h one_ne_zero
  refine ⟨H, hH, hHv.apply_boundary hc, fun U hU hUc => ?_⟩
  obtain ⟨U', V, χ₁, χ₂, hU', -, hVW, hVc, hy, -, h₁, h₂, h₁₂⟩ := hsplit U hU hUc
  have hempty : U' = ∅ := eq_empty_of_subset_empty fun x hx => by simpa using hU' hx
  subst hempty
  obtain rfl : χ₁ = 0 := h₁.unique Canon.hasEulerChar_of_isEmpty
  rw [zero_add] at h₁₂
  have he : {y : (𝓡∂ 3).boundary M | 1 * v y ≤ 0} = {y | v y ≤ 0} := by simp
  refine ⟨V, χ₂, he ▸ hVW, ?_, hy, h₂, h₁₂⟩
  exact hVc.preimage (Homeomorph.setCongr he.symm).continuous

/-- A region has an Euler characteristic if each of its points has a zero in its component. -/
theorem IsCollar.exists_hasEulerChar_sublevel (hc : IsCollar c)
    (o : Manifold.Orientation (𝓡∂ 3) M) (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v)
    (hreg : ∀ y, v y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) v y ≠ 0)
    (hmeet : ∀ y, v y ≤ 0 → ∃ z ∈ connectedComponentIn {y | v y ≤ 0} y, v z = 0) :
    ∃ χ, Canon.HasEulerChar {y | v y ≤ 0} χ := by
  obtain ⟨H, -, hHv, hsplit⟩ := hc.exists_regionHeight o hv hreg
  obtain ⟨V, χ, hVW, hVc, hy, hχ, -⟩ := hsplit _ subset_rfl
    (by simp only [Subtype.coe_preimage_self]; exact isClopen_univ)
  suffices he : V = {y | v y ≤ 0} from ⟨χ, he ▸ hχ⟩
  refine hVW.antisymm fun y hy0 => ?_
  obtain ⟨z, hz, hz0⟩ := hmeet y hy0
  have hpre := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_connectedComponentIn (x := y) (F := {y | v y ≤ 0}))
  have hsub := connectedComponentIn_subset {y | v y ≤ 0} y
  exact (isPreconnected_range (continuous_inclusion hsub)).subset_isClopen hVc
    ⟨inclusion hsub ⟨z, hz⟩, mem_range_self _, (hy z hz0).2 ((hHv z).trans hz0)⟩
    (mem_range_self (⟨y, mem_connectedComponentIn hy0⟩ :
      connectedComponentIn {y | v y ≤ 0} y))

/-- A connected region whose frontier has two parts has an Euler characteristic that is not
positive. -/
theorem IsCollar.exists_hasEulerChar_nonpos (hc : IsCollar c)
    (o : Manifold.Orientation (𝓡∂ 3) M) (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v)
    (hreg : ∀ y, v y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) v y ≠ 0)
    (hconn : IsPreconnected {y | v y ≤ 0}) {A : Set ((𝓡∂ 3).boundary M)} (hA : IsOpen A)
    (hA' : IsClosed ({y | v y = 0} ∩ A)) {y₀ y₁ : (𝓡∂ 3).boundary M} (h₀ : v y₀ = 0)
    (h₀A : y₀ ∈ A) (h₁ : v y₁ = 0) (h₁A : y₁ ∉ A) :
    ∃ χ, Canon.HasEulerChar {y | v y ≤ 0} χ ∧ χ ≤ 0 := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨H, hH, hHv, hsplit⟩ := hc.exists_regionHeight o hv hreg
  have hS := hH.isSmoothTwoSidedSurface
  have hb : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  set C := connectedComponentIn (H ⁻¹' {0}) (y₀ : M)
  have hy₀ : (y₀ : M) ∈ H ⁻¹' {0} := (hHv y₀).trans h₀
  have hCsub : C ⊆ H ⁻¹' {0} := connectedComponentIn_subset _ _
  obtain ⟨hC, hC'⟩ := hS.isClosed_component (y₀ : M)
  have hCc : IsClopen (Subtype.val ⁻¹' C : Set ↥(H ⁻¹' {0})) := by
    refine ⟨hC.preimage continuous_subtype_val, ?_⟩
    have : (Subtype.val ⁻¹' C : Set ↥(H ⁻¹' {0})) = (Subtype.val ⁻¹' (H ⁻¹' {0} \ C))ᶜ := by
      ext x
      simp
    rw [this]
    exact (hC'.preimage continuous_subtype_val).isOpen_compl
  obtain ⟨V, χ, hVW, hVc, hy, hχ, hχC⟩ := hsplit C hCsub hCc
  have hV : V = {y | v y ≤ 0} := hVW.antisymm fun y hy0 => by
    have := isPreconnected_iff_preconnectedSpace.1 hconn
    exact isPreconnected_univ.subset_isClopen hVc
      ⟨⟨y₀, h₀.le⟩, trivial, (hy y₀ h₀).2 (mem_connectedComponentIn hy₀)⟩
      (mem_univ (⟨y, hy0⟩ : {y | v y ≤ 0}))
  have hy₁ : (y₁ : M) ∈ C := (hy y₁ h₁).1 (hV ▸ (h₁.le : v y₁ ≤ 0))
  have hCS : Canon.IsSmoothTwoSidedSurface C := hS.component (y₀ : M)
  obtain ⟨g, b, -, hgb, hχ'⟩ := NormalSurfaces.Haken.Hierarchy.exists_isSurfaceOfType
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace (M := M) ⟨o⟩) hCS
    (isConnected_connectedComponentIn_iff.2 hy₀)
    ⟨y₀, mem_connectedComponentIn hy₀, hb.superset y₀.2⟩
  refine ⟨χ, hV ▸ hχ, ?_⟩
  -- two boundary components
  obtain ⟨σ⟩ := hgb.boundaryComponents
  let f : Canon.manifoldBoundary 2 C → {y : (𝓡∂ 3).boundary M | v y = 0} := fun x =>
    ⟨⟨(x.1 : M), hb.subset ((hCS.mem_boundary_iff x.1).1 x.2)⟩,
      (hHv _).symm.trans (hCsub x.1.2)⟩
  have hf : Continuous f :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hAc : IsClopen (f ⁻¹' (Subtype.val ⁻¹' A)) := by
    refine IsClopen.preimage ⟨?_, hA.preimage continuous_subtype_val⟩ hf
    have he : (Subtype.val ⁻¹' A : Set {y : (𝓡∂ 3).boundary M | v y = 0}) =
        Subtype.val ⁻¹' ({y | v y = 0} ∩ A) := Set.ext fun x => (and_iff_right x.2).symm
    rw [he]
    exact hA'.preimage continuous_subtype_val
  let w₀ : Canon.manifoldBoundary 2 C := ⟨⟨y₀, mem_connectedComponentIn hy₀⟩,
    (hCS.mem_boundary_iff _).2 (hb.superset y₀.2)⟩
  let w₁ : Canon.manifoldBoundary 2 C := ⟨⟨y₁, hy₁⟩, (hCS.mem_boundary_iff _).2 (hb.superset y₁.2)⟩
  have hne : σ (ConnectedComponents.mk w₀) ≠ σ (ConnectedComponents.mk w₁) := fun he => by
    have hw : w₁ ∈ connectedComponent w₀ :=
      ConnectedComponents.coe_eq_coe'.1 (σ.injective he).symm
    exact h₁A (isPreconnected_connectedComponent.subset_isClopen hAc
      ⟨w₀, mem_connectedComponent, h₀A⟩ hw : f w₁ ∈ Subtype.val ⁻¹' A)
  have hb2 : 2 ≤ b := by
    have := Fintype.one_lt_card_iff.2 ⟨_, _, hne⟩
    simp only [Fintype.card_fin] at this
    omega
  rw [hχC.unique hχ', Canon.surfaceEulerChar]
  omega

/-- **Additivity.**  A compact piece of the boundary that holds the zeros of a regular function
in its interior has the sum of the Euler characteristics of its two sides. -/
theorem IsCollar.hasEulerChar_add (hc : IsCollar c) (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v)
    {K : Set ((𝓡∂ 3).boundary M)} (hK : IsClosed K) (hKi : ∀ y ∈ K, v y = 0 → y ∈ interior K)
    (hreg : ∀ y ∈ K, v y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) v y ≠ 0) {a b : ℤ}
    (ha : Canon.HasEulerChar ↥(K ∩ {y | v y ≤ 0}) a)
    (hb : Canon.HasEulerChar ↥(K ∩ {y | 0 ≤ v y}) b) : Canon.HasEulerChar K (a + b) := by
  have := compactSpace_boundary (M := M)
  have hinj := hc.isOpenEmbedding.injective
  obtain ⟨P, _, _, _, _, ι, hι⟩ := EndFlow.exists_interiorModel M
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : SecondCountableTopology P := hι.isOpenEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) P
  -- the function carried into the manifold
  let ext₀ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → ℝ := fun p =>
    (1 - Real.smoothTransition (halfLineCoord p.1 - 1)) * v p.2
  have hext : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ ext₀ :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const))).contMDiff.comp
        (contMDiff_halfLineCoord.comp contMDiff_fst)).mul (hv.comp contMDiff_snd)
  have hV : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (extend c ext₀ 0) :=
    Manifold.contMDiff_extend_zero hc.isLocalDiffeomorph hinj hext
      ((isCompact_halfLineCoord_le 2).prod isCompact_univ) fun p hp => by
        have : 2 < halfLineCoord p.1 := not_le.1 fun h => hp ⟨h, mem_univ _⟩
        simp [ext₀,
          Real.smoothTransition.one_of_one_le (show 1 ≤ halfLineCoord p.1 - 1 by linarith)]
  have hVc : ∀ p, halfLineCoord p.1 ≤ 1 → extend c ext₀ 0 (c p) = v p.2 := fun p hp => by
    rw [hinj.extend_apply]
    simp [ext₀, Real.smoothTransition.zero_of_nonpos (show halfLineCoord p.1 - 1 ≤ 0 by linarith)]
  -- the copy at depth one half
  set m : EuclideanHalfSpace 1 := halfLineMk (1 / 2)
  have hm : halfLineCoord m = 1 / 2 := halfLineCoord_mk_of_nonneg (by norm_num)
  have hint : ∀ y, c (m, y) ∈ range ι := fun y => by
    rw [hι.range_eq, ← hc.depth_pos_iff, hc.depth_apply (by rw [hm]; norm_num), hm]
    norm_num
  let φ : (𝓡∂ 3).boundary M → P := fun y => (hint y).choose
  have hφ : ∀ y, ι (φ y) = c (m, y) := fun y => (hint y).choose_spec
  have hφc : IsEmbedding φ := by
    refine IsEmbedding.of_comp ?_ hι.isOpenEmbedding.continuous ?_
    · rw [hι.isOpenEmbedding.isInducing.continuous_iff, show ι ∘ φ = fun y => c (m, y) from
        funext hφ]
      exact hc.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)
    · rw [show ι ∘ φ = fun y => c (m, y) from funext hφ]
      exact hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkRight m)
  let O : Set P := ι ⁻¹' (c '' {p | 0 < halfLineCoord p.1 ∧ halfLineCoord p.1 < 1 ∧
    p.2 ∈ interior K})
  have hbox : IsOpen {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M |
      0 < halfLineCoord p.1 ∧ halfLineCoord p.1 < 1 ∧ p.2 ∈ interior K} :=
    (isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_fst)).inter
      ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
        (isOpen_interior.preimage continuous_snd))
  have hO : IsOpen O :=
    (hc.isOpenEmbedding.isOpenMap _ hbox).preimage hι.isOpenEmbedding.continuous
  let F : P → ℝ := fun x => depth c (ι x) - 1 / 2
  let s : P → ℝ := fun x => extend c ext₀ 0 (ι x)
  have hsφ : ∀ y, s (φ y) = v y := fun y => by
    simp only [s, hφ]
    exact hVc _ (by show halfLineCoord m ≤ 1; rw [hm]; norm_num)
  have hFφ : ∀ y, F (φ y) = 0 := fun y => by
    simp only [F, hφ]
    rw [hc.depth_apply (show halfLineCoord m ≤ 1 by rw [hm]; norm_num), hm, sub_self]
  have himg : ∀ (S : Set ((𝓡∂ 3).boundary M)) (k : ℤ),
      Canon.HasEulerChar S k ↔ Canon.HasEulerChar ↥(φ '' S) k := fun S k =>
    ⟨fun h => h.of_homeomorph (hφc.homeomorphImage S),
      fun h => h.of_homeomorph (hφc.homeomorphImage S).symm⟩
  have hKc : IsCompact K := hK.isCompact
  have hclosed : ∀ {S : Set ℝ}, IsClosed S → IsClosed (φ '' (K ∩ v ⁻¹' S)) := fun hS =>
    ((hKc.inter_right (hS.preimage hv.continuous)).image hφc.continuous).isClosed
  have hsplit : Canon.Sutured.IsLevelSplit (φ '' K) (φ '' (K ∩ v ⁻¹' Iic 0))
      (φ '' (K ∩ v ⁻¹' Ici 0)) O F s := by
    refine ⟨hO, (hc.contMDiff_depth.comp hι.contMDiff).sub contMDiff_const,
      hV.comp hι.contMDiff, hKc.image hφc.continuous, hclosed isClosed_Iic, hclosed isClosed_Ici,
      ?_, ?_, fun x hx => ?_, fun x _ hxT => ?_, fun x _ hxT => ?_, fun x hx => ?_⟩
    · rw [← image_union, ← inter_union_distrib_left, ← preimage_union, Iic_union_Ici,
        preimage_univ, inter_univ]
    · rintro x ⟨⟨y, ⟨hy, hy0⟩, rfl⟩, ⟨y', ⟨-, hy1⟩, he⟩⟩
      obtain rfl := hφc.injective he
      exact ⟨(m, y'), ⟨(show 0 < halfLineCoord m by rw [hm]; norm_num),
        (show halfLineCoord m < 1 by rw [hm]; norm_num),
        hKi y' hy (le_antisymm hy0 hy1)⟩, (hφ y').symm⟩
    · obtain ⟨p, ⟨hp0, hp1, hpK⟩, hpx⟩ := hx
      refine ⟨?_, fun h => ⟨p.2, interior_subset hpK, hι.isOpenEmbedding.injective ?_⟩⟩
      · rintro ⟨y, -, rfl⟩
        exact hFφ y
      · simp only [F, ← hpx, hc.depth_apply hp1.le, sub_eq_zero] at h
        rw [hφ, ← hpx, show p = (m, p.2) from Prod.ext (halfLine_ext (h.trans hm.symm)) rfl]
    · obtain ⟨y, hy, rfl⟩ := hxT
      rw [hsφ]
      exact ⟨fun ⟨y', ⟨_, h⟩, he⟩ => hφc.injective he ▸ h, fun h => ⟨y, ⟨hy, h⟩, rfl⟩⟩
    · obtain ⟨y, hy, rfl⟩ := hxT
      rw [hsφ]
      exact ⟨fun ⟨y', ⟨_, h⟩, he⟩ => hφc.injective he ▸ h, fun h => ⟨y, ⟨hy, h⟩, rfl⟩⟩
    · obtain ⟨⟨y, ⟨hy, hy0⟩, rfl⟩, ⟨y', ⟨-, hy1⟩, he⟩⟩ := hx
      obtain rfl := hφc.injective he
      have hv0 : v y' = 0 := le_antisymm hy0 hy1
      -- the pair of derivatives in the collar
      let p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M := (m, y')
      let fV : M → ℝ × ℝ := fun z => (extend c ext₀ 0 z, depth c z - 1 / 2)
      have hfV : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) ∞ fV :=
        hV.prodMk_space (hc.contMDiff_depth.sub contMDiff_const)
      have hev : fV ∘ c =ᶠ[𝓝 p] fun q => (v q.2, halfLineCoord q.1 - 1 / 2) := by
        filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
          continuous_const).mem_nhds (show halfLineCoord m < 1 by rw [hm]; norm_num)] with q hq
        simp only [fV, comp_apply, hVc q (le_of_lt hq), hc.depth_apply (le_of_lt hq)]
      obtain ⟨w, hw⟩ : ∃ w, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) v y' w ≠ (0 : ℝ) := by
        by_contra! hall
        exact hreg y' hy hv0 (ContinuousLinearMap.ext hall)
      intro t
      let a₁ : ℝ := (show ℝ × ℝ from t).1 / (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) v y' w)
      let z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
        ((show ℝ × ℝ from t).2 • halfLineInward, a₁ • w)
      have hfst : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 1)
          (Prod.fst : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → EuclideanHalfSpace 1) p
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) :=
        hasMFDerivAt_fst p
      have hsnd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2)
          (Prod.snd : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M) p
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) :=
        hasMFDerivAt_snd p
      have hd1 := ((hv y').mdifferentiableAt (by simp)).hasMFDerivAt.comp p hsnd
      have hd2 := ((Manifold.hasMFDerivAt_halfLineCoord p.1).comp p hfst).sub
        (hasMFDerivAt_const (1 / 2 : ℝ) p)
      have hd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
          (fun q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M =>
            (v q.2, halfLineCoord q.1 - 1 / 2)) p _ :=
        ⟨hd1.1.prodMk hd2.1, hd1.2.prodMk hd2.2⟩
      have hcomp : mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) (fV ∘ c) p z = t := by
        rw [hev.mfderiv_eq, hd.mfderiv]
        refine Prod.ext ?_ ?_
        · show (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) v y' (a₁ • w) : ℝ) = (show ℝ × ℝ from t).1
          rw [map_smul]
          exact div_mul_cancel₀ (G₀ := ℝ) _ hw
        · show ((show ℝ × ℝ from t).2 • halfLineInward : EuclideanSpace ℝ (Fin 1)) 0 - 0 =
            (show ℝ × ℝ from t).2
          simp [Manifold.halfLineInward_apply]
      have hcomp' := (mfderiv_comp_apply p ((hfV _).mdifferentiableAt (by simp))
        ((hc.isLocalDiffeomorph.contMDiff p).mdifferentiableAt (by simp)) z).symm.trans hcomp
      obtain ⟨z', hz'⟩ := (hι.derivEquiv (φ y')).surjective
        (show TangentSpace (𝓡∂ 3) (ι (φ y')) from mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p z)
      refine ⟨z', ?_⟩
      have h := mfderiv_comp_apply (φ y') (g := fV) ((hfV _).mdifferentiableAt (by simp))
        ((hι.contMDiff _).mdifferentiableAt (by simp)) z'
      refine h.trans ?_
      rw [show mfderiv (𝓡 3) (𝓡∂ 3) ι (φ y') z' = _ from hz']
      show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) fV (ι (φ y')) _ = t
      rw [hφ]
      exact hcomp'
  exact (himg K _).2 (hsplit.hasEulerChar ((himg _ _).1 ha) ((himg _ _).1 hb))

end Sutured.NotTaut
