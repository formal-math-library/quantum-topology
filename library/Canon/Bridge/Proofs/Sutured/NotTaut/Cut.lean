/-
The regions between a function with regular zeros and a level of a coordinate on the boundary.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Regions
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cuts of the boundary

A cut consists of a function `u` with regular zeros and a regular level `S = t` of another, below
which `u` is negative and from each point of which the region `u ≤ 0 ≤ S - t` leads to a zero of
`u`.  The components of this region are isolated as regions of functions with regular zeros, so
they have Euler characteristics, and those that reach the level have ones that are not positive.
So either a component off the level has one that is not negative, or no clopen part has a
positive one.

## Main definitions

* `Sutured.NotTaut.IsCut u S t`: a cut.

## Main results

* `Sutured.NotTaut.exists_isolated`: a clopen part of a region is a region.
* `Sutured.NotTaut.IsCut.exists_middle_or_nonpos`: the alternative.
-/

open Set Filter Function Manifold Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}

/-- A smooth cutoff on the boundary: one near a closed set, zero near the complement of an open
set around it. -/
theorem exists_cutoff_boundary {Q O : Set ((𝓡∂ 3).boundary M)} (hQ : IsClosed Q) (hO : IsOpen O)
    (hQO : Q ⊆ O) :
    ∃ θ : (𝓡∂ 3).boundary M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ θ ∧ (∀ y, θ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Q, ∀ᶠ z in 𝓝 y, θ z = 1) ∧ (∀ y ∉ O, ∀ᶠ z in 𝓝 y, θ z = 0) := by
  have := compactSpace_boundary (M := M)
  obtain ⟨f, h0, h1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2) (n := ⊤)
    hO.isClosed_compl hQ (disjoint_compl_left_iff_subset.2 hQO)
  rw [eventually_nhdsSet_iff_forall] at h0 h1
  exact ⟨f, f.contMDiff, hf, h1, fun y hy => h0 y hy⟩

/-- A clopen part of a region is the region of another function with regular zeros, equal to the
first near the part. -/
theorem exists_isolated {v : (𝓡∂ 3).boundary M → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v)
    (hreg : ∀ y, v y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) v y ≠ 0)
    {Q : Set ((𝓡∂ 3).boundary M)} (hQ : Q ⊆ {y | v y ≤ 0})
    (hQc : IsClopen (Subtype.val ⁻¹' Q : Set {y | v y ≤ 0})) :
    ∃ v' : (𝓡∂ 3).boundary M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v' ∧
      (∀ y, v' y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) v' y ≠ 0) ∧ {y | v' y ≤ 0} = Q ∧
      ∀ y ∈ Q, v' y = v y := by
  obtain ⟨hQcl, O, hO, hQO⟩ :=
    exists_isOpen_of_isClopen (isClosed_le hv.continuous continuous_const) hQ hQc
  obtain ⟨θ, hθ, hθ01, hθ1, hθ0⟩ :=
    exists_cutoff_boundary hQcl hO (hQO ▸ inter_subset_right)
  have hle : ∀ y, θ y * v y + (1 - θ y) ≤ 0 → y ∈ Q := fun y hy => by
    have hyO : y ∈ O := by
      by_contra h
      rw [(hθ0 y h).self_of_nhds] at hy
      linarith
    have hvy : v y ≤ 0 := by
      by_contra! h
      rcases (hθ01 y).1.lt_or_eq with h' | h'
      · nlinarith [mul_pos h' h, (hθ01 y).2]
      · rw [← h'] at hy
        linarith
    exact hQO.superset ⟨hvy, hyO⟩
  have heq : ∀ y ∈ Q, (fun z => θ z * v z + (1 - θ z)) =ᶠ[𝓝 y] v := fun y hy =>
    (hθ1 y hy).mono fun z hz => by simp [hz]
  refine ⟨fun y => θ y * v y + (1 - θ y), (hθ.mul hv).add (contMDiff_const.sub hθ),
    fun y hy => ?_, ext fun y => ⟨hle y, fun h => (heq y h).eq_of_nhds.trans_le (hQ h)⟩,
    fun y hy => (heq y hy).eq_of_nhds⟩
  have hyQ := hle y hy.le
  rw [(heq y hyQ).mfderiv_eq]
  exact hreg y ((heq y hyQ).eq_of_nhds ▸ hy)

/-- A function with regular zeros and a regular level of another below which it is negative, so
that the region between them leads from each point of the level to a zero. -/
structure IsCut (u S : (𝓡∂ 3).boundary M → ℝ) (t : ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u
  contMDiff_level : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ S
  regular : ∀ y, u y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) u y ≠ 0
  regular_level : ∀ y, S y = t → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) S y ≠ 0
  neg : ∀ y, S y ≤ t → u y < 0
  leads : ∀ y, S y = t → ∃ z, u z = 0 ∧ z ∈ connectedComponentIn {y | u y ≤ 0 ∧ t ≤ S y} y
  exists_below : ∀ y : (𝓡∂ 3).boundary M, ∃ z ∈ connectedComponent y, S z < t

namespace IsCut

variable {u S : (𝓡∂ 3).boundary M → ℝ} {t : ℝ} (h : IsCut u S t)
include h

omit [CompactSpace M] [T2Space M]

/-- The product that has the region as its region. -/
theorem region_eq : {y | u y * (S y - t) ≤ 0} = {y | u y ≤ 0 ∧ t ≤ S y} := by
  ext y
  refine ⟨fun hy => ?_, fun hy => mul_nonpos_of_nonpos_of_nonneg hy.1 (sub_nonneg.2 hy.2)⟩
  have hy' : u y * (S y - t) ≤ 0 := hy
  rcases le_or_gt (S y) t with hS | hS
  · have hu := h.neg y hS
    exact ⟨hu.le, by nlinarith⟩
  · exact ⟨by nlinarith, hS.le⟩

/-- The product has regular zeros. -/
theorem regular_region : ∀ y, u y * (S y - t) = 0 →
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => u y * (S y - t)) y ≠ 0 := by
  intro y hy h0
  have hu := ((h.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt
  have hS := ((h.contMDiff_level y).mdifferentiableAt (by simp)).hasMFDerivAt.sub
    (hasMFDerivAt_const t y)
  have hd : ∀ w, u y * (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) S y w) +
      (S y - t) * (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) u y w) = 0 := fun w => by
    have h2 :=
      (congrArg (fun L => L w) (hu.mul hS).mfderiv).symm.trans (congrArg (fun L => L w) h0)
    have h3 : u y * ((show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) S y w) - 0) +
        (S y - t) * (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) u y w) = 0 := h2
    rwa [sub_zero] at h3
  rcases mul_eq_zero.1 hy with h1 | h1
  · have hne : S y - t ≠ 0 := fun h' => (h.neg y (by linarith)).ne h1
    refine h.regular y h1 (ContinuousLinearMap.ext fun w => ?_)
    have h2 := hd w
    rw [h1, zero_mul, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_left hne
  · have hne : u y ≠ 0 := (h.neg y (by linarith)).ne
    refine h.regular_level y (by linarith) (ContinuousLinearMap.ext fun w => ?_)
    have h2 := hd w
    rw [h1, zero_mul, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hne

/-- The product is smooth. -/
theorem contMDiff_region : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun y => u y * (S y - t) :=
  h.contMDiff.mul (h.contMDiff_level.sub contMDiff_const)

/-- Each component of the region has a zero of the product. -/
theorem exists_zero_mem {y : (𝓡∂ 3).boundary M} (hy : y ∈ {y | u y ≤ 0 ∧ t ≤ S y}) :
    ∃ z ∈ connectedComponentIn {y | u y ≤ 0 ∧ t ≤ S y} y, u z * (S z - t) = 0 := by
  set v := fun y => u y * (S y - t)
  rw [← h.region_eq] at hy ⊢
  rcases (show v y ≤ 0 from hy).eq_or_lt with h0 | hlt
  · exact ⟨y, mem_connectedComponentIn hy, h0⟩
  have : LocallyConnectedSpace ((𝓡∂ 3).boundary M) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hopen : IsOpen {y | v y < 0} := isOpen_lt h.contMDiff_region.continuous continuous_const
  by_contra! hno
  set C := connectedComponentIn {y | v y < 0} y
  have hyC : y ∈ C := mem_connectedComponentIn hlt
  have hpre : IsPreconnected (closure C) := isPreconnected_connectedComponentIn.closure
  have hle : closure C ⊆ {y | v y ≤ 0} :=
    closure_minimal (fun z hz => show v z ≤ 0 from le_of_lt
      (connectedComponentIn_subset {y | v y < 0} y hz : v z < 0))
      (isClosed_le h.contMDiff_region.continuous continuous_const)
  have hsub : closure C ⊆ C := hpre.subset_connectedComponentIn (subset_closure hyC) fun z hz =>
    (show v z ≤ 0 from hle hz).lt_of_ne
      (hno z (hpre.subset_connectedComponentIn (subset_closure hyC) hle hz))
  have hclopen : IsClopen C := ⟨closure_subset_iff_isClosed.1 hsub, hopen.connectedComponentIn⟩
  obtain ⟨z, hz, hzt⟩ := h.exists_below y
  have hvz : v z < 0 :=
    connectedComponentIn_subset {y | v y < 0} y (hclopen.connectedComponent_subset hyC hz)
  have := mul_pos_of_neg_of_neg (h.neg z hzt.le) (sub_neg.2 hzt)
  linarith

variable [CompactSpace M] [T2Space M]

/-- The region has finitely many components, each closed and open in it. -/
theorem finite_components (hc : IsCollar c) (o : Manifold.Orientation (𝓡∂ 3) M) :
    Finite (ConnectedComponents {y | u y ≤ 0 ∧ t ≤ S y}) := by
  obtain ⟨H, hH, hHv, -⟩ := hc.exists_regionHeight o h.contMDiff_region h.regular_region
  have := compactSpace_boundary (M := M)
  set Z := {y : (𝓡∂ 3).boundary M | H y = 0}
  have : LocallyConnectedSpace Z := hH.hasArcs_boundary.locallyConnectedSpace
  have : CompactSpace Z := (isClosed_eq (hH.contMDiff.continuous.comp continuous_subtype_val)
    continuous_const).isClosedEmbedding_subtypeVal.compactSpace
  have : Finite (ConnectedComponents Z) := finite_of_compact_of_discrete
  have hsub : Z ⊆ {y | u y ≤ 0 ∧ t ≤ S y} := fun y hy =>
    h.region_eq.subset (show u y * (S y - t) ≤ 0 from ((hHv y).symm.trans hy).le)
  refine Finite.of_surjective (continuous_inclusion hsub).connectedComponentsMap fun q => ?_
  obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨z, hz, hz0⟩ := h.exists_zero_mem hy
  refine ⟨ConnectedComponents.mk ⟨z, (hHv z).trans hz0⟩, ConnectedComponents.coe_eq_coe'.2 ?_⟩
  rw [connectedComponentIn_eq_image hy] at hz
  obtain ⟨z', hz', he⟩ := hz
  convert hz' using 1
  exact Subtype.ext he.symm

/-- **The alternative.**  A component of the region off the level has an Euler characteristic
that is not negative, or no clopen part of the region has a positive one. -/
theorem exists_middle_or_nonpos (hc : IsCollar c) (o : Manifold.Orientation (𝓡∂ 3) M) :
    (∃ Q ⊆ {y | u y ≤ 0 ∧ t ≤ S y},
        IsClopen (Subtype.val ⁻¹' Q : Set {y | u y ≤ 0 ∧ t ≤ S y}) ∧ IsPreconnected Q ∧
        (∀ y ∈ Q, S y ≠ t) ∧ (∃ z ∈ Q, u z = 0) ∧ ∃ χ, Canon.HasEulerChar Q χ ∧ 0 ≤ χ) ∨
      ∀ V ⊆ {y | u y ≤ 0 ∧ t ≤ S y},
        IsClopen (Subtype.val ⁻¹' V : Set {y | u y ≤ 0 ∧ t ≤ S y}) →
        ∃ χ, Canon.HasEulerChar V χ ∧ χ ≤ 0 := by
  classical
  set W := {y | u y ≤ 0 ∧ t ≤ S y}
  have := h.finite_components hc o
  have := Fintype.ofFinite (ConnectedComponents W)
  let A : ConnectedComponents W → Set W := fun q => ConnectedComponents.mk ⁻¹' {q}
  have hA : ∀ q, IsClopen (A q) := fun q =>
    (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  have hAc : ∀ q, IsPreconnected (A q) := fun q => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    simp only [A, connectedComponents_preimage_singleton]
    exact isPreconnected_connectedComponent
  let Q : ConnectedComponents W → Set ((𝓡∂ 3).boundary M) := fun q => Subtype.val '' A q
  have hQW : ∀ q, Q q ⊆ W := fun q => Subtype.coe_image_subset _ _
  have hpre : ∀ q, (Subtype.val ⁻¹' Q q : Set W) = A q := fun q =>
    preimage_image_eq _ Subtype.val_injective
  have hQc : ∀ q, IsClopen (Subtype.val ⁻¹' Q q : Set W) := fun q => by
    rw [hpre]; exact hA q
  have hQconn : ∀ q, IsPreconnected (Q q) := fun q =>
    (hAc q).image _ continuous_subtype_val.continuousOn
  have hzero : ∀ q, ∃ z ∈ Q q, u z * (S z - t) = 0 := fun q => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨z, hz, hz0⟩ := h.exists_zero_mem hy
    rw [connectedComponentIn_eq_image hy, ← connectedComponents_preimage_singleton] at hz
    exact ⟨z, hz, hz0⟩
  have hchi : ∀ q, ∃ χ, Canon.HasEulerChar (Q q) χ ∧ ((∃ y ∈ Q q, S y = t) → χ ≤ 0) := fun q => by
    have hWv : W = {y | u y * (S y - t) ≤ 0} := h.region_eq.symm
    obtain ⟨v', hv', hreg', hv'Q, hv'eq⟩ := exists_isolated h.contMDiff_region h.regular_region
      (Q := Q q) (hWv ▸ hQW q) ((hQc q).preimage (Homeomorph.setCongr hWv.symm).continuous)
    by_cases hedge : ∃ y ∈ Q q, S y = t
    · obtain ⟨y₀, hy₀, hy₀t⟩ := hedge
      obtain ⟨z, hz0, hz⟩ := h.leads y₀ hy₀t
      have hy₀W : y₀ ∈ W := hQW q hy₀
      have hzQ : z ∈ Q q := by
        have := isPreconnected_iff_preconnectedSpace.1
          (isPreconnected_connectedComponentIn (F := W) (x := y₀))
        exact (isPreconnected_range (continuous_inclusion
          (connectedComponentIn_subset W y₀))).subset_isClopen (hQc q)
          ⟨_, mem_range_self (⟨y₀, mem_connectedComponentIn hy₀W⟩ : connectedComponentIn W y₀),
            hy₀⟩ (mem_range_self (⟨z, hz⟩ : connectedComponentIn W y₀))
      have hzero' : {y | v' y = 0} ∩ {y | u y ≠ 0} = Q q ∩ {y | S y = t} := by
        refine ext fun y => ⟨fun ⟨hy, hu⟩ => ?_, fun ⟨hy, hS⟩ => ?_⟩
        · have hyQ : y ∈ Q q := hv'Q.subset (show v' y ≤ 0 from (show v' y = 0 from hy).le)
          have := (hv'eq y hyQ).symm.trans hy
          exact ⟨hyQ, sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hu)⟩
        · refine ⟨(hv'eq y hy).trans ?_, (h.neg y (show S y = t from hS).le).ne⟩
          simp [show S y = t from hS]
      obtain ⟨χ, hχ, hle⟩ := hc.exists_hasEulerChar_nonpos o hv' hreg' (hv'Q.symm ▸ hQconn q)
        (A := {y | u y ≠ 0}) (isOpen_ne_fun h.contMDiff.continuous continuous_const)
        (hzero' ▸ ((exists_isOpen_of_isClopen ((isClosed_le h.contMDiff.continuous
          continuous_const).inter (isClosed_le continuous_const h.contMDiff_level.continuous))
            (hQW q) (hQc q)).1.inter (isClosed_eq h.contMDiff_level.continuous continuous_const)))
        (y₀ := y₀) (y₁ := z) ((hv'eq y₀ hy₀).trans (by simp [hy₀t]))
        (h.neg y₀ hy₀t.le).ne ((hv'eq z hzQ).trans (by simp [hz0])) (not_not.2 hz0)
      exact ⟨χ, hv'Q ▸ hχ, fun _ => hle⟩
    · obtain ⟨χ, hχ⟩ := hc.exists_hasEulerChar_sublevel o hv' hreg' fun y hy => by
        obtain ⟨z, hz, hz0⟩ := hzero q
        refine ⟨z, ?_, (hv'eq z hz).trans hz0⟩
        rw [hv'Q]
        exact (hQconn q).subset_connectedComponentIn (hv'Q.subset hy) subset_rfl hz
      exact ⟨χ, hv'Q ▸ hχ, fun he => absurd he hedge⟩
  choose χ hχ hedge using hchi
  by_cases hmid : ∃ q, (∀ y ∈ Q q, S y ≠ t) ∧ 0 ≤ χ q
  · obtain ⟨q, hq, hq0⟩ := hmid
    obtain ⟨z, hz, hz0⟩ := hzero q
    exact Or.inl ⟨Q q, hQW q, hQc q, hQconn q, hq,
      ⟨z, hz, (mul_eq_zero.1 hz0).resolve_right (sub_ne_zero.2 (hq z hz))⟩, χ q, hχ q, hq0⟩
  refine Or.inr fun V hV hVc => ?_
  have hle : ∀ q, χ q ≤ 0 := fun q => by
    by_cases he : ∃ y ∈ Q q, S y = t
    · exact hedge q he
    · exact le_of_lt (not_le.1 fun h0 => hmid ⟨q, fun y hy hy' => he ⟨y, hy, hy'⟩, h0⟩)
  set J := Finset.univ.filter fun q => (A q ∩ Subtype.val ⁻¹' V).Nonempty
  have hJ : (⋃ q ∈ J, A q) = Subtype.val ⁻¹' V := by
    refine Subset.antisymm (iUnion₂_subset fun q hq => ?_) fun x hx =>
      mem_iUnion₂.2 ⟨ConnectedComponents.mk x, Finset.mem_filter.2
        ⟨Finset.mem_univ _, x, rfl, hx⟩, rfl⟩
    exact (hAc q).subset_isClopen hVc (Finset.mem_filter.1 hq).2
  have hu := Canon.HasEulerChar.iUnion_sum A (fun q => (hA q).isOpen) J
    (fun q _ q' _ hne => (disjoint_singleton.2 hne).preimage _) χ fun q _ =>
      (hχ q).of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage (A q)).symm
  rw [hJ] at hu
  exact ⟨_, hu.of_homeomorph ((Canon.interSubtypeHomeomorph W V).trans
    (Homeomorph.setCongr (inter_eq_right.2 hV))), Finset.sum_nonpos fun q _ => hle q⟩

end IsCut

end Sutured.NotTaut
