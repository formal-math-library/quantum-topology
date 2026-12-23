/-
A gradient-like field without zeros on a product sutured manifold.
-/
import Canon.Bridge.Proofs.Sutured.Product.EndChart
import Canon.Lemmas.Sutured.BoundaryHeight
import Canon.Lemmas.Sutured.SideSurface
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Sutured.Diagram
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# The height of a product sutured manifold

A product structure whose second coordinate is the height near the boundary is smoothed away from
the boundary.  Its second coordinate is then a height without critical points in the interior, and
a partition of unity gives a field along which it increases.

## Main definitions

* `Sutured.SuturedManifold.IsSmoothProduct`

## Main results

* `Sutured.SuturedManifold.HasProductStructure.exists_isSmoothProduct`
* `Sutured.SuturedManifold.HasProductStructure.exists_height_regular`
* `Sutured.SuturedManifold.IsProduct.exists_isGradientLike`
-/

open scoped Manifold ContDiff
open Set Filter Function
open Manifold (halfLineCoord halfLineMk)
open Topology

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A function with a vector of positive derivative at a point increases along some smooth field
near that point. -/
theorem exists_section_pos {f : M → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) {x : M}
    {v : TangentSpace (𝓡∂ 3) x}
    (hv : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v)) :
    ∃ W ∈ 𝓝 x, ∃ σ : ∀ q : M, TangentSpace (𝓡∂ 3) q,
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun q => (⟨q, σ q⟩ : TangentBundle (𝓡∂ 3) M)) W ∧
      ∀ q ∈ W, 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (σ q)) := by
  obtain ⟨s, hs, hσ⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡∂ 3)
    (EuclideanSpace ℝ (Fin 3)) v
  set σ : ∀ q : M, TangentSpace (𝓡∂ 3) q := FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) v
  have hc : ContinuousAt (fun q => (tangentMap (𝓡∂ 3) 𝓘(ℝ, ℝ) f ⟨q, σ q⟩).2) x :=
    ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := 0)).continuous.comp
      (hf.contMDiff_tangentMap (m := 0) (by simp)).continuous).continuousAt.comp
      (hσ.continuousOn.continuousAt hs)
  have hx : σ x = v := FiberBundle.extend_apply_self _ v
  have hpos : ∀ᶠ q in 𝓝 x, 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (σ q)) := by
    refine hc.eventually (isOpen_Ioi.mem_nhds (?_ : (0 : ℝ) < _))
    show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x (σ x))
    rw [hx]
    exact hv
  exact ⟨s ∩ {q | 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (σ q))}, inter_mem hs hpos, σ,
    hσ.mono inter_subset_left, fun q hq => hq.2⟩

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

namespace SuturedManifold

theorem edges_subset_boundary : γ.edges ⊆ (𝓡∂ 3).boundary M := by
  rintro _ ⟨i, z, rfl | rfl⟩ <;> exact γ.collar_subset i (mem_range_self _)

/-- A homeomorphism onto `R₊ × [-1, 1]` that is regular off the boundary and on a neighbourhood `N`
of it, in the collar `c`, has the projection for the bottom map `ψ` as its first coordinate. -/
structure IsSmoothProduct (E : M ≃ₜ γ.rPlus × HeightInterval)
    (ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M)
    (c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M) (N : Set M) : Prop where
  isOpen : IsOpen N
  boundary_subset : (𝓡∂ 3).boundary M ⊆ N
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c
  collar_zero : ∀ y, c (halfLineMk 0, y) = y
  bottom_mem : ∀ y : (𝓡∂ 3).boundary M, (ψ y : M) ∈ γ.rMinus ↔ (y : M) ∈ γ.rPlus
  bottom_band : ∀ i z t, 1 ≤ t → t ≤ 3 →
    ψ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, -t)
  bottom_regular : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus → (y : M) ∉ γ.annuli →
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ψ y
  proj : ∀ r y, c (r, y) ∈ N →
    γ.rPlusToBoundary (E (c (r, y))).1 = γ.cornerProj ψ (halfLineCoord r) y
  height_rPlus : ∀ q ∈ γ.rPlus, ((E q).2 : ℝ) = 1
  height_rMinus : ∀ q ∈ γ.rMinus, ((E q).2 : ℝ) = -1
  height_collar : ∀ i z t, ((E (γ.collar i (z, t))).2 : ℝ) = Profile.rise t
  regular : ∀ q ∉ (𝓡∂ 3).boundary M, IsLocalDiffeomorphAt (𝓡∂ 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
    (fun p => (γ.rPlusToBoundary (E p).1, ((E p).2 : ℝ))) q

/-- **A smooth product structure.**  A sutured manifold with a product structure has one that is
regular off the boundary, and near the boundary its second coordinate is a height with a field of
the boundary behaviour of a balanced diagram. -/
theorem HasProductStructure.exists_isSmoothProduct (hγ : γ.HasProductStructure) :
    ∃ (E : M ≃ₜ γ.rPlus × HeightInterval) (ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M)
      (c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M) (N : Set M)
      (f₀ : M → ℝ) (w₀ : ∀ q : M, TangentSpace (𝓡∂ 3) q),
      γ.IsSmoothProduct E ψ c N ∧
      (∀ q ∈ N, ((E q).2 : ℝ) = f₀ q) ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f₀ ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun q => (⟨q, w₀ q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      ((∀ q ∈ γ.rMinus, f₀ q = -1) ∧ (∀ q ∈ γ.rPlus, f₀ q = 1) ∧
        ∀ i z, f₀ (γ.suture i z) = 0) ∧
      (∀ q, γ.IsBoundaryVector q (w₀ q)) ∧
      (∀ q ∈ N, w₀ q ≠ 0 ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₀ q ≠ 0) ∧
      ∀ q ∈ N, q ∉ γ.edges →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₀ q (w₀ q)) := by
  classical
  have hT : γ.tori = ∅ := hγ.1
  obtain ⟨e, ψ, htop, hbot, hside, hψR, hψ3, hψd⟩ := hγ.exists_homeomorph_standard
  obtain ⟨f₀, w₀, c, T, δ, hδ, hc, hco, hc0, hTs, hTc, hTp, hTm, hfc, hf₀s, hw₀s, hval, hfI, -,
    hbv, hne, hpos⟩ := γ.exists_boundaryHeight_collar hT
  obtain ⟨E, ε₁, hε₁, hε₁δ, hEb, hEc⟩ := γ.exists_homeomorph_endChart hT htop hbot hside hψR hψ3
    hco hc0 hfI hδ hfc hTs.continuous hTc hTp hTm
  obtain ⟨ε₂, hε₂, hG⟩ :=
    γ.exists_pos_isLocalDiffeomorphAt_endChart hT hψR hψ3 hψd hTs hTc hTp hTm
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  -- the structure as a map to `∂M × ℝ`
  have : CompactSpace γ.rPlus := isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact
  let Ê : M → (𝓡∂ 3).boundary M × ℝ := fun q => (γ.rPlusToBoundary (E q).1, (E q).2)
  have hÊc : Continuous Ê :=
    (γ.continuous_rPlusToBoundary.comp (continuous_fst.comp E.continuous)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp E.continuous))
  have hÊi : Injective Ê := fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact E.injective (Prod.ext (Subtype.ext (congrArg (fun u : (𝓡∂ 3).boundary M => (u : M)) h₁))
      (Subtype.ext h₂))
  let U : TopologicalSpace.Opens ((𝓡∂ 3).boundary M × ℝ) :=
    ⟨(Subtype.val ⁻¹' (γ.rMinus ∪ γ.annuli))ᶜ ×ˢ Ioo (-1 : ℝ) 1,
      (((γ.isClosed_rMinus.union γ.isClosed_annuli).preimage
        continuous_subtype_val).isOpen_compl).prod isOpen_Ioo⟩
  have hbd : ∀ q ∈ (𝓡∂ 3).boundary M, Ê q ∉ U := by
    intro q hq hqU
    obtain ⟨hx, ⟨h1, h2⟩⟩ := hqU
    change ¬((E q).1 : M) ∈ γ.rMinus ∪ γ.annuli at hx
    change (-1 : ℝ) < (E q).2 at h1
    change ((E q).2 : ℝ) < 1 at h2
    have h := γ.boundary_eq.subset hq
    rw [hT, union_empty] at h
    rcases h with (h | h) | h
    · have he : E q = (⟨q, h⟩, ⟨1, by norm_num⟩) := by
        rw [hEb q hq, e.symm_apply_eq, htop]
      rw [he] at h2
      exact lt_irrefl _ h2
    · have hu : (ψ.symm ⟨q, hq⟩ : M) ∈ γ.rPlus := by
        rw [← hψR, ψ.apply_symm_apply]
        exact h
      have he : E q = (⟨_, hu⟩, ⟨-1, by norm_num⟩) := by
        rw [hEb q hq, e.symm_apply_eq, hbot,
          show γ.rPlusToBoundary ⟨_, hu⟩ = ψ.symm ⟨q, hq⟩ from rfl, ψ.apply_symm_apply]
      rw [he] at h1
      exact lt_irrefl _ h1
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
      have he : E (γ.collar i (z, t)) = (⟨_, γ.edge_mem_rPlus i z⟩,
          ⟨Profile.rise t, abs_le.1 (Profile.abs_rise_le t)⟩) := by
        rw [hEb _ hq, e.symm_apply_eq, hside i z _ _ rfl, riseInv_rise (Ioo_subset_Icc_self ht)]
      rw [he] at hx
      exact hx (Or.inr (mem_iUnion.2 ⟨i, (z, 1), ⟨by norm_num, le_rfl⟩, rfl⟩))
  have hint : ∀ q ∉ (𝓡∂ 3).boundary M, Ê q ∈ U := by
    intro q hq
    have hne : ∀ p, (E q = p) → e p ∉ (𝓡∂ 3).boundary M := fun p hp h => by
      have h' := hEb _ h
      rw [e.symm_apply_apply, ← hp] at h'
      rw [← hp, E.injective h'] at h
      exact hq h
    obtain ⟨⟨x, τ⟩, hp⟩ : ∃ p, E q = p := ⟨_, rfl⟩
    have hmem := hne _ hp
    refine ⟨?_, ?_, ?_⟩
    · show ¬((E q).1 : M) ∈ γ.rMinus ∪ γ.annuli
      rw [hp]
      rintro (hx | hx)
      · exact disjoint_left.1 γ.disjoint_rPlus_rMinus x.2 hx
      · obtain ⟨i, ⟨z, t⟩, ht, hxt⟩ := mem_iUnion.1 hx
        obtain rfl : t = 1 := le_antisymm ht.2 ((γ.mem_rPlus_iff i (z, t)).1 (hxt ▸ x.2))
        exact hmem (by
          rw [hside i z x τ hxt.symm]
          exact γ.collar_subset i (mem_range_self _))
    · refine lt_of_le_of_ne (E q).2.2.1 fun h => hmem ?_
      change (-1 : ℝ) = (E q).2 at h
      rw [hp] at h
      rw [show τ = ⟨-1, by norm_num⟩ from Subtype.ext h.symm, hbot]
      exact (ψ _).2
    · refine lt_of_le_of_ne (E q).2.2.2 fun h => hmem ?_
      change ((E q).2 : ℝ) = 1 at h
      rw [hp] at h
      rw [show τ = ⟨1, by norm_num⟩ from Subtype.ext h, htop]
      exact γ.rPlus_subset_boundary x.2
  -- the two interiors
  have : T2Space ((𝓡∂ 3).boundary M × ℝ) := inferInstance
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨X, _, _, _, _, ιM, hιM, hιMe, hιMr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) M
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨Y, _, _, _, _, ιU, hιU, hιUe, hιUr⟩ :=
    Canon.exists_interiorManifold_of_equiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) U L
  let ιY : Y → (𝓡∂ 3).boundary M × ℝ := fun y => (ιU y).1
  have hιY : IsLocalDiffeomorph (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ ιY := fun y =>
    (hιU y).comp (K := (𝓡 2).prod 𝓘(ℝ, ℝ)) (P := (𝓡∂ 3).boundary M × ℝ)
      (U.isLocalDiffeomorph_val (ιU y))
  have hιYe : IsOpenEmbedding ιY := U.2.isOpenEmbedding_subtypeVal.comp hιUe
  have hintM : ∀ {q : M}, q ∈ range ιM ↔ q ∉ (𝓡∂ 3).boundary M := fun {q} => by
    rw [hιMr, ← ModelWithCorners.compl_boundary, mem_compl_iff]
  have hrangeY : range ιY = U := by
    show range (Subtype.val ∘ ιU) = _
    rw [range_comp, hιUr, ModelWithCorners.interior_eq_univ, image_univ]
    exact Subtype.range_coe
  have hrange : range (Ê ∘ ιM) = range ιY := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨x, rfl⟩
      rw [hrangeY]
      exact hint _ (hintM.1 (mem_range_self x))
    · rw [hrangeY] at hp
      obtain ⟨hp1, hp2⟩ := hp
      have hp1' : (p.1 : M) ∈ γ.rPlus := by
        have h := γ.boundary_eq.subset p.1.2
        rw [hT, union_empty] at h
        rcases h with (h | h) | h
        · exact h
        · exact absurd (Or.inl h) hp1
        · obtain ⟨i, a, ha, hpa⟩ := mem_iUnion.1 h
          exact absurd (Or.inr
            (mem_iUnion.2 ⟨i, a, Ioo_subset_Icc_self ha, hpa⟩ : (p.1 : M) ∈ γ.annuli)) hp1
      set q := E.symm (⟨p.1, hp1'⟩, ⟨p.2, Ioo_subset_Icc_self hp2⟩)
      have hq : Ê q = p := by
        show (γ.rPlusToBoundary (E q).1, ((E q).2 : ℝ)) = p
        rw [E.apply_symm_apply]
        rfl
      obtain ⟨x, hx⟩ := hintM.2 fun h => hbd q h (by rw [hq]; exact ⟨hp1, hp2⟩)
      exact ⟨x, by rw [comp_apply, hx, hq]⟩
  let g : X ≃ₜ Y :=
    ((hÊc.isClosedEmbedding hÊi).isEmbedding.comp hιMe.isEmbedding).toHomeomorph.trans
      ((Homeomorph.setCongr hrange).trans hιYe.isEmbedding.toHomeomorph.symm)
  have hg : ∀ x, ιY (g x) = Ê (ιM x) := fun x =>
    congrArg Subtype.val (hιYe.isEmbedding.toHomeomorph.apply_symm_apply _)
  -- the collar, where the map is regular
  let O : Set M := c '' {p | halfLineCoord p.1 < ε}
  have hO : IsOpen O :=
    hco.isOpenMap _ (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const)
  have hOb : (𝓡∂ 3).boundary M ⊆ O := fun q hq =>
    ⟨(halfLineMk 0, ⟨q, hq⟩), by
      show halfLineCoord (halfLineMk 0) < ε
      rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl], hc0 ⟨q, hq⟩⟩
  have hOf : ∀ q ∈ O, ((E q).2 : ℝ) = f₀ q := by
    rintro _ ⟨⟨r, y⟩, hr, rfl⟩
    exact (hEc r y (lt_of_lt_of_le hr (min_le_left _ _))).2
  have hOreg : ∀ x, ιM x ∈ O → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := by
    intro x hx
    obtain ⟨⟨r, y⟩, hr, hxc⟩ := hx
    change halfLineCoord r < ε at hr
    have hr0 : 0 < halfLineCoord r := by
      refine (Manifold.halfLineCoord_nonneg r).lt_of_ne fun h => hintM.1 (mem_range_self x) ?_
      have hr' : r = halfLineMk 0 := Manifold.halfLine_ext (by
        rw [← h, Manifold.halfLineCoord_mk_of_nonneg le_rfl])
      rw [← hxc, hr', hc0]
      exact y.2
    let κ : ℝ × (𝓡∂ 3).boundary M → M := fun p => c (halfLineMk (0 + p.1), p.2)
    have hk : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ κ (halfLineCoord r, y) :=
      (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (J := 𝓡 2)
        (N := (𝓡∂ 3).boundary M) (a := 0) (p := (halfLineCoord r, y)) (by simpa using hr0)).comp
          (K := 𝓡∂ 3) (P := M) (hc _)
    have hκ : κ (halfLineCoord r, y) = ιM x := by
      show c (halfLineMk (0 + halfLineCoord r), y) = _
      rw [zero_add, ← hxc]
      exact congrArg (fun s => c (s, y)) (Manifold.halfLine_ext
        (Manifold.halfLineCoord_mk_of_nonneg (Manifold.halfLineCoord_nonneg r)))
    have hÊd : IsLocalDiffeomorphAt (𝓡∂ 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ Ê (ιM x) := by
      rw [← hκ]
      refine hk.of_comp_right
        ((hG _ y hr0 (hr.trans_le (min_le_right _ _))).congr_of_eventuallyEq ?_)
      filter_upwards [((isOpen_Ioo (a := (0 : ℝ)) (b := ε)).preimage continuous_fst).mem_nhds
        (show ((halfLineCoord r, y) : ℝ × (𝓡∂ 3).boundary M) ∈ Prod.fst ⁻¹' Ioo 0 ε from
          ⟨hr0, hr⟩)] with p hp
      have hp1 : halfLineCoord (halfLineMk (0 + p.1)) = p.1 := by
        rw [zero_add, Manifold.halfLineCoord_mk_of_nonneg hp.1.le]
      have hlt : halfLineCoord (halfLineMk (0 + p.1)) < ε₁ := by
        rw [hp1]
        exact hp.2.trans_le (min_le_left _ _)
      obtain ⟨h1, h2⟩ := hEc _ p.2 hlt
      refine Prod.ext ?_ ?_
      · show γ.rPlusToBoundary (E (κ p)).1 = _
        rw [h1, hp1]
      · show ((E (κ p)).2 : ℝ) = _
        rw [h2, hfc _ _ (hlt.trans_le hε₁δ), hp1]
    refine (hιY (g x)).of_comp g.continuous.continuousAt ?_
    exact ((hιM x).comp (K := (𝓡 2).prod 𝓘(ℝ, ℝ)) (P := (𝓡∂ 3).boundary M × ℝ)
      hÊd).congr_of_eventuallyEq (Eventually.of_forall hg)
  -- smooth away from the boundary
  have hbdc : IsClosed ((𝓡∂ 3).boundary M) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)
  obtain ⟨O₁, hO₁, hA₁, hO₁O⟩ := normal_exists_closure_subset hbdc hO hOb
  obtain ⟨O₂, hO₂, hA₂, hO₂O₁⟩ := normal_exists_closure_subset hbdc hO₁ hA₁
  have hcpt : ∀ W : Set M, IsOpen W → (𝓡∂ 3).boundary M ⊆ W → IsCompact (ιM ⁻¹' Wᶜ) :=
    fun W hW hbW => hιMe.isInducing.isCompact_preimage' hW.isClosed_compl.isCompact
      fun p hp => hintM.2 fun h => hp (hbW h)
  obtain ⟨φ, hφ, -, hφreg⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular g
    (hcpt O₁ hO₁ hA₁) (isClosed_closure.preimage hιMe.continuous)
    (show ιM ⁻¹' closure O₁ ⊆ Canon.Smoothing.regularSet g from
      fun x hx => hOreg x (hO₁O hx))
    (U := ιM ⁻¹' (closure O₂)ᶜ) (isClosed_closure.isOpen_compl.preimage hιMe.continuous)
    fun x hx h => hx (hO₂O₁ h)
  obtain ⟨Φ, -, hΦj, hΦout⟩ := hφ.exists_extend hιMe (hcpt O₂ hO₂ hA₂)
    fun x hx => .inl fun h => hx fun h' => h (subset_closure h')
  have hΦ : ∀ q ∈ O₂, Φ q = q := fun q hq => hΦout q (by rintro ⟨x, hx, rfl⟩; exact hx hq)
  have hN : ∀ q ∈ O₂ ∩ O, ((E (Φ q)).2 : ℝ) = f₀ q := fun q hq => by rw [hΦ q hq.1, hOf q hq.2]
  have hNb : (𝓡∂ 3).boundary M ⊆ O₂ ∩ O := subset_inter hA₂ hOb
  refine ⟨Φ.trans E, ψ, c, O₂ ∩ O, f₀, w₀, ⟨hO₂.inter hO, hNb, hc, hc0, hψR, hψ3, hψd, ?_,
    fun q hq => (hN q (hNb (γ.rPlus_subset_boundary hq))).trans (hval.2.1 q hq),
    fun q hq => (hN q (hNb (γ.rMinus_subset_boundary hq))).trans (hval.1 q hq), fun i z t => ?_,
    fun q hq => ?_⟩, hN, hf₀s, hw₀s, hval, hbv, ?_, ?_⟩
  · rintro r y ⟨hq, ⟨r', y'⟩, hr, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hco.injective h)
    rw [Homeomorph.trans_apply, hΦ _ hq]
    exact (hEc r' y' (lt_of_lt_of_le hr (min_le_left _ _))).1
  · have hb : γ.collar i (z, t) ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self _)
    rw [Homeomorph.trans_apply, hN _ ⟨hA₂ hb, hOb hb⟩]
    rcases le_or_gt |t| 1 with ht | ht
    · have h := hfc (halfLineMk 0) (γ.collarToBoundary i (z, t)) (by simpa using hδ)
      rw [hc0, hTc, Profile.saturate_of_abs_le (ht.trans (by norm_num))] at h
      exact h.trans (by simp [collarHeight])
    · rcases lt_abs.1 ht with h | h
      · rw [Profile.rise_of_ge h.le, hval.2.1 _ ((γ.mem_rPlus_iff i _).2 h.le)]
      · rw [Profile.rise_of_le (by linarith),
          hval.1 _ ((γ.mem_rMinus_iff i _).2 (show t ≤ -1 by linarith))]
  · obtain ⟨x, rfl⟩ := hintM.2 hq
    have hreg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ.trans g) x := hφreg (by
      by_cases h : ιM x ∈ O₁
      · exact .inr (subset_closure h)
      · exact .inl h)
    refine (hιM x).of_comp_right ((hreg.comp (K := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (P := (𝓡∂ 3).boundary M × ℝ) (hιY _)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_))
    show Ê (Φ (ιM z)) = ιY (g (φ z))
    rw [hΦj, hg]
  all_goals
    rintro q ⟨-, ⟨r, y⟩, hr, rfl⟩
  · exact hne _ ⟨(r, y), (lt_of_lt_of_le hr (min_le_left _ _)).trans_le hε₁δ, rfl⟩
  · exact hpos _ ⟨(r, y), (lt_of_lt_of_le hr (min_le_left _ _)).trans_le hε₁δ, rfl⟩

/-- **A height without critical points.**  A sutured manifold with a product structure has a smooth
height with values in `[-1, 1]`, regular everywhere and the standard rise on the annuli, that agrees
near the boundary with a height and field of the boundary behaviour of a balanced diagram. -/
theorem HasProductStructure.exists_height_regular (hγ : γ.HasProductStructure) :
    ∃ (f f₀ : M → ℝ) (w₀ : ∀ q : M, TangentSpace (𝓡∂ 3) q) (N : Set M),
      IsOpen N ∧ (𝓡∂ 3).boundary M ⊆ N ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ q, f q ∈ Icc (-1 : ℝ) 1) ∧
      (∀ q ∈ N, f =ᶠ[𝓝 q] f₀) ∧
      (∀ i z t, f (γ.collar i (z, t)) = Profile.rise t) ∧
      (∀ q, ∃ v, 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q v)) ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun q => (⟨q, w₀ q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      ((∀ q ∈ γ.rMinus, f₀ q = -1) ∧ (∀ q ∈ γ.rPlus, f₀ q = 1) ∧
        ∀ i z, f₀ (γ.suture i z) = 0) ∧
      (∀ q, γ.IsBoundaryVector q (w₀ q)) ∧
      (∀ q ∈ N, w₀ q ≠ 0) ∧
      ∀ q ∈ N, q ∉ γ.edges →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₀ q (w₀ q)) := by
  obtain ⟨E, ψ, c, N, f₀, w₀, hE, hN, hf₀s, hw₀s, hval, hbv, hne, hpos⟩ :=
    hγ.exists_isSmoothProduct
  have hNf : ∀ q ∈ N, (fun p => ((E p).2 : ℝ)) =ᶠ[𝓝 q] f₀ := fun q hq => by
    filter_upwards [hE.isOpen.mem_nhds hq] with p hp using hN p hp
  refine ⟨fun q => (E q).2, f₀, w₀, N, hE.isOpen, hE.boundary_subset, fun q => ?_,
    fun q => (E q).2.2, hNf, hE.height_collar, fun q => ?_, hw₀s, hval, hbv,
    fun q hq => (hne q hq).1, hpos⟩
  · by_cases hq : q ∈ (𝓡∂ 3).boundary M
    · exact hf₀s.contMDiffAt.congr_of_eventuallyEq (hNf q (hE.boundary_subset hq))
    · exact contMDiffAt_snd.comp q (hE.regular q hq).contMDiffAt
  · by_cases hq : q ∈ (𝓡∂ 3).boundary M
    · have hne' := (hne q (hE.boundary_subset hq)).2
      rw [← (hNf q (hE.boundary_subset hq)).mfderiv_eq] at hne'
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun p => ((E p).2 : ℝ)) q
      obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
        by_contra! h
        exact hne' (ContinuousLinearMap.ext (f := D) h)
      rcases hv.lt_or_gt with h | h
      · exact ⟨(-v : EuclideanSpace ℝ (Fin 3)), (neg_pos.2 h).trans_eq (map_neg D v).symm⟩
      · exact ⟨v, h⟩
    · have hF := hE.regular q hq
      let D := hF.mfderivToContinuousLinearEquiv (by simp)
      obtain ⟨v, hv⟩ := D.surjective ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
      refine ⟨v, ?_⟩
      have h := mfderiv_comp_apply (I := 𝓡∂ 3) (I'' := 𝓘(ℝ, ℝ))
        (f := fun p => (γ.rPlusToBoundary (E p).1, ((E p).2 : ℝ)))
        (g := Prod.snd) q mdifferentiableAt_snd (hF.mdifferentiableAt (by simp)) v
      rw [mfderiv_snd, ← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hF (by simp)] at h
      exact zero_lt_one.trans_eq ((congrArg Prod.snd hv).symm.trans h.symm)

/-- **A product sutured manifold has a gradient-like field without zeros.** -/
theorem IsProduct.exists_isGradientLike (hγ : γ.IsProduct) :
    ∃ (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ),
      IsGradientLike γ w f (Fin.elim0 : Fin 0 → M) Fin.elim0 := by
  classical
  obtain ⟨f, f₀, w₀, N, hN, hbN, hfs, hfI, hfN, -, hreg, hw₀s, hval, hbv, hne, hpos⟩ :=
    hγ.hasProductStructure.exists_height_regular
  have hbdc : IsClosed ((𝓡∂ 3).boundary M) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)
  obtain ⟨V, hV, hbV, hVN⟩ := normal_exists_closure_subset hbdc hN hbN
  let t : (q : M) → Set (TangentSpace (𝓡∂ 3) q) := fun q =>
    if q ∈ closure V then {w₀ q}
    else {v | 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q v)}
  have ht : ∀ q, Convex ℝ (t q) := fun q => by
    simp only [t]
    split_ifs
    exacts [convex_singleton _,
      convex_halfSpace_gt (f := fun v : TangentSpace (𝓡∂ 3) q =>
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q v))
        ⟨fun u v => map_add _ u v, fun a v => map_smul _ a v⟩ 0]
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨w, hw⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡∂ 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (fun q : M => TangentSpace (𝓡∂ 3) q) t ht
    (fun q => by
      by_cases hq : q ∈ N
      · refine ⟨N, hN.mem_nhds hq, w₀, hw₀s.contMDiffOn, fun p hp => ?_⟩
        simp only [t]
        split_ifs with h
        · rfl
        · show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p (w₀ p))
          rw [(hfN p hp).mfderiv_eq]
          exact hpos p hp fun he => h (subset_closure (hbV (γ.edges_subset_boundary he)))
      · obtain ⟨v, hv⟩ := hreg q
        obtain ⟨W, hW, σ, hσs, hσ⟩ := exists_section_pos hfs hv
        refine ⟨W ∩ (closure V)ᶜ, inter_mem hW (isClosed_closure.isOpen_compl.mem_nhds
          fun h => hq (hVN h)), σ, hσs.mono inter_subset_left, fun p hp => ?_⟩
        simp only [t, if_neg (show p ∉ closure V from hp.2)]
        exact hσ p hp.1)
  have hwV : ∀ q ∈ closure V, w q = w₀ q := fun q hq => by
    have h := hw q
    simp only [t, if_pos hq] at h
    exact h
  have hwpos : ∀ q ∉ γ.edges, 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) := by
    intro q hq
    by_cases h : q ∈ closure V
    · rw [hwV q h, (hfN q (hVN h)).mfderiv_eq]
      exact hpos q (hVN h) hq
    · have h' := hw q
      simp only [t, if_neg h] at h'
      exact h'
  refine ⟨fun q => w q, f, w.contMDiff, hfs,
    ⟨injective_of_subsingleton _, injective_of_subsingleton _,
      disjoint_left.2 fun _ ⟨i, _⟩ => i.elim0⟩,
    fun q => ⟨fun h => absurd h ?_, ?_⟩, fun i => i.elim0, fun i => i.elim0,
    ⟨hfI, fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩, fun q hq _ => hwpos q hq, fun q => ?_⟩
  · show w q ≠ 0
    by_cases h : q ∈ closure V
    · rw [hwV q h]
      exact hne q (hVN h)
    · intro h0
      have := hwpos q fun he => h (subset_closure (hbV (γ.edges_subset_boundary he)))
      rw [show w q = 0 from h0, map_zero] at this
      exact lt_irrefl _ this
  · rintro (⟨i, -⟩ | ⟨i, -⟩) <;> exact i.elim0
  · rw [(hfN q (hbN (γ.rMinus_subset_boundary hq))).self_of_nhds, hval.1 q hq]
  · rw [(hfN q (hbN (γ.rPlus_subset_boundary hq))).self_of_nhds, hval.2.1 q hq]
  · rw [(hfN _ (hbN (γ.collar_subset i (mem_range_self _) :
      γ.suture i z ∈ (𝓡∂ 3).boundary M))).self_of_nhds, hval.2.2 i z]
  · by_cases hq : q ∈ (𝓡∂ 3).boundary M
    · show γ.IsBoundaryVector q (w q)
      rw [hwV q (subset_closure (hbV hq))]
      exact hbv q
    · exact ⟨fun h => absurd (γ.rPlus_subset_boundary h.1) hq,
        fun h => absurd (γ.rMinus_subset_boundary h.1) hq,
        fun i z t _ h => absurd (h ▸ γ.collar_subset i (mem_range_self (z, t))) hq⟩

end SuturedManifold

end Sutured
