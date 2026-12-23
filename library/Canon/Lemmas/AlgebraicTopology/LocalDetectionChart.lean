/-
Detection at one point of the image of a compact convex set under a chart.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionConvex
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision

/-!
# Detection at one point in a chart

Let `g` map an open subset `D` of a normed space of finite dimension homeomorphically onto an
open subset of a Hausdorff space, and let `K` be a compact convex subset of `D`.  The homology
relative to the complement of `g '' K` is the local homology at any point of `g '' K`: a chain
whose boundary misses `g '' K` and which is homologous to zero relative to the complement of one
point of `g '' K` is homologous to zero relative to the complement of `g '' K`.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

/-- **Detection at one point in a chart.**  Let `g` map an open subset `D` of a normed space of
finite dimension homeomorphically onto an open subset of a Hausdorff space, and let `K` be a
compact convex subset of `D`.  A chain whose boundary misses `g '' K` and which is homologous to
zero relative to the complement of one point of `g '' K` is homologous to zero relative to the
complement of `g '' K`. -/
theorem homologousRel_compl_zero_of_convex_chart {X : Type} [TopologicalSpace X] [T2Space X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E}
    (hD : IsOpen D) {g : E → X} (hg : ContinuousOn g D) (hinj : Set.InjOn g D)
    (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U)) {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKD : K ⊆ D) {i : ℕ} (z : singularChain X i)
    (hz : singularChainBoundary X i z ∈ singularChainsIn X (g '' K)ᶜ (i - 1)) {x : X}
    (hx : x ∈ g '' K) (h : HomologousRel {x}ᶜ z 0) : HomologousRel (g '' K)ᶜ z 0 := by
  -- the chart, as an open embedding of the subspace `D`
  let f : C(D, X) := ⟨D.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩
  have hf : Topology.IsOpenEmbedding f := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous
      (Set.injOn_iff_injective.1 hinj) fun U hU => ?_
    have hfU : f '' U = g '' (Subtype.val '' U) := by
      rw [Set.image_image]
      rfl
    rw [hfU]
    exact hopen _ (Subtype.coe_image_subset D U) (hD.isOpenMap_subtype_val U hU)
  -- linear coordinates on `D`, as an open embedding into a Euclidean space
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let j : C(D, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    ⟨fun y => L y, L.continuous.comp continuous_subtype_val⟩
  have hj : Topology.IsOpenEmbedding j :=
    L.toHomeomorph.isOpenEmbedding.comp hD.isOpenEmbedding_subtypeVal
  -- the compact convex set, in `D` and in the coordinates
  let K₀ : Set D := Subtype.val ⁻¹' K
  have hfK : f '' K₀ = g '' K := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hKD hk⟩, hk, rfl⟩
  have hjK : j '' K₀ = L '' K := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hKD hk⟩, hk, rfl⟩
  have hfK' : IsClosed (f '' K₀) := by
    rw [hfK]
    exact (hK.image_of_continuousOn (hg.mono hKD)).isClosed
  have hLK : IsCompact (L '' K) := hK.image L.continuous
  have hjK' : IsClosed (j '' K₀) := by
    rw [hjK]
    exact hLK.isClosed
  obtain ⟨k, hk, rfl⟩ := hx
  let y : D := ⟨k, hKD hk⟩
  rw [← hfK] at hz ⊢
  -- excision: the chain comes from a chain `c` of `D`
  obtain ⟨c, hc, hzc⟩ := exists_homologousRel_singularChainPush hf hfK' z hz
  -- `c` is homologous to zero relative to the complement of the point over `g k`
  have h1 : HomologousRel (f '' {y})ᶜ (singularChainPush i f c) 0 := by
    rw [Set.image_singleton]
    refine ((HomologousRel.mono ?_ hzc).symm).trans h
    exact Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 ⟨y, hk, rfl⟩)
  have h2 : HomologousRel ({y}ᶜ : Set D) c 0 :=
    homologousRel_compl_of_singularChainPush hf
      (by rw [Set.image_singleton]; exact isClosed_singleton) h1
  -- in the coordinates: from the point to the compact convex set
  have h3 : HomologousRel ({L k}ᶜ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (singularChainPush i j c) 0 := by
    have h3' := HomologousRel.singularChainPush_compl hj.injective h2
    rwa [map_zero, Set.image_singleton] at h3'
  have hbd : singularChainBoundary _ i (singularChainPush i j c) ∈
      singularChainsIn _ (L '' K)ᶜ (i - 1) := by
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn (i - 1) j (fun p hp => ?_) hc
    rintro ⟨k', hk', hkp⟩
    have hkp' : k' = (p : E) := L.injective hkp
    exact hp (show (p : E) ∈ K from hkp' ▸ hk')
  have h4 : HomologousRel (j '' K₀)ᶜ (singularChainPush i j c) 0 := by
    rw [hjK]
    exact homologousRel_compl_zero_of_convex hLK (hKc.linear_image L.toLinearMap)
      (singularChainPush i j c) hbd ⟨k, hk, rfl⟩ h3
  -- back in `D`, and then in `X`
  have h5 : HomologousRel K₀ᶜ c 0 := homologousRel_compl_of_singularChainPush hj hjK' h4
  have h6 := HomologousRel.singularChainPush_compl hf.injective h5
  rw [map_zero] at h6
  exact hzc.trans h6

end AlgebraicTopology
