/-
Surgery on a graph clasper presented by maps, in manifolds with or without boundary.
-/
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.Clasper.FramedSurgeryReindex
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.Manifold.RightInverseCorners

/-!
# Surgery on a graph clasper presented by maps

A result of surgery on a graph clasper in a 3-manifold without boundary is presented by a map
`f` and new solid tori (`Clasper.IsFramedSurgery`) in which `f` embeds the complement of the
cores of the solid tori as an open set.  In a manifold which may have boundary, a surgery
realised inside a piece of the interior by a map with compact support is presented in this way.

## Main results

* `Clasper.IsFramedSurgery.reindex`: surgery along framed solid tori does not depend on the
  indexing of the solid tori.
* `Clasper.GraphClasper.isSurgeryResult_iff_exists_isFramedSurgery`: in a 3-manifold without
  boundary the results of surgery on a graph clasper are the manifolds presented in this way.
* `Clasper.GraphClasper.IsSurgeryTube.exists_isFramedSurgery_map`: a surgery realised inside a
  piece of the interior presents the manifold itself as a result of the surgery.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Clasper

namespace GraphClasper

section Boundaryless

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {γ : Set M}

/-- In a 3-manifold without boundary, the results of surgery on a graph clasper are the oriented
manifolds presented by a map and new solid tori as results of the surgery along a system of solid
tori of the clasper, the map embedding the complement of the cores as an open set. -/
theorem isSurgeryResult_iff_exists_isFramedSurgery {G : GraphClasper oM γ} :
    G.IsSurgeryResult oN ↔
      ∃ (U : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M) (f : M → N)
        (ν : Fin G.numEdges × Bool → ℝ × ℂ → N),
        G.IsSurgeryTube U κ ∧ IsFramedSurgery oM κ oN f ν ∧
          IsOpenEmbedding ((tubeCores κ)ᶜ.domRestrict f) := by
  constructor
  · rintro ⟨U, κ, hκ, c, e, L, T, hT, hD⟩
    obtain ⟨f, ν, h⟩ := exists_isFramedSurgery_of_isOrientedDehnSurgery hD
    have hTκ : (fun x => T (e.symm x)) = κ := funext fun x => by rw [hT, e.apply_symm_apply]
    have h' := h.reindex e.symm
    rw [hTκ] at h'
    refine ⟨U, κ, f, _, hκ, h', IsOpenEmbedding.of_continuous_injective_isOpenMap
      (h'.2.1.continuousOn.domRestrict) (injOn_iff_injective.1 h'.2.2.1) fun V hV => ?_⟩
    have hVo : IsOpen (Subtype.val '' V) :=
      (h'.1.isCompact_tubeCores.isClosed.isOpen_compl.isOpenMap_subtype_val) V hV
    have heq : (tubeCores κ)ᶜ.domRestrict f '' V = f '' (Subtype.val '' V) := by
      rw [image_image]
      rfl
    rw [heq]
    exact h'.isOpen_image hVo (by rintro _ ⟨p, -, rfl⟩; exact p.2)
  · rintro ⟨U, κ, f, ν, hκ, h, -⟩
    have : T2Space N := h.t2Space
    exact hκ.isSurgeryResult_of_isTubeRegluing h.2

end Boundaryless

section Corners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace E M₀]
  [IsManifold 𝓘(ℝ, E) ∞ M₀]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o₀ : Manifold.Orientation 𝓘(ℝ, E) M₀} {γ₀ : Set M₀} {o : Manifold.Orientation I M} {γ : Set M}

/-- A surgery realised inside a piece of the interior of a manifold, which may have boundary,
presents the manifold itself as a result of the surgery: let `f` and the solid tori `ν x` realise
the surgery along a system of solid tori `κ` of a graph clasper in `M₀`, with `f` the identity
outside a compact set, and let `j` be a smooth injective orientation-preserving map of `M₀` into
the interior of `(M, o)`.  Then `M` is presented as the result of the surgery along the image
tori by a map which embeds the complement of their cores as an open set. -/
theorem IsSurgeryTube.exists_isFramedSurgery_map {G : GraphClasper o₀ γ₀} {U : Set M₀}
    {κ ν : Fin G.numEdges × Bool → ℝ × ℂ → M₀} (hU : G.IsSurgeryTube U κ) {f : M₀ → M₀}
    (hf : IsTubeExchange o₀ κ ν f) {K : Set M₀} (hK : IsCompact K)
    (hfK : ∀ p, p ∉ K → f p = p) {j : M₀ → M} (hj : ContMDiff 𝓘(ℝ, E) I ∞ j)
    (hinj : Function.Injective j) (hor : o₀.Preserves o j)
    (hint : ∀ x, j x ∈ I.interior M) (hγ : ∀ x, j x ∈ γ ↔ x ∈ γ₀) :
    ∃ (V : Set M) (κ' : Fin G.numEdges × Bool → ℝ × ℂ → M) (f' : M → M)
      (ν' : Fin G.numEdges × Bool → ℝ × ℂ → M),
      (G.map o γ j hj hinj hor hint hγ).IsSurgeryTube V κ' ∧
        IsFramedSurgery o κ' o f' ν' ∧ IsOpenEmbedding ((tubeCores κ')ᶜ.domRestrict f') := by
  set f' : M → M := Function.extend j (j ∘ f) id
  have hc : IsClosed (tubeCores κ) := hU.isCompact_tubeCores.isClosed
  have hU' := hU.map (o' := o) (γ' := γ) (hj := hj) (hinj := hinj) (hor := hor) (hint := hint)
    (hγ := hγ)
  have hF : IsTubeExchange o (fun x => j ∘ κ x) (fun x => j ∘ ν x) f' :=
    hf.map hc hK hfK hj hinj hor
  have hcores : tubeCores (fun x => j ∘ κ x) = j '' tubeCores κ := tubeCores_comp κ j
  refine ⟨_, fun x => j ∘ κ x, f', fun x => j ∘ ν x, hU', ⟨hU'.isFramedTubes, hF⟩, ?_⟩
  obtain ⟨hsm, hinjf, -⟩ := hF
  -- `j` maps neighbourhoods onto neighbourhoods
  have hjnhds : ∀ q, 𝓝 (j q) ≤ Filter.map j (𝓝 q) := fun q S hS => by
    obtain ⟨g, hg1, hg2, hg3⟩ := Manifold.exists_contMDiffAt_rightInverse_of_corners (n := ∞)
      (by simp) (hj q) (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hor q))
    have hgS : g ⁻¹' (j ⁻¹' S) ∈ 𝓝 (j q) :=
      hg2.continuousAt.preimage_mem_nhds (by rw [hg1]; exact hS)
    filter_upwards [hgS, hg3] with y hy hy'
    rwa [← hy']
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hsm.continuousOn.domRestrict
    (injOn_iff_injective.1 hinjf) fun W hW => ?_
  have hcl : IsClosed (tubeCores fun x => j ∘ κ x) := hU'.isCompact_tubeCores.isClosed
  have hWo : IsOpen (Subtype.val '' W) := hcl.isOpen_compl.isOpenMap_subtype_val W hW
  suffices h : IsOpen (f' '' (Subtype.val '' W)) by
    rw [image_image] at h
    exact h
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  suffices hmap : 𝓝 (f' y) ≤ Filter.map f' (𝓝 y) from
    hmap (Filter.image_mem_map (hWo.mem_nhds hy))
  by_cases hyr : y ∈ range j
  · obtain ⟨q, rfl⟩ := hyr
    have hq : q ∈ (tubeCores κ)ᶜ := fun hq => by
      obtain ⟨p, -, hp⟩ := hy
      exact p.2 (hp ▸ hcores.symm ▸ mem_image_of_mem j hq)
    have hfq : 𝓝 (f q) ≤ Filter.map f (𝓝 q) := by
      have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f q :=
        (hf.1.contMDiffAt (hc.isOpen_compl.mem_nhds hq)).of_le (by simp)
      exact (Manifold.map_nhds_eq_of_bijective_mfderiv h1
        (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hf.2.2.1 q hq))).ge
    have hcomp : f' ∘ j = j ∘ f := funext fun z => hinj.extend_apply _ _ z
    calc 𝓝 (f' (j q)) = 𝓝 (j (f q)) := congrArg 𝓝 (congrFun hcomp q)
      _ ≤ Filter.map j (Filter.map f (𝓝 q)) := (hjnhds _).trans (Filter.map_mono hfq)
      _ = Filter.map f' (Filter.map j (𝓝 q)) := by rw [Filter.map_map, Filter.map_map, hcomp]
      _ ≤ Filter.map f' (𝓝 (j q)) := Filter.map_mono hj.continuous.continuousAt
  · have hnear : f' =ᶠ[𝓝 y] id := by
      have hyK : y ∈ (j '' K)ᶜ := fun ⟨q, _, hq⟩ => hyr ⟨q, hq⟩
      filter_upwards [(hK.image hj.continuous).isClosed.isOpen_compl.mem_nhds hyK] with z hz
      by_cases hzr : z ∈ range j
      · obtain ⟨q, rfl⟩ := hzr
        rw [show f' (j q) = j (f q) from hinj.extend_apply _ _ q,
          hfK q fun hq => hz ⟨q, hq, rfl⟩]
        rfl
      · exact Function.extend_apply' _ _ _ hzr
    rw [Filter.map_congr hnear, Filter.map_id, hnear.eq_of_nhds]
    rfl

end Corners

end GraphClasper

end Clasper
