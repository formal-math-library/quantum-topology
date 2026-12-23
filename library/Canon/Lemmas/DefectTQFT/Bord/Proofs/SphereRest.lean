/-
What embeddings of half-open cylinders on labelled spheres leave.
-/
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SphereProduct
import Canon.Lemmas.DefectTQFT.Bord.Proofs.StraightAxes

/-!
# What is left over labelled spheres

An embedding of a half-open cylinder on a labelled sphere in the one on another, compatible with the
strata, leaves a product compatible with the labels, however the lines without walls run.

## Main result

* `DefectTQFT.StratifiedComplex.IsLabelledSphere.exists_isProductAbove_of_isEndEmbedding`
-/

open Set Topology Filter EndProduct
open scoped unitInterval

universe u

/-- Product structures over the whole space are carried along by homeomorphisms that keep the
top. -/
theorem EndProduct.IsProductAbove.comp_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1} {Φ : X × I → X × Ioc (0 : ℝ) 1}
    {G : X × Ioc (0 : ℝ) 1 ≃ₜ X × Ioc (0 : ℝ) 1}
    (hG : ∀ x, G (x, ⟨1, one_pos, le_rfl⟩) = (x, ⟨1, one_pos, le_rfl⟩))
    (h : IsProductAbove (G ∘ j) univ Φ) : IsProductAbove j univ (G.symm ∘ Φ) := by
  have hj (s) : G.symm '' ((G ∘ j) '' s) = j '' s := by
    rw [image_comp, G.image_symm, preimage_image_eq _ G.injective]
  refine ⟨G.symm.continuous.comp_continuousOn h.continuousOn, G.symm.injective.comp_injOn h.injOn,
    ?_, fun x hx => ?_, ?_⟩
  · rw [image_comp, h.image_eq, image_sdiff G.symm.injective, hj]
    simp
  · rw [Function.comp_apply, h.apply_one x hx, G.symm_apply_eq, hG]
  · rw [image_comp, h.image_zero, image_inter G.symm.injective, hj]
    simp

namespace DefectTQFT.StratifiedComplex.IsLabelledSphere

variable {L L' : Fin 4 → Type u} {X : StratifiedComplex L 1} {Y : StratifiedComplex L' 1}

/-- **What is left over a labelled sphere is a product**: an embedding of half-open cylinders on
labelled spheres that is compatible with the strata leaves a product compatible with the labels. -/
theorem exists_isProductAbove_of_isEndEmbedding (hX : X.IsLabelledSphere) (hY : Y.IsLabelledSphere)
    {k : Y.Space × Ioo (0 : ℝ) 2 → X.Space × Ioc (0 : ℝ) 1} (hk : IsOpenEmbedding k)
    (hj : IsEndEmbedding (k ∘ inclusion)) (hl : ∀ q, X.pointIndex (k q).1 = Y.pointIndex q.1) :
    ∃ Φ : X.Space × I → X.Space × Ioc (0 : ℝ) 1, IsProductAbove (k ∘ inclusion) univ Φ ∧
      ∀ q, X.labelAt (Φ q).1 = X.labelAt q.1 := by
  obtain ⟨e⟩ := hX.nonempty_homeomorph
  obtain ⟨e'⟩ := hY.nonempty_homeomorph
  have : CompactSpace X.Space := e.symm.compactSpace
  have : CompactSpace Y.Space := e'.symm.compactSpace
  -- discs around the points without walls
  have hB := finite_setOf_isBareAt X
  obtain ⟨V, hV, hVd⟩ := hB.t2_separation
  have hU (x : {x | X.IsBareAt x}) : ∃ U : Set X.Space, IsOpen U ∧ x.1 ∈ U ∧ U ⊆ V x ∧
      ∀ y ∈ U, y ≠ x.1 → X.pointIndex y = 3 := by
    have h1 : ∀ᶠ y in 𝓝 x.1, X.pointIndex y ≠ 2 := (isBareAt_iff.1 x.2).2
    have h2 : ∀ᶠ y in 𝓝 x.1, y ≠ x.1 → X.pointIndex y ≠ 1 := by
      filter_upwards [(hX.isGraphIn.finite_vertices.subset (sdiff_subset (t := {x.1}))).isClosed
        |>.isOpen_compl.mem_nhds fun h => h.2 rfl] with y hy hyx hy1
      exact hy ⟨hy1, hyx⟩
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
      ((h1.and h2).and ((hV x).2.mem_nhds (hV x).1))
    refine ⟨U, hUo, hxU, fun y hy => (hU y hy).2, fun y hy hyx => ?_⟩
    have h3 := (hU y hy).1
    have h4 := card_support_le y
    have h5 := h3.2 hyx
    omega
  choose U hUo hxU hUV hU3 using hU
  choose ψ hψ hψ0 hψU using fun x => hX.exists_planeChart (hUo x) (hxU x)
  have hbare (q) : X.IsBareAt (k q).1 ↔ Y.IsBareAt q.1 := by
    rw [isBareAt_iff, isBareAt_iff, hl, ← map_fst_nhds, eventually_map, ← hk.map_nhds_eq,
      eventually_map, ← map_fst_nhds, eventually_map]
    simp only [hl]
  obtain ⟨G, r, hr, hG1, hGd, hjG, hs⟩ := exists_homeomorph_straight hk hj hB
    (B' := {y | Y.IsBareAt y}) hbare hψ hψ0
    (fun x x' h => ((hVd x.2 x'.2 (Subtype.coe_ne_coe.2 h)).mono (hUV x) (hUV x')).mono (hψU x)
      (hψU x')) fun y _ => (hY.exists_planeChart isOpen_univ (mem_univ y)).imp fun _ h =>
        ⟨h.1, h.2.1⟩
  have hGi (p) : X.pointIndex (G p).1 = X.pointIndex p.1 := by
    obtain h | ⟨x, z, z', h1, h2, h3⟩ := hGd p
    · rw [h]
    · have key {z} (hz : z ≠ 0) : X.pointIndex (ψ x z) = 3 := hU3 x _ (hψU x ⟨z, rfl⟩) fun h =>
        hz ((hψ x).injective (h.trans (hψ0 x).symm))
      rw [h1, h2]
      by_cases hz : z = 0
      · rw [hz, h3.1 hz]
      · rw [key hz, key (mt h3.2 hz)]
  obtain ⟨Φ, hΦ, hΦl, -⟩ := hX.exists_isProductAbove hY (G.isOpenEmbedding.comp hk) hjG
    (fun q => (hGi _).trans (hl q)) hr hs
  have hΦ' := IsProductAbove.comp_symm hG1 hΦ
  refine ⟨_, hΦ', hX.frontier.labelAt_eq_of_isProductAbove hΦ' fun p => ?_⟩
  have h1 := hGi (G.symm (Φ p))
  rw [G.apply_symm_apply] at h1
  exact h1.symm.trans (by rw [pointIndex, pointIndex, hΦl])

end DefectTQFT.StratifiedComplex.IsLabelledSphere
