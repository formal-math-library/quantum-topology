/-
Embeddings of half-open cylinders on labelled spheres have products above them.
-/
import Canon.Lemmas.DefectTQFT.Bord.BareLines
import Canon.Lemmas.DefectTQFT.Bord.CutOpen
import Canon.Lemmas.DefectTQFT.Bord.RayCharts
import Canon.Lemmas.DefectTQFT.Bord.StrataLabels
import Canon.Lemmas.Surface.ArcGraph
import Canon.Lemmas.Topology.EndProduct.Proofs.Graph

/-!
# Products above embeddings of half-open cylinders on labelled spheres

On a triangulated sphere with labels the walls form a graph, whose vertices are the points of the
lines.  So an embedding of a half-open cylinder on such a sphere in the one on another, compatible
with the strata, leaves a product, compatible with the labels.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsLabelledSphere`: triangulated spheres with labels.

## Main results

* `DefectTQFT.StratifiedComplex.IsLabelledSphere.isGraphIn`: the walls form a graph.
* `DefectTQFT.StratifiedComplex.IsLabelledSphere.exists_isProductAbove`: the product.
* `DefectTQFT.StratifiedComplex.exists_isProductAbove_sphere`: the product over decorated spheres.
-/

open Set Topology Filter EndProduct PL
open scoped unitInterval

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L L' : Fin 4 → Type u} {S X : StratifiedComplex L 1} {Y : StratifiedComplex L' 1}

variable (S) in
/-- The points of the walls and their ends. -/
def wallGraph : Set S.Space := closure {x | S.pointIndex x = 2}

variable (S) in
/-- The complex triangulates a sphere of dimension two, the walls of which are curves that end at
the lines. -/
structure IsLabelledSphere : Prop where
  nonempty_homeomorph : Nonempty (S.Space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  nonempty_cyclicOrder : ∀ v ∈ S.vertices, Nonempty (CyclicOrder (S.link v))
  frontier : S.Frontier
  isClosedFacets : S.IsClosedFacets

theorem notMem_wallGraph_iff {x : S.Space} :
    x ∉ S.wallGraph ↔ ∀ᶠ y in 𝓝 x, S.pointIndex y ≠ 2 := by
  rw [wallGraph, mem_closure_iff_frequently, not_frequently]
  rfl

/-- A complex can be cut open along the complement of a union of open simplices. -/
theorem exists_isCutOpen {U : Set S.Space} (R : Set (Finset ℕ)) (hR : R ⊆ S.faces)
    (hU : ∀ x, x ∈ U ↔ S.support x.1 ∈ R) : ∃ (P : Type) (_ : TopologicalSpace P)
      (_ : TopologicalSpace.MetrizableSpace P) (π : P → S.Space), IsCutOpen U π := by
  have := (S.finite_faces.subset hR).to_subtype
  have := Fintype.ofFinite (Side R)
  rw [Set.ext hU]
  exact ⟨cutSpace R, inferInstance, inferInstance, uncut hR, isCutOpen_uncut hR⟩

variable (S) in
/-- A complex can be cut open along the walls. -/
theorem exists_isCutOpen_compl : ∃ (P : Type) (_ : TopologicalSpace P)
    (_ : TopologicalSpace.MetrizableSpace P) (π : P → S.Space), IsCutOpen S.wallGraphᶜ π := by
  refine exists_isCutOpen {s ∈ S.faces | ∀ t z, s ⊆ t → S.label t = some z → (z.1 : ℕ) ≠ 2}
    (fun t h => h.1) fun x => ?_
  rw [mem_compl_iff, notMem_wallGraph_iff, eventually_pointIndex_ne_iff]
  exact (and_iff_right x.2.2.2.1).symm

/-- A product that keeps the strata keeps the labels. -/
theorem Frontier.labelAt_eq_of_isProductAbove (hX : X.Frontier) {Z : Type*} [TopologicalSpace Z]
    {j : Z × Ioc (0 : ℝ) 1 → X.Space × Ioc (0 : ℝ) 1} {Φ : X.Space × I → X.Space × Ioc (0 : ℝ) 1}
    (hΦ : IsProductAbove j univ Φ) (hi : ∀ p, X.pointIndex (Φ p).1 = X.pointIndex p.1)
    (q : X.Space × I) : X.labelAt (Φ q).1 = X.labelAt q.1 := by
  have hc : Continuous fun s => (Φ (q.1, s)).1 :=
    continuous_fst.comp ((by simpa using hΦ.continuousOn : Continuous Φ).comp (by fun_prop))
  refine (hX.labelAt_eq_of_isPreconnected (i := X.pointIndex q.1) (isPreconnected_range hc)
    (range_subset_iff.2 fun s => mem_indexSet_iff.2 (hi (q.1, s)))
    (mem_range_self q.2) (mem_range_self 1)).trans ?_
  rw [hΦ.apply_one _ (mem_univ _)]

namespace IsLabelledSphere

/-- A labelled sphere has small plane charts. -/
theorem exists_planeChart (h : S.IsLabelledSphere) {x : S.Space} {U : Set S.Space} (hU : IsOpen U)
    (hx : x ∈ U) : ∃ j : ℂ → S.Space, IsOpenEmbedding j ∧ j 0 = x ∧ range j ⊆ U := by
  obtain ⟨e⟩ := h.nonempty_homeomorph
  obtain ⟨j, hj, hjx, hjU⟩ := Surface.exists_planeChart (x := e x) (hU.preimage e.symm.continuous)
    (by simpa using hx)
  exact ⟨e.symm ∘ j, e.symm.isOpenEmbedding.comp hj, by simp [hjx],
    range_subset_iff.2 fun z => hjU ⟨z, rfl⟩⟩

/-- A point of a wall that is a vertex has two edges in the walls. -/
theorem ncard_edges (h : S.IsLabelledSphere) (v : ℕ) (b : Σ i, L i) (hb : S.label {v} = some b)
    (hb2 : (b.1 : ℕ) = 2) :
    {w | w ≠ v ∧ ∃ a, S.label {v, w} = some a ∧ (a.1 : ℕ) = 2}.ncard = 2 := by
  obtain ⟨a, a', haa', ha, -⟩ := h.isClosedFacets {v} b hb (by rw [Finset.card_singleton, hb2])
  refine (congrArg ncard (Set.ext fun w => ?_)).trans (ncard_pair haa')
  refine ⟨fun ⟨hw, c, hc, hc2⟩ => (ha w).1 ⟨by simpa using hw, ?_⟩, fun hw => ?_⟩
  · rw [Finset.pair_comm, hc, hb]
    refine congrArg some ((h.frontier hc (by simp) hb).resolve_right fun h' => ?_).symm
    have := Fin.lt_def.1 h'
    omega
  · obtain ⟨hwv, hw⟩ := (ha w).2 hw
    exact ⟨by simpa using hwv, b, by rw [Finset.pair_comm, hw, hb], hb2⟩

/-- The regions are the complement of the walls and the lines. -/
theorem pointIndex_eq_three_iff (h : S.IsLabelledSphere) {x : S.Space} :
    S.pointIndex x = 3 ↔ x ∉ S.wallGraph ∧ S.pointIndex x ≠ 1 := by
  refine ⟨fun h3 => ⟨notMem_wallGraph_iff.2 ?_, by omega⟩, fun ⟨h2, h1⟩ => ?_⟩
  · filter_upwards [eventually_support_subset x] with y hy
    have := pointIndex_le h.frontier hy
    omega
  · have := card_support_le x
    have : S.pointIndex x ≠ 2 := fun h => h2 (subset_closure h)
    omega

/-- The walls are what their closure has off the lines. -/
theorem pointIndex_eq_two_iff (h : S.IsLabelledSphere) {x : S.Space} :
    S.pointIndex x = 2 ↔ x ∈ S.wallGraph ∧ S.pointIndex x ≠ 1 := by
  refine ⟨fun h2 => ⟨subset_closure h2, by omega⟩, fun ⟨h2, h1⟩ => ?_⟩
  have := card_support_le x
  have : S.pointIndex x ≠ 3 := fun h3 => (h.pointIndex_eq_three_iff.1 h3).1 h2
  omega

/-- The walls can be cut open at the lines. -/
theorem exists_isCutOpen_walls (h : S.IsLabelledSphere) : ∃ (P : Type) (_ : TopologicalSpace P)
    (_ : TopologicalSpace.MetrizableSpace P) (π : P → S.Space),
      IsCutOpen (S.wallGraph \ {x | S.pointIndex x = 1}) π :=
  exists_isCutOpen {t | ∃ z, S.label t = some z ∧ (z.1 : ℕ) = 2}
    (fun _ ⟨_, hz, _⟩ => mem_faces.2 (hz ▸ rfl)) fun _ =>
      h.pointIndex_eq_two_iff.symm.trans mem_indexSet_iff.symm

/-- **The walls of a labelled sphere form a graph**, whose vertices are the points of the lines. -/
theorem isGraphIn (h : S.IsLabelledSphere) : IsGraphIn S.wallGraph {x | S.pointIndex x = 1} := by
  refine ⟨fun x => ?_⟩
  obtain ⟨F, ψ, hF, hψ, hψx, h2, h3, hF2, hF3⟩ := exists_rayChart h.nonempty_cyclicOrder
    (fun x => (h.exists_planeChart isOpen_univ (mem_univ x)).imp fun _ hj => ⟨hj.1, 0, hj.2.1⟩)
    (fun _ _ _ _ hts hs ht => (h.frontier hs hts ht).elim (fun e => e ▸ le_rfl) le_of_lt)
    h.ncard_edges x
  simp only [mem_indexSet_iff] at h2 h3 hF2 hF3
  have hψF : ∀ (ζ : Circle) (r : ℝ), 0 < r → (ψ (r * ζ) ∈ S.wallGraph ↔ ζ ∈ F) :=
    fun ζ r hr => ⟨fun h' => by_contra fun hζ => (h.pointIndex_eq_three_iff.1 (h3 ζ hζ r hr)).1 h',
      fun hζ => subset_closure (h2 ζ hζ r hr)⟩
  refine ⟨F, ψ, hF, hψ, hψx, hψF, ⟨fun hx => ?_, fun ⟨ζ, hζ⟩ => ?_⟩,
    fun hx hx1 => hF2 (h.pointIndex_eq_two_iff.2 ⟨hx, hx1⟩), fun z hz h1 => ?_⟩
  · obtain ⟨_, ⟨z, rfl⟩, hz⟩ := mem_closure_iff.1 hx _ hψ.isOpen_range ⟨0, hψx⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact nonempty_of_ncard_ne_zero ((hF2 (hψx ▸ hz)).symm ▸ two_ne_zero)
    · obtain ⟨ζ, r, hr, rfl⟩ := exists_ray hz0
      exact ⟨ζ, (hψF ζ r hr).1 (subset_closure hz)⟩
  · have hc : Continuous fun r : ℝ => ψ (r * ζ) := hψ.continuous.comp (by fun_prop)
    simpa [wallGraph, hψx] using map_mem_closure hc (show (0 : ℝ) ∈ closure (Ioi 0) by simp)
      fun r hr => (hψF ζ r hr).2 hζ
  · obtain ⟨ζ, r, hr, rfl⟩ := exists_ray hz
    by_cases hζ : ζ ∈ F
    · exact absurd (h1.symm.trans (h2 ζ hζ r hr)) (by norm_num)
    · exact absurd (h1.symm.trans (h3 ζ hζ r hr)) (by norm_num)

/-- **What is left over a labelled sphere is a product**: an embedding of half-open cylinders on
labelled spheres that is compatible with the strata leaves a product compatible with the labels; it
is the given product near the points of the lines without walls. -/
theorem exists_isProductAbove (hX : X.IsLabelledSphere) (hY : Y.IsLabelledSphere)
    {k : Y.Space × Ioo (0 : ℝ) 2 → X.Space × Ioc (0 : ℝ) 1} (hk : IsOpenEmbedding k)
    (hj : IsEndEmbedding (k ∘ inclusion)) (hl : ∀ q, X.pointIndex (k q).1 = Y.pointIndex q.1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ x, X.IsBareAt x → ∀ᶠ y in 𝓝 x, ∀ t : Ioc (0 : ℝ) 1,
      (y, t) ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r) :
    ∃ Φ : X.Space × I → X.Space × Ioc (0 : ℝ) 1, IsProductAbove (k ∘ inclusion) univ Φ ∧
      (∀ q, X.labelAt (Φ q).1 = X.labelAt q.1) ∧
      ∀ x, X.IsBareAt x → ∀ᶠ y in 𝓝 x, ∀ t,
        (Φ (y, t)).1 = y ∧ ((Φ (y, t)).2 : ℝ) = r + (1 - r) * t := by
  obtain ⟨eX⟩ := hX.nonempty_homeomorph
  obtain ⟨eY⟩ := hY.nonempty_homeomorph
  obtain ⟨P₁, _, _, π₁, hπ₁⟩ := hX.exists_isCutOpen_walls
  obtain ⟨P₂, _, _, π₂, hπ₂⟩ := exists_isCutOpen_compl X
  obtain ⟨Q₁, _, _, ρ₁, hρ₁⟩ := hY.exists_isCutOpen_walls
  obtain ⟨Q₂, _, _, ρ₂, hρ₂⟩ := exists_isCutOpen_compl Y
  have hbare : ∀ x, X.IsBareAt x ↔ x ∈ {x | X.pointIndex x = 1} \ X.wallGraph := fun x =>
    isBareAt_iff.trans (and_congr_right fun _ => notMem_wallGraph_iff.symm)
  have hΓ : ∀ q, (k q).1 ∈ X.wallGraph ↔ q.1 ∈ Y.wallGraph := fun q => by
    rw [← not_iff_not, notMem_wallGraph_iff, notMem_wallGraph_iff, ← map_fst_nhds, eventually_map,
      ← hk.map_nhds_eq, eventually_map, ← map_fst_nhds, eventually_map]
    simp only [hl]
  obtain ⟨Φ, hΦ, hΦΓ, hΦV, hΦs⟩ := exists_isProductAbove_of_graph eX eY hX.isGraphIn hY.isGraphIn
    hπ₁ hπ₂ hρ₁ hρ₂ hk hj hΓ (fun q => by simp only [mem_ofPred_eq, hl]) hr
      fun x hx => hs x ((hbare x).2 hx)
  refine ⟨Φ, hΦ, hX.frontier.labelAt_eq_of_isProductAbove hΦ fun p => ?_,
    fun x hx => hΦs x ((hbare x).1 hx)⟩
  have h1 : X.pointIndex (Φ p).1 = 1 ↔ X.pointIndex p.1 = 1 := hΦV p
  have h2 := hX.pointIndex_eq_two_iff.trans ((and_congr (hΦΓ p) (not_congr h1)).trans
    hX.pointIndex_eq_two_iff.symm)
  have := card_support_le (Φ p).1
  have := card_support_le p.1
  omega

end IsLabelledSphere

variable {D : DefectData.{u} 3}

/-- Decorated spheres are labelled spheres. -/
theorem IsDefectSphere.isLabelledSphere {S : StratifiedComplex D.Label 1}
    (hS : IsDefectSphere D.adjacency (i := 0) S) : S.IsLabelledSphere where
  nonempty_homeomorph :=
    let ⟨f⟩ := FurtherNotions.DefectData.nonempty_homeomorph_sphere hS
    ⟨f⟩
  nonempty_cyclicOrder _ hv := FurtherNotions.RTDefect.nonempty_cyclicOrder hS hv
  frontier := frontier_of_isModelledAt D.exists_isDefectSphere S hS.1
  isClosedFacets := isClosedFacets_of_isModelledAt D.exists_isDefectSphere S hS.1

/-- **What is left over a decorated sphere is a product**, compatible with the labels; it is the
given product near the points without walls. -/
theorem exists_isProductAbove_sphere {X Y : StratifiedComplex D.Label 1}
    (hX : IsDefectSphere D.adjacency (i := 0) X) (hY : IsDefectSphere D.adjacency (i := 0) Y)
    (k : Y.Space × Ioo (0 : ℝ) 2 → X.Space × Ioc (0 : ℝ) 1) (hk : IsOpenEmbedding k)
    (hj : IsEndEmbedding (k ∘ inclusion)) (hl : ∀ q, X.labelAt (k q).1 = Y.labelAt q.1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ x, X.IsBareAt x → ∀ᶠ y in 𝓝 x, ∀ t : Ioc (0 : ℝ) 1,
      (y, t) ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r) :
    ∃ Φ : X.Space × I → X.Space × Ioc (0 : ℝ) 1, IsProductAbove (k ∘ inclusion) univ Φ ∧
      (∀ q, X.labelAt (Φ q).1 = X.labelAt q.1) ∧
      ∀ x, X.IsBareAt x → ∀ᶠ y in 𝓝 x, ∀ t,
        (Φ (y, t)).1 = y ∧ ((Φ (y, t)).2 : ℝ) = r + (1 - r) * t :=
  hX.isLabelledSphere.exists_isProductAbove hY.isLabelledSphere hk hj
    (fun q => by rw [pointIndex, pointIndex, hl]) hr hs

end DefectTQFT.StratifiedComplex
