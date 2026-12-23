/-
The two sides of a connected proper surface that separates a three-manifold.
-/
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.TopManifold.Submanifold
import Mathlib.Analysis.Convex.PathConnected

/-!
# The sides of a separating component

A component `F` of a proper surface in a connected three-manifold, whose complement is
disconnected, is the common part of two closed path connected sets covering the manifold, which
are half spaces in charts at its points.

## Main results

* `CyclicSurgery.exists_sides`
-/

open Set Metric Topology

namespace CyclicSurgery

variable {M : Type*} [TopologicalSpace M]

/-- The vertical unit vector of space. -/
noncomputable def vert (t : ℝ) : EuclideanSpace ℝ (Fin 3) := t • EuclideanSpace.single 2 1

theorem vert_apply_two (t : ℝ) : vert t 2 = t := by simp [vert]

/-- The height in space. -/
def ht (v : EuclideanSpace ℝ (Fin 3)) : ℝ := v 2

theorem isLinearMap_ht : IsLinearMap ℝ ht := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- A chart about a point of `S`, read in a convex model that contains its vertical lines and
shrunk to a ball, sees only the component of the point, and cuts out connected halves, each of
which comes close to every point of the component in the chart. -/
theorem exists_ball_chart {X : Type*} [TopologicalSpace X] {ι : X → EuclideanSpace ℝ (Fin 3)} (hι : IsInducing ι)
    (hconv : Convex ℝ (range ι)) (hvert : ∀ v ∈ range ι, ∀ t : ℝ, v + vert t ∈ range ι)
    (Φ : OpenPartialHomeomorph M X) {S : Set M} {x : M} (hx : x ∈ Φ.source) (hxS : x ∈ S)
    (hS : ∀ y ∈ Φ.source, y ∈ S ↔ ι (Φ y) 2 = 0) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ Φ.source ∧ W ∩ S ⊆ connectedComponentIn S x ∧
      IsPathConnected (W ∩ S) ∧
      IsPreconnected (W ∩ {y | 0 < ι (Φ y) 2}) ∧ IsPreconnected (W ∩ {y | ι (Φ y) 2 < 0}) ∧
      (∀ y ∈ W ∩ S, y ∈ closure (W ∩ {y | 0 < ι (Φ y) 2}) ∧
        y ∈ closure (W ∩ {y | ι (Φ y) 2 < 0})) ∧
      IsPathConnected (W ∩ {y | 0 ≤ ι (Φ y) 2}) ∧ IsPathConnected (W ∩ {y | ι (Φ y) 2 ≤ 0}) := by
  obtain ⟨O, hO, hOe⟩ := hι.isOpen_iff.1 Φ.open_target
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (ι (Φ x)) (by
    rw [← mem_preimage, hOe]; exact Φ.map_source hx)
  have hBt : ι ⁻¹' ball (ι (Φ x)) ε ⊆ Φ.target := fun v hv => hOe ▸ hball hv
  let W : Set M := Φ.source ∩ Φ ⁻¹' (ι ⁻¹' ball (ι (Φ x)) ε)
  have hW : IsOpen W := Φ.isOpen_inter_preimage (isOpen_ball.preimage hι.continuous)
  -- a part of the ball seen in the manifold
  have himg : ∀ A : Set (EuclideanSpace ℝ (Fin 3)),
      W ∩ {y | ι (Φ y) ∈ A} = Φ.symm '' (ι ⁻¹' (ball (ι (Φ x)) ε ∩ A)) := fun A => by
    ext y
    constructor
    · rintro ⟨⟨hy, hyB⟩, hyA⟩
      exact ⟨Φ y, ⟨hyB, hyA⟩, Φ.left_inv hy⟩
    · rintro ⟨v, ⟨hvB, hvA⟩, rfl⟩
      have hv := hBt hvB
      refine ⟨⟨Φ.map_target hv, ?_⟩, ?_⟩
      · show ι (Φ (Φ.symm v)) ∈ ball (ι (Φ x)) ε
        rw [Φ.right_inv hv]; exact hvB
      · show ι (Φ (Φ.symm v)) ∈ A
        rw [Φ.right_inv hv]; exact hvA
  have hsub : ∀ A : Set (EuclideanSpace ℝ (Fin 3)),
      ι '' (ι ⁻¹' (ball (ι (Φ x)) ε ∩ A)) = ball (ι (Φ x)) ε ∩ A ∩ range ι := fun A =>
    image_preimage_eq_inter_range
  have hpre : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ A →
      IsPreconnected (W ∩ {y | ι (Φ y) ∈ A}) := fun A hA => by
    rw [himg]
    refine IsPreconnected.image ?_ _ (Φ.continuousOn_symm.mono fun v hv => hBt hv.1)
    rw [← hι.isPreconnected_image, hsub]
    exact (((convex_ball _ ε).inter hA).inter hconv).isPreconnected
  have hpath : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ A → ι (Φ x) ∈ A →
      IsPathConnected (W ∩ {y | ι (Φ y) ∈ A}) := fun A hA hxA => by
    rw [himg]
    refine IsPathConnected.image' ?_ (Φ.continuousOn_symm.mono fun v hv => hBt hv.1)
    rw [hι.isPathConnected_iff, hsub]
    exact (((convex_ball _ ε).inter hA).inter hconv).isPathConnected
      ⟨ι (Φ x), ⟨mem_ball_self hε, hxA⟩, mem_range_self _⟩
  have hx0 : ι (Φ x) 2 = 0 := (hS x hx).1 hxS
  have hWS : W ∩ S = W ∩ {y | ι (Φ y) ∈ {v | ht v = 0}} := by
    ext y
    exact and_congr_right fun hy => hS y hy.1
  have hxW : x ∈ W := ⟨hx, mem_ball_self hε⟩
  have hslice : IsPathConnected (W ∩ S) :=
    hWS ▸ hpath _ (convex_hyperplane isLinearMap_ht 0) hx0
  -- small vertical moves stay in the chart
  have hmove : ∀ y ∈ W ∩ S, ∀ s : ℝ → ℝ, Continuous s → s 0 = 0 →
      ∀ A : Set (EuclideanSpace ℝ (Fin 3)),
        (∀ᶠ t in 𝓝[>] (0 : ℝ), ι (Φ y) + vert (s t) ∈ A) →
        y ∈ closure (W ∩ {z | ι (Φ z) ∈ A}) := by
    intro y hy s hs hs0 A hA
    rw [_root_.mem_closure_iff]
    intro V hV hyV
    have hnhds : Φ.target ∩ Φ.symm ⁻¹' V ∩ ι ⁻¹' ball (ι (Φ x)) ε ∈ 𝓝 (Φ y) :=
      ((Φ.symm.isOpen_inter_preimage hV).inter (isOpen_ball.preimage hι.continuous)).mem_nhds
        ⟨⟨Φ.map_source hy.1.1, by rwa [mem_preimage, Φ.left_inv hy.1.1]⟩, hy.1.2⟩
    rw [hι.nhds_eq_comap, Filter.mem_comap] at hnhds
    obtain ⟨U, hU, hUsub⟩ := hnhds
    have htend : Filter.Tendsto (fun t => ι (Φ y) + vert (s t)) (𝓝[>] 0) (𝓝 (ι (Φ y))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h : Continuous fun t => ι (Φ y) + vert (s t) := by
        unfold vert
        fun_prop
      simpa [hs0, vert] using h.tendsto 0
    obtain ⟨t, htU, htA⟩ := ((htend.eventually_mem hU).and hA).exists
    obtain ⟨v, hv⟩ := hvert _ (mem_range_self (Φ y)) (s t)
    have hv' := hUsub (show v ∈ ι ⁻¹' U by rw [mem_preimage, hv]; exact htU)
    refine ⟨Φ.symm v, hv'.1.2, ?_⟩
    rw [himg]
    exact ⟨v, ⟨hv'.2, by rw [hv]; exact htA⟩, rfl⟩
  refine ⟨W, hW, hxW, inter_subset_left,
    hslice.isConnected.isPreconnected.subset_connectedComponentIn ⟨hxW, hxS⟩ inter_subset_right,
    hslice,
    hpre {v | 0 < ht v} (convex_halfSpace_gt isLinearMap_ht 0),
    hpre {v | ht v < 0} (convex_halfSpace_lt isLinearMap_ht 0),
    fun y hy => ⟨?_, ?_⟩,
    hpath {v | 0 ≤ ht v} (convex_halfSpace_ge isLinearMap_ht 0) hx0.ge,
    hpath {v | ht v ≤ 0} (convex_halfSpace_le isLinearMap_ht 0) hx0.le⟩
  · have hy0 : ι (Φ y) 2 = 0 := (hS y hy.1.1).1 hy.2
    refine hmove y hy id continuous_id rfl {v | 0 < ht v} ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    show 0 < (ι (Φ y) + vert t) 2
    simpa [hy0, vert_apply_two] using ht'
  · have hy0 : ι (Φ y) 2 = 0 := (hS y hy.1.1).1 hy.2
    refine hmove y hy (fun t => -t) continuous_neg neg_zero {v | ht v < 0} ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    show (ι (Φ y) + vert (-t)) 2 < 0
    simpa [hy0, vert_apply_two] using ht'

/-- A point of `S` has a neighbourhood cut by `S` in two connected halves, which are all of it
off `S`. -/
structure HalvesAt (S : Set M) (x : M) where
  /-- The neighbourhood. -/
  nhd : Set M
  /-- The height over `S`. -/
  height : M → ℝ
  isOpen_nhd : IsOpen nhd
  mem_nhd : x ∈ nhd
  mem_iff : ∀ y ∈ nhd, y ∈ S ↔ height y = 0
  subset_component : nhd ∩ S ⊆ connectedComponentIn S x
  isPathConnected_slice : IsPathConnected (nhd ∩ S)
  isPreconnected_pos : IsPreconnected (nhd ∩ {y | 0 < height y})
  isPreconnected_neg : IsPreconnected (nhd ∩ {y | height y < 0})
  mem_closure_halves : ∀ y ∈ nhd ∩ S, y ∈ closure (nhd ∩ {y | 0 < height y}) ∧
    y ∈ closure (nhd ∩ {y | height y < 0})
  isPathConnected_nonneg : IsPathConnected (nhd ∩ {y | 0 ≤ height y})
  isPathConnected_nonpos : IsPathConnected (nhd ∩ {y | height y ≤ 0})

/-- The model plane is where the last coordinate vanishes. -/
theorem mem_coordPlane_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ TopManifold.coordPlane 3 2 ↔ v 2 = 0 := by
  refine ⟨fun h => h 2 le_rfl, fun h i hi => ?_⟩
  obtain rfl : i = 2 := by omega
  exact h

/-- A flat chart gives halves, with the last coordinate as height. -/
theorem exists_halves_interior {S : Set M} {x : M} (hx : x ∈ S)
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hxΦ : x ∈ Φ.source)
    (himg : Φ '' (Φ.source ∩ S) = Φ.target ∩ TopManifold.coordPlane 3 2) :
    ∃ D : HalvesAt S x, D.nhd ⊆ Φ.source ∧ ∀ y, D.height y = Φ y 2 := by
  have hmem : ∀ y ∈ Φ.source, y ∈ S ↔ id (Φ y) 2 = 0 := fun y hy => by
    refine ⟨fun h => (mem_coordPlane_iff _).1 (himg.subset ⟨y, ⟨hy, h⟩, rfl⟩).2, fun h => ?_⟩
    obtain ⟨z, hz, hzy⟩ := himg.symm.subset ⟨Φ.map_source hy, (mem_coordPlane_iff _).2 h⟩
    exact Φ.injOn hz.1 hy hzy ▸ hz.2
  obtain ⟨W, hW, hxW, hWsrc, h1, h0, h2, h3, h4, h5, h6⟩ := exists_ball_chart IsInducing.id
    (by rw [range_id]; exact convex_univ) (fun v _ t => mem_range_self _) Φ hxΦ hx hmem
  exact ⟨⟨W, _, hW, hxW, fun y hy => hmem y (hWsrc hy), h1, h0, h2, h3, h4, h5, h6⟩, hWsrc,
    fun _ => rfl⟩

/-- A boundary chart gives halves, with the last coordinate as height. -/
theorem exists_halves_boundary {S : Set M} {x : M} (hx : x ∈ S)
    (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) (hxΦ : x ∈ Φ.source)
    (himg : Φ '' (Φ.source ∩ S) = Φ.target ∩ {v | v.1 ∈ TopManifold.coordPlane 3 2}) :
    ∃ D : HalvesAt S x, D.nhd ⊆ Φ.source ∧ ∀ y, D.height y = (Φ y).1 2 := by
  have hmem : ∀ y ∈ Φ.source, y ∈ S ↔ (Φ y).1 2 = 0 := fun y hy => by
    refine ⟨fun h => (mem_coordPlane_iff _).1 (himg.subset ⟨y, ⟨hy, h⟩, rfl⟩).2, fun h => ?_⟩
    obtain ⟨z, hz, hzy⟩ := himg.symm.subset ⟨Φ.map_source hy, (mem_coordPlane_iff _).2 h⟩
    exact Φ.injOn hz.1 hy hzy ▸ hz.2
  obtain ⟨W, hW, hxW, hWsrc, h1, h0, h2, h3, h4, h5, h6⟩ := exists_ball_chart
    (X := EuclideanHalfSpace 3) IsInducing.subtypeVal
    (by
      have e : range (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) =
          {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} :=
        Subset.antisymm (range_subset_iff.2 fun v => v.2) fun v hv => ⟨⟨v, hv⟩, rfl⟩
      exact e ▸ convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    (fun v hv t => by
      obtain ⟨⟨v, hv0⟩, rfl⟩ := hv
      exact ⟨⟨v + vert t, by simpa [vert] using hv0⟩, rfl⟩)
    Φ hxΦ hx hmem
  exact ⟨⟨W, _, hW, hxW, fun y hy => hmem y (hWsrc hy), h1, h0, h2, h3, h4, h5, h6⟩, hWsrc,
    fun _ => rfl⟩

/-- Every point of a proper surface has halves. -/
theorem nonempty_halvesAt {S : Set M} (hS : TopManifold.IsProperSubmanifold 3 2 S)
    {x : M} (hx : x ∈ S) : Nonempty (HalvesAt S x) := by
  rcases hS.2.2 x hx with ⟨Φ, hxΦ, himg⟩ | ⟨-, Φ, hxΦ, -, himg⟩
  · obtain ⟨D, -⟩ := exists_halves_interior hx Φ hxΦ himg; exact ⟨D⟩
  · obtain ⟨D, -⟩ := exists_halves_boundary hx Φ hxΦ himg; exact ⟨D⟩

namespace HalvesAt

variable {S : Set M} {x : M} (D : HalvesAt S x)

theorem pos_nonempty (hx : x ∈ S) : (D.nhd ∩ {y | 0 < D.height y}).Nonempty :=
  closure_nonempty_iff.1 ⟨x, (D.mem_closure_halves x ⟨D.mem_nhd, hx⟩).1⟩

theorem neg_nonempty (hx : x ∈ S) : (D.nhd ∩ {y | D.height y < 0}).Nonempty :=
  closure_nonempty_iff.1 ⟨x, (D.mem_closure_halves x ⟨D.mem_nhd, hx⟩).2⟩

/-- Off `S` the neighbourhood is the two halves. -/
theorem cases {q : M} (hS : connectedComponentIn S x = connectedComponentIn S q) {z : M}
    (hz : z ∈ D.nhd) : z ∈ connectedComponentIn S q ∨
      z ∈ D.nhd ∩ {y | 0 < D.height y} ∨ z ∈ D.nhd ∩ {y | D.height y < 0} := by
  rcases lt_trichotomy (D.height z) 0 with h | h | h
  · exact .inr (.inr ⟨hz, h⟩)
  · exact .inl (hS ▸ D.subset_component ⟨hz, (D.mem_iff z hz).2 h⟩)
  · exact .inr (.inl ⟨hz, h⟩)

end HalvesAt

section Sides

variable {S : Set M} {p : M}

/-- Each half avoids the component, so it lies in one of two open sets off it. -/
theorem half_subset_or {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcov : A ∪ B = (connectedComponentIn S p)ᶜ) {x : M} (D : HalvesAt S x) :
    (D.nhd ∩ {y | 0 < D.height y} ⊆ A ∨ D.nhd ∩ {y | 0 < D.height y} ⊆ B) ∧
      (D.nhd ∩ {y | D.height y < 0} ⊆ A ∨ D.nhd ∩ {y | D.height y < 0} ⊆ B) :=
  ⟨D.isPreconnected_pos.subset_or_subset hA hB hAB fun z hz => hcov.symm.subset fun h =>
      (show (0 : ℝ) < D.height z from hz.2).ne'
        ((D.mem_iff z hz.1).1 (connectedComponentIn_subset _ _ h)),
    D.isPreconnected_neg.subset_or_subset hA hB hAB fun z hz => hcov.symm.subset fun h =>
      (show D.height z < (0 : ℝ) from hz.2).ne
        ((D.mem_iff z hz.1).1 (connectedComponentIn_subset _ _ h))⟩

/-- **No point of a separating component has both sides in one part.** -/
theorem false_of_halves_subset [PreconnectedSpace M]
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {A B : Set M} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hcov : A ∪ B = (connectedComponentIn S p)ᶜ) (hAne : A.Nonempty)
    (hBne : B.Nonempty) {y : M} (hy : y ∈ connectedComponentIn S p) (D : HalvesAt S y)
    (h1 : D.nhd ∩ {z | 0 < D.height z} ⊆ A) (h2 : D.nhd ∩ {z | D.height z < 0} ⊆ A) : False := by
  have heq : ∀ z ∈ connectedComponentIn S p,
      connectedComponentIn S z = connectedComponentIn S p := fun z hz =>
    (connectedComponentIn_eq hz).symm
  let Q : Set M := interior (A ∪ connectedComponentIn S p)
  have hQ : ∀ z ∈ connectedComponentIn S p, ∀ E : HalvesAt S z,
      E.nhd ∩ {v | 0 < E.height v} ⊆ A → E.nhd ∩ {v | E.height v < 0} ⊆ A → z ∈ Q :=
    fun z hz E g1 g2 => mem_interior.2 ⟨E.nhd, fun v hv => by
      rcases E.cases (heq z hz) hv with h | h | h
      exacts [.inr h, .inl (g1 h), .inl (g2 h)], E.isOpen_nhd, E.mem_nhd⟩
  have hmeet : ∀ z, z ∈ closure B → z ∉ Q := fun z hzB hzQ => by
    obtain ⟨w, hwQ, hwB⟩ := _root_.mem_closure_iff.1 hzB Q isOpen_interior hzQ
    rcases interior_subset hwQ with h | h
    · exact hAB.le_bot ⟨h, hwB⟩
    · exact (hcov.subset (.inr hwB)) h
  have hopen : ∀ z ∈ connectedComponentIn S p, z ∉ Q →
      ∃ N, IsOpen N ∧ z ∈ N ∧ N ∩ connectedComponentIn S p ⊆ closure B := by
    intro z hz hzQ
    obtain ⟨E⟩ := nonempty_halvesAt hS (connectedComponentIn_subset _ _ hz)
    refine ⟨E.nhd, E.isOpen_nhd, E.mem_nhd, fun w hw => ?_⟩
    have hcl := E.mem_closure_halves w ⟨hw.1, connectedComponentIn_subset _ _ hw.2⟩
    obtain ⟨hp | hp, hn | hn⟩ := half_subset_or hA hB hAB hcov E
    · exact absurd (hQ z hz E hp hn) hzQ
    · exact closure_mono hn hcl.2
    all_goals exact closure_mono hp hcl.1
  choose! N hNo hzN hNB using hopen
  have hall : connectedComponentIn S p ⊆ Q := fun z hz => by
    by_contra hzQ
    let R : Set M := ⋃ v ∈ connectedComponentIn S p \ Q, N v
    obtain ⟨w, hw, hwQ, hwR⟩ := isPreconnected_connectedComponentIn Q R isOpen_interior
      (isOpen_biUnion fun v hv => hNo v hv.1 hv.2)
      (fun v hv => (em (v ∈ Q)).imp id fun hvQ => mem_biUnion ⟨hv, hvQ⟩ (hzN v hv hvQ))
      ⟨y, hy, hQ y hy D h1 h2⟩ ⟨z, hz, mem_biUnion ⟨hz, hzQ⟩ (hzN z hz hzQ)⟩
    obtain ⟨v, hv, hwN⟩ := mem_iUnion₂.1 hwR
    exact hmeet w (hNB v hv.1 hv.2 ⟨hwN, hw⟩) hwQ
  have hBcl : IsClosed B := isClosed_of_closure_subset fun z hz => by
    by_contra hzB
    by_cases hzF : z ∈ connectedComponentIn S p
    · exact hmeet z hz (hall hzF)
    · obtain ⟨w, hwA, hwB⟩ :=
        _root_.mem_closure_iff.1 hz A hA ((hcov.symm.subset hzF).resolve_right hzB)
      exact hAB.le_bot ⟨hwA, hwB⟩
  have huniv : B = univ := IsClopen.eq_univ ⟨hBcl, hB⟩ hBne
  exact hAne.ne_empty (disjoint_univ.1 (huniv ▸ hAB))

/-- At each point of a separating component the halves lie in different parts. -/
theorem halves_separated [PreconnectedSpace M]
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {A B : Set M} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hcov : A ∪ B = (connectedComponentIn S p)ᶜ) (hAne : A.Nonempty)
    (hBne : B.Nonempty) {y : M} (hy : y ∈ connectedComponentIn S p) (D : HalvesAt S y) :
    (D.nhd ∩ {z | 0 < D.height z} ⊆ A ∧ D.nhd ∩ {z | D.height z < 0} ⊆ B) ∨
      (D.nhd ∩ {z | 0 < D.height z} ⊆ B ∧ D.nhd ∩ {z | D.height z < 0} ⊆ A) := by
  obtain ⟨hp | hp, hn | hn⟩ := half_subset_or hA hB hAB hcov D
  · exact (false_of_halves_subset hS hA hB hAB hcov hAne hBne hy D hp hn).elim
  · exact .inl ⟨hp, hn⟩
  · exact .inr ⟨hp, hn⟩
  · exact (false_of_halves_subset hS hB hA hAB.symm (by rw [union_comm, hcov]) hBne hAne hy D hp
      hn).elim

/-- A component of a proper surface is path connected. -/
theorem isPathConnected_component (hS : TopManifold.IsProperSubmanifold 3 2 S) (hp : p ∈ S) :
    IsPathConnected (connectedComponentIn S p) := by
  set F := connectedComponentIn S p
  have hpF : p ∈ F := mem_connectedComponentIn hp
  refine ⟨p, hpF, fun {z} hz => ?_⟩
  by_contra hzJ
  let E : ∀ v ∈ F, HalvesAt S v := fun v hv =>
    (nonempty_halvesAt hS (connectedComponentIn_subset _ _ hv)).some
  have hjoin : ∀ v (hv : v ∈ F), ∀ w ∈ (E v hv).nhd, w ∈ F → JoinedIn F v w := fun v hv w hw hwF =>
    ((E v hv).isPathConnected_slice.joinedIn v
      ⟨(E v hv).mem_nhd, connectedComponentIn_subset _ _ hv⟩ w
      ⟨hw, connectedComponentIn_subset _ _ hwF⟩).mono fun u hu =>
        by
          have := (E v hv).subset_component hu
          rwa [← connectedComponentIn_eq hv] at this
  obtain ⟨w, hwF, hw1, hw2⟩ := isPreconnected_connectedComponentIn
    (⋃ (v : M) (hv : v ∈ F) (_ : JoinedIn F p v), (E v hv).nhd)
    (⋃ (v : M) (hv : v ∈ F) (_ : ¬ JoinedIn F p v), (E v hv).nhd)
    (isOpen_iUnion fun v => isOpen_iUnion fun hv => isOpen_iUnion fun _ => (E v hv).isOpen_nhd)
    (isOpen_iUnion fun v => isOpen_iUnion fun hv => isOpen_iUnion fun _ => (E v hv).isOpen_nhd)
    (fun v hv => by
      simp only [mem_union, mem_iUnion]
      by_cases hJ : JoinedIn F p v
      · exact .inl ⟨v, hv, hJ, (E v hv).mem_nhd⟩
      · exact .inr ⟨v, hv, hJ, (E v hv).mem_nhd⟩)
    ⟨p, hpF, by simp only [mem_iUnion]; exact ⟨p, hpF, .refl hpF, (E p hpF).mem_nhd⟩⟩
    ⟨z, hz, by simp only [mem_iUnion]; exact ⟨z, hz, hzJ, (E z hz).mem_nhd⟩⟩
  simp only [mem_iUnion] at hw1 hw2
  obtain ⟨v, hv, hJ, hwv⟩ := hw1
  obtain ⟨v', hv', hJ', hwv'⟩ := hw2
  exact hJ' ((hJ.trans (hjoin v hv w hwv hwF)).trans (hjoin v' hv' w hwv' hwF).symm)

end Sides

/-- Turning the last coordinate round. -/
def flipSpace : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[v 0, v 1, -v 2]
  invFun v := !₂[v 0, v 1, -v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Turning the last coordinate of the half space round. -/
def flipHalf : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 where
  toFun v := ⟨flipSpace v.1, by simpa [flipSpace] using v.2⟩
  invFun v := ⟨flipSpace v.1, by simpa [flipSpace] using v.2⟩
  left_inv v := Subtype.ext (flipSpace.left_inv v.1)
  right_inv v := Subtype.ext (flipSpace.left_inv v.1)
  continuous_toFun := (flipSpace.continuous.comp continuous_subtype_val).subtype_mk
    fun v => by simpa [flipSpace] using v.2
  continuous_invFun := (flipSpace.continuous.comp continuous_subtype_val).subtype_mk
    fun v => by simpa [flipSpace] using v.2

/-- **The two sides.** A component of a proper surface that separates a connected manifold is
the common part of two closed path connected sets that cover the manifold and are half spaces in
flat and boundary charts at its points. -/
theorem exists_sides [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {S : Set M} (hS : TopManifold.IsProperSubmanifold 3 2 S) {p : M} (hp : p ∈ S)
    (hsep : ¬ IsPreconnected (connectedComponentIn S p)ᶜ) :
    ∃ A₁ A₂ : Set M, IsClosed A₁ ∧ IsClosed A₂ ∧ A₁ ∪ A₂ = univ ∧
      A₁ ∩ A₂ = connectedComponentIn S p ∧
      IsPathConnected A₁ ∧ IsPathConnected A₂ ∧ IsPathConnected (connectedComponentIn S p) ∧
      (∀ x ∈ connectedComponentIn S p, x ∈ TopManifold.boundary 3 M →
        ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧ (Φ x).1 0 = 0 ∧
          ∀ y ∈ Φ.source, (y ∈ A₁ ↔ 0 ≤ (Φ y).1 2) ∧ (y ∈ A₂ ↔ (Φ y).1 2 ≤ 0) ∧
            (y ∈ S ↔ y ∈ connectedComponentIn S p)) ∧
      ∀ x ∈ connectedComponentIn S p, x ∉ TopManifold.boundary 3 M →
        ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Φ.source ∧
          ∀ y ∈ Φ.source, (y ∈ A₁ ↔ 0 ≤ Φ y 2) ∧ (y ∈ A₂ ↔ Φ y 2 ≤ 0) := by
  set F := connectedComponentIn S p with hFdef
  have := hM.locallyPathConnectedSpace
  have := hM.t2Space
  have hFcl : IsClosed F := by
    rw [hFdef, connectedComponentIn_eq_image hp]
    exact hS.2.1.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hpF : p ∈ F := mem_connectedComponentIn hp
  have hopc : ∀ z, IsOpen (connectedComponentIn Fᶜ z) := fun z =>
    hFcl.isOpen_compl.connectedComponentIn
  have hrest : ∀ z, IsOpen (Fᶜ \ connectedComponentIn Fᶜ z) := fun z => by
    refine isOpen_iff_forall_mem_open.2 fun w hw =>
      ⟨connectedComponentIn Fᶜ w, fun v hv => ⟨connectedComponentIn_subset _ _ hv, fun hv' => ?_⟩,
        hopc w, mem_connectedComponentIn hw.1⟩
    rw [connectedComponentIn_eq hv'] at hw
    exact hw.2 (connectedComponentIn_eq hv ▸ mem_connectedComponentIn hw.1)
  have hne : ∀ z ∈ Fᶜ, (Fᶜ \ connectedComponentIn Fᶜ z).Nonempty := fun z hz => by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    exact hsep ((connectedComponentIn_subset Fᶜ z).antisymm h ▸ isPreconnected_connectedComponentIn)
  have hsplit : ∀ z, connectedComponentIn Fᶜ z ∪ (Fᶜ \ connectedComponentIn Fᶜ z) = Fᶜ := fun z =>
    union_sdiff_cancel (connectedComponentIn_subset _ _)
  obtain ⟨u, hu⟩ : (Fᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hsep
    exact hsep isPreconnected_empty
  set U := connectedComponentIn Fᶜ u with hUdef
  set V := Fᶜ \ U with hVdef
  obtain ⟨v, hv⟩ : V.Nonempty := hne u hu
  -- the second part is one component
  have hVconn : V = connectedComponentIn Fᶜ v := by
    refine Subset.antisymm (fun w hw => ?_) fun w hw => ⟨connectedComponentIn_subset _ _ hw,
      fun hwU => hv.2 ?_⟩
    · obtain ⟨D⟩ := nonempty_halvesAt hS hp
      have key : ∀ z ∈ V, ∀ P Q : Set M,
          (P ⊆ U ∧ Q ⊆ V ∧ P.Nonempty ∧ ((P ⊆ connectedComponentIn Fᶜ z) ∨
            (Q ⊆ connectedComponentIn Fᶜ z))) → Q ⊆ connectedComponentIn Fᶜ z := by
        rintro z hz P Q ⟨hP, -, ⟨a, ha⟩, h | h⟩
        · exfalso
          refine hz.2 ?_
          rw [hUdef, connectedComponentIn_eq (hP ha), ← connectedComponentIn_eq (h ha)]
          exact mem_connectedComponentIn hz.1
        · exact h
      obtain ⟨b, hb, hbv, hbw⟩ : ∃ b, b ∈ V ∧ b ∈ connectedComponentIn Fᶜ v ∧
          b ∈ connectedComponentIn Fᶜ w := by
        rcases halves_separated hS (hopc u) (hrest u) disjoint_sdiff_right (hsplit u)
          ⟨u, mem_connectedComponentIn hu⟩ ⟨v, hv⟩ hpF D with ⟨hPU, hQV⟩ | ⟨hQV, hPU⟩
        · obtain ⟨b, hb⟩ := D.neg_nonempty hp
          have : ∀ z ∈ V, b ∈ connectedComponentIn Fᶜ z := fun z hz => by
            refine key z hz _ _ ⟨hPU, hQV, D.pos_nonempty hp, ?_⟩ hb
            rcases halves_separated hS (hopc z) (hrest z) disjoint_sdiff_right (hsplit z)
              ⟨z, mem_connectedComponentIn hz.1⟩ (hne z hz.1) hpF D with h | h
            exacts [.inl h.1, .inr h.2]
          exact ⟨b, hQV hb, this v hv, this w hw⟩
        · obtain ⟨b, hb⟩ := D.pos_nonempty hp
          have : ∀ z ∈ V, b ∈ connectedComponentIn Fᶜ z := fun z hz => by
            refine key z hz _ _ ⟨hPU, hQV, D.neg_nonempty hp, ?_⟩ hb
            rcases halves_separated hS (hopc z) (hrest z) disjoint_sdiff_right (hsplit z)
              ⟨z, mem_connectedComponentIn hz.1⟩ (hne z hz.1) hpF D with h | h
            exacts [.inr h.1, .inl h.2]
          exact ⟨b, hQV hb, this v hv, this w hw⟩
      rw [connectedComponentIn_eq hbv, ← connectedComponentIn_eq hbw]
      exact mem_connectedComponentIn hw.1
    · rw [hUdef, connectedComponentIn_eq hwU, ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hv.1
  have hUo : IsOpen U := hopc u
  have hVo : IsOpen V := hrest u
  have hUV : Disjoint U V := disjoint_sdiff_right
  have hUF : ∀ z ∈ U, z ∉ F := fun z hz => connectedComponentIn_subset Fᶜ u hz
  have hVF : ∀ z ∈ V, z ∉ F := fun z hz => hz.1
  have hcompl1 : (U ∪ F)ᶜ = V := by
    ext z; simp only [mem_compl_iff, mem_union, not_or, hVdef, mem_sdiff]; tauto
  have hcompl2 : (V ∪ F)ᶜ = U := by
    ext z; simp only [mem_compl_iff, mem_union, not_or, hVdef, mem_sdiff]
    have := hUF z; tauto
  -- the sign of the halves
  have hsign : ∀ x ∈ F, ∀ D : HalvesAt S x,
      (∀ y ∈ D.nhd, (y ∈ U ∪ F ↔ 0 ≤ D.height y) ∧ (y ∈ V ∪ F ↔ D.height y ≤ 0) ∧
        (y ∈ S ↔ y ∈ F)) ∨
      ∀ y ∈ D.nhd, (y ∈ U ∪ F ↔ D.height y ≤ 0) ∧ (y ∈ V ∪ F ↔ 0 ≤ D.height y) ∧
        (y ∈ S ↔ y ∈ F) := by
    intro x hx D
    have hzero : ∀ y ∈ D.nhd, D.height y = 0 → y ∈ F := fun y hy h =>
      (connectedComponentIn_eq hx).symm.subset (D.subset_component ⟨hy, (D.mem_iff y hy).2 h⟩)
    have hFS : ∀ y ∈ D.nhd, y ∈ S ↔ y ∈ F := fun y hy =>
      ⟨fun h => hzero y hy ((D.mem_iff y hy).1 h), fun h => connectedComponentIn_subset _ _ h⟩
    rcases halves_separated hS hUo hVo hUV (hsplit u) ⟨u, mem_connectedComponentIn hu⟩ ⟨v, hv⟩
      hx D with ⟨hP, hN⟩ | ⟨hP, hN⟩
    · refine .inl fun y hy => ⟨?_, ?_, hFS y hy⟩
      all_goals rcases lt_trichotomy (D.height y) 0 with h | h | h
      · exact iff_of_false (fun hy' => (hcompl1.symm.subset (hN ⟨hy, h⟩)) hy') h.not_ge
      · exact iff_of_true (.inr (hzero y hy h)) h.ge
      · exact iff_of_true (.inl (hP ⟨hy, h⟩)) h.le
      · exact iff_of_true (.inl (hN ⟨hy, h⟩)) h.le
      · exact iff_of_true (.inr (hzero y hy h)) h.le
      · exact iff_of_false (fun hy' => (hcompl2.symm.subset (hP ⟨hy, h⟩)) hy') h.not_ge
    · refine .inr fun y hy => ⟨?_, ?_, hFS y hy⟩
      all_goals rcases lt_trichotomy (D.height y) 0 with h | h | h
      · exact iff_of_true (.inl (hN ⟨hy, h⟩)) h.le
      · exact iff_of_true (.inr (hzero y hy h)) h.le
      · exact iff_of_false (fun hy' => (hcompl1.symm.subset (hP ⟨hy, h⟩)) hy') h.not_ge
      · exact iff_of_false (fun hy' => (hcompl2.symm.subset (hN ⟨hy, h⟩)) hy') h.not_ge
      · exact iff_of_true (.inr (hzero y hy h)) h.ge
      · exact iff_of_true (.inl (hP ⟨hy, h⟩)) h.le
  -- each part with the component is path connected
  have hpart : ∀ A : Set M, IsPathConnected A → A ⊆ Fᶜ →
      (∀ x ∈ F, ∃ G : Set M, IsPathConnected G ∧ x ∈ G ∧ G ⊆ A ∪ F ∧ (G ∩ A).Nonempty) →
      IsPathConnected (A ∪ F) := by
    intro A hA _ hG
    obtain ⟨a, ha⟩ := hA.nonempty
    refine ⟨a, .inl ha, fun {z} hz => ?_⟩
    rcases hz with hz | hz
    · exact (hA.joinedIn a ha z hz).mono subset_union_left
    · obtain ⟨G, hG, hzG, hGsub, b, hbG, hbA⟩ := hG z hz
      exact ((hA.joinedIn a ha b hbA).mono subset_union_left).trans
        ((hG.joinedIn b hbG z hzG).mono hGsub)
  have hUpc : IsPathConnected U :=
    hUo.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hu)
  have hVpc : IsPathConnected V := by
    rw [hVconn]
    exact (hopc v).isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hv.1)
  have hedge : ∀ x ∈ F,
      (∃ G : Set M, IsPathConnected G ∧ x ∈ G ∧ G ⊆ U ∪ F ∧ (G ∩ U).Nonempty) ∧
      ∃ G : Set M, IsPathConnected G ∧ x ∈ G ∧ G ⊆ V ∪ F ∧ (G ∩ V).Nonempty := by
    intro x hx
    have hxS : x ∈ S := connectedComponentIn_subset _ _ hx
    obtain ⟨D⟩ := nonempty_halvesAt hS hxS
    have hx0 := (D.mem_iff x D.mem_nhd).1 hxS
    obtain ⟨a, ha⟩ := D.pos_nonempty hxS
    obtain ⟨b, hb⟩ := D.neg_nonempty hxS
    rcases hsign x hx D with h | h
    · refine ⟨⟨_, D.isPathConnected_nonneg, ⟨D.mem_nhd, hx0.ge⟩, fun y hy => (h y hy.1).1.2 hy.2,
          a, ⟨ha.1, le_of_lt (show 0 < D.height a from ha.2)⟩, ?_⟩,
        ⟨_, D.isPathConnected_nonpos, ⟨D.mem_nhd, hx0.le⟩, fun y hy => (h y hy.1).2.1.2 hy.2,
          b, ⟨hb.1, le_of_lt (show D.height b < 0 from hb.2)⟩, ?_⟩⟩
      · exact ((h a ha.1).1.2 (le_of_lt (show 0 < D.height a from ha.2))).resolve_right
          fun h' => (show 0 < D.height a from ha.2).ne'
          ((D.mem_iff a ha.1).1 (connectedComponentIn_subset _ _ h'))
      · exact ((h b hb.1).2.1.2 (le_of_lt (show D.height b < 0 from hb.2))).resolve_right
          fun h' => (show D.height b < 0 from hb.2).ne
          ((D.mem_iff b hb.1).1 (connectedComponentIn_subset _ _ h'))
    · refine ⟨⟨_, D.isPathConnected_nonpos, ⟨D.mem_nhd, hx0.le⟩, fun y hy => (h y hy.1).1.2 hy.2,
          b, ⟨hb.1, le_of_lt (show D.height b < 0 from hb.2)⟩, ?_⟩,
        ⟨_, D.isPathConnected_nonneg, ⟨D.mem_nhd, hx0.ge⟩, fun y hy => (h y hy.1).2.1.2 hy.2,
          a, ⟨ha.1, le_of_lt (show 0 < D.height a from ha.2)⟩, ?_⟩⟩
      · exact ((h b hb.1).1.2 (le_of_lt (show D.height b < 0 from hb.2))).resolve_right
          fun h' => (show D.height b < 0 from hb.2).ne
          ((D.mem_iff b hb.1).1 (connectedComponentIn_subset _ _ h'))
      · exact ((h a ha.1).2.1.2 (le_of_lt (show 0 < D.height a from ha.2))).resolve_right
          fun h' => (show 0 < D.height a from ha.2).ne'
          ((D.mem_iff a ha.1).1 (connectedComponentIn_subset _ _ h'))
  refine ⟨U ∪ F, V ∪ F, isOpen_compl_iff.1 (hcompl1.symm ▸ hVo),
    isOpen_compl_iff.1 (hcompl2.symm ▸ hUo), ?_, ?_,
    hpart U hUpc hUF fun x hx => (hedge x hx).1, hpart V hVpc hVF fun x hx => (hedge x hx).2,
    isPathConnected_component hS hp, fun x hx hxb => ?_, fun x hx hxb => ?_⟩
  · rw [union_union_union_comm, hsplit u, union_self, compl_union_self]
  · rw [← inter_union_distrib_right, hUV.inter_eq, empty_union]
  · have hxS : x ∈ S := connectedComponentIn_subset _ _ hx
    rcases hS.2.2 x hxS with ⟨Φ, hxΦ, -⟩ | ⟨-, Φ, hxΦ, h0, himg⟩
    · exact absurd hxb (TopManifold.notMem_boundary_of_mem_source Φ hxΦ)
    obtain ⟨D, hDs, hDh⟩ := exists_halves_boundary hxS Φ hxΦ himg
    have hsrc : ∀ y, y ∈ (Φ.restrOpen D.nhd D.isOpen_nhd).source → y ∈ D.nhd := fun y hy => hy.2
    rcases hsign x hx D with h | h
    · exact ⟨Φ.restrOpen D.nhd D.isOpen_nhd, ⟨hxΦ, D.mem_nhd⟩, h0, fun y hy => by
        obtain ⟨e1, e2, e3⟩ := h y (hsrc y hy)
        rw [hDh] at e1 e2
        exact ⟨e1, e2, e3⟩⟩
    · refine ⟨(Φ.restrOpen D.nhd D.isOpen_nhd).transHomeomorph flipHalf, ⟨hxΦ, D.mem_nhd⟩, ?_,
        fun y hy => ?_⟩
      · simpa [flipHalf, flipSpace] using h0
      · simpa [flipHalf, flipSpace, hDh] using h y (hsrc y hy)
  · have hxS : x ∈ S := connectedComponentIn_subset _ _ hx
    rcases hS.2.2 x hxS with ⟨Φ, hxΦ, himg⟩ | ⟨-, Φ, hxΦ, h0, -⟩
    swap
    · exact absurd ⟨Φ, hxΦ, h0⟩ hxb
    obtain ⟨D, hDs, hDh⟩ := exists_halves_interior hxS Φ hxΦ himg
    have hsrc : ∀ y, y ∈ (Φ.restrOpen D.nhd D.isOpen_nhd).source → y ∈ D.nhd := fun y hy => hy.2
    rcases hsign x hx D with h | h
    · exact ⟨Φ.restrOpen D.nhd D.isOpen_nhd, ⟨hxΦ, D.mem_nhd⟩, fun y hy => by
        obtain ⟨e1, e2, -⟩ := h y (hsrc y hy)
        rw [hDh] at e1 e2
        exact ⟨e1, e2⟩⟩
    · refine ⟨(Φ.restrOpen D.nhd D.isOpen_nhd).transHomeomorph flipSpace, ⟨hxΦ, D.mem_nhd⟩,
        fun y hy => ?_⟩
      obtain ⟨e1, e2, -⟩ := h y (hsrc y hy)
      simpa [flipSpace, hDh] using And.intro e1 e2

end CyclicSurgery
