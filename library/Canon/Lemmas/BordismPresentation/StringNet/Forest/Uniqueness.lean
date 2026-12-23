import Canon.Lemmas.BordismPresentation.StringNet.Forest.Unique
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Value

/-!
# Uniqueness of the values of forests

With central endomorphisms of the unit a graph has at most one value on given legs in a piece of a
disc with at most one vertex and no whole edge, and changing the inside of the piece keeps it.

## Main results

* `BordismPresentation.StringNets.hasValue_forest_unique`: the value is unique.
* `BordismPresentation.StringNets.hasValue_forest_unique_of_frontier`: it depends on the inside
  of the piece only through the combinatorics.
* `BordismPresentation.StringNets.hasValue_mapData_forest_unique`: it survives a motion of the
  inside of the piece.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Central endomorphisms of the unit commute with signed colours. -/
theorem IsUnitCentral.isCentral (hC : IsUnitCentral C) :
    (linePairing (C := C)).IsCentral := by
  intro f a
  have key := hC f (lineLetter a)
  simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, onRight,
    onLeft, List.cons_append, List.nil_append, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv,
    appIso_nil_inv]
  calc
    _ = 𝟙 _ ⊗≫ ((ρ_ (lineLetter a)).inv ≫ lineLetter a ◁ f ≫ (ρ_ (lineLetter a)).hom) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ (lineLetter a)).inv ≫ f ▷ lineLetter a ≫ (λ_ (lineLetter a)).hom) ⊗≫ 𝟙 _ := by
      rw [key]
    _ = _ := by
      monoidal

open scoped Manifold

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ}

/-- **The value of a forest is unique**: in a piece with at most one vertex and no whole edge a
graph has one value on given legs. -/
theorem hasValue_forest_unique (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hone : ∀ v w, G.vertex v ∈ h '' Q → G.vertex w ∈ h '' Q → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) {L : List (Leg C)}
    {c c' : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h Q L c)
    (hv' : HasValue G.toGraphData h Q L c') : c = c' := by
  obtain ⟨s, hs⟩ := exists_isStopMap (h := h) G
  obtain ⟨nl, f, hN⟩ := exists_isNode G.toGraphData h Q
  exact LetterPairing.IsForest.value_unique linePairing_isCyclic hC.isCentral hN.nodup_keys _
    le_rfl (isForest_of_hasValue G hd hs hv hQ hone hwhole hN)
    (isForest_of_hasValue G hd hs hv' hQ hone hwhole hN)

omit [PivotalCategoryB C] [T2Space S] [ChartedSpace ℂ S] [TopologicalSpace S] in
/-- The node depends on the vertices only through those in the piece. -/
theorem IsNode.congr_points {G : GraphData C S} {vx : Fin G.numVertices → S}
    {ed : Fin G.numEdges → ℝ → S} (hin : ∀ v, vx v ∈ h '' Q ↔ G.vertex v ∈ h '' Q)
    {nl : List ((C × Bool) × PartKey)}
    {f : listObj lineLetter [] ⟶ listObj lineLetter (nl.map Prod.fst)} (H : IsNode G h Q nl f) :
    IsNode { G with vertex := vx, edge := ed } h Q nl f := by
  cases H with
  | empty hn => exact IsNode.empty fun v hv => hn v ((hin v).1 hv)
  | vertex v hv => exact IsNode.vertex (G := { G with vertex := vx, edge := ed }) v ((hin v).2 hv)

/-- **Graphs that differ inside a piece only have one value as forests**: they have the same
combinatorics, the same part in the piece and the same edges at the same times on its frontier. -/
theorem hasValue_forest_unique_of_frontier (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {V : Set S} (G' : ColouredGraph C σ V)
    {vx : Fin G.numVertices → S} {ed : Fin G.numEdges → ℝ → S}
    (hG' : G'.toGraphData = { G.toGraphData with vertex := vx, edge := ed })
    (hvx : ∀ v, vx v ∈ h '' Q ↔ G.vertex v ∈ h '' Q)
    (hed : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ed e t ∈ h '' Q ↔ G.edge e t ∈ h '' Q)
    (hfr : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ frontier Q, G.edge e t = h z → ed e t = h z)
    (hone : ∀ v w, G.vertex v ∈ h '' Q → G.vertex w ∈ h '' Q → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) {L : List (Leg C)}
    {c c' : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h Q L c)
    (hv' : HasValue G'.toGraphData h Q L c') : c = c' := by
  obtain ⟨D, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := G'
  dsimp only at hG'
  subst hG'
  let G₁ : ColouredGraph C σ V := ⟨_, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩
  obtain ⟨s, hs⟩ := exists_isStopMap (h := h) G
  obtain ⟨s', hs'⟩ := exists_isStopMap (h := h) G₁
  have H := hasLegs_of_hasValue G hd hv hQ
  have hmark : L.map (markLeg s') = L.map (markLeg s) := by
    refine List.map_congr_left fun x hx => Prod.ext rfl ?_
    have hxf := H.mem_frontier x hx
    have hxs := hQ.subset (hQ.frontier_subset hxf)
    obtain ⟨e, τ, hτ, he, -, hsx, -⟩ := (H.isLegAt x hx).exists_stop hs hxs
    exact (hs' x.point hxs e τ hτ (hfr e τ hτ _ hxf he)).trans hsx.symm
  obtain ⟨nl, f, hN⟩ := exists_isNode G.toGraphData h Q
  have hN' : IsNode G₁.toGraphData h Q nl f := hN.congr_points hvx
  have h1 := isForest_of_hasValue G hd hs hv hQ hone hwhole hN
  have h2 := isForest_of_hasValue G₁ hd hs' hv' hQ
    (fun v w hv hw => hone v w ((hvx v).1 hv) ((hvx w).1 hw))
    (fun e he => hwhole e (by rintro y ⟨t, ht, rfl⟩; exact (hed e t ht).1 (he ⟨t, ht, rfl⟩))) hN'
  rw [legStops, hmark] at h2
  exact LetterPairing.IsForest.value_unique linePairing_isCyclic hC.isCentral hN.nodup_keys _
    le_rfl h1 h2

/-- **A motion of the inside of a piece keeps the value of a forest.** -/
theorem hasValue_mapData_forest_unique (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {φ : S ≃ₜ S} (hφ : IsSurfaceAut σ φ)
    (hfix : ∀ x ∉ h '' interior Q, φ x = x)
    (hone : ∀ v w, G.vertex v ∈ h '' Q → G.vertex w ∈ h '' Q → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) {L : List (Leg C)}
    {c c' : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h Q L c)
    (hv' : HasValue (mapData φ G.toGraphData) h Q L c') : c = c' := by
  have hsub : h '' interior Q ⊆ h '' Q := image_mono interior_subset
  -- the motion keeps the piece
  have hin : ∀ y, φ y ∈ h '' Q ↔ y ∈ h '' Q := by
    intro y
    by_cases hy : y ∈ h '' interior Q
    · refine ⟨fun _ => hsub hy, fun _ => hsub ?_⟩
      by_contra hn
      exact hn ((φ.injective (hfix (φ y) hn)).symm ▸ hy)
    · rw [hfix y hy]
  refine hasValue_forest_unique_of_frontier hC G hd hQ (mapGraph hφ (mapsTo_image φ U') G) rfl
    (fun v => hin _) (fun e t _ => hin _) (fun e t _ z hz he => ?_) hone hwhole hv hv'
  show φ (G.edge e t) = h z
  rw [he, hfix _ ?_]
  rintro ⟨w, hw, hwz⟩
  exact hz.2 (hd.injOn (hQ.subset (interior_subset hw)) (hQ.subset (hQ.frontier_subset hz))
    hwz ▸ hw)

end BordismPresentation.StringNets
