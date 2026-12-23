import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopAgreement
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopFaces

/-!
# The vertex of a marked polygon in another graph

A graph in which the marked dual graph occurs outside a set has, for every marked polygon with its
centre off this set, the same vertex: its half-edges run along the edge from the marked point and
along the strands as long as these miss the set.

## Main results

* `BordismPresentation.StringNets.IsRecentred.exists_markedStar`: this vertex and its half-edges.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold
open _root_.StringNet (walk boundaryWord discSource)

universe s v u t

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {o : _root_.StringNet.Orientation M} {Y : F → Option (Center C)}
  {Δ₀ Δ : CellDecomposition σ M base}

/-- **The vertex of a marked polygon** in a graph in which the dual graph occurs outside `K`: its
half-edges run along the edge from the marked point and the strands as long as these miss `K`. -/
theorem IsRecentred.exists_markedStar (hrec : IsRecentred Δ₀ Δ cornerPoint) {X : E → C}
    {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f} (G' : ColouredGraph C σ univ)
    {K : Set S} (ho : (markedDualData Δ₀ o X (discColour Y) (centreColour ψ)).OccursOutside
      G'.toGraphData K) {f : F} {y : Center C} (hy : Y f = some y)
    (hK : Δ.cell f cornerPoint ∉ K) :
    ∃ (v : Fin G'.numVertices) (a₀ : Fin G'.numEdges × Bool) (a : D → Fin G'.numEdges × Bool),
      G'.vertex v = Δ.cell f cornerPoint ∧
      G'.halfEdges v = a₀ :: (walk M (base.1 f)).map a ∧
      G'.ends v = (y.1, false) :: (walk M (base.1 f)).map (dartLeg o X) ∧
      HEq (G'.vertexColour v) (bendDisc (Y f) (ψ f)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc t 1, Δ.cell f (s • cornerPoint) ∉ K) →
        ∃ τ ∈ Icc (0 : ℝ) 1, G'.germ a₀ τ = Δ.cell f (t • cornerPoint) ∧
          G'.germ a₀ '' Icc 0 τ ⊆ (fun s : ℝ => Δ.cell f (s • cornerPoint)) '' Icc t 1) ∧
      ∀ d ∈ walk M (base.1 f), ∀ r ∈ Icc (0 : ℝ) 1,
        (∀ s ∈ Icc 0 r, (apexPlaces M cornerPoint_mem).crossPath Δ d s ∉ K) →
          ∃ τ ∈ Icc (0 : ℝ) 1, G'.germ (a d) τ = (apexPlaces M cornerPoint_mem).crossPath Δ d r ∧
            G'.germ (a d) '' Icc 0 τ ⊆ (apexPlaces M cornerPoint_mem).crossPath Δ d '' Icc 0 r := by
  set Φ := {f | (Y f).isSome}
  set G := markedDualData Δ₀ o X (discColour Y) (centreColour ψ)
  let g : Φ := ⟨f, by simp [Φ, hy]⟩
  have hc : Δ.cell f cornerPoint = Δ₀.cell f squareCentre := by
    simpa using hrec f 0 ⟨le_rfl, zero_le_one⟩ 0 zero_mem_rim
  have hv : G.vertex (markedVertexNumber M Φ (.inl f)) = Δ.cell f cornerPoint := by
    rw [markedDualData_vertex, hc]
    rfl
  have hhe : G.halfEdges (markedVertexNumber M Φ (.inl f)) = (markedEdgeNumber M Φ (.inr g), false) ::
      (walk M (base.1 f)).map fun d => (markedEdgeNumber M Φ (.inl (M.edge d)), o.1 d) := by
    simp [G, Φ, g, markedDualData, markedHalfEdges, hy]
  obtain ⟨v, b, h1, h2, h3, h4, h5⟩ := exists_vertex_of_occursOutside G' ho
    (markedDualData_nodup ..) (hhe ▸ List.cons_ne_nil _ _) (hv ▸ hK)
  refine ⟨v, b (markedEdgeNumber M Φ (.inr g), false),
    fun d => b (markedEdgeNumber M Φ (.inl (M.edge d)), o.1 d), h1.trans hv, ?_, ?_, ?_, ?_, ?_⟩
  · exact h2.trans ((congrArg (List.map b) hhe).trans (congrArg (_ :: ·) (List.map_map ..)))
  · refine h3.trans ((markedDualData_ends ..).trans ?_)
    simp [markedHalfEdges, hy, discColour, Function.comp_def]
  · refine h4.trans ((heq_of_eq (markedDualData_vertexColour ..)).trans ?_)
    exact (comp_castLine_heq _ _).trans ((comp_castLine_heq _ _).trans (comp_eqToHom_heq _ _))
  · intro t ht hs
    have hgerm : ∀ s ∈ Icc (0 : ℝ) 1, G.germ (markedEdgeNumber M Φ (.inr g), false) s =
        Δ.cell f ((1 - s) • cornerPoint) := fun s hs => by
      rw [germ_markedDualData_inr, cond_false]
      exact hrec.markedArc_eq g ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
    obtain ⟨τ, hτ, h6, h7⟩ := h5 (markedEdgeNumber M Φ (.inr g), false) (hhe ▸ List.mem_cons_self)
      (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩ fun s hs' => by
        rw [hgerm s ⟨hs'.1, by linarith [hs'.2, ht.1]⟩]
        exact hs _ ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    refine ⟨τ, hτ, ?_, h7.trans ?_⟩
    · rw [h6, hgerm _ ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩, sub_sub_cancel]
    · rintro _ ⟨s, hs', rfl⟩
      exact ⟨1 - s, ⟨by linarith [hs'.2], by linarith [hs'.1]⟩,
        (hgerm s ⟨hs'.1, by linarith [hs'.2, ht.1]⟩).symm⟩
  · intro d hd r hr hs
    have hgerm : ∀ s ∈ Icc (0 : ℝ) 1, G.germ (markedEdgeNumber M Φ (.inl (M.edge d)), o.1 d) s =
        (apexPlaces M cornerPoint_mem).crossPath Δ d s := fun s hs => by
      rw [germ_markedDualData_inl, hrec.crossPath_eq cornerPoint_mem d hs]
    have hI : Icc 0 r ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hr.2
    obtain ⟨τ, hτ, h6, h7⟩ := h5 (markedEdgeNumber M Φ (.inl (M.edge d)), o.1 d)
      (hhe ▸ List.mem_cons_of_mem _ (List.mem_map_of_mem hd)) r hr fun s hs' =>
        hgerm s (hI hs') ▸ hs s hs'
    exact ⟨τ, hτ, h6.trans (hgerm r hr), h7.trans
      (image_congr fun s hs' => hgerm s (hI hs')).subset⟩

end BordismPresentation.StringNets
