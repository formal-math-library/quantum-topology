import Canon.CobordismLurie.FibrewiseBounded.Proofs.Basic

/-!
# Compressing graphs

The compression of graph spaces commutes with the maps induced by maps of vertex sets, lies over
the compression of `ℝ^∞ × ℝ^d × |Δ^l|_e`, and is the identity when all values at the vertices
vanish.
-/

open Bundle

namespace CobordismLurie.Compression

open HigherBord

variable {d l l' m : ℕ} {X : Type} {F : Type} {E : X → Type}

/-- The compression of graphs commutes with the maps induced by maps of vertex sets. -/
theorem graph_map (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (z : GraphInf F E d l') :
    graph w (GraphInf.map f z) = GraphInf.map f (graph (w ∘ f) z) := by
  simp only [graph, inf, GraphInf.map, TotalInf.map, ExtSimplex.stepTime_map]

/-- The preimage of compressed graphs under the map induced by `f` is the compressed preimage. -/
theorem preimage_map_graph (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (G : Set (GraphInf F E d l)) :
    GraphInf.map f ⁻¹' (graph w '' G) = graph (w ∘ f) '' (GraphInf.map f ⁻¹' G) := by
  ext z
  constructor
  · rintro ⟨y, hy, hyz⟩
    have hts : y.1.1.2 = (z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) :=
      congrArg (fun u : GraphInf F E d l => u.1.1.2) hyz
    let y' : GraphInf F E d l' := (((y.1.1.1, z.1.1.2), y.1.2), y.2)
    have hy' : GraphInf.map f y' = y :=
      Prod.ext (Prod.ext (Prod.ext rfl hts.symm) rfl) rfl
    refine ⟨y', by show GraphInf.map f y' ∈ G; rwa [hy'], ?_⟩
    rw [← hy', graph_map] at hyz
    obtain ⟨⟨⟨v, t, s⟩, a⟩, e⟩ := z
    simp only [GraphInf.map, TotalInf.map, graph, inf, y', Prod.mk.injEq] at hyz ⊢
    exact ⟨⟨⟨hyz.1.1.1, trivial⟩, hyz.1.2⟩, hyz.2⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨GraphInf.map f y, hy, graph_map f w y⟩

/-- The points under a compressed graph are the compressed points under the graph. -/
theorem support_graph (w : Fin (l + 1) → ℝ) (G : Set (GraphInf F E d l)) :
    GraphInf.support F E (graph w '' G) = inf w '' GraphInf.support F E G := by
  simp only [GraphInf.support, Set.image_image]
  rfl

/-- Compressed graphs over pairwise disjoint sets lie over pairwise disjoint sets. -/
theorem pairwise_disjoint_support_graph (w : Fin (l + 1) → ℝ)
    (hw : Function.Injective (inf (d := d) w)) {ι : Type*} {G : ι → Set (GraphInf F E d l)}
    (h : Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (G β))) :
    Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (graph w '' G β)) :=
  fun β β' hne => by
    show Disjoint (GraphInf.support F E (graph w '' G β)) (GraphInf.support F E (graph w '' G β'))
    rw [support_graph, support_graph]
    exact Set.disjoint_image_of_injective hw (h hne)

/-- With the value `0` at all vertices graphs stay. -/
theorem graph_zero (z : GraphInf F E d l) : graph (fun _ => 0) z = z := by
  obtain ⟨⟨⟨v, t, s⟩, ⟨u, a⟩⟩, e⟩ := z
  simp [graph, inf, ExtSimplex.stepTime_zero]

/-- With the value `0` at all vertices sets of graph points stay. -/
theorem image_graph_zero (G : Set (GraphInf F E d l)) : graph (fun _ => 0) '' G = G := by
  rw [show (graph (fun _ => 0) : GraphInf F E d l → GraphInf F E d l) = id from funext graph_zero,
    Set.image_id]

end CobordismLurie.Compression
