import Canon.CobordismSingularities.Proofs.Looping.Geometry.FoldCoordinates
import Canon.CobordismSingularities.Proofs.Looping.Geometry.HalfImage

/-!
# The fold of the first direction and the free boundary

The fold at the second place keeps the hyperplane and pulls the cuts of the other directions back,
so it sends the part in a gap of a graph that crosses the hyperplane transversally to such a
graph.

## Main results

* `CobordismSingularities.Looping.keepsWall_foldGraph`: the hyperplane is kept.
* `CobordismSingularities.Looping.isTransverse_foldGraph_gap`: transversality is kept.
* `CobordismSingularities.Looping.avoids_bdryTuple`: tuples with free boundary avoid the
  intervals of the first direction.
-/

open HigherBord Bundle

noncomputable section

namespace CobordismSingularities.Looping

variable {d l k : ℕ} {K : Fin (d + 1) → ℕ} {X : Type} {F : Type} {E : X → Type}

/-- The fold behind the first coordinate keeps the hyperplane. -/
theorem keepsWall_foldGraph :
    KeepsWall (foldGraph (F := F) (E := E) (d := d) (l := l) 1) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => congrArg (foldInfPoint 1) h⟩

/-- The half of the part in a gap is the part in the gap of the half. -/
theorem image_foldGraph_half_gap (I : IntSimplex k l) (a : Fin k)
    (G : Set (GraphInf F E (d + 1) l)) :
    foldGraph 1 '' (G ∩ GraphInf.halfSpace F E (d + 1) l ∩ gapSet I a) =
      foldGraph 1 '' (G ∩ gapSet I a) ∩ GraphInf.halfSpace F E d l := by
  rw [Set.inter_right_comm, keepsWall_foldGraph.image_inter_halfSpace]

/-- Transversality passes to a part containing every triple over each of its points. -/
theorem isTransverse_inter_of_point {d : ℕ} {K : Fin d → ℕ}
    {I : ∀ i : Fin d, IntSimplex (K i) l} {G S : Set (GraphInf F E d l)}
    (h : GraphInf.IsTransverse I G)
    (hS : ∀ z z' : GraphInf F E d l, z'.1.1 = z.1.1 → z ∈ S → z' ∈ S) :
    GraphInf.IsTransverse I (G ∩ S) := by
  refine ⟨fun z hz hz0 => ?_, fun i j z hz hz0 h1 h2 => ?_⟩
  · obtain ⟨z', hz', hpt, hne⟩ := h.1 z hz.1 hz0
    exact ⟨z', ⟨hz', hS z z' hpt hz.2⟩, hpt, hne⟩
  · obtain ⟨z', hz', hpt, hne, hbox⟩ := h.2 i j z hz.1 hz0 h1 h2
    exact ⟨z', ⟨hz', hS z z' hpt hz.2⟩, hpt, hne, hbox⟩

/-- The fold of the part in a gap of a transverse graph is transverse. -/
theorem isTransverse_foldGraph_gap {I : ∀ i : Fin (d + 1), IntSimplex (K i) l}
    {G : Set (GraphInf F E (d + 1) l)} (h : GraphInf.IsTransverse I G) (a : Fin (K 0)) :
    GraphInf.IsTransverse (fun i : Fin d => I i.succ) (foldGraph 1 '' (G ∩ gapSet (I 0) a)) :=
  isTransverse_image keepsWall_foldGraph (isTransverse_inter_of_point h fun z z' hpt hz => by
    show Gap (I 0) a (z'.1.1.2.1 0) z'.1.1.2.2
    rw [hpt]
    exact hz) fun i j _ _ h1 h2 =>
      ⟨i.succ, j, ⟨h1, h2⟩, fun _ _ hv i' hi' => hv i'.succ (Fin.succ_le_succ_iff.2 hi')⟩

/-- A part of a graph framed along the hyperplane is so framed. -/
theorem isInwardFramed_mono {n d : ℕ}
    {G G' : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l)}
    (h : GraphInf.IsInwardFramed G) (hG : G' ⊆ G) : GraphInf.IsInwardFramed G' :=
  fun z hz h0 => h z (hG hz) h0

/-- A family with free boundary has no point over an interval of the first direction when its
dimension is at most the number of the other directions. -/
theorem avoids_bdryTuple [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n q : ℕ}
    (p : StableBdryTuple F E n (d + 1) q K l) (hnd : n ≤ d) (β : Fin q) :
    Avoids p.1.1 (p.1.2 β) := by
  obtain ⟨t, hI, -, hG⟩ := p.2
  rw [← hI, hG β]
  exact (avoids_tuple t hnd β).mono Set.inter_subset_left

end CobordismSingularities.Looping
