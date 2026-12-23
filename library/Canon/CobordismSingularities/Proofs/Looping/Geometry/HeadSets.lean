import Canon.CobordismSingularities.Collar.Proofs.Thicken

/-!
# Thickening over a head

Over a head, a monotone map `φ` to `{0, 1}`, the new first direction has the intervals
`[0, 1/4] ≤ [3/4, 1]` reindexed by `φ`; a graph at the tail gives the graph at the time `1/2` of
this direction, cut to the box of the intervals, so a constant head gives the empty graph.

## Main definitions

* `CobordismSingularities.Looping.headIntervals`: the intervals over a head.
* `CobordismSingularities.Looping.headGraph`: the graphs over a head.

## Main results

* `CobordismSingularities.Looping.headGraph_of_const`: a constant head gives the empty graph.
* `CobordismSingularities.Looping.headGraph_spatial`, `headGraph_reindex`, `headGraph_iUnion`:
  the graphs follow the structure maps.
-/

open Bundle HigherBord
open CobordismSingularities.Collar (gapIntervals thickenGraph)

noncomputable section

namespace CobordismSingularities.Looping

variable {d l l' q q' : ℕ} {k k' : Fin (d + 1) → ℕ}

/-- The intervals over a head and the intervals at the tail. -/
def headIntervals (φ : Fin (k 0 + 1) →o Fin 2) (I : ∀ i : Fin d, IntSimplex (k i.succ) l) :
    ∀ i : Fin (d + 1), IntSimplex (k i) l :=
  Fin.cases ((gapIntervals 1 l).reindex φ) I

/-- In the new direction the intervals are those of the head. -/
theorem headIntervals_zero (φ : Fin (k 0 + 1) →o Fin 2)
    (I : ∀ i : Fin d, IntSimplex (k i.succ) l) :
    headIntervals φ I 0 = (gapIntervals 1 l).reindex φ := rfl

/-- In the other directions they are unchanged. -/
theorem headIntervals_succ (φ : Fin (k 0 + 1) →o Fin 2)
    (I : ∀ i : Fin d, IntSimplex (k i.succ) l) (i : Fin d) :
    headIntervals φ I i.succ = I i := by simp [headIntervals]

/-- The intervals over a head follow changes of the parameter. -/
theorem headIntervals_spatial (φ : Fin (k 0 + 1) →o Fin 2)
    (I : ∀ i : Fin d, IntSimplex (k i.succ) l) (f : Fin (l' + 1) → Fin (l + 1)) :
    (fun i => (headIntervals φ I i).spatial f) = headIntervals φ fun i => (I i).spatial f := by
  funext i
  induction i using Fin.cases with
  | zero => exact IntSimplex.ext rfl rfl
  | succ i => rw [headIntervals_succ, headIntervals_succ]

/-- The intervals over a head follow reindexing. -/
theorem headIntervals_reindex (φ : Fin (k 0 + 1) →o Fin 2)
    (I : ∀ i : Fin d, IntSimplex (k i.succ) l)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    (fun i => (headIntervals φ I i).reindex (g i)) =
      headIntervals (φ.comp (g 0)) fun i => (I i).reindex (g i.succ) := by
  funext i
  induction i using Fin.cases with
  | zero => exact IntSimplex.ext rfl rfl
  | succ i => rw [headIntervals_succ, headIntervals_succ]

/-- The times at the tail of times in the box of a head lie in the box at the tail. -/
theorem tail_mem_boxFamily {φ : Fin (k 0 + 1) →o Fin 2}
    {I : ∀ i : Fin d, IntSimplex (k i.succ) l} {x : (Fin (d + 1) → ℝ) × ExtSimplex l}
    (h : x ∈ boxFamily (headIntervals φ I)) :
    ((fun i => x.1 i.succ, x.2) : (Fin d → ℝ) × ExtSimplex l) ∈ boxFamily I := fun i => by
  have hi := h i.succ
  rwa [headIntervals_succ] at hi

/-- The time `1/2` is outside the box of a constant head. -/
theorem notMem_boxFamily_of_const {φ : Fin (k 0 + 1) →o Fin 2} {a : Fin 2} (hφ : ∀ v, φ v = a)
    (I : ∀ i : Fin d, IntSimplex (k i.succ) l) (t : Fin d → ℝ) (s : ExtSimplex l) :
    ((Fin.cons (1 / 2) t, s) : (Fin (d + 1) → ℝ) × ExtSimplex l) ∉
      boxFamily (headIntervals φ I) := fun h => by
  obtain ⟨h1, h2⟩ := h 0
  rw [headIntervals_zero] at h1 h2
  simp only [Fin.cons_zero] at h1 h2
  change (gapIntervals 1 l).a (φ 0) s < 1 / 2 at h1
  change 1 / 2 < (gapIntervals 1 l).b (φ (Fin.last _)) s at h2
  rw [hφ] at h1 h2
  exact Collar.gapIntervals_not_half a s ⟨h1.le, h2.le⟩

variable {X F : Type} {E : X → Type}

/-- The graph over a head: the thickened graph cut to the box. -/
def headGraph (φ : Fin (k 0 + 1) →o Fin 2) (I : ∀ i : Fin d, IntSimplex (k i.succ) l)
    (G : Set (GraphInf F E d l)) : Set (GraphInf F E (d + 1) l) :=
  thickenGraph '' G ∩ {z | z.1.1.2 ∈ boxFamily (headIntervals φ I)}

/-- The graph over a constant head is empty. -/
theorem headGraph_of_const {φ : Fin (k 0 + 1) →o Fin 2} {a : Fin 2} (hφ : ∀ v, φ v = a)
    (I : ∀ i : Fin d, IntSimplex (k i.succ) l) (G : Set (GraphInf F E d l)) :
    headGraph φ I G = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨w, -, rfl⟩, h⟩
  exact notMem_boxFamily_of_const hφ I _ _ h

/-- The graph over a head follows changes of the parameter. -/
theorem headGraph_spatial (φ : Fin (k 0 + 1) →o Fin 2)
    (I : ∀ i : Fin d, IntSimplex (k i.succ) l) (f : Fin (l' + 1) → Fin (l + 1))
    (G : Set (GraphInf F E d l)) :
    GraphInf.map f ⁻¹' headGraph φ I G =
      headGraph φ (fun i => (I i).spatial f) (GraphInf.map f ⁻¹' G) := by
  simp only [headGraph, ← headIntervals_spatial]
  ext z
  constructor
  · rintro ⟨⟨w, hw, e⟩, hz⟩
    refine ⟨⟨(((z.1.1.1, (fun i => z.1.1.2.1 i.succ, z.1.1.2.2)),
      (z.1.2.1, fun i => z.1.2.2 i.succ)), z.2), ?_, ?_⟩, hz⟩
    · obtain ⟨⟨⟨w1, w2, w3⟩, w4, w5⟩, w6⟩ := w
      obtain ⟨⟨⟨z1, z2, z3⟩, z4, z5⟩, z6⟩ := z
      simp only [thickenGraph, GraphInf.map, TotalInf.map, Prod.mk.injEq] at e
      obtain ⟨⟨⟨rfl, h2, rfl⟩, rfl, h5⟩, rfl⟩ := e
      show _ ∈ G
      simpa [GraphInf.map, TotalInf.map, ← h2, ← h5] using hw
    · obtain ⟨⟨⟨w1, w2, w3⟩, w4, w5⟩, w6⟩ := w
      obtain ⟨⟨⟨z1, z2, z3⟩, z4, z5⟩, z6⟩ := z
      simp only [thickenGraph, GraphInf.map, TotalInf.map, Prod.mk.injEq] at e
      obtain ⟨⟨⟨rfl, h2, rfl⟩, rfl, h5⟩, rfl⟩ := e
      simp [thickenGraph, ← h2, ← h5]
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    exact ⟨⟨GraphInf.map f w, hw, rfl⟩, hz⟩

/-- The graph over a head follows reindexing. -/
theorem headGraph_reindex (φ : Fin (k 0 + 1) →o Fin 2)
    (I : ∀ i : Fin d, IntSimplex (k i.succ) l) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (G : Set (GraphInf F E d l)) :
    headGraph φ I G ∩ {z | z.1.1.2 ∈ boxFamily fun i => (headIntervals φ I i).reindex (g i)} =
      headGraph (φ.comp (g 0)) (fun i => (I i).reindex (g i.succ))
        (G ∩ {z | z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i.succ)}) := by
  simp only [headGraph, headIntervals_reindex]
  ext z
  constructor
  · rintro ⟨⟨⟨w, hw, rfl⟩, -⟩, hz⟩
    exact ⟨⟨w, ⟨hw, by simpa [thickenGraph] using tail_mem_boxFamily hz⟩, rfl⟩, hz⟩
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    refine ⟨⟨⟨w, hw.1, rfl⟩, ?_⟩, hz⟩
    refine boxFamily_reindex_subset (headIntervals φ I) g ?_
    rw [headIntervals_reindex]
    exact hz

/-- The graph over a head follows unions. -/
theorem headGraph_iUnion {κ : Sort*} (φ : Fin (k 0 + 1) →o Fin 2)
    (I : ∀ i : Fin d, IntSimplex (k i.succ) l) (G : κ → Set (GraphInf F E d l)) :
    headGraph φ I (⋃ a, G a) = ⋃ a, headGraph φ I (G a) := by
  simp only [headGraph, Set.image_iUnion, Set.iUnion_inter]

end CobordismSingularities.Looping
