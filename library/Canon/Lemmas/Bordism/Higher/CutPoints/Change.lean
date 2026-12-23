import Canon.Lemmas.Bordism.Higher.CutPoints.TimeChange
import Canon.Lemmas.Bordism.Higher.CutPoints.Wide

/-!
# Framed bordisms with cut points pulled back along changes of the times

A change of the times pulls back the closed framed manifolds in `ℝ^∞ × ℝ^d`, and their parts in the
half-space of `ℝ^∞`.  Cut points for the pullback are any functions that the change sends to the cut
points of the manifold.  All conditions on bordisms with cut points are kept; the distance from the
cut points within which the manifolds are cut transversally changes as distances do.

## Main definitions

* `HigherBord.CutData.change φ φ' t p`: the pullback, with the cut points `t`.
-/

open Bundle CobordismProgram CobordismProgram.Fold

namespace HigherBord

noncomputable section

variable {n d l m : ℕ} {k : Fin d → ℕ} {φ φ' : Fin d → ℝ → ExtSimplex l → ℝ}

/-- The pullback of a structured family along a change of the times is a structured family. -/
theorem IsTimeChange.isStructuredFamily {X F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {e : ℕ} {G : Set (GraphInf F E d l)}
    (h : IsTimeChange φ φ') (hG : IsStructuredFamily F E e Set.univ G) :
    IsStructuredFamily F E e Set.univ (timeGraph φ φ' ⁻¹' G) := fun s => by
  obtain ⟨U, hU, hs, r, M, f, hM, hf, hfG⟩ := hG s
  obtain ⟨M', f', hM', hf', hG'⟩ := h.exists_isFamily hM hf
    (isOpen_univ.inter (hU.preimage continuous_snd)) fun _ hq => hq
  refine ⟨U, hU, hs, r, M', f', hM', hf', hG'.trans (Set.ext fun z => ?_)⟩
  rw [hfG]
  exact ⟨fun hz => hz.2, fun hz => ⟨⟨trivial, hz.2⟩, hz⟩⟩

/-- Submersivity at a cut is pulled back along a change of the times. -/
theorem GraphInf.IsCutAt.preimage_timeGraph {G : Set (FrGraph n d l)} {i : Fin d}
    (hφ : ∀ i t s, φ' i t s ≠ 0) {x : TotalInf d l}
    (h : GraphInf.IsCutAt G i (x.1, timeBase φ x.2)) :
    GraphInf.IsCutAt (timeGraph φ φ' ⁻¹' G) i x := fun u => by
  obtain ⟨⟨⟨_, v⟩, e⟩, hz, rfl, hu⟩ := h fun i' => φ' i' (x.2.1 i') x.2.2 * u i'
  refine ⟨((x, (v.1, fun i' => (φ' i' (x.2.1 i') x.2.2)⁻¹ * v.2 i')), e), ?_, rfl, fun i' hi => ?_⟩
  · simpa only [Set.mem_preimage, timeGraph, mul_inv_cancel_left₀ (hφ _ _ _)] using hz
  · exact (congrArg _ (hu i' hi)).trans (inv_mul_cancel_left₀ (hφ _ _ _) _)

/-- Crossing the hyperplane inside a cut is pulled back along a change of the times. -/
theorem GraphInf.IsCrossingAt.preimage_timeGraph {G : Set (FrGraph n d l)} {i : Fin d}
    (hφ : ∀ i t s, φ' i t s ≠ 0) {x : TotalInf d l}
    (h : GraphInf.IsCrossingAt G i (x.1, timeBase φ x.2)) :
    GraphInf.IsCrossingAt (timeGraph φ φ' ⁻¹' G) i x := by
  obtain ⟨⟨⟨_, v⟩, e⟩, hz, rfl, h0, hu⟩ := h
  refine ⟨((x, (v.1, fun i' => (φ' i' (x.2.1 i') x.2.2)⁻¹ * v.2 i')), e), ?_, rfl, h0,
    fun i' hi => ?_⟩
  · simpa only [Set.mem_preimage, timeGraph, mul_inv_cancel_left₀ (hφ _ _ _)] using hz
  · exact (congrArg _ (hu i' hi)).trans (mul_zero _)

namespace CutData

/-- The manifolds pulled back along a change of the times, with the cut points `t`. -/
def change (φ φ' : Fin d → ℝ → ExtSimplex l → ℝ) (t : ∀ i, CutSimplex (k i) l)
    (p : CutData n d m k l) : CutData n d m k l where
  cut := t
  graph β := timeGraph φ φ' ⁻¹' p.graph β

variable {p q : CutData n d m k l} {t : ∀ i, CutSimplex (k i) l} {w w' : ℝ}

/-- Closed manifolds stay closed manifolds. -/
theorem IsClosed.change (h : p.IsClosed) (hφ : IsTimeChange φ φ')
    (ht : ∀ i j s, φ i ((t i).t j s) s = (p.cut i).t j s) : (p.change φ φ' t).IsClosed where
  isFamily β := hφ.isStructuredFamily (h.isFamily β)
  exists_support := h.exists_support.imp fun _ h β z hz => h β (timeGraph φ φ' z) hz
  disjoint β β' hβ := by
    refine Set.disjoint_left.2 ?_
    rintro y ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    exact Set.disjoint_left.1 (h.disjoint hβ) ⟨timeGraph φ φ' z, hz, rfl⟩
      ⟨timeGraph φ φ' z', hz', congrArg (fun x : TotalInf d l => (x.1, timeBase φ x.2)) he⟩
  isCutAt β i z hz := fun ⟨j, hj⟩ => (h.isCutAt β i (timeGraph φ φ' z) hz
    ⟨j, (congrArg (φ i · _) hj).trans (ht i j _)⟩).preimage_timeGraph
      fun i t s => (hφ.pos i t s).ne'

/-- Continuations beyond the hyperplane are pulled back. -/
theorem IsContinuation.change (h : q.IsContinuation p) (hφ : IsTimeChange φ φ')
    (ht : ∀ i j s, φ i ((t i).t j s) s = (p.cut i).t j s) :
    (q.change φ φ' t).IsContinuation (p.change φ φ' t) where
  isClosed := h.isClosed.change hφ (h.cut_eq ▸ ht)
  cut_eq := rfl
  graph_eq β := congrArg (timeGraph φ φ' ⁻¹' ·) (h.graph_eq β)
  crosses β z hz h0 := by
    obtain ⟨⟨⟨_, v⟩, e⟩, hz', rfl, h1⟩ := h.crosses β (timeGraph φ φ' z) hz h0
    refine ⟨((z.1.1, (v.1, fun i => (φ' i (z.1.1.2.1 i) z.1.1.2.2)⁻¹ * v.2 i)), e),
      Set.mem_preimage.2 ?_, rfl, h1⟩
    simpa only [timeGraph, mul_inv_cancel_left₀ (hφ.pos _ _ _).ne'] using hz'
  isCrossingAt β i z hz h0 := fun ⟨j, hj⟩ => (h.isCrossingAt β i (timeGraph φ φ' z) hz h0
    ⟨j, (congrArg (φ i · _) hj).trans (h.cut_eq ▸ ht i j _)⟩).preimage_timeGraph
      fun i t s => (hφ.pos i t s).ne'

section Wide

variable (hφ : IsTimeChange φ φ') (hw' : 0 ≤ w')
  (hw : ∀ i j s x, |x - (t i).t j s| ≤ w' → |φ i x s - (p.cut i).t j s| ≤ w)

include hφ hw' hw

/-- The closed box with margin `w'` goes to the closed box with margin `w` when the points at most
`w'` away from a cut point go to points at most `w` away from it. -/
theorem timeBase_mem_closedBox {q : (Fin d → ℝ) × ExtSimplex l} (hq : q ∈ closedBox w' t) :
    timeBase φ q ∈ closedBox w p.cut := fun i => by
  have h0 := abs_le.1 (hw i 0 q.2 ((t i).t 0 q.2 - w') (by rw [sub_sub_cancel_left, abs_neg,
    abs_of_nonneg hw']))
  have h1 := abs_le.1 (hw i (Fin.last _) q.2 ((t i).t (Fin.last _) q.2 + w') (by
    rw [add_sub_cancel_left, abs_of_nonneg hw']))
  have h2 := (hφ.strictMono i q.2).monotone (hq i).1
  have h3 := (hφ.strictMono i q.2).monotone (hq i).2
  exact ⟨by simp only [timeBase]; linarith [h0.1], by simp only [timeBase]; linarith [h1.2]⟩

/-- A point near a cut point goes to a point near it. -/
theorem nearCut_timeBase {i : Fin d} {q : (Fin d → ℝ) × ExtSimplex l} (hq : NearCut w' t i q) :
    NearCut w p.cut i (timeBase φ q) :=
  ⟨timeBase_mem_closedBox hφ hw' hw hq.1, hq.2.imp fun j => hw i j q.2 _⟩

/-- The width of a pullback. -/
theorem IsWide.change (h : p.IsWide w) : (p.change φ φ' t).IsWide w' where
  isCutAt β i z hz hi := (h.isCutAt β i (timeGraph φ φ' z) hz
    (nearCut_timeBase hφ hw' hw hi)).preimage_timeGraph fun i t s => (hφ.pos i t s).ne'
  bounded := h.bounded.imp fun _ h β z hz hi =>
    h β (timeGraph φ φ' z) hz (timeBase_mem_closedBox hφ hw' hw hi)

/-- The width of a pullback at the hyperplane. -/
theorem IsWideAtWall.change (h : p.IsWideAtWall w) : (p.change φ φ' t).IsWideAtWall w' :=
  fun β i z hz h0 hi => (h β i (timeGraph φ φ' z) hz h0
    (nearCut_timeBase hφ hw' hw hi)).preimage_timeGraph fun i t s => (hφ.pos i t s).ne'

end Wide

/-- The width of a pullback of manifolds with boundary. -/
theorem HasWideBoundary.change (h : p.HasWideBoundary w) (hφ : IsTimeChange φ φ') (hw' : 0 ≤ w')
    (ht : ∀ i j s, φ i ((t i).t j s) s = (p.cut i).t j s)
    (hw : ∀ i j s x, |x - (t i).t j s| ≤ w' → |φ i x s - (p.cut i).t j s| ≤ w) :
    (p.change φ φ' t).HasWideBoundary w' := by
  obtain ⟨⟨q, hq, hqw, hqw'⟩, hp⟩ := h
  have hw₁ := hq.cut_eq ▸ hw
  exact ⟨⟨_, hq.change hφ ht, hqw.change hφ hw' hw₁, hqw'.change hφ hw' hw₁⟩,
    fun β z hz => hp β (timeGraph φ φ' z) hz⟩

end CutData

end

end HigherBord
