/-
A closed surface added to a surface in the cylinder.
-/
import Canon.BarNatan.Cob3
import Canon.Lemmas.BarNatan.Underlying.Surface

/-!
# Adding a closed surface

A closed surface added to a surface in the cylinder, wherever it lies, adds a closed component of
its genus to the underlying cobordism.

## Main results

* `BarNatan.Underlying.IsUnderlying.union`
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C F : Set (ℂ × ℝ)}
  {hb : StrictMono fun i => (b i).arg} {hS : IsSmoothing (range b) S}
  {hS' : IsSmoothing (range b) S'} {X : Cobordism (smoothing hb hS) (smoothing hb hS')}

/-- **A closed surface added to a surface** adds a closed component, wherever it lies. -/
theorem IsUnderlying.union (hX : IsUnderlying hb hS hS' C X) (hC : IsCobordism (range b) S' S C)
    (hF : IsCompact F) (hn : IsConnected F) (hFs : F ⊆ ball 0 1 ×ˢ Ioo 0 1) (hd : Disjoint C F)
    {g : ℕ} (hg : eulerCharacteristic F = 2 - 2 * (g : ℤ)) :
    IsUnderlying hb hS hS' (C ∪ F) (X.addClosed g) := by
  have := locallyConnectedSpace_of_isNeatSurface hC.2.2.2.2.1 hC.2.2.1.isClosed hC.2.2.2.1
  have hcomp : ∀ x, component (C ∪ F) (edge hb hS hS' x) = component C (edge hb hS hS' x) :=
    fun x => iUnion₂_congr fun p hp => connectedComponentIn_union_left hC.2.2.1.isClosed hF.isClosed
      hd (edge_subset hb hS hC x hp)
  refine ⟨fun x y => ?_, fun x => ?_, fun n => ?_⟩
  · rw [hcomp, hcomp]
    exact hX.rel_iff x y
  · rw [hcomp]
    exact hX.euler_eq x
  have hFC : F ∉ {P ∈ closedPieces C | eulerCharacteristic P = 2 - 2 * (n : ℤ)} := fun h => by
    obtain ⟨x, hx⟩ := hn.nonempty
    exact disjoint_left.1 hd (subset_of_mem_pieces h.1.1 hx) hx
  have hfin := (finite_pieces hC.2.2.1).subset fun P (h : P ∈ {P ∈ closedPieces C |
    eulerCharacteristic P = 2 - 2 * (n : ℤ)}) => h.1.1
  have hset : {P ∈ closedPieces (C ∪ F) | eulerCharacteristic P = 2 - 2 * (n : ℤ)} =
      {P ∈ closedPieces C | eulerCharacteristic P = 2 - 2 * (n : ℤ)} ∪ {P | P = F ∧ n = g} := by
    ext P
    rw [mem_sep_iff, closedPieces, pieces_union hC.2.2.1.isClosed hF.isClosed hd,
      pieces_of_isConnected hn]
    constructor
    · rintro ⟨⟨h | rfl, hP⟩, hχ⟩
      · exact Or.inl ⟨⟨h, hP⟩, hχ⟩
      · exact Or.inr ⟨rfl, by omega⟩
    · rintro (⟨⟨h, hP⟩, hχ⟩ | ⟨rfl, rfl⟩)
      exacts [⟨⟨Or.inl h, hP⟩, hχ⟩, ⟨⟨Or.inr rfl, hFs⟩, hg⟩]
  rw [hset, Cobordism.addClosed, Multiset.count_cons, hX.count_closed]
  split_ifs with h
  · have : {P | P = F ∧ n = g} = {F} := by ext; simp [h]
    rw [this, union_singleton, ncard_insert_of_notMem hFC hfin]
  · have : {P | P = F ∧ n = g} = ∅ := by ext; simp [h]
    rw [this, union_empty, add_zero]

end BarNatan.Underlying

end
