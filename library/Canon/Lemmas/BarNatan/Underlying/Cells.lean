/-
The components of a space made of connected cells.
-/
import Canon.Lemmas.BarNatan.Underlying.Parts
import Mathlib.Data.Setoid.Basic

/-!
# The components of a space made of cells

A set that consists of finitely many connected closed cells and of a closed rest off the cells has
as its components the unions of cells that hang together, and the components of the rest.

## Main definitions and results

* `BarNatan.Underlying.component C e`: the component of `C` through the connected set `e`.
* `BarNatan.Underlying.IsCellUnion.component_cell`: the component through a cell.
* `BarNatan.Underlying.IsCellUnion.pieces_eq`: all the components.
-/

open Set FurtherNotions

noncomputable section

namespace BarNatan.Underlying

variable {E : Type*} [TopologicalSpace E] {C e P : Set E}

/-- The component of `C` through the set `e`, for a connected subset `e` of `C`. -/
def component (C e : Set E) : Set E := ⋃ p ∈ e, connectedComponentIn C p

/-- The component through a set is the component of each of its points. -/
theorem component_eq (he : IsPreconnected e) (hC : e ⊆ C) {p : E} (hp : p ∈ e) :
    component C e = connectedComponentIn C p := by
  refine Subset.antisymm (iUnion₂_subset fun q hq => ?_)
    (subset_iUnion₂ (s := fun p (_ : p ∈ e) => connectedComponentIn C p) p hp)
  rw [connectedComponentIn_eq (he.subset_connectedComponentIn hp hC hq)]

/-- The component through a connected set is a component. -/
theorem component_mem_pieces (he : IsConnected e) (hC : e ⊆ C) : component C e ∈ pieces C := by
  obtain ⟨p, hp⟩ := he.nonempty
  exact ⟨p, hC hp, (component_eq he.isPreconnected hC hp).symm⟩

/-- A subset is a part of its component. -/
theorem subset_component (hC : e ⊆ C) : e ⊆ component C e := fun _ hp =>
  mem_iUnion₂.2 ⟨_, hp, mem_connectedComponentIn (hC hp)⟩

/-- A component that meets a connected set is the component through this set. -/
theorem eq_component (he : IsConnected e) (hC : e ⊆ C) (hP : P ∈ pieces C) {p : E} (hp : p ∈ e)
    (hpP : p ∈ P) : P = component C e :=
  eq_of_mem_pieces hP (component_mem_pieces he hC) hpP (subset_component hC hp)

/-- The set `F` consists of finitely many connected closed cells and of a closed rest `R` off the
cells.  Cells related by `r` meet, and cells that meet are joined by a chain of related cells. -/
structure IsCellUnion {ι : Type*} (r : ι → ι → Prop) (cell : ι → Set E) (F R : Set E) : Prop where
  isConnected : ∀ i, IsConnected (cell i)
  isClosed : ∀ i, IsClosed (cell i)
  nonempty_inter : ∀ i j, r i j → (cell i ∩ cell j).Nonempty
  eqvGen : ∀ i j, (cell i ∩ cell j).Nonempty → Relation.EqvGen r i j
  isClosed_rest : IsClosed R
  disjoint_rest : ∀ i, Disjoint (cell i) R
  eq_union : F = (⋃ i, cell i) ∪ R

namespace IsCellUnion

variable {ι : Type*} {r : ι → ι → Prop} {cell : ι → Set E} {F R : Set E}
  (h : IsCellUnion r cell F R)
include h

/-- The cells are parts of the set. -/
theorem cell_subset (i : ι) : cell i ⊆ F :=
  h.eq_union ▸ (subset_iUnion cell i).trans subset_union_left

/-- Cells that hang together lie on one component. -/
theorem component_eq_component {i j : ι} (hij : Relation.EqvGen r i j) :
    component F (cell i) = component F (cell j) :=
  Setoid.eqvGen_le (s := Setoid.ker fun i => component F (cell i)) (fun i j hij => by
    obtain ⟨x, hx, hx'⟩ := h.nonempty_inter i j hij
    exact eq_component (h.isConnected j) (h.cell_subset j)
      (component_mem_pieces (h.isConnected i) (h.cell_subset i)) hx'
      (subset_component (h.cell_subset i) hx)) hij

variable [Finite ι]

/-- **The component through a cell** consists of the cells that hang together with it. -/
theorem component_cell (i : ι) :
    component F (cell i) = ⋃ j ∈ {j | Relation.EqvGen r i j}, cell j := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun j hj => (subset_component (h.cell_subset j)).trans
    (h.component_eq_component hj).symm.subset)
  have hclosed : ∀ s : Set ι, IsClosed (⋃ j ∈ s, cell j) := fun s =>
    s.toFinite.isClosed_biUnion fun j _ => h.isClosed j
  obtain ⟨x, hx⟩ := (h.isConnected i).nonempty
  have hpre : IsPreconnected (component F (cell i)) := by
    rw [component_eq (h.isConnected i).isPreconnected (h.cell_subset i) hx]
    exact isPreconnected_connectedComponentIn
  have hcov : F ⊆ (⋃ j ∈ {j | Relation.EqvGen r i j}, cell j) ∪
      ((⋃ j ∈ {j | ¬ Relation.EqvGen r i j}, cell j) ∪ R) := by
    rw [h.eq_union, ← union_assoc, ← biUnion_union]
    exact union_subset_union_left _ (iUnion_subset fun j =>
      subset_iUnion₂_of_subset j (em _) subset_rfl)
  have hdis : Disjoint (⋃ j ∈ {j | Relation.EqvGen r i j}, cell j)
      ((⋃ j ∈ {j | ¬ Relation.EqvGen r i j}, cell j) ∪ R) := by
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
    rcases hy' with hy' | hy'
    · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy'
      exact hl (hj.trans _ _ _ (h.eqvGen j l ⟨y, hyj, hyl⟩))
    · exact disjoint_left.1 (h.disjoint_rest j) hyj hy'
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ (hclosed _)
    ((hclosed _).union h.isClosed_rest)
    ((subset_of_mem_pieces (component_mem_pieces (h.isConnected i) (h.cell_subset i))).trans hcov)
    (by rw [hdis.inter_eq, inter_empty])).resolve_right fun h' => ?_
  exact disjoint_left.1 hdis (mem_iUnion₂.2 ⟨i, .refl i, hx⟩)
    (h' (subset_component (h.cell_subset i) hx))

/-- Two cells lie on one component exactly if they hang together. -/
theorem component_eq_iff {i j : ι} :
    component F (cell i) = component F (cell j) ↔ Relation.EqvGen r i j := by
  refine ⟨fun h' => ?_, h.component_eq_component⟩
  obtain ⟨x, hx⟩ := (h.isConnected j).nonempty
  have hx' := h'.symm.subset (subset_component (h.cell_subset j) hx)
  rw [h.component_cell] at hx'
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx'
  exact hl.trans _ _ _ (h.eqvGen l j ⟨x, hxl, hx⟩)

/-- **All the components**: those through the cells and those of the rest. -/
theorem pieces_eq : pieces F = range (fun i => component F (cell i)) ∪ pieces R := by
  have hRF : ∀ x ∈ R, connectedComponentIn F x = connectedComponentIn R x := fun x hx => by
    rw [h.eq_union, union_comm]
    exact connectedComponentIn_union_left h.isClosed_rest (isClosed_iUnion_of_finite h.isClosed)
      (disjoint_iUnion_right.2 fun i => (h.disjoint_rest i).symm) hx
  ext P
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases h.eq_union.subset hx with h' | h'
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact Or.inl ⟨i, component_eq (h.isConnected i).isPreconnected (h.cell_subset i) hi⟩
    · exact Or.inr ⟨x, h', (hRF x h').symm⟩
  · rintro (⟨i, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact component_mem_pieces (h.isConnected i) (h.cell_subset i)
    · exact ⟨x, h.eq_union.symm.subset (Or.inr hx), hRF x hx⟩

end IsCellUnion

end BarNatan.Underlying

end
