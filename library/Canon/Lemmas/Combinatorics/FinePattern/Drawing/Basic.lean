/-
Complexes drawn in a space and their subdivisions.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Subdivide
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Separation.Hausdorff

/-!
# Drawings

A drawing of a complex is a map of its weights into a space, continuous on each simplex and one to
one.  A drawn complex is also a drawing of its fine subdivision, with the same support, so any
iterated subdivision is drawn, and the regions left by drawn edges are unions of open cells.

## Main definitions and results

* `FinePattern.Drawing`: the drawing, with `point`, `cell`, `openCell`, `support`.
* `FinePattern.Drawing.subdivide`, `FinePattern.Drawing.support_subdivide`.
* `FinePattern.Drawing.LocallyFiniteCells.subdivide`: local finiteness passes on.
-/

universe u

noncomputable section

open Set Topology

namespace FinePattern

variable {V : Type u} {W : Type*} [TopologicalSpace W]

/-- A complex drawn in a space. -/
structure Drawing (K : Set (Finset V)) (W : Type*) [TopologicalSpace W] where
  /-- The point of a weight. -/
  map : (V → ℝ) → W
  /-- It is continuous on each simplex. -/
  continuousOn : ∀ t ∈ simplices K, ContinuousOn map (weights t)
  /-- Different weights have different points. -/
  injOn : InjOn map (body K)

namespace Drawing

variable {K : Set (Finset V)} (D : Drawing K W)

/-- The closed cell of a simplex. -/
def cell (t : Finset V) : Set W := D.map '' weights t

/-- The open cell of a simplex. -/
def openCell (t : Finset V) : Set W := D.map '' openWeights t

/-- The drawn complex. -/
def support : Set W := D.map '' body K

/-- The point of a vertex. -/
def point [DecidableEq V] (v : V) : W := D.map (Pi.single v 1)

theorem openCell_subset (t : Finset V) : D.openCell t ⊆ D.cell t := image_mono fun _ h => h.1

theorem cell_subset_support {t : Finset V} (ht : t ∈ simplices K) : D.cell t ⊆ D.support :=
  image_mono (weights_subset_body ht)

theorem cell_mono {s t : Finset V} (h : s ⊆ t) : D.cell s ⊆ D.cell t := image_mono (weights_mono h)

theorem support_eq : D.support = ⋃ t ∈ simplices K, D.cell t := by
  rw [support, body, image_iUnion₂]
  rfl

/-- A closed cell is compact. -/
theorem isCompact_cell {t : Finset V} (ht : t ∈ simplices K) : IsCompact (D.cell t) :=
  (isCompact_weights t).image_of_continuousOn (D.continuousOn t ht)

/-- An open cell is connected. -/
theorem isPreconnected_openCell {t : Finset V} (ht : t ∈ simplices K) :
    IsPreconnected (D.openCell t) :=
  (convex_openWeights t).isPreconnected.image D.map ((D.continuousOn t ht).mono fun _ h => h.1)

/-- An open cell is dense in its closed cell. -/
theorem cell_subset_closure_openCell {t : Finset V} (ht : t ∈ simplices K) :
    D.cell t ⊆ closure (D.openCell t) := by
  have hcl : closure (openWeights t) ⊆ weights t :=
    (isClosed_weights t).closure_subset_iff.2 fun _ h => h.1
  exact (image_mono (weights_subset_closure_openWeights t)).trans
    ((D.continuousOn t ht).mono hcl).image_closure

/-- The closure of an open cell is the closed cell. -/
theorem closure_openCell [T2Space W] {t : Finset V} (ht : t ∈ simplices K) :
    closure (D.openCell t) = D.cell t :=
  (closure_minimal (D.openCell_subset t) (D.isCompact_cell ht).isClosed).antisymm
    (D.cell_subset_closure_openCell ht)

/-- Two cells meet in their common face. -/
theorem cell_inter_cell [DecidableEq V] {s t : Finset V} (hs : s ∈ simplices K)
    (ht : t ∈ simplices K) : D.cell s ∩ D.cell t ⊆ D.cell (s ∩ t) := by
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, he⟩
  obtain rfl := D.injOn (weights_subset_body ht hy) (weights_subset_body hs hx) he
  exact mem_image_of_mem _ (weights_inter hx hy)

/-- An open cell meets a closed cell only if that contains it. -/
theorem subset_of_openCell_inter_cell {s t : Finset V} (hs : s ∈ simplices K)
    (ht : t ∈ simplices K) {w : W} (hw : w ∈ D.openCell s) (hw' : w ∈ D.cell t) : s ⊆ t := by
  obtain ⟨x, hx, rfl⟩ := hw
  obtain ⟨y, hy, he⟩ := hw'
  obtain rfl := D.injOn (weights_subset_body ht hy) (weights_subset_body hs hx.1) he
  exact fun v hv => by_contra fun h => (hx.2 v hv).ne' (hy.2.1 v h)

/-- A point of a cell is in the open cell of a face. -/
theorem exists_openCell {t : Finset V} {w : W} (hw : w ∈ D.cell t) :
    ∃ s ⊆ t, w ∈ D.openCell s := by
  obtain ⟨x, hx, rfl⟩ := hw
  obtain ⟨s, hs, hxs⟩ := exists_openWeights hx
  exact ⟨s, hs, mem_image_of_mem _ hxs⟩

/-- Each point has a neighbourhood that meets finitely many cells. -/
def LocallyFiniteCells : Prop := LocallyFinite fun t : simplices K => D.cell t

/-- The union of some cells of a locally finite drawing is closed. -/
theorem LocallyFiniteCells.isClosed_biUnion [T2Space W] {D : Drawing K W}
    (h : D.LocallyFiniteCells) {S : Set (Finset V)} (hS : S ⊆ simplices K) :
    IsClosed (⋃ t ∈ S, D.cell t) := by
  rw [biUnion_eq_iUnion]
  exact (h.comp_injective (inclusion_injective hS)).isClosed_iUnion fun t =>
    (D.isCompact_cell (hS t.2)).isClosed

variable [DecidableEq V]

/-- A node with all its vertices in a finite set is one of finitely many. -/
theorem finite_setOf_nodes (T : Finset V) :
    {n : FineVertex K | ∀ v, nodeWeight n.1 v ≠ 0 → v ∈ T}.Finite := by
  refine Finite.of_finite_image (Finite.subset
    (((T.finite_toSet.image Node.old).union
      (T.powerset.finite_toSet.image Node.mid)).union
        ((T.powerset ×ˢ T).finite_toSet.image fun q => Node.inner q.1 q.2)) ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨⟨n, hn⟩, h, rfl⟩
  cases n with
  | old a => exact .inl (.inl ⟨a, h a (by simp [nodeWeight]), rfl⟩)
  | mid e =>
    exact .inl (.inr ⟨e, Finset.mem_powerset.2 fun v hv => h v (by simp [nodeWeight, hv]), rfl⟩)
  | inner t a =>
    have ht : ∀ v ∈ t, v ∈ T := fun v hv => h v (by
      simp only [nodeWeight, hv, if_true]; split_ifs <;> norm_num)
    exact .inr ⟨(t, a), Finset.mem_product.2 ⟨Finset.mem_powerset.2 ht, ht a hn.2.2⟩, rfl⟩

/-- A drawn complex draws its fine subdivision. -/
def subdivide : Drawing (cliques (fineGraph K)) W where
  map := D.map ∘ fineWeights
  continuousOn τ hτ := by
    rcases τ.eq_empty_or_nonempty with rfl | hne
    · exact (continuousOn_empty _).mono fun x hx => by simp [weights] at hx
    obtain ⟨t, ht, h⟩ := exists_carrier hτ hne
    exact (D.continuousOn t ht).comp (continuousOn_fineWeights τ) fun x hx => fineWeights_mem hx h
  injOn := D.injOn.comp injOn_fineWeights mapsTo_fineWeights_body

/-- It has the same support. -/
theorem support_subdivide (hK : IsClosedComplex K) (hcard : ∀ t ∈ K, t.card ≤ 3) :
    D.subdivide.support = D.support := by
  rw [support, support, ← image_fineWeights_body hK hcard, ← image_comp]
  rfl

/-- A small cell lies in a cell. -/
theorem exists_cell_subdivide {τ : Finset (FineVertex K)}
    (hτ : τ ∈ simplices (cliques (fineGraph K))) (hne : τ.Nonempty) :
    ∃ t ∈ simplices K, D.subdivide.cell τ ⊆ D.cell t ∧
      ∀ n ∈ τ, ∀ v, nodeWeight n.1 v ≠ 0 → v ∈ t := by
  obtain ⟨t, ht, h⟩ := exists_carrier hτ hne
  refine ⟨t, ht, ?_, h⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mem_image_of_mem _ (fineWeights_mem hx h)

/-- **Local finiteness passes to the subdivision.** -/
theorem LocallyFiniteCells.subdivide {D : Drawing K W} (h : D.LocallyFiniteCells) :
    D.subdivide.LocallyFiniteCells := by
  intro w
  obtain ⟨U, hU, hfin⟩ := h w
  let N := (finite_setOf_nodes (K := K) (hfin.toFinset.biUnion fun t => t.1)).toFinset
  refine ⟨U, hU, Finite.of_finite_image (N.powerset.finite_toSet.subset ?_)
    Subtype.val_injective.injOn⟩
  rintro _ ⟨⟨τ, hτ⟩, ⟨z, hz, hzU⟩, rfl⟩
  have hne : τ.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by
    obtain ⟨x, hx, -⟩ := hz
    simp [e, weights] at hx
  obtain ⟨t, ht, hsub, hn⟩ := D.exists_cell_subdivide hτ hne
  exact Finset.mem_powerset.2 fun n hn' => (finite_setOf_nodes _).mem_toFinset.2 fun v hv =>
    Finset.mem_biUnion.2 ⟨⟨t, ht⟩, hfin.mem_toFinset.2 ⟨z, hsub hz, hzU⟩, hn n hn' v hv⟩

end Drawing

end FinePattern

end
