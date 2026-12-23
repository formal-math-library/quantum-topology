/-
The dual spine of a gluing gives the gluing back.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ConeStars
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Skeleton
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.VertexKinds
import Canon.Lemmas.Topology.TetrahedralGluing.ChainClasses
import Canon.Lemmas.Topology.TetrahedralGluing.DualSpine

/-!
# Reading a gluing from its dual spine

The triangles of the dual spine are the chains of the cells of positive dimension of the flags.
The edges in three triangles join the centres of tetrahedra and faces, so the nodes are the
centres of the tetrahedra and the triple lines the faces; the wings are carried by the pairing
and the vertex maps.

## Main results

* `TetrahedralGluing.isFullSingular_dualSpineComplex`: the singular set is full.
* `TetrahedralGluing.exists_isReading_dualSpineComplex`: the gluing is read from its dual spine.
-/

open Equiv Finset Geometry Canon.Ends Canon.GluingSpines

noncomputable section

namespace TetrahedralGluing

variable {σ : Type} (g : TetrahedralGluing σ) [Fintype (secondSubdivision g).Vertices]
  [DecidableEq (secondSubdivision g).Vertices]
  [DecidableEq ((secondSubdivision g).Vertices → ℝ)]

/-- The order of dimensions from a tetrahedron down. -/
def nodeOrder : Perm (Fin 4) :=
  swap 0 3 * swap 1 2

/-- The order of dimensions from a face to its tetrahedron. -/
def faceOrder : Perm (Fin 4) :=
  nodeOrder * swap 0 1

omit [DecidableEq ((secondSubdivision g).Vertices → ℝ)] in
/-- The dual spine has finitely many faces. -/
theorem finite_faces_dualSpineComplex : g.dualSpineComplex.faces.Finite :=
  SpineModels.finite_faces_realise _

/-- The point of the chain of the first cells of a flag in the given order. -/
def cellChainPoint (x : σ × Perm (Fin 4)) (ρ : Perm (Fin 4)) (j : Fin 4) :
    (secondSubdivision g).Vertices → ℝ :=
  (subdivision g).cornerPosition ((x, ρ), j)

/-- The triangle of a flag and an order of its cells of positive dimension. -/
def spineTriangle (x : σ × Perm (Fin 4)) (ρ : Perm (Fin 4)) :
    Finset ((secondSubdivision g).Vertices → ℝ) :=
  {g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1, g.cellChainPoint x ρ 2}

omit [Fintype (secondSubdivision g).Vertices]
  [DecidableEq ((secondSubdivision g).Vertices → ℝ)] in
/-- When two points of chains are equal. -/
theorem cellChainPoint_eq_iff {x y : σ × Perm (Fin 4)} {ρ τ : Perm (Fin 4)} {j j' : Fin 4}
    (hj : j ≠ 3) : g.cellChainPoint x ρ j = g.cellChainPoint y τ j' ↔
      j = j' ∧ cellLabels ρ j = cellLabels τ j ∧ g.SameChain (cellLabels ρ j) x y :=
  ((subdivision g).cornerPosition_eq_iff).trans (g.cornerClass_secondSubdivision_iff hj)

omit [Fintype (secondSubdivision g).Vertices]
  [DecidableEq ((secondSubdivision g).Vertices → ℝ)] in
/-- One flag gives one point for orders with the same first cells. -/
theorem cellChainPoint_congr (x : σ × Perm (Fin 4)) {ρ τ : Perm (Fin 4)} {j : Fin 4} (hj : j ≠ 3)
    (h : cellLabels ρ j = cellLabels τ j) : g.cellChainPoint x ρ j = g.cellChainPoint x τ j :=
  (g.cellChainPoint_eq_iff hj).2 ⟨rfl, h, SameChain.refl x⟩

omit [Fintype (secondSubdivision g).Vertices]
  [DecidableEq ((secondSubdivision g).Vertices → ℝ)] in
/-- Flags with a common chain give one point. -/
theorem cellChainPoint_eq {x y : σ × Perm (Fin 4)} {ρ : Perm (Fin 4)} {j : Fin 4} (hj : j ≠ 3)
    (h : g.SameChain (cellLabels ρ j) x y) : g.cellChainPoint x ρ j = g.cellChainPoint y ρ j :=
  (g.cellChainPoint_eq_iff hj).2 ⟨rfl, rfl, h⟩

omit [Fintype (secondSubdivision g).Vertices] in
/-- The points of a triangle. -/
theorem mem_spineTriangle {x : σ × Perm (Fin 4)} {ρ : Perm (Fin 4)}
    {p : (secondSubdivision g).Vertices → ℝ} :
    p ∈ g.spineTriangle x ρ ↔ ∃ i, i ≠ 3 ∧ g.cellChainPoint x ρ i = p := by
  simp only [spineTriangle, mem_insert, mem_singleton]
  refine ⟨?_, fun ⟨i, hi, h⟩ => ?_⟩
  · rintro (h | h | h)
    exacts [⟨0, by decide, h.symm⟩, ⟨1, by decide, h.symm⟩, ⟨2, by decide, h.symm⟩]
  · have : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 4, i ≠ 3 → i = 0 ∨ i = 1 ∨ i = 2) i hi
    rcases this with rfl | rfl | rfl
    exacts [.inl h.symm, .inr (.inl h.symm), .inr (.inr h.symm)]

omit [Fintype (secondSubdivision g).Vertices] in
/-- A common point of two triangles has one label and one chain. -/
theorem cellChainPoint_mem_spineTriangle_iff {x y : σ × Perm (Fin 4)} {ρ τ : Perm (Fin 4)}
    {j : Fin 4} (hj : j ≠ 3) : g.cellChainPoint x ρ j ∈ g.spineTriangle y τ ↔
      cellLabels ρ j = cellLabels τ j ∧ g.SameChain (cellLabels ρ j) x y := by
  rw [mem_spineTriangle]
  refine ⟨fun ⟨i, _, h⟩ => ?_, fun h => ⟨j, hj, ((g.cellChainPoint_eq_iff hj).2 ⟨rfl, h⟩).symm⟩⟩
  obtain ⟨rfl, h1, h2⟩ := (g.cellChainPoint_eq_iff hj).1 h.symm
  exact ⟨h1, h2⟩

omit [Fintype (secondSubdivision g).Vertices] in
/-- A triangle has three points. -/
theorem card_spineTriangle (x : σ × Perm (Fin 4)) (ρ : Perm (Fin 4)) :
    (g.spineTriangle x ρ).card = 3 := by
  have key : ∀ i j : Fin 4, i ≠ 3 → i ≠ j → g.cellChainPoint x ρ i ≠ g.cellChainPoint x ρ j :=
    fun i j hi hij h => hij ((g.cellChainPoint_eq_iff hi).1 h).1
  exact card_eq_three.2 ⟨_, _, _, key 0 1 (by decide) (by decide),
    key 0 2 (by decide) (by decide), key 1 2 (by decide) (by decide), rfl⟩

omit [Fintype (secondSubdivision g).Vertices] in
/-- A triangle less its first point. -/
theorem erase_spineTriangle_zero (x : σ × Perm (Fin 4)) (ρ : Perm (Fin 4)) :
    (g.spineTriangle x ρ).erase (g.cellChainPoint x ρ 0) =
      {g.cellChainPoint x ρ 1, g.cellChainPoint x ρ 2} := by
  refine erase_insert fun h => ?_
  simp only [mem_insert, mem_singleton, g.cellChainPoint_eq_iff (show (0 : Fin 4) ≠ 3 by decide),
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, false_and, or_self] at h

omit [Fintype (secondSubdivision g).Vertices] in
/-- A triangle less its middle point. -/
theorem erase_spineTriangle_one (x : σ × Perm (Fin 4)) (ρ : Perm (Fin 4)) :
    (g.spineTriangle x ρ).erase (g.cellChainPoint x ρ 1) =
      {g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 2} := by
  rw [spineTriangle, Finset.insert_comm]
  refine erase_insert fun h => ?_
  simp only [mem_insert, mem_singleton, g.cellChainPoint_eq_iff (show (1 : Fin 4) ≠ 3 by decide),
    show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, false_and, or_self] at h

omit [Fintype (secondSubdivision g).Vertices] [DecidableEq (secondSubdivision g).Vertices]
  [DecidableEq ((secondSubdivision g).Vertices → ℝ)] in
/-- The vertices of the dual spine are the chains without a vertex. -/
theorem cornerVertex_mem_dualSpineVertices_iff {x : σ × Perm (Fin 4)} {ρ : Perm (Fin 4)}
    {j : Fin 4} :
    (secondSubdivision g).cornerVertex ((x, ρ), j) ∈ g.dualSpineVertices ↔
      0 ∉ cellLabels ρ j := by
  have key : ∀ (ρ : Perm (Fin 4)) (j : Fin 4), j < ρ.symm 0 ↔ 0 ∉ cellLabels ρ j := by
    decide +kernel
  constructor
  · rintro ⟨⟨y, τ⟩, k, hk, h⟩
    obtain ⟨rfl, hl, -⟩ := g.sameChain_of_cornerClass (congrArg Subtype.val h)
    exact hl ▸ (key τ k).1 hk
  · exact fun h => ⟨(x, ρ), j, (key ρ j).2 h, rfl⟩

/-- The faces of the dual spine are the sets of points of its triangles. -/
theorem mem_faces_dualSpineComplex {s : Finset ((secondSubdivision g).Vertices → ℝ)} :
    s ∈ g.dualSpineComplex.faces ↔
      s.Nonempty ∧ ∃ x ρ, ρ 3 = 0 ∧ s ⊆ g.spineTriangle x ρ := by
  constructor
  · intro hs
    obtain ⟨hne, ⟨x, τ⟩, hsx⟩ := (subdivision g).mem_faces_iff_facetPoints.1
      (g.faces_dualSpineComplex_subset hs)
    obtain ⟨a, ha, rfl⟩ := SpineModels.mem_faces_realise_iff.1 hs
    have key : ∀ τ : Perm (Fin 4), ∃ ρ : Perm (Fin 4), ρ 3 = 0 ∧ ∀ i, 0 ∉ cellLabels τ i →
        i ≠ 3 ∧ cellLabels τ i = cellLabels ρ i := by
      decide +kernel
    obtain ⟨ρ, hρ, hρi⟩ := key τ
    refine ⟨hne, x, ρ, hρ, fun p hp => ?_⟩
    obtain ⟨i, -, hi⟩ := mem_image.1 (hsx hp)
    obtain ⟨v, hv, rfl⟩ := (@mem_image _ _ (_) _ _ _).1 hp
    obtain ⟨h3, hl⟩ := hρi i (g.cornerVertex_mem_dualSpineVertices_iff.1
      (SpineModels.corner_injective hi ▸ ha.2 (mem_coe.2 hv)))
    exact (g.mem_spineTriangle).2 ⟨i, h3, (g.cellChainPoint_congr x h3 hl).symm.trans hi⟩
  · rintro ⟨hne, x, ρ, hρ, hs⟩
    have hmem : ∀ p ∈ s, ∃ i, 0 ∉ cellLabels ρ i ∧ g.cellChainPoint x ρ i = p := fun p hp => by
      obtain ⟨i, hi, he⟩ := g.mem_spineTriangle.1 (hs hp)
      exact ⟨i, (by decide +kernel : ∀ (ρ : Perm (Fin 4)) (i : Fin 4), ρ 3 = 0 → i ≠ 3 →
        0 ∉ cellLabels ρ i) ρ i hρ hi, he⟩
    obtain ⟨a, -, ha⟩ := subset_image_iff.1 (show s ⊆ ((secondSubdivision g).facet (x, ρ)).image
        SpineModels.corner from fun p hp => by
      obtain ⟨i, -, rfl⟩ := hmem p hp
      exact mem_image.2 ⟨(secondSubdivision g).cornerVertex ((x, ρ), i), by simp [facet], rfl⟩)
    subst ha
    refine SpineModels.mem_faces_realise_iff.2 ⟨a, ⟨⟨by simpa using hne, (x, ρ), fun v hv => ?_⟩,
      fun v hv => ?_⟩, by convert rfl⟩
    all_goals
      obtain ⟨i, hi, he⟩ := hmem _ (mem_image_of_mem _ hv)
      rw [← SpineModels.corner_injective (show SpineModels.corner _ = _ from he)]
    · simp [facet]
    · exact g.cornerVertex_mem_dualSpineVertices_iff.2 hi

/-- The triangles at a face. -/
theorem mem_trianglesAt_dualSpine {e t : Finset ((secondSubdivision g).Vertices → ℝ)} :
    t ∈ trianglesAt g.finite_faces_dualSpineComplex e ↔
      ∃ x ρ, ρ 3 = 0 ∧ g.spineTriangle x ρ = t ∧ e ⊆ t := by
  rw [mem_trianglesAt]
  constructor
  · rintro ⟨⟨ht, htc⟩, het⟩
    obtain ⟨-, x, ρ, hρ, hs⟩ := g.mem_faces_dualSpineComplex.1 ht
    exact ⟨x, ρ, hρ, (eq_of_subset_of_card_le hs (by rw [g.card_spineTriangle, htc])).symm, het⟩
  · rintro ⟨x, ρ, hρ, rfl, het⟩
    exact ⟨⟨g.mem_faces_dualSpineComplex.2
      ⟨⟨_, mem_insert_self _ _⟩, x, ρ, hρ, subset_rfl⟩, g.card_spineTriangle x ρ⟩, het⟩

omit [Fintype (secondSubdivision g).Vertices] in
/-- Flags with the chain of all dimensions in common give one triangle. -/
theorem spineTriangle_eq {x y : σ × Perm (Fin 4)} {ρ : Perm (Fin 4)} (hρ : ρ 3 = 0)
    (h : g.SameChain (cellLabels ρ 2) x y) : g.spineTriangle x ρ = g.spineTriangle y ρ := by
  have key : ∀ (ρ : Perm (Fin 4)) (i : Fin 4), ρ 3 = 0 → i ≠ 3 →
      cellLabels ρ i ⊆ cellLabels ρ 2 := by
    decide +kernel
  have e : ∀ i, i ≠ 3 → g.cellChainPoint x ρ i = g.cellChainPoint y ρ i :=
    fun i hi => g.cellChainPoint_eq hi (h.mono (key ρ i hρ hi))
  simp only [spineTriangle, e 0 (by decide), e 1 (by decide), e 2 (by decide)]

/-- An edge at the point of a full chain is in two triangles. -/
theorem card_trianglesAt_top (x : σ × Perm (Fin 4)) {ρ : Perm (Fin 4)} (hρ : ρ 3 = 0) {i : Fin 4}
    (hi : i = 0 ∨ i = 1) :
    (trianglesAt g.finite_faces_dualSpineComplex
      {g.cellChainPoint x ρ i, g.cellChainPoint x ρ 2}).card = 2 := by
  obtain ⟨k, hk, h2, hi', hki, hks⟩ : ∃ k : Fin 4, (ρ * swap k (k + 1)) 3 = 0 ∧
      cellLabels (ρ * swap k (k + 1)) 2 = cellLabels ρ 2 ∧
      cellLabels (ρ * swap k (k + 1)) i = cellLabels ρ i ∧
      k ≠ 3 ∧ cellLabels (ρ * swap k (k + 1)) k ≠ cellLabels ρ k :=
    (by decide +kernel : ∀ (ρ : Perm (Fin 4)) (i : Fin 4), ρ 3 = 0 → i = 0 ∨ i = 1 →
      ∃ k : Fin 4, (ρ * swap k (k + 1)) 3 = 0 ∧
      cellLabels (ρ * swap k (k + 1)) 2 = cellLabels ρ 2 ∧
      cellLabels (ρ * swap k (k + 1)) i = cellLabels ρ i ∧
      k ≠ 3 ∧ cellLabels (ρ * swap k (k + 1)) k ≠ cellLabels ρ k) ρ i hρ hi
  set ρ' := ρ * swap k (k + 1) with hρ'
  have hi3 : i ≠ 3 := by rcases hi with rfl | rfl <;> decide
  have hsub : ∀ {y τ}, {g.cellChainPoint x ρ i, g.cellChainPoint x ρ 2} ⊆ g.spineTriangle y τ ↔
      (cellLabels ρ i = cellLabels τ i ∧ g.SameChain (cellLabels ρ i) x y) ∧
      cellLabels ρ 2 = cellLabels τ 2 ∧ g.SameChain (cellLabels ρ 2) x y := fun {y τ} => by
    rw [insert_subset_iff, singleton_subset_iff, g.cellChainPoint_mem_spineTriangle_iff hi3,
      g.cellChainPoint_mem_spineTriangle_iff (show (2 : Fin 4) ≠ 3 by decide)]
  refine card_eq_two.2 ⟨g.spineTriangle x ρ, g.spineTriangle x ρ', fun e => ?_, ?_⟩
  · have : g.cellChainPoint x ρ k ∈ g.spineTriangle x ρ' :=
      e ▸ g.mem_spineTriangle.2 ⟨k, hki, rfl⟩
    exact hks ((g.cellChainPoint_mem_spineTriangle_iff hki).1 this).1.symm
  ext t
  rw [mem_trianglesAt_dualSpine, mem_insert, mem_singleton]
  constructor
  · rintro ⟨y, τ, hτ, rfl, het⟩
    obtain ⟨⟨hli, -⟩, hl2, hc⟩ := hsub.1 het
    have hor : τ = ρ ∨ τ = ρ' := by
      have key : ∀ (ρ τ : Perm (Fin 4)) (i k : Fin 4), ρ 3 = 0 → τ 3 = 0 → (i = 0 ∨ i = 1) →
          (k ≠ 3 ∧ cellLabels (ρ * swap k (k + 1)) k ≠ cellLabels ρ k ∧
            cellLabels (ρ * swap k (k + 1)) i = cellLabels ρ i ∧
            (ρ * swap k (k + 1)) 3 = 0) →
          cellLabels ρ i = cellLabels τ i → τ = ρ ∨ τ = ρ * swap k (k + 1) := by
        decide +kernel
      exact key ρ τ i k hρ hτ hi ⟨hki, hks, hi', hk⟩ hli
    rcases hor with rfl | rfl
    · exact .inl (g.spineTriangle_eq hρ hc).symm
    · exact .inr (g.spineTriangle_eq hk (h2.symm ▸ hc)).symm
  · rintro (rfl | rfl)
    · exact ⟨x, ρ, hρ, rfl, hsub.2 ⟨⟨rfl, .refl x⟩, rfl, .refl x⟩⟩
    · exact ⟨x, ρ', hk, rfl, hsub.2 ⟨⟨hi'.symm, .refl x⟩, h2.symm, .refl x⟩⟩

/-- The triangles at a short edge. -/
theorem mem_trianglesAt_low {x : σ × Perm (Fin 4)} {ρ : Perm (Fin 4)} (hρ : ρ 3 = 0)
    {t : Finset ((secondSubdivision g).Vertices → ℝ)} :
    t ∈ trianglesAt g.finite_faces_dualSpineComplex
        {g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1} ↔
      ∃ y, g.SameChain (cellLabels ρ 1) x y ∧ g.spineTriangle y ρ = t := by
  have hsub : ∀ {y τ}, {g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1} ⊆ g.spineTriangle y τ ↔
      (cellLabels ρ 0 = cellLabels τ 0 ∧ g.SameChain (cellLabels ρ 0) x y) ∧
      cellLabels ρ 1 = cellLabels τ 1 ∧ g.SameChain (cellLabels ρ 1) x y := fun {y τ} => by
    rw [insert_subset_iff, singleton_subset_iff,
      g.cellChainPoint_mem_spineTriangle_iff (show (0 : Fin 4) ≠ 3 by decide),
      g.cellChainPoint_mem_spineTriangle_iff (show (1 : Fin 4) ≠ 3 by decide)]
  rw [mem_trianglesAt_dualSpine]
  constructor
  · rintro ⟨y, τ, hτ, rfl, het⟩
    obtain ⟨⟨h0, -⟩, h1, hc⟩ := hsub.1 het
    obtain rfl : τ = ρ := (by decide +kernel : ∀ ρ τ : Perm (Fin 4), ρ 3 = 0 → τ 3 = 0 →
      cellLabels ρ 0 = cellLabels τ 0 → cellLabels ρ 1 = cellLabels τ 1 → τ = ρ) ρ τ hρ hτ h0 h1
    exact ⟨y, hc, rfl⟩
  · rintro ⟨y, hc, rfl⟩
    exact ⟨y, ρ, hρ, rfl, hsub.2 ⟨⟨rfl, hc.mono ((by decide +kernel : ∀ ρ : Perm (Fin 4),
      cellLabels ρ 0 ⊆ cellLabels ρ 1) ρ)⟩, rfl, hc⟩⟩

/-- An edge of the dual spine is two points of a triangle. -/
theorem exists_eq_of_edge {e : Finset ((secondSubdivision g).Vertices → ℝ)}
    (he : e ∈ g.dualSpineComplex.faces) (hc : e.card = 2) :
    ∃ x ρ, ρ 3 = 0 ∧ (e = {g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1} ∨
      ∃ i, (i = 0 ∨ i = 1) ∧ e = {g.cellChainPoint x ρ i, g.cellChainPoint x ρ 2}) := by
  obtain ⟨-, x, ρ, hρ, hs⟩ := g.mem_faces_dualSpineComplex.1 he
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
  simp only [insert_subset_iff, singleton_subset_iff, mem_spineTriangle] at hs
  obtain ⟨⟨i, hi, rfl⟩, j, hj, rfl⟩ := hs
  refine ⟨x, ρ, hρ, ?_⟩
  rcases (by decide : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    ((i = 0 ∨ i = 1) ∧ j = 2) ∨ (i = 2 ∧ (j = 0 ∨ j = 1))) i j hi hj with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hi', rfl⟩ | ⟨rfl, hj'⟩
  · exact absurd rfl hab
  · exact .inl rfl
  · exact .inl (pair_comm _ _)
  · exact .inr ⟨i, hi', rfl⟩
  · exact .inr ⟨j, hj', pair_comm _ _⟩

/-- An edge between two cells of which one is no face of a tetrahedron is in two triangles. -/
theorem card_trianglesAt_low {x : σ × Perm (Fin 4)} {ρ : Perm (Fin 4)} (hρ : ρ 3 = 0)
    (hJ : cellLabels ρ 1 ≠ {2, 3}) :
    (trianglesAt g.finite_faces_dualSpineComplex
      {g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1}).card = 2 := by
  have h2 : cellLabels ρ 2 = {1, 2, 3} := (by decide +kernel : ∀ ρ : Perm (Fin 4), ρ 3 = 0 →
    cellLabels ρ 2 = {1, 2, 3}) ρ hρ
  have top : ∀ y z : σ × Perm (Fin 4), y.1 = z.1 → cellLabels y.2 1 = cellLabels z.2 1 →
      cellLabels y.2 2 = cellLabels z.2 2 → g.SameChain (cellLabels ρ 2) y z := fun y z h h1 h2' =>
    (sameChain_iff_of_three (by simp [h2])).2 ⟨h, fun k hk => by
      simp only [h2, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      exacts [h1, h2', (by decide +kernel : ∀ p q : Perm (Fin 4), cellLabels p 3 = cellLabels q 3)
        y.2 z.2]⟩
  have hne : ∀ y, g.SameChain (cellLabels ρ 1) x y → ¬ g.SameChain (cellLabels ρ 2) x y →
      g.spineTriangle x ρ ≠ g.spineTriangle y ρ := fun y _ hn he => by
    have := (g.cellChainPoint_mem_spineTriangle_iff (show (2 : Fin 4) ≠ 3 by decide)).1
      (he ▸ g.mem_spineTriangle.2 ⟨2, by decide, rfl⟩ :
        g.cellChainPoint x ρ 2 ∈ g.spineTriangle y ρ)
    exact hn this.2
  rcases (by decide +kernel : ∀ ρ : Perm (Fin 4), ρ 3 = 0 → cellLabels ρ 1 ≠ {2, 3} →
    cellLabels ρ 1 = {1, 3} ∨ cellLabels ρ 1 = {1, 2}) ρ hρ hJ with h1 | h1
  · -- a tetrahedron and one of its edges
    set y := g.flagStep 2 x with hy
    have hy' : y = (x.1, x.2 * swap 2 3) := by simp [hy, flagStep]
    have hxy : g.SameChain (cellLabels ρ 1) x y := SameChain.step (by simp [h1]) x
    refine card_eq_two.2 ⟨g.spineTriangle x ρ, g.spineTriangle y ρ, hne y hxy fun h => ?_, ?_⟩
    · have := ((sameChain_iff_of_three (by simp [h2])).1 h).2 2 (by simp [h2])
      rw [hy'] at this
      exact (by decide +kernel : ∀ π : Perm (Fin 4),
        cellLabels π 2 ≠ cellLabels (π * swap 2 3) 2) x.2 this
    ext t
    rw [g.mem_trianglesAt_low hρ, mem_insert, mem_singleton]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨ht, hl⟩ := (sameChain_iff_of_three (by simp [h1])).1 hz
      have h11 := hl 1 (by simp [h1])
      rcases (by decide +kernel : ∀ p q : Perm (Fin 4), cellLabels p 1 = cellLabels q 1 →
        (cellLabels p 1 = cellLabels q 1 ∧ cellLabels p 2 = cellLabels q 2) ∨
        (cellLabels (p * swap 2 3) 1 = cellLabels q 1 ∧
          cellLabels (p * swap 2 3) 2 = cellLabels q 2)) x.2 z.2 h11 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact .inl (g.spineTriangle_eq hρ (top x z ht e1 e2)).symm
      · exact .inr (g.spineTriangle_eq hρ (top y z (by rw [hy']; exact ht)
          (by rw [hy']; exact e1) (by rw [hy']; exact e2))).symm
    · rintro (rfl | rfl)
      exacts [⟨x, .refl x, rfl⟩, ⟨y, hxy, rfl⟩]
  · -- a face and one of its edges
    set y := g.flagStep 3 x with hy
    have hxy : g.SameChain (cellLabels ρ 1) x y := SameChain.step (by simp [h1]) x
    refine card_eq_two.2 ⟨g.spineTriangle x ρ, g.spineTriangle y ρ, hne y hxy fun h => ?_, ?_⟩
    · obtain ⟨ht, hl⟩ := (sameChain_iff_of_three (by simp [h2])).1 h
      have h3 : x.2 3 = y.2 3 := (by decide +kernel : ∀ p q : Perm (Fin 4),
        cellLabels p 2 = cellLabels q 2 → p 3 = q 3) _ _ (hl 2 (by simp [h2]))
      refine g.partner_ne (x.1, x.2 3) (Prod.ext (by simpa [hy, flagStep] using ht.symm) ?_)
      simpa [hy, flagStep, g.vertexMap_self (x.1, x.2 3)] using h3.symm
    ext t
    rw [g.mem_trianglesAt_low hρ, mem_insert, mem_singleton]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have key : ∀ {u v}, g.SameChain {1, 2} u v → g.SameChain {1, 2, 3} x u ∨
          g.SameChain {1, 2, 3} y u → g.SameChain {1, 2, 3} x v ∨ g.SameChain {1, 2, 3} y v := by
        intro u v huv
        suffices h : (g.SameChain {1, 2, 3} x u ∨ g.SameChain {1, 2, 3} y u) =
            (g.SameChain {1, 2, 3} x v ∨ g.SameChain {1, 2, 3} y v) from fun hu => h ▸ hu
        refine huv.invariant (fun w => g.SameChain {1, 2, 3} x w ∨ g.SameChain {1, 2, 3} y w)
          fun a ha w => propext ?_
        rcases (by decide : ∀ a : Fin 4, a ∉ ({1, 2} : Finset (Fin 4)) → a = 0 ∨ a = 3) a ha with
          rfl | rfl
        · have hw : g.SameChain {1, 2, 3} w (g.flagStep 0 w) := SameChain.step (by decide) w
          exact or_congr ⟨fun h => h.trans hw.symm, fun h => h.trans hw⟩
            ⟨fun h => h.trans hw.symm, fun h => h.trans hw⟩
        · -- crossing the face carries flags of one chain to flags of one chain
          have cross : ∀ {p q}, g.SameChain {1, 2, 3} p q →
              g.SameChain {1, 2, 3} (g.flagStep 3 p) (g.flagStep 3 q) := by
            intro p q hpq
            induction hpq with
            | rel p q h =>
              obtain ⟨a, ha, rfl⟩ := h
              obtain rfl := (by decide : ∀ a : Fin 4, a ∉ ({1, 2, 3} : Finset (Fin 4)) → a = 0) a ha
              have e : g.flagStep 3 (g.flagStep 0 p) = g.flagStep 0 (g.flagStep 3 p) := by
                have h03 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
                simp [flagStep, mul_assoc, h03]
              rw [e]
              exact SameChain.step (by decide) _
            | refl => exact .refl _
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
          constructor
          · rintro (h | h)
            · exact .inr (hy ▸ (by simpa [g.flagStep_flagStep] using cross h))
            · exact .inl (by simpa [hy, g.flagStep_flagStep] using cross h)
          · rintro (h | h)
            · exact .inr (hy ▸ cross h)
            · exact .inl (by simpa [hy, g.flagStep_flagStep] using cross h)
      rw [h1] at hz
      rcases key hz (.inl (.refl x)) with h | h
      · exact .inl (g.spineTriangle_eq hρ (h2 ▸ h)).symm
      · exact .inr (g.spineTriangle_eq hρ (h2 ▸ h)).symm
    · rintro (rfl | rfl)
      exacts [⟨x, .refl x, rfl⟩, ⟨y, hxy, rfl⟩]

/-- A tetrahedron or face centre and the centre of their pair make an edge in three triangles. -/
theorem card_trianglesAt_singular (x : σ × Perm (Fin 4)) {ρ : Perm (Fin 4)} (hρ : ρ 3 = 0)
    (hJ : cellLabels ρ 1 = {2, 3}) :
    (trianglesAt g.finite_faces_dualSpineComplex
      {g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1}).card = 3 := by
  have h2 : cellLabels ρ 2 = {1, 2, 3} := (by decide +kernel : ∀ ρ : Perm (Fin 4), ρ 3 = 0 →
    cellLabels ρ 2 = {1, 2, 3}) ρ hρ
  have hpair : ∀ p q : Perm (Fin 4), p 3 = q 3 → p 2 = q 2 →
      ∀ k ∈ ({1, 2, 3} : Finset (Fin 4)), cellLabels p k = cellLabels q k := by
    decide +kernel
  let F : {b : Fin 4 // b ≠ x.2 3} → σ × Perm (Fin 4) := fun b =>
    (x.1, x.2 * swap 2 (x.2.symm b.1))
  have hF : ∀ b, (F b).2 3 = x.2 3 ∧ (F b).2 2 = b.1 := fun b => by
    have h3 : (3 : Fin 4) ≠ x.2.symm b.1 := fun e => b.2 (by simpa using congrArg x.2 e.symm)
    simp [F, swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 2 by decide) h3]
  have hsame : ∀ b, g.SameChain (cellLabels ρ 1) x (F b) := fun b =>
    (sameChain_iff_of_three (by simp [hJ])).2 ⟨rfl, hJ ▸ (by decide +kernel :
      ∀ p q : Perm (Fin 4), p 3 = q 3 → ∀ k ∈ ({2, 3} : Finset (Fin 4)),
        cellLabels p k = cellLabels q k) _ _ (hF b).1.symm⟩
  have himg : trianglesAt g.finite_faces_dualSpineComplex
      {g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1} =
        univ.image fun b => g.spineTriangle (F b) ρ := by
    ext t
    rw [g.mem_trianglesAt_low hρ, mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨ht, hl⟩ := (sameChain_iff_of_three (by simp [hJ])).1 hz
      have h3 : x.2 3 = z.2 3 := (by decide +kernel : ∀ p q : Perm (Fin 4),
        cellLabels p 2 = cellLabels q 2 → p 3 = q 3) _ _ (hl 2 (by simp [hJ]))
      let b : {b : Fin 4 // b ≠ x.2 3} := ⟨z.2 2, fun e => absurd
        (z.2.injective (e.trans h3)) (by decide)⟩
      exact ⟨b, mem_univ b, g.spineTriangle_eq hρ ((sameChain_iff_of_three (by simp [h2])).2
        ⟨ht, h2 ▸ hpair _ _ ((hF b).1.trans h3) (hF b).2⟩)⟩
    · rintro ⟨b, -, rfl⟩
      exact ⟨F b, hsame b, rfl⟩
  rw [himg, card_image_of_injective, card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_subtype_eq]
  intro b c h
  have hm := (g.cellChainPoint_mem_spineTriangle_iff (show (2 : Fin 4) ≠ 3 by decide)).1
    (show g.cellChainPoint (F b) ρ 2 ∈ g.spineTriangle (F c) ρ from
      (congrArg (g.cellChainPoint (F b) ρ 2 ∈ ·) h).mp (g.mem_spineTriangle.2 ⟨2, by decide, rfl⟩))
  have hl := ((sameChain_iff_of_three (by simp [h2])).1 hm.2).2
  exact Subtype.ext ((hF b).2.symm.trans (((by decide +kernel : ∀ p q : Perm (Fin 4),
    cellLabels p 1 = cellLabels q 1 → cellLabels p 2 = cellLabels q 2 → p 2 = q 2) _ _
      (hl 1 (by simp [h2])) (hl 2 (by simp [h2]))).trans (hF c).2))

/-- The singular edges join tetrahedra and faces to their pairs. -/
theorem singularEdge_cases {e : Finset ((secondSubdivision g).Vertices → ℝ)}
    (he : e ∈ g.dualSpineComplex.faces) (hc : e.card = 2)
    (h : (trianglesAt g.finite_faces_dualSpineComplex e).card ≠ 2) :
    ∃ x ρ, (ρ = nodeOrder ∨ ρ = faceOrder) ∧
      e = {g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1} := by
  obtain ⟨x, ρ, hρ, hlow | ⟨i, hi, rfl⟩⟩ := g.exists_eq_of_edge he hc
  · subst hlow
    refine ⟨x, ρ, (by decide +kernel : ∀ ρ : Perm (Fin 4), ρ 3 = 0 → cellLabels ρ 1 = {2, 3} →
      ρ = nodeOrder ∨ ρ = faceOrder) ρ hρ ?_, rfl⟩
    by_contra hJ
    exact h (g.card_trianglesAt_low hρ hJ)
  · exact absurd (g.card_trianglesAt_top x hρ hi) h

omit [Fintype (secondSubdivision g).Vertices]
  [DecidableEq ((secondSubdivision g).Vertices → ℝ)] in
/-- The two orders have their second and third points in common. -/
theorem cellChainPoint_faceOrder (x : σ × Perm (Fin 4)) :
    g.cellChainPoint x faceOrder 1 = g.cellChainPoint x nodeOrder 1 ∧
      g.cellChainPoint x faceOrder 2 = g.cellChainPoint x nodeOrder 2 :=
  ⟨g.cellChainPoint_congr x (by decide) (by decide +kernel),
    g.cellChainPoint_congr x (by decide) (by decide +kernel)⟩

omit [Fintype (secondSubdivision g).Vertices]
  [DecidableEq ((secondSubdivision g).Vertices → ℝ)] in
/-- The centres of tetrahedra are known by the tetrahedra. -/
theorem cellChainPoint_node_eq_iff {x y : σ × Perm (Fin 4)} :
    g.cellChainPoint x nodeOrder 0 = g.cellChainPoint y nodeOrder 0 ↔ x.1 = y.1 := by
  rw [g.cellChainPoint_eq_iff (by decide), show cellLabels nodeOrder 0 = {3} by decide +kernel,
    sameChain_iff_of_three (mem_singleton_self 3)]
  exact ⟨fun h => h.2.2.1, fun h => ⟨rfl, rfl, h, fun k hk => (mem_singleton.1 hk) ▸
    (by decide +kernel : ∀ p q : Perm (Fin 4), cellLabels p 3 = cellLabels q 3) _ _⟩⟩

omit [Fintype (secondSubdivision g).Vertices]
  [DecidableEq ((secondSubdivision g).Vertices → ℝ)] in
/-- The pairs of a tetrahedron and a face are known by the tetrahedron and the opposite label. -/
theorem cellChainPoint_germ_eq_iff {x y : σ × Perm (Fin 4)} :
    g.cellChainPoint x nodeOrder 1 = g.cellChainPoint y nodeOrder 1 ↔
      x.1 = y.1 ∧ x.2 3 = y.2 3 := by
  rw [g.cellChainPoint_eq_iff (by decide), show cellLabels nodeOrder 1 = {2, 3} by decide +kernel,
    sameChain_iff_of_three (by decide)]
  have key : ∀ p q : Perm (Fin 4), p 3 = q 3 ↔
      ∀ k ∈ ({2, 3} : Finset (Fin 4)), cellLabels p k = cellLabels q k := by
    decide +kernel
  exact ⟨fun h => ⟨h.2.2.1, (key _ _).2 h.2.2.2⟩, fun h => ⟨rfl, rfl, h.1, (key _ _).1 h.2⟩⟩

omit [Fintype (secondSubdivision g).Vertices]
  [DecidableEq ((secondSubdivision g).Vertices → ℝ)] in
/-- Crossing a face changes the pair of the tetrahedron and the face. -/
theorem cellChainPoint_germ_flagStep_ne (x : σ × Perm (Fin 4)) :
    g.cellChainPoint x nodeOrder 1 ≠ g.cellChainPoint (g.flagStep 3 x) nodeOrder 1 := fun h => by
  obtain ⟨ht, h3⟩ := (g.cellChainPoint_germ_eq_iff).1 h
  refine g.partner_ne (x.1, x.2 3) (Prod.ext (by simpa [flagStep] using ht.symm) ?_)
  simpa [flagStep, g.vertexMap_self (x.1, x.2 3)] using h3.symm

omit [Fintype (secondSubdivision g).Vertices]
  [DecidableEq ((secondSubdivision g).Vertices → ℝ)] in
/-- A flag at the centre of a face is on one of its two sides. -/
theorem cellChainPoint_germ_of_face {x y : σ × Perm (Fin 4)}
    (h : g.cellChainPoint x faceOrder 0 = g.cellChainPoint y faceOrder 0) :
    g.cellChainPoint y nodeOrder 1 = g.cellChainPoint x nodeOrder 1 ∨
      g.cellChainPoint y nodeOrder 1 = g.cellChainPoint (g.flagStep 3 x) nodeOrder 1 := by
  have hc := ((g.cellChainPoint_eq_iff (by decide)).1 h).2.2
  rw [show cellLabels faceOrder 0 = {2} by decide +kernel] at hc
  have hs := hc.invariant (fun z => s((z.1, z.2 3), g.partner (z.1, z.2 3))) fun a ha z => by
    rcases (by decide : ∀ a : Fin 4, a ∉ ({2} : Finset (Fin 4)) → a = 0 ∨ a = 1 ∨ a = 3) a ha with
      rfl | rfl | rfl
    · simp [flagStep, swap_apply_of_ne_of_ne]
    · simp [flagStep, swap_apply_of_ne_of_ne]
    · have e : ((g.flagStep 3 z).1, (g.flagStep 3 z).2 3) = g.partner (z.1, z.2 3) := by
        simp [flagStep, g.vertexMap_self (z.1, z.2 3)]
      rw [e, g.partner_partner, Sym2.eq_swap]
  rcases Sym2.eq_iff.1 hs with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact .inl (g.cellChainPoint_germ_eq_iff.2 ⟨(congrArg Prod.fst h1).symm,
      (congrArg Prod.snd h1).symm⟩)
  · exact .inr (g.cellChainPoint_germ_eq_iff.2 ⟨by simp [flagStep, h2],
      by simp [flagStep, g.vertexMap_self (x.1, x.2 3), h2]⟩)

/-- The branch vertices of a link are the other ends of singular edges. -/
theorem mem_branchVertices_dualSpine {q p : (secondSubdivision g).Vertices → ℝ} :
    p ∈ branchVertices (linkEdges g.finite_faces_dualSpineComplex q) ↔
      p ≠ q ∧ ∃ x ρ, (ρ = nodeOrder ∨ ρ = faceOrder) ∧
        ((q = g.cellChainPoint x ρ 0 ∧ p = g.cellChainPoint x ρ 1) ∨
          (q = g.cellChainPoint x ρ 1 ∧ p = g.cellChainPoint x ρ 0)) := by
  rw [branchVertices, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hdeg⟩
    obtain ⟨hpq, hf⟩ := pair_mem_faces_of_mem_link g.finite_faces_dualSpineComplex hp
    rw [card_filter_linkEdges g.finite_faces_dualSpineComplex hpq] at hdeg
    obtain ⟨x, ρ, hρ, he⟩ := g.singularEdge_cases hf (card_pair hpq.symm) hdeg
    refine ⟨hpq, x, ρ, hρ, ?_⟩
    have hq : q ∈ ({g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1} : Finset _) :=
      he ▸ mem_insert_self q {p}
    have hp' : p ∈ ({g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1} : Finset _) :=
      he ▸ mem_insert_of_mem (mem_singleton_self p)
    simp only [mem_insert, mem_singleton] at hq hp'
    rcases hq with rfl | rfl <;> rcases hp' with rfl | rfl
    exacts [absurd rfl hpq, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, absurd rfl hpq]
  · rintro ⟨hpq, x, ρ, hρ, h⟩
    have h3 : (trianglesAt g.finite_faces_dualSpineComplex {q, p}).card = 3 := by
      have := g.card_trianglesAt_singular x (ρ := ρ)
        (by rcases hρ with rfl | rfl <;> decide +kernel)
        (by rcases hρ with rfl | rfl <;> decide +kernel)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [this, by rwa [pair_comm]]
    rw [← card_filter_linkEdges g.finite_faces_dualSpineComplex hpq] at h3
    obtain ⟨ε, hε⟩ := card_pos.1 (by omega :
      0 < ((linkEdges g.finite_faces_dualSpineComplex q).filter (p ∈ ·)).card)
    obtain ⟨hε, hpε⟩ := Finset.mem_filter.1 hε
    exact ⟨mem_biUnion.2 ⟨ε, hε, hpε⟩, by omega⟩

/-- At the centre of a tetrahedron four triple lines end. -/
theorem branchVertices_node (t : σ) :
    branchVertices (linkEdges g.finite_faces_dualSpineComplex
        (g.cellChainPoint (t, 1) nodeOrder 0)) =
      univ.image fun a => g.cellChainPoint (t, swap a 3) nodeOrder 1 := by
  ext p
  rw [mem_branchVertices_dualSpine, mem_image]
  constructor
  · rintro ⟨-, y, ρ, hρ, ⟨hq, rfl⟩ | ⟨hq, -⟩⟩
    · rcases hρ with rfl | rfl
      · have ht : t = y.1 := (g.cellChainPoint_node_eq_iff).1 hq
        exact ⟨y.2 3, mem_univ _, g.cellChainPoint_germ_eq_iff.2 ⟨ht, by simp⟩⟩
      · exact absurd ((g.cellChainPoint_eq_iff (by decide)).1 hq).2.1 (by decide +kernel)
    · exact absurd ((g.cellChainPoint_eq_iff (by decide)).1 hq).1 (by decide)
  · rintro ⟨a, -, rfl⟩
    exact ⟨fun h => absurd ((g.cellChainPoint_eq_iff (by decide)).1 h).1 (by decide),
      (t, swap a 3), nodeOrder, .inl rfl, .inl ⟨g.cellChainPoint_node_eq_iff.2 rfl, rfl⟩⟩

/-- At the centre of a pair two edges of a triple line meet. -/
theorem branchVertices_germ (x : σ × Perm (Fin 4)) :
    branchVertices (linkEdges g.finite_faces_dualSpineComplex (g.cellChainPoint x nodeOrder 1)) =
      {g.cellChainPoint x nodeOrder 0, g.cellChainPoint x faceOrder 0} := by
  ext p
  rw [mem_branchVertices_dualSpine, mem_insert, mem_singleton]
  have hf := (g.cellChainPoint_faceOrder x).1
  constructor
  · rintro ⟨-, y, ρ, hρ, ⟨hq, -⟩ | ⟨hq, rfl⟩⟩
    · exact absurd ((g.cellChainPoint_eq_iff (by decide)).1 hq).1 (by decide)
    · have hc := ((g.cellChainPoint_eq_iff (by decide)).1 hq).2.2
      rcases hρ with rfl | rfl
      · exact .inl (g.cellChainPoint_eq (by decide) (hc.mono (by decide +kernel))).symm
      · exact .inr (g.cellChainPoint_eq (by decide) (hc.mono (by decide +kernel))).symm
  · rintro (rfl | rfl)
    · exact ⟨fun h => absurd ((g.cellChainPoint_eq_iff (by decide)).1 h).1 (by decide), x,
        nodeOrder, .inl rfl, .inr ⟨rfl, rfl⟩⟩
    · exact ⟨fun h => absurd ((g.cellChainPoint_eq_iff (by decide)).1 h).1 (by decide), x,
        faceOrder, .inr rfl, .inr ⟨hf.symm, rfl⟩⟩

/-- At the centre of a face two edges of a triple line meet. -/
theorem branchVertices_face (x : σ × Perm (Fin 4)) :
    branchVertices (linkEdges g.finite_faces_dualSpineComplex (g.cellChainPoint x faceOrder 0)) =
      {g.cellChainPoint x nodeOrder 1, g.cellChainPoint (g.flagStep 3 x) nodeOrder 1} := by
  ext p
  rw [mem_branchVertices_dualSpine, mem_insert, mem_singleton]
  constructor
  · rintro ⟨-, y, ρ, hρ, ⟨hq, rfl⟩ | ⟨hq, -⟩⟩
    · rcases hρ with rfl | rfl
      · exact absurd ((g.cellChainPoint_eq_iff (by decide)).1 hq).2.1 (by decide +kernel)
      · rw [(g.cellChainPoint_faceOrder y).1]
        exact g.cellChainPoint_germ_of_face hq
    · exact absurd ((g.cellChainPoint_eq_iff (by decide)).1 hq).1 (by decide)
  · have hne : ∀ y : σ × Perm (Fin 4),
        g.cellChainPoint y nodeOrder 1 ≠ g.cellChainPoint x faceOrder 0 := fun y h =>
      absurd ((g.cellChainPoint_eq_iff (by decide)).1 h).1 (by decide)
    rintro (rfl | rfl)
    · exact ⟨hne x, x, faceOrder, .inr rfl, .inl ⟨rfl, (g.cellChainPoint_faceOrder x).1.symm⟩⟩
    · exact ⟨hne _, g.flagStep 3 x, faceOrder, .inr rfl, .inl
        ⟨g.cellChainPoint_eq (by decide) (SameChain.step (by decide +kernel) x),
          (g.cellChainPoint_faceOrder _).1.symm⟩⟩

/-- The nodes of the dual spine are the centres of the tetrahedra. -/
theorem bijOn_nodes : Set.BijOn (fun t : σ => g.cellChainPoint (t, 1) nodeOrder 0) Set.univ
    (nodes g.finite_faces_dualSpineComplex) := by
  refine ⟨fun t _ => ⟨g.mem_faces_dualSpineComplex.2 ⟨singleton_nonempty _, (t, 1), nodeOrder,
    by decide +kernel, singleton_subset_iff.2 (mem_insert_self _ _)⟩, ?_⟩,
    fun a _ b _ h => g.cellChainPoint_node_eq_iff.1 h, ?_⟩
  · rw [g.branchVertices_node, card_image_of_injective _ fun a b h => by
      simpa using (g.cellChainPoint_germ_eq_iff.1 h).2, card_univ, Fintype.card_fin]
  · rintro q ⟨-, h4⟩
    obtain ⟨p, hp⟩ := card_pos.1 (by omega :
      0 < (branchVertices (linkEdges g.finite_faces_dualSpineComplex q)).card)
    obtain ⟨-, x, ρ, hρ, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := g.mem_branchVertices_dualSpine.1 hp
    · rcases hρ with rfl | rfl
      · exact ⟨x.1, trivial, g.cellChainPoint_node_eq_iff.2 rfl⟩
      · rw [g.branchVertices_face, card_pair (g.cellChainPoint_germ_flagStep_ne x)] at h4
        omega
    · have e : g.cellChainPoint x ρ 1 = g.cellChainPoint x nodeOrder 1 := by
        rcases hρ with rfl | rfl
        exacts [rfl, (g.cellChainPoint_faceOrder x).1]
      rw [e, g.branchVertices_germ] at h4
      have := card_le_two (a := g.cellChainPoint x nodeOrder 0)
        (b := g.cellChainPoint x faceOrder 0)
      omega

/-- The singular set of the dual spine is full. -/
theorem isFullSingular_dualSpineComplex :
    IsFullSingular g.finite_faces_dualSpineComplex := by
  intro s hs hsing
  obtain ⟨hne, x, ρ, hρ, hsub⟩ := g.mem_faces_dualSpineComplex.1 hs
  have hlabel : ∀ p ∈ s, ∃ i, i ≠ 2 ∧ i ≠ 3 ∧ p = g.cellChainPoint x ρ i ∧
      (i = 1 → cellLabels ρ 1 = {2, 3}) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := g.mem_spineTriangle.1 (hsub hp)
    obtain ⟨e, ⟨he, hec, he3⟩, hpe⟩ := Set.mem_iUnion₂.1 (hsing _ hp)
    have hv : {g.cellChainPoint x ρ i} ∈ g.dualSpineComplex.faces :=
      g.dualSpineComplex.down_closed hs (singleton_subset_iff.2 hp) (singleton_nonempty _)
    have hmem := (SimplicialComplex.vertex_mem_convexHull_iff hv he).1 hpe
    obtain ⟨y, τ, hτ, rfl⟩ := g.singularEdge_cases he hec (by omega)
    have h0 : cellLabels τ 1 = {2, 3} := by rcases hτ with rfl | rfl <;> decide +kernel
    simp only [mem_insert, mem_singleton, g.cellChainPoint_eq_iff hi] at hmem
    rcases hmem with ⟨rfl, -, -⟩ | ⟨rfl, hl, -⟩
    · exact ⟨0, by decide, hi, rfl, fun h => absurd h (by decide)⟩
    · exact ⟨1, by decide, hi, rfl, fun _ => hl.trans h0⟩
  have hpair : s ⊆ {g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1} := fun p hp => by
    obtain ⟨i, hi2, hi3, rfl, -⟩ := hlabel p hp
    rcases (by decide : ∀ i : Fin 4, i ≠ 2 → i ≠ 3 → i = 0 ∨ i = 1) i hi2 hi3 with rfl | rfl <;>
      simp
  by_cases h1 : g.cellChainPoint x ρ 1 ∈ s
  · obtain ⟨i, hi2, hi3, he, hJ⟩ := hlabel _ h1
    obtain rfl : i = 1 := (((g.cellChainPoint_eq_iff (by decide)).1 he).1).symm
    refine fun y hy => Set.mem_iUnion₂.2 ⟨_, ⟨g.mem_faces_dualSpineComplex.2
      ⟨insert_nonempty _ _, x, ρ, hρ, fun p hp => by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [spineTriangle]⟩, ?_, ?_⟩,
      convexHull_mono (coe_subset.2 hpair) hy⟩
    · exact card_pair fun h => absurd ((g.cellChainPoint_eq_iff (by decide)).1 h).1 (by decide)
    · exact g.card_trianglesAt_singular x hρ (hJ rfl)
  · have h0 : s = {g.cellChainPoint x ρ 0} := by
      refine hne.subset_singleton_iff.1 fun p hp => ?_
      have := hpair hp
      simp only [mem_insert, mem_singleton] at this ⊢
      exact this.resolve_right fun e => h1 (e ▸ hp)
    subst h0
    rw [coe_singleton, convexHull_singleton, Set.singleton_subset_iff]
    exact hsing _ (mem_singleton_self _)

/-- The link edge of a triangle at one of its points. -/
theorem erase_mem_linkEdges_spineTriangle {x : σ × Perm (Fin 4)} {ρ : Perm (Fin 4)} (hρ : ρ 3 = 0)
    {p : (secondSubdivision g).Vertices → ℝ} (hp : p ∈ g.spineTriangle x ρ) :
    (g.spineTriangle x ρ).erase p ∈ linkEdges g.finite_faces_dualSpineComplex p :=
  (mem_linkEdges _).2 ⟨notMem_erase _ _, by rw [card_erase_of_mem hp, g.card_spineTriangle],
    (by rw [insert_erase hp]
        exact g.mem_faces_dualSpineComplex.2 ⟨⟨p, hp⟩, x, ρ, hρ, subset_rfl⟩)⟩

/-- Two link edges at an edge in two triangles are all the link edges there and follow each
other on their arc. -/
theorem arcAdj_of_two {q p : (secondSubdivision g).Vertices → ℝ} (hpq : p ≠ q)
    (h2 : (trianglesAt g.finite_faces_dualSpineComplex {q, p}).card = 2)
    {e f : Finset ((secondSubdivision g).Vertices → ℝ)}
    (he : e ∈ linkEdges g.finite_faces_dualSpineComplex q)
    (hf : f ∈ linkEdges g.finite_faces_dualSpineComplex q) (hpe : p ∈ e) (hpf : p ∈ f)
    (hef : e ≠ f) :
    ArcAdj (linkEdges g.finite_faces_dualSpineComplex q) e f ∧
      (linkEdges g.finite_faces_dualSpineComplex q).filter (p ∈ ·) = {e, f} := by
  rw [← card_filter_linkEdges g.finite_faces_dualSpineComplex hpq] at h2
  refine ⟨⟨he, hf, p, hpe, hpf, h2⟩, (eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm⟩
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [mem_filter.2 ⟨he, hpe⟩, mem_filter.2 ⟨hf, hpf⟩]
  · rw [card_pair hef, h2]

/-- The arc of a wing at a tetrahedron goes through the edge of the tetrahedron to the face
across it. -/
theorem arcEnds_node (x : σ × Perm (Fin 4)) :
    arcEnds (linkEdges g.finite_faces_dualSpineComplex (g.cellChainPoint x nodeOrder 0))
        ((g.spineTriangle x nodeOrder).erase (g.cellChainPoint x nodeOrder 0)) =
      {g.cellChainPoint x nodeOrder 1, g.cellChainPoint (g.flagStep 2 x) nodeOrder 1} := by
  set ρm : Perm (Fin 4) := nodeOrder * swap 1 2 with hρm
  set x' := g.flagStep 2 x with hx'
  set q := g.cellChainPoint x nodeOrder 0 with hq
  set Γ := linkEdges g.finite_faces_dualSpineComplex q
  have hρn : nodeOrder 3 = 0 := by decide +kernel
  have hρm3 : ρm 3 = 0 := by decide +kernel
  have hm : ∀ y, g.cellChainPoint y ρm 0 = g.cellChainPoint y nodeOrder 0 ∧
      g.cellChainPoint y ρm 2 = g.cellChainPoint y nodeOrder 2 := fun y =>
    ⟨g.cellChainPoint_congr y (by decide) (by decide +kernel),
      g.cellChainPoint_congr y (by decide) (by decide +kernel)⟩
  have hnode : g.cellChainPoint x' nodeOrder 0 = q :=
    g.cellChainPoint_node_eq_iff.2 (by simp [hx', flagStep])
  have hmid : g.cellChainPoint x' ρm 1 = g.cellChainPoint x ρm 1 :=
    (g.cellChainPoint_eq (by decide) (SameChain.step (by decide +kernel) x)).symm
  have hwing : g.cellChainPoint x nodeOrder 2 ≠ g.cellChainPoint x' nodeOrder 2 := fun h => by
    have hc := ((g.cellChainPoint_eq_iff (by decide)).1 h).2.2
    rw [show cellLabels nodeOrder 2 = {1, 2, 3} by decide +kernel] at hc
    have := ((sameChain_iff_of_three (by simp)).1 hc).2 2 (by simp)
    simp only [hx', flagStep, show (2 : Fin 4) ≠ 3 by decide, if_false] at this
    exact (by decide +kernel : ∀ p : Perm (Fin 4),
      cellLabels p 2 ≠ cellLabels (p * swap 2 (2 + 1)) 2) x.2 this
  have hpos : ∀ {y z : σ × Perm (Fin 4)} {ρ τ : Perm (Fin 4)} {i j : Fin 4}, i ≠ 3 → i ≠ j →
      g.cellChainPoint y ρ i ≠ g.cellChainPoint z τ j := fun hi hij h =>
    hij ((g.cellChainPoint_eq_iff hi).1 h).1
  have hgm : ∀ y z : σ × Perm (Fin 4),
      g.cellChainPoint y nodeOrder 1 ≠ g.cellChainPoint z ρm 1 := fun y z h =>
    absurd ((g.cellChainPoint_eq_iff (by decide)).1 h).2.1 (by decide +kernel)
  -- the four edges of the arc
  set E₁ := fun y : σ × Perm (Fin 4) =>
    ({g.cellChainPoint y nodeOrder 1, g.cellChainPoint y nodeOrder 2} :
      Finset ((secondSubdivision g).Vertices → ℝ)) with hE₁
  set E₂ := fun y : σ × Perm (Fin 4) =>
    ({g.cellChainPoint y ρm 1, g.cellChainPoint y nodeOrder 2} :
      Finset ((secondSubdivision g).Vertices → ℝ)) with hE₂
  have hΓ : ∀ y, g.cellChainPoint y nodeOrder 0 = q → E₁ y ∈ Γ ∧ E₂ y ∈ Γ := fun y hy => by
    constructor
    · have := g.erase_mem_linkEdges_spineTriangle (x := y) hρn
        (mem_insert_self _ _ : g.cellChainPoint y nodeOrder 0 ∈ g.spineTriangle y nodeOrder)
      rwa [g.erase_spineTriangle_zero, hy] at this
    · have := g.erase_mem_linkEdges_spineTriangle (x := y) hρm3
        (mem_insert_self _ _ : g.cellChainPoint y ρm 0 ∈ g.spineTriangle y ρm)
      rwa [g.erase_spineTriangle_zero, (hm y).1, hy, (hm y).2] at this
  obtain ⟨h₁, h₂⟩ := hΓ x rfl
  obtain ⟨h₁', h₂'⟩ := hΓ x' hnode
  -- the edges follow each other
  have hw : ∀ y, g.cellChainPoint y nodeOrder 0 = q →
      ArcAdj Γ (E₁ y) (E₂ y) ∧ Γ.filter (g.cellChainPoint y nodeOrder 2 ∈ ·) = {E₁ y, E₂ y} := by
    intro y hy
    have h2 := g.card_trianglesAt_top y hρn (i := 0) (.inl rfl)
    rw [hy] at h2
    refine g.arcAdj_of_two (hy ▸ hpos (by decide) (by decide)) h2 (hΓ y hy).1 (hΓ y hy).2
      (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      fun h => ?_
    have : g.cellChainPoint y nodeOrder 1 ∈ E₂ y := h ▸ mem_insert_self _ _
    simp only [hE₂, mem_insert, mem_singleton] at this
    exact this.elim (hgm y y) (hpos (by decide) (by decide))
  have hmq : ArcAdj Γ (E₂ x) (E₂ x') ∧
      Γ.filter (g.cellChainPoint x ρm 1 ∈ ·) = {E₂ x, E₂ x'} := by
    have h2 := g.card_trianglesAt_low (x := x) hρm3 (by decide +kernel)
    rw [(hm x).1] at h2
    refine g.arcAdj_of_two (hq ▸ hpos (by decide) (by decide)) h2 h₂ h₂'
      (mem_insert_self _ _) (hmid ▸ mem_insert_self _ _) fun h => ?_
    have : g.cellChainPoint x nodeOrder 2 ∈ E₂ x' := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [hE₂, mem_insert, mem_singleton] at this
    exact this.elim (hpos (by decide) (by decide)) hwing
  set A : Finset (Finset ((secondSubdivision g).Vertices → ℝ)) :=
    {E₁ x, E₂ x, E₂ x', E₁ x'} with hA
  have hdeg : ∀ f ∈ A, ∀ p ∈ f,
      ((∃ y, (y = x ∨ y = x') ∧ p = g.cellChainPoint y nodeOrder 1) ∨
        (Γ.filter (p ∈ ·)).card = 2 ∧ Γ.filter (p ∈ ·) ⊆ A) := by
    intro f hf p hp
    have hmem : p = g.cellChainPoint x nodeOrder 1 ∨ p = g.cellChainPoint x' nodeOrder 1 ∨
        p = g.cellChainPoint x nodeOrder 2 ∨ p = g.cellChainPoint x' nodeOrder 2 ∨
        p = g.cellChainPoint x ρm 1 := by
      simp only [hA, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;>
        simp only [hE₁, hE₂, mem_insert, mem_singleton, hmid] at hp <;> tauto
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨x, .inl rfl, rfl⟩
    · exact .inl ⟨x', .inr rfl, rfl⟩
    all_goals refine .inr ⟨?_, ?_⟩
    · obtain ⟨-, -, r, hr₁, hr₂, -⟩ := (hw x rfl).1
      rw [(hw x rfl).2, card_pair fun h => ?_]
      have : g.cellChainPoint x nodeOrder 1 ∈ E₂ x := h ▸ mem_insert_self _ _
      simp only [hE₂, mem_insert, mem_singleton] at this
      exact this.elim (hgm x x) (hpos (by decide) (by decide))
    · rw [(hw x rfl).2]
      simp [hA, insert_subset_iff]
    · rw [(hw x' hnode).2, card_pair fun h => ?_]
      have : g.cellChainPoint x' nodeOrder 1 ∈ E₂ x' := h ▸ mem_insert_self _ _
      simp only [hE₂, mem_insert, mem_singleton] at this
      exact this.elim (hgm x' x') (hpos (by decide) (by decide))
    · rw [(hw x' hnode).2]
      simp [hA, insert_subset_iff]
    · rw [hmq.2, card_pair fun h => ?_]
      have : g.cellChainPoint x nodeOrder 2 ∈ E₂ x' := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [hE₂, mem_insert, mem_singleton] at this
      exact this.elim (hpos (by decide) (by decide)) hwing
    · rw [hmq.2]
      simp [hA, insert_subset_iff]
  have hbranch : ∀ y, g.cellChainPoint y nodeOrder 0 = q →
      g.cellChainPoint y nodeOrder 1 ∈ branchVertices Γ := fun y hy =>
    g.mem_branchVertices_dualSpine.2 ⟨hy ▸ hpos (by decide) (by decide), y, nodeOrder, .inl rfl,
      .inl ⟨hy.symm, rfl⟩⟩
  have hnb : ∀ p, (Γ.filter (p ∈ ·)).card = 2 → p ∉ branchVertices Γ := fun p h hb =>
    (mem_filter.1 hb).2 h
  rw [g.erase_spineTriangle_zero]
  change arcEnds Γ (E₁ x) = _
  ext p
  constructor
  · rintro ⟨hp, f, hf, hpf⟩
    have hfA : f ∈ A := by
      clear hpf
      induction hf with
      | refl => simp [hA]
      | @tail a b _ hab ih =>
        obtain ⟨-, hb, r, hra, hrb, hr2⟩ := hab
        rcases hdeg a ih r hra with ⟨y, hy, rfl⟩ | ⟨-, hsub⟩
        · refine absurd hr2 (mem_filter.1 (hbranch y ?_)).2
          rcases hy with rfl | rfl
          exacts [rfl, hnode]
        · exact hsub (mem_filter.2 ⟨hb, hrb⟩)
    rcases hdeg f hfA p hpf with ⟨y, hy, rfl⟩ | ⟨h2, -⟩
    · rcases hy with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · exact absurd hp (hnb p h2)
  · rintro (rfl | rfl)
    · exact ⟨hbranch x rfl, E₁ x, .refl, mem_insert_self _ _⟩
    · refine ⟨hbranch x' hnode, E₁ x', ?_, mem_insert_self _ _⟩
      exact (((Relation.ReflTransGen.single (hw x rfl).1).tail hmq.1).trans
        (ArcLinked.symm (Relation.ReflTransGen.single (hw x' hnode).1)))

/-- The wing of a flag at its tetrahedron lies between the faces opposite its last two labels. -/
theorem isWingAt_node (x : σ × Perm (Fin 4)) :
    IsWingAt g.finite_faces_dualSpineComplex (fun t : σ => g.cellChainPoint (t, 1) nodeOrder 0)
      (fun t a => g.cellChainPoint (t, swap a 3) nodeOrder 1) x.1 (x.2 3) (x.2 2)
      (g.spineTriangle x nodeOrder) := by
  have h0 : g.cellChainPoint (x.1, 1) nodeOrder 0 = g.cellChainPoint x nodeOrder 0 :=
    g.cellChainPoint_node_eq_iff.2 rfl
  have h1 : ∀ y : σ × Perm (Fin 4), y.1 = x.1 →
      g.cellChainPoint (x.1, swap (y.2 3) 3) nodeOrder 1 = g.cellChainPoint y nodeOrder 1 :=
    fun y hy => g.cellChainPoint_germ_eq_iff.2 ⟨hy.symm, by simp⟩
  have h2 := h1 (g.flagStep 2 x) (by simp [flagStep])
  simp only [flagStep, show (2 : Fin 4) ≠ 3 by decide, if_false] at h2
  refine ⟨?_, ?_⟩
  · simp only [h0, h1 x rfl]
    exact (g.mem_trianglesAt_low (by decide +kernel)).2 ⟨x, .refl x, rfl⟩
  · simp only [h0, h1 x rfl, g.arcEnds_node x]
    simp only [flagStep, show (2 : Fin 4) ≠ 3 by decide, if_false]
    rw [← h2]
    simp

/-- Wings at a pair and the neighbouring centre follow each other. -/
theorem wingStep_germ (x : σ × Perm (Fin 4)) :
    WingStep g.finite_faces_dualSpineComplex
      ({g.cellChainPoint x nodeOrder 0, g.cellChainPoint x nodeOrder 1},
        g.spineTriangle x nodeOrder)
      ({g.cellChainPoint x faceOrder 0, g.cellChainPoint x nodeOrder 1},
        g.spineTriangle x faceOrder) := by
  obtain ⟨hf1, hf2⟩ := g.cellChainPoint_faceOrder x
  have hρn : nodeOrder 3 = 0 := by decide +kernel
  have hρf : faceOrder 3 = 0 := by decide +kernel
  have hpos : ∀ {ρ τ : Perm (Fin 4)} {i j : Fin 4}, i ≠ 3 → i ≠ j →
      g.cellChainPoint x ρ i ≠ g.cellChainPoint x τ j := fun hi hij h =>
    hij ((g.cellChainPoint_eq_iff hi).1 h).1
  have hwing : ∀ ρ, ρ 3 = 0 → cellLabels ρ 1 = {2, 3} →
      IsWing g.finite_faces_dualSpineComplex
        ({g.cellChainPoint x ρ 0, g.cellChainPoint x ρ 1}, g.spineTriangle x ρ) := fun ρ hρ hJ =>
    ⟨g.mem_faces_dualSpineComplex.2 ⟨insert_nonempty _ _, x, ρ, hρ, fun p hp => by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [spineTriangle]⟩,
      card_pair (hpos (by decide) (by decide)), g.card_trianglesAt_singular x hρ hJ,
      (g.mem_trianglesAt_low hρ).2 ⟨x, .refl x, rfl⟩⟩
  have hn0 : g.cellChainPoint x nodeOrder 0 ≠ g.cellChainPoint x faceOrder 0 := fun h =>
    absurd ((g.cellChainPoint_eq_iff (by decide)).1 h).2.1 (by decide +kernel)
  refine ⟨hwing _ hρn (by decide +kernel), ?_, fun h => ?_, g.cellChainPoint x nodeOrder 1,
    by simp, by simp, ?_, .single ?_⟩
  · simpa only [hf1] using hwing _ hρf (by decide +kernel)
  · have : g.cellChainPoint x nodeOrder 0 ∈
        ({g.cellChainPoint x faceOrder 0, g.cellChainPoint x nodeOrder 1} : Finset _) :=
      by dsimp only at h; exact h ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at this
    exact this.elim hn0 (hpos (by decide) (by decide))
  · rw [g.branchVertices_germ, card_pair hn0]
  · have he := g.erase_mem_linkEdges_spineTriangle (x := x) hρn
      (p := g.cellChainPoint x nodeOrder 1) (g.mem_spineTriangle.2 ⟨1, by decide, rfl⟩)
    have hf := g.erase_mem_linkEdges_spineTriangle (x := x) hρf
      (p := g.cellChainPoint x faceOrder 1) (g.mem_spineTriangle.2 ⟨1, by decide, rfl⟩)
    have e₁ : (g.spineTriangle x faceOrder).erase (g.cellChainPoint x nodeOrder 1) =
        {g.cellChainPoint x faceOrder 0, g.cellChainPoint x nodeOrder 2} := by
      rw [← hf1, g.erase_spineTriangle_one, hf2]
    have e₂ := g.erase_spineTriangle_one x nodeOrder
    rw [e₂] at he
    rw [hf1, e₁] at hf
    show ArcAdj _ ((g.spineTriangle x nodeOrder).erase _) ((g.spineTriangle x faceOrder).erase _)
    rw [e₁, e₂]
    refine (g.arcAdj_of_two (hpos (by decide) (by decide))
      (g.card_trianglesAt_top x hρn (.inr rfl)) he hf (by simp) (by simp) fun h => ?_).1
    have : g.cellChainPoint x nodeOrder 0 ∈
        ({g.cellChainPoint x faceOrder 0, g.cellChainPoint x nodeOrder 2} : Finset _) :=
      h ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at this
    exact this.elim hn0 (hpos (by decide) (by decide))

/-- Wings on the two sides of a face follow each other. -/
theorem wingStep_face (x : σ × Perm (Fin 4)) :
    WingStep g.finite_faces_dualSpineComplex
      ({g.cellChainPoint x faceOrder 0, g.cellChainPoint x nodeOrder 1},
        g.spineTriangle x faceOrder)
      ({g.cellChainPoint (g.flagStep 3 x) faceOrder 0,
          g.cellChainPoint (g.flagStep 3 x) nodeOrder 1},
        g.spineTriangle (g.flagStep 3 x) faceOrder) := by
  set y := g.flagStep 3 x with hy
  set ρr : Perm (Fin 4) := faceOrder * swap 1 2 with hρr
  have hρf : faceOrder 3 = 0 := by decide +kernel
  have hρr3 : ρr 3 = 0 := by decide +kernel
  have h0 : g.cellChainPoint y faceOrder 0 = g.cellChainPoint x faceOrder 0 :=
    (g.cellChainPoint_eq (by decide) (SameChain.step (by decide +kernel) x)).symm
  have hr0 : ∀ z, g.cellChainPoint z ρr 0 = g.cellChainPoint z faceOrder 0 ∧
      g.cellChainPoint z ρr 2 = g.cellChainPoint z faceOrder 2 := fun z =>
    ⟨g.cellChainPoint_congr z (by decide) (by decide +kernel),
      g.cellChainPoint_congr z (by decide) (by decide +kernel)⟩
  have hr1 : g.cellChainPoint y ρr 1 = g.cellChainPoint x ρr 1 :=
    (g.cellChainPoint_eq (by decide) (SameChain.step (by decide +kernel) x)).symm
  have hgerm := g.cellChainPoint_germ_flagStep_ne x
  have hpos : ∀ {u v : σ × Perm (Fin 4)} {ρ τ : Perm (Fin 4)} {i j : Fin 4}, i ≠ 3 → i ≠ j →
      g.cellChainPoint u ρ i ≠ g.cellChainPoint v τ j := fun hi hij h =>
    hij ((g.cellChainPoint_eq_iff hi).1 h).1
  have hgr : ∀ z, g.cellChainPoint z faceOrder 1 ≠ g.cellChainPoint z ρr 1 := fun z h =>
    absurd ((g.cellChainPoint_eq_iff (by decide)).1 h).2.1 (by decide +kernel)
  have hwing : ∀ z, IsWing g.finite_faces_dualSpineComplex
      ({g.cellChainPoint z faceOrder 0, g.cellChainPoint z nodeOrder 1},
        g.spineTriangle z faceOrder) := fun z => by
    rw [← (g.cellChainPoint_faceOrder z).1]
    exact ⟨g.mem_faces_dualSpineComplex.2 ⟨insert_nonempty _ _, z, faceOrder, hρf, fun p hp => by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [spineTriangle]⟩,
      card_pair (hpos (by decide) (by decide)),
      g.card_trianglesAt_singular z hρf (by decide +kernel),
      (g.mem_trianglesAt_low hρf).2 ⟨z, .refl z, rfl⟩⟩
  refine ⟨hwing x, hwing y, fun h => ?_, g.cellChainPoint x faceOrder 0, by simp, by simp [h0],
    ?_, ?_⟩
  · have : g.cellChainPoint x nodeOrder 1 ∈
        ({g.cellChainPoint y faceOrder 0, g.cellChainPoint y nodeOrder 1} : Finset _) :=
      by dsimp only at h; exact h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at this
    exact this.elim (hpos (by decide) (by decide)) hgerm
  · rw [g.branchVertices_face, card_pair hgerm]
  · have hlink : ∀ z, g.cellChainPoint z faceOrder 0 = g.cellChainPoint x faceOrder 0 →
        ArcAdj (linkEdges g.finite_faces_dualSpineComplex (g.cellChainPoint x faceOrder 0))
          {g.cellChainPoint z faceOrder 1, g.cellChainPoint z faceOrder 2}
          {g.cellChainPoint z ρr 1, g.cellChainPoint z faceOrder 2} := fun z hz => by
      have he := g.erase_mem_linkEdges_spineTriangle (x := z) hρf
        (mem_insert_self _ _ : g.cellChainPoint z faceOrder 0 ∈ g.spineTriangle z faceOrder)
      have hf := g.erase_mem_linkEdges_spineTriangle (x := z) hρr3
        (mem_insert_self _ _ : g.cellChainPoint z ρr 0 ∈ g.spineTriangle z ρr)
      have h2 := g.card_trianglesAt_top z hρf (i := 0) (.inl rfl)
      rw [g.erase_spineTriangle_zero, hz] at he
      rw [g.erase_spineTriangle_zero, (hr0 z).1, hz, (hr0 z).2] at hf
      rw [hz] at h2
      refine (g.arcAdj_of_two (hpos (by decide) (by decide)) h2 he hf (by simp) (by simp)
        fun h => ?_).1
      have : g.cellChainPoint z faceOrder 1 ∈
          ({g.cellChainPoint z ρr 1, g.cellChainPoint z faceOrder 2} : Finset _) :=
        h ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at this
      exact this.elim (hgr z) (hpos (by decide) (by decide))
    have hmid : ArcAdj (linkEdges g.finite_faces_dualSpineComplex (g.cellChainPoint x faceOrder 0))
        {g.cellChainPoint x ρr 1, g.cellChainPoint x faceOrder 2}
        {g.cellChainPoint y ρr 1, g.cellChainPoint y faceOrder 2} := by
      have hex : ∀ z, g.cellChainPoint z faceOrder 0 = g.cellChainPoint x faceOrder 0 →
          {g.cellChainPoint z ρr 1, g.cellChainPoint z faceOrder 2} ∈
            linkEdges g.finite_faces_dualSpineComplex (g.cellChainPoint x faceOrder 0) :=
        fun z hz => (hlink z hz).2.1
      have h2 := g.card_trianglesAt_low (x := x) hρr3 (by decide +kernel)
      rw [(hr0 x).1] at h2
      refine (g.arcAdj_of_two (hpos (by decide) (by decide)) h2 (hex x rfl) (hex y h0)
        (mem_insert_self _ _) (hr1 ▸ mem_insert_self _ _) fun h => ?_).1
      have : g.cellChainPoint x faceOrder 2 ∈
          ({g.cellChainPoint y ρr 1, g.cellChainPoint y faceOrder 2} : Finset _) :=
        h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at this
      rcases this with e | e
      · exact hpos (by decide) (by decide) e
      · have hc := ((g.cellChainPoint_eq_iff (by decide)).1 e).2.2
        exact hgerm (g.cellChainPoint_eq (by decide) (hc.mono (by decide +kernel)))
    show ArcLinked _ ((g.spineTriangle x faceOrder).erase _) ((g.spineTriangle y faceOrder).erase _)
    nth_rw 3 [← h0]
    rw [g.erase_spineTriangle_zero, g.erase_spineTriangle_zero]
    exact ((Relation.ReflTransGen.single (hlink x rfl)).tail hmid).trans
      (ArcLinked.symm (Relation.ReflTransGen.single (hlink y h0)))

/-- **A gluing is read from its dual spine.** -/
theorem exists_isReading_dualSpineComplex :
    ∃ η germ, IsReading g.finite_faces_dualSpineComplex g η germ := by
  refine ⟨fun t => g.cellChainPoint (t, 1) nodeOrder 0,
    fun t a => g.cellChainPoint (t, swap a 3) nodeOrder 1, g.bijOn_nodes, fun t => ?_, ?_⟩
  · rw [g.branchVertices_node, coe_image, coe_univ]
    exact Set.InjOn.bijOn_image fun a _ b _ h => by
      simpa using (g.cellChainPoint_germ_eq_iff.1 h).2
  intro t a b hab τ hτ
  obtain ⟨hτ, harc⟩ := hτ
  have h0 : g.cellChainPoint (t, 1) nodeOrder 0 = g.cellChainPoint (t, swap a 3) nodeOrder 0 :=
    g.cellChainPoint_node_eq_iff.2 rfl
  simp only [h0, g.mem_trianglesAt_low (by decide +kernel : nodeOrder 3 = 0)] at hτ
  obtain ⟨x, hx, rfl⟩ := hτ
  have hg1 := g.cellChainPoint_eq (by decide) hx
  obtain ⟨ht, ha⟩ := g.cellChainPoint_germ_eq_iff.1 hg1
  simp only [swap_apply_right] at ha
  obtain rfl : t = x.1 := ht
  subst ha
  have hwx := g.isWingAt_node x
  have hb : b = x.2 2 := by
    have hends := hwx.2
    rw [harc] at hends
    have : g.cellChainPoint (x.1, swap b 3) nodeOrder 1 ∈
        ({g.cellChainPoint (x.1, swap (x.2 3) 3) nodeOrder 1,
          g.cellChainPoint (x.1, swap (x.2 2) 3) nodeOrder 1} : Set _) := hends ▸ .inr rfl
    rcases this with h | h
    · exact absurd (by simpa using (g.cellChainPoint_germ_eq_iff.1 h).2) hab.symm
    · simpa using (g.cellChainPoint_germ_eq_iff.1 h).2
  subst hb
  set y := g.flagStep 3 x with hy
  have hy' : y = ((g.partner (x.1, x.2 3)).1, g.vertexMap (x.1, x.2 3) * x.2) := by
    simp [hy, flagStep]
  refine ⟨g.spineTriangle y nodeOrder, ?_, ?_⟩
  · have := g.isWingAt_node y
    rw [hy'] at this ⊢
    simpa [g.vertexMap_self (x.1, x.2 3)] using this
  · have e : ∀ z : σ × Perm (Fin 4),
        g.cellChainPoint (z.1, swap (z.2 3) 3) nodeOrder 1 = g.cellChainPoint z nodeOrder 1 :=
      fun z => g.cellChainPoint_germ_eq_iff.2 ⟨rfl, by simp⟩
    have e0 : ∀ z : σ × Perm (Fin 4),
        g.cellChainPoint (z.1, 1) nodeOrder 0 = g.cellChainPoint z nodeOrder 0 :=
      fun z => g.cellChainPoint_node_eq_iff.2 rfl
    have ey := e y
    have ey0 := e0 y
    rw [hy'] at ey ey0
    simp only [Perm.coe_mul, Function.comp_apply, g.vertexMap_self (x.1, x.2 3)] at ey
    simp only [e, e0, ey, ey0, ← hy']
    exact ((Relation.ReflTransGen.single (g.wingStep_germ x)).tail (g.wingStep_face x)).trans
      (Relation.ReflTransGen.single (g.wingStep_germ y).symm)

end TetrahedralGluing

end
