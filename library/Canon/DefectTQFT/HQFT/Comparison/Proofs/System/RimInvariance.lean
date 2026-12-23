/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.RelTop.Invariance
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimPoints
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimReps
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeEnds

/-!
# Systems with one simplicial rim have one rim sum

The free faces of a system whose tetrahedra are those of a triangulation carry its boundary.  So
two such systems with the same free faces, ordered alike, agree on the boundary, and two glued
oriented systems of a bordism with the same simplicial rim have the same sums with every rim
functional, the paths to the base point being arbitrary off the vertices of the rim.

## Main definitions

* `FieldTheoryResults.RimSystem.freeVertices`: the vertices of the free faces.

## Main results

* `FieldTheoryResults.RimSystem.exists_boundaryMatch_of_freeFaces_eq`: the agreement on the boundary.
* `FieldTheoryResults.RimSystem.systemSumWith_congr_rim`: the equality of the sums.
-/

open CategoryTheory MonoidalCategory TensorCat Function Set Manifold AbstractSimplicialComplex
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT HQFT.StateSum
open FieldTheoryResults.Orbifold (BoundaryMatch faceMapping freeFaces)
open scoped Manifold ContDiff Classical

universe w w' v₁ u₁

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {P P' : BordismB.ClosedOrientedManifold 2} {W : BordismB P P'}

section Triangulation

variable {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
  {S : TriangulationB W.carrier} {σ : Fin T.card ≃ S.Simplex 3}

/-- The corners of a face of the system in the triangulation. -/
def faceCorner (σ : Fin T.card ≃ S.Simplex 3) (a : Fin T.card × Fin 4) (l : Fin 3) :
    Fin S.numVertices :=
  (σ a.1).vertex (a.2.succAbove l)

/-- The vertices of the free faces of a system in the triangulation. -/
def freeVertices (σ : Fin T.card ≃ S.Simplex 3) : Finset (Fin S.numVertices) :=
  Finset.univ.filter fun w => ∃ a, T.mate a = none ∧ ∃ l, faceCorner σ a l = w

theorem injective_faceCorner (a : Fin T.card × Fin 4) : Function.Injective (faceCorner σ a) :=
  (σ a.1).vertex.injective.comp Fin.succAbove_right_injective

/-- The corners of a face are those of a face of the triangulation. -/
theorem faceCorner_mem (a : Fin T.card × Fin 4) (l : Fin 3) : faceCorner σ a l ∈ (σ a.1).1 :=
  Finset.orderEmbOfFin_mem _ _ _

variable (hσ : ∀ t, (σ t).toSingular = T.cell t)

include hσ in
/-- A point supported on a face of the system is given there by its coordinates at the corners. -/
theorem exists_faceMapping_eq (a : Fin T.card × Fin 4) (z : S.complex.stdRealization)
    (hz : ∀ w, (z : Fin S.numVertices → ℝ) w ≠ 0 → ∃ l, faceCorner σ a l = w) :
    ∃ q : stdSimplex ℝ (Fin 3), (∀ l, q l = (z : Fin S.numVertices → ℝ) (faceCorner σ a l)) ∧
      faceMapping T a q = S.toHomeomorph z := by
  obtain ⟨hpos, hone⟩ := S.complex.realization_subset_stdSimplex z.2
  have hout : ∀ w ∉ Finset.univ.image (faceCorner σ a), (z : Fin S.numVertices → ℝ) w = 0 :=
    fun w hw => by_contra fun h => hw (by
      obtain ⟨l, rfl⟩ := hz w h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ l))
  refine ⟨⟨fun l => (z : Fin S.numVertices → ℝ) (faceCorner σ a l), fun l => hpos _,
    (Finset.sum_image fun p _ p' _ e => injective_faceCorner a e).symm.trans
      ((Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hout w hw).trans hone)⟩,
    fun l => rfl, ?_⟩
  rw [faceMapping, ← hσ]
  refine congrArg S.toHomeomorph (Subtype.ext (funext fun w => ?_))
  show (stdSimplex.map (σ a.1).vertex (stdSimplex.map a.2.succAbove _) :
    Fin S.numVertices → ℝ) w = _
  rw [stdSimplex.map_comp_apply]
  by_cases hw : w ∈ Finset.univ.image (faceCorner σ a)
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hw
    exact Orbifold.map_apply_of_injective (injective_faceCorner a) _ _
  · rw [hout w hw]
    by_contra hne
    obtain ⟨l, hl, -⟩ := Orbifold.exists_weight_of_map_ne hne
    exact hw (hl ▸ Finset.mem_image_of_mem (faceCorner σ a) (Finset.mem_univ l))

variable (hcover : ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1)
  (hfull : ∀ t (Q : Finset (Fin 4)), Q.Nonempty →
    (∀ p ∈ Q, ∃ a, T.mate a = none ∧ ∃ l, (σ t).vertex p = (σ a.1).vertex (a.2.succAbove l)) →
    ∃ a, T.mate a = none ∧ ∀ p ∈ Q, ∃ l, (σ t).vertex p = (σ a.1).vertex (a.2.succAbove l))

include hcover hfull

/-- A simplex on vertices of free faces lies in one free face. -/
theorem exists_free_of_subset {s : Finset (Fin S.numVertices)} (hs : s ∈ S.faces)
    (hsV : s ⊆ freeVertices σ) :
    ∃ a, T.mate a = none ∧ ∀ w ∈ s, ∃ l, faceCorner σ a l = w := by
  obtain ⟨t, ht⟩ := hcover s hs
  have hp : ∀ w ∈ s, ∃ p, (σ t).vertex p = w := fun w hw => by
    have : w ∈ range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact ht hw
    exact this
  obtain ⟨w, hw⟩ := S.nonempty_of_mem s hs
  obtain ⟨p, hpw⟩ := hp w hw
  obtain ⟨a, ha, hl⟩ := hfull t (Finset.univ.filter fun p => (σ t).vertex p ∈ s)
    ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hpw ▸ hw⟩⟩ fun p hp => by
      obtain ⟨b, hb, l, hl⟩ := (Finset.mem_filter.1 (hsV (Finset.mem_filter.1 hp).2)).2
      exact ⟨b, hb, l, hl.symm⟩
  refine ⟨a, ha, fun w hw => ?_⟩
  obtain ⟨p, rfl⟩ := hp w hw
  obtain ⟨l, hl⟩ := hl p (Finset.mem_filter.2 ⟨Finset.mem_univ p, hw⟩)
  exact ⟨l, hl.symm⟩

include hσ

/-- **The vertices of the free faces carry the boundary.** -/
theorem isBoundaryVertexSet_freeVertices :
    IsBoundaryVertexSet (m := 2) S (freeVertices σ) := fun z => by
  let : ChartedSpace (EuclideanHalfSpace 3) W.carrier := W.chartedSpace
  have hclosed : IsClosed ((𝓡∂ (2 + 1)).boundary W.carrier) :=
    (𝓡∂ (2 + 1)).isClosed_boundary (n := 1) (by simp)
  set u := Finset.univ.filter fun w => (z : Fin S.numVertices → ℝ) w ≠ 0 with hudef
  obtain ⟨s, hs, ⟨hpos, hone⟩, hzs⟩ := mem_iUnion₂.1 z.2
  have hu : u ∈ S.faces := by
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hone.trans_ne one_ne_zero)
    exact S.down_closed s hs u
      (fun i hi => by_contra fun h => (Finset.mem_filter.1 hi).2 (hzs i h))
      ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩
  constructor
  · intro hz
    have hM := RelTop.isTopologicalManifoldWithBoundary_carrier W
    let C := RelTop.asCanon S
    have hzb := (C.mem_plBoundary_iff hM ⟨z.1, C.mem_space_geometricComplex z⟩).2 (by
      rw [Canon.manifoldBoundary_eq_boundary]
      exact hz)
    obtain ⟨F, hF, huF⟩ := Canon.Triangulation.exists_isBoundaryTriangle_superset
      (C.isPLManifoldSet_geometricComplex hM) (s := u) hu
      (Canon.mem_openFace_map_unitVertex (x := z.1)
        ⟨⟨hpos, hone⟩, fun i hi => by_contra fun h =>
          hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)⟩
        fun i hi => lt_of_le_of_ne (hpos i) (Finset.mem_filter.1 hi).2.symm) hzb
    obtain ⟨hFf, hF3⟩ := (Canon.Triangulation.mem_triangles_iff
      (C.isPLManifoldSet_geometricComplex hM)).1 hF.1
    obtain ⟨t, ht⟩ := hcover F hFf
    obtain ⟨x, hx, hxpos⟩ := RelTop.exists_point_supported (T := C) hFf
    let y : stdSimplex ℝ (Fin 4) :=
      ⟨fun p => x.1 ((σ t).vertex p), fun p => hx.1.1 _, by
        rw [← hx.1.2]
        refine (Finset.sum_image fun p _ p' _ e => (σ t).vertex.injective e).symm.trans
          (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hx.2 w fun hwF => hw ?_)
        have : w ∈ range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
          rw [Finset.range_orderEmbOfFin]
          exact ht hwF
        obtain ⟨p, hp⟩ := this
        exact Finset.mem_image.2 ⟨p, Finset.mem_univ p, hp⟩⟩
    have hy : ∀ p, y p = 0 ↔ (σ t).vertex p ∉ F := fun p =>
      ⟨fun h hm => (hxpos _ hm).ne' h, fun h => hx.2 _ h⟩
    have hvert : ∀ w ∈ F, ∃ p, (σ t).vertex p = w := fun w hw => by
      have : w ∈ range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact ht hw
      exact this
    have hzero : (Finset.univ.filter fun p => y p = 0).card ≤ 1 := by
      have himg : (Finset.univ.filter fun p => ¬y p = 0).image (σ t).vertex = F := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hy, not_not]
        exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp, fun hw => by
          obtain ⟨p, rfl⟩ := hvert w hw
          exact ⟨p, hw, rfl⟩⟩
      have h3 := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ (σ t).vertex.injective, hF3] at h3
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 4))) (fun p => y p = 0)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hcell : T.cell t y ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
      have hxb := C.homeo_mem_manifoldBoundary hM hF x hx
      rw [Canon.manifoldBoundary_eq_boundary] at hxb
      refine Eq.subst (motive := (· ∈ (𝓡∂ (2 + 1)).boundary W.carrier)) ?_ hxb
      rw [← hσ]
      refine congrArg S.toHomeomorph (Subtype.ext (funext fun w => ?_))
      by_cases hw : ∃ p, (σ t).vertex p = w
      · obtain ⟨p, rfl⟩ := hw
        exact (Orbifold.map_apply_of_injective (σ t).vertex.injective y p).symm
      · rw [hx.2 w fun h => hw (hvert w h)]
        by_contra hne
        obtain ⟨p, hp, -⟩ := Orbifold.exists_weight_of_map_ne (Ne.symm hne)
        exact hw ⟨p, hp⟩
    obtain ⟨j, hj, hjm⟩ := (T.mem_boundary t y hzero).1 hcell
    intro i hi
    obtain ⟨p, rfl⟩ := hvert i (huF (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (x := p) (y := j) fun e =>
      (hy p).1 (e ▸ hj) (huF (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (t, j), hjm, l, rfl⟩
  · intro hz
    obtain ⟨a, ha, hl⟩ := exists_free_of_subset hcover hfull hu
      fun w hw => hz w (Finset.mem_filter.1 hw).2
    obtain ⟨q, -, hq⟩ := exists_faceMapping_eq hσ a z
      fun w hw => hl w (Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩)
    exact hq ▸ faceMapping_mem hclosed ha q

end Triangulation

section Match

variable {T₁ T₂ : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
  {S₁ S₂ : TriangulationB W.carrier} {σ₁ : Fin T₁.card ≃ S₁.Simplex 3}
  {σ₂ : Fin T₂.card ≃ S₂.Simplex 3} (hσ₁ : ∀ t, (σ₁ t).toSingular = T₁.cell t)
  (hσ₂ : ∀ t, (σ₂ t).toSingular = T₂.cell t)

include hσ₁ hσ₂ in
/-- The corners of faces with one map are the same points. -/
theorem vertex_faceCorner_eq {a : Fin T₁.card × Fin 4} {b : Fin T₂.card × Fin 4}
    (h : faceMapping T₁ a = faceMapping T₂ b) (l : Fin 3) :
    S₂.vertex (faceCorner σ₂ b l) = S₁.vertex (faceCorner σ₁ a l) :=
  ((Orbifold.vertex_succAbove_eq hσ₂ b l).trans (congrFun h _).symm).trans
    (Orbifold.vertex_succAbove_eq hσ₁ a l).symm

variable (hcover₁ : ∀ s ∈ S₁.faces, ∃ t, s ⊆ (σ₁ t).1)
  (hfull₁ : ∀ t (Q : Finset (Fin 4)), Q.Nonempty →
    (∀ p ∈ Q, ∃ a, T₁.mate a = none ∧ ∃ l, (σ₁ t).vertex p = (σ₁ a.1).vertex (a.2.succAbove l)) →
    ∃ a, T₁.mate a = none ∧ ∀ p ∈ Q, ∃ l, (σ₁ t).vertex p = (σ₁ a.1).vertex (a.2.succAbove l))
  (hF : freeFaces T₁ = freeFaces T₂)

include hσ₁ hσ₂ hcover₁ hfull₁ hF

/-- A simplex on the free faces of one triangulation gives one of the other at the same points,
on a free face with the same map. -/
theorem exists_free_pair {s : Finset (Fin S₁.numVertices)} (hs : s ∈ S₁.faces)
    (hsV : s ⊆ freeVertices σ₁) :
    ∃ a b, T₁.mate a = none ∧ T₂.mate b = none ∧ faceMapping T₁ a = faceMapping T₂ b ∧
      (∀ w ∈ s, ∃ l, faceCorner σ₁ a l = w) ∧
      ∀ l, S₂.vertex (faceCorner σ₂ b l) = S₁.vertex (faceCorner σ₁ a l) := by
  obtain ⟨a, ha, hl⟩ := exists_free_of_subset hcover₁ hfull₁ hs hsV
  obtain ⟨b, hb, e⟩ := hF.subset (⟨a, ha, rfl⟩ : faceMapping T₁ a ∈ freeFaces T₁)
  exact ⟨a, b, ha, hb, e.symm, hl, vertex_faceCorner_eq hσ₁ hσ₂ e.symm⟩

/-- Vertices of free faces at the same points span simplices alike. -/
theorem image_mem_faces_of_free {ι : Type*} {f₁ : ι → Fin S₁.numVertices}
    {f₂ : ι → Fin S₂.numVertices} (hpt : ∀ i, S₂.vertex (f₂ i) = S₁.vertex (f₁ i))
    {s : Finset ι} (hV : ∀ i, f₁ i ∈ freeVertices σ₁) (hs : s.image f₁ ∈ S₁.faces) :
    s.image f₂ ∈ S₂.faces := by
  obtain ⟨a, b, -, -, -, hl, he⟩ := exists_free_pair hσ₁ hσ₂ hcover₁ hfull₁ hF hs fun w hw => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact hV i
  refine S₂.down_closed _ (σ₂ b.1).2.1 _ (Finset.image_subset_iff.2 fun i hi => ?_)
    ((Finset.image_nonempty.1 (S₁.nonempty_of_mem _ hs)).image _)
  obtain ⟨l, e⟩ := hl _ (Finset.mem_image_of_mem f₁ hi)
  have : f₂ i = faceCorner σ₂ b l := S₂.vertex_injective (by rw [hpt, he, e])
  exact this ▸ faceCorner_mem b l

variable (hcover₂ : ∀ s ∈ S₂.faces, ∃ t, s ⊆ (σ₂ t).1)
  (hfull₂ : ∀ t (Q : Finset (Fin 4)), Q.Nonempty →
    (∀ p ∈ Q, ∃ a, T₂.mate a = none ∧ ∃ l, (σ₂ t).vertex p = (σ₂ a.1).vertex (a.2.succAbove l)) →
    ∃ a, T₂.mate a = none ∧ ∀ p ∈ Q, ∃ l, (σ₂ t).vertex p = (σ₂ a.1).vertex (a.2.succAbove l))
  {r : W.carrier → ℕ} (hrim : Orbifold.IsSimplicialRim (freeFaces T₁) r)
  (hord₁ : ∀ a b, T₁.mate a = none → T₁.mate b = none → ∀ i j,
    r (faceMapping T₁ a (stdSimplex.vertex i)) < r (faceMapping T₁ b (stdSimplex.vertex j)) →
      (σ₁ a.1).vertex (a.2.succAbove i) < (σ₁ b.1).vertex (b.2.succAbove j))
  (hord₂ : ∀ a b, T₂.mate a = none → T₂.mate b = none → ∀ i j,
    r (faceMapping T₂ a (stdSimplex.vertex i)) < r (faceMapping T₂ b (stdSimplex.vertex j)) →
      (σ₂ a.1).vertex (a.2.succAbove i) < (σ₂ b.1).vertex (b.2.succAbove j))

include hcover₂ hfull₂ hrim hord₁ hord₂

/-- **Triangulations of systems with one simplicial rim agree on the boundary**, with the orders
of its edges. -/
theorem exists_boundaryMatch_of_freeFaces_eq :
    ∃ M : BoundaryMatch S₁ S₂ ((𝓡∂ (2 + 1)).boundary W.carrier),
      (∀ u, S₁.vertex (M.left u) = S₂.vertex (M.right u)) ∧
      (∀ u, M.left u ∈ freeVertices σ₁) ∧
      ∀ u w, {M.left u, M.left w} ∈ S₁.faces → M.left u < M.left w →
        M.right u < M.right w := by
  set V := freeVertices σ₁
  let L : Fin V.card ↪ Fin S₁.numVertices := (V.orderEmbOfFin rfl).toEmbedding
  have hLV : ∀ u, L u ∈ V := fun u => Finset.orderEmbOfFin_mem _ _ _
  have hrangeL : ∀ w ∈ V, w ∈ range L := fun w hw => by
    have : w ∈ range (V.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hw
    exact this
  have hex : ∀ u, ∃ w, S₂.vertex w = S₁.vertex (L u) ∧ w ∈ freeVertices σ₂ := fun u => by
    obtain ⟨a, ha, l, hl⟩ := (Finset.mem_filter.1 (hLV u)).2
    obtain ⟨b, hb, e⟩ := hF.subset (⟨a, ha, rfl⟩ : faceMapping T₁ a ∈ freeFaces T₁)
    exact ⟨_, (vertex_faceCorner_eq hσ₁ hσ₂ e.symm l).trans (congrArg _ hl),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, l, rfl⟩⟩
  choose R hR hRV using hex
  have hRinj : Function.Injective R := fun u u' e => L.injective (S₁.vertex_injective (by
    rw [← hR, ← hR, e]))
  have hrangeR : ∀ w ∈ freeVertices σ₂, w ∈ range R := fun w hw => by
    obtain ⟨b, hb, l, rfl⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨a, ha, e⟩ := hF.superset (⟨b, hb, rfl⟩ : faceMapping T₂ b ∈ freeFaces T₂)
    obtain ⟨u, hu⟩ := hrangeL _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, l, rfl⟩)
    exact ⟨u, S₂.vertex_injective (by rw [hR, hu, vertex_faceCorner_eq hσ₁ hσ₂ e l])⟩
  have hB₁ := isBoundaryVertexSet_freeVertices hσ₁ hcover₁ hfull₁
  have hB₂ := isBoundaryVertexSet_freeVertices hσ₂ hcover₂ hfull₂
  have hsupp : ∀ (y : S₁.complex.stdRealization) (z : S₂.complex.stdRealization),
      (∀ i, (y : Fin S₁.numVertices → ℝ) i ≠ 0 → i ∈ range L) →
      (∀ i, (z : Fin S₂.numVertices → ℝ) i ≠ 0 → i ∈ range R) →
      (∀ u, (y : Fin S₁.numVertices → ℝ) (L u) = (z : Fin S₂.numVertices → ℝ) (R u)) →
      S₁.toHomeomorph y = S₂.toHomeomorph z := by
    intro y z hy hz h
    obtain ⟨s, hs, ⟨-, hone⟩, hys⟩ := mem_iUnion₂.1 y.2
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hone.trans_ne one_ne_zero)
    have hu : (Finset.univ.filter fun i => (y : Fin S₁.numVertices → ℝ) i ≠ 0) ∈ S₁.faces :=
      S₁.down_closed s hs _
        (fun i hi => by_contra fun h => (Finset.mem_filter.1 hi).2 (hys i h))
        ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩
    obtain ⟨a, b, -, -, hab, hl, he⟩ := exists_free_pair hσ₁ hσ₂ hcover₁ hfull₁ hF hu fun i hi => by
      obtain ⟨u, rfl⟩ := hy i (Finset.mem_filter.1 hi).2
      exact hLV u
    have hcorner : ∀ u l, L u = faceCorner σ₁ a l ↔ R u = faceCorner σ₂ b l := fun u l =>
      ⟨fun e => S₂.vertex_injective (by rw [hR, he, e]),
        fun e => S₁.vertex_injective (by rw [← hR, ← he, e])⟩
    obtain ⟨q, hq, hqy⟩ := exists_faceMapping_eq hσ₁ a y
      fun i hi => hl i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    obtain ⟨q', hq', hqz⟩ := exists_faceMapping_eq hσ₂ b z fun i hi => by
      obtain ⟨u, rfl⟩ := hz i hi
      obtain ⟨l, e⟩ := hl (L u)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h]; exact hi⟩)
      exact ⟨l, ((hcorner u l).1 e.symm).symm⟩
    have hqq : q = q' := stdSimplex.ext (funext fun l => by
      rw [hq, hq']
      by_cases hu : ∃ u, L u = faceCorner σ₁ a l
      · obtain ⟨u, e⟩ := hu
        rw [← e, ← (hcorner u l).1 e, h]
      · rw [show (y : Fin S₁.numVertices → ℝ) (faceCorner σ₁ a l) = 0 from
          by_contra fun hne => hu (hy _ hne)]
        refine (by_contra fun hne => ?_ : (z : Fin S₂.numVertices → ℝ) (faceCorner σ₂ b l) = 0).symm
        obtain ⟨u, e⟩ := hz _ hne
        exact hu ⟨u, (hcorner u l).2 e⟩)
    rw [← hqy, ← hqz, ← hqq, hab]
  refine ⟨{
    card := V.card
    left := L
    right := ⟨R, hRinj⟩
    mem_iff := fun s => ⟨image_mem_faces_of_free hσ₁ hσ₂ hcover₁ hfull₁ hF hR hLV,
      image_mem_faces_of_free hσ₂ hσ₁ hcover₂ hfull₂ hF.symm (fun u => (hR u).symm) hRV⟩
    mem_left := fun y => (hB₁ y).trans (forall₂_congr fun i _ =>
      ⟨hrangeL i, by rintro ⟨u, rfl⟩; exact hLV u⟩)
    mem_right := fun y => (hB₂ y).trans (forall₂_congr fun i _ =>
      ⟨hrangeR i, by rintro ⟨u, rfl⟩; exact hRV u⟩)
    apply_eq := hsupp }, fun u => (hR u).symm, hLV, fun u w hm hlt => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hl, he⟩ := exists_free_pair hσ₁ hσ₂ hcover₁ hfull₁ hF hm
    (Finset.insert_subset (hLV u) (Finset.singleton_subset_iff.2 (hLV w)))
  obtain ⟨i, hi⟩ := hl _ (Finset.mem_insert_self _ _)
  obtain ⟨j, hj⟩ := hl _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hRu : R u = faceCorner σ₂ b i := S₂.vertex_injective (by rw [hR, he, hi])
  have hRw : R w = faceCorner σ₂ b j := S₂.vertex_injective (by rw [hR, he, hj])
  have hij : i < j := by
    have := hrim.strictMono _ (⟨a, ha, rfl⟩ : faceMapping T₁ a ∈ freeFaces T₁)
    rcases lt_trichotomy i j with hlt' | heq | hgt
    · exact hlt'
    · exact absurd (hi.symm.trans (heq ▸ hj)) hlt.ne
    · exact absurd (hi ▸ hj ▸ hord₁ a a ha ha j i (this hgt) : L w < L u) hlt.asymm
  show R u < R w
  rw [hRu, hRw]
  refine hord₂ b b hb hb i j ?_
  rw [← hab]
  exact hrim.strictMono _ (⟨a, ha, rfl⟩ : faceMapping T₁ a ∈ freeFaces T₁) hij

end Match

variable {Z : Type*} [TopologicalSpace Z] {z₀ : Z} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat Z z₀ ≃* G) {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) [Nonempty R.Label]

/-- Homotopic paths have trivial holonomy along a constant path. -/
theorem holonomy_eq_one_of_homotopic {M : Type} [TopologicalSpace M] (g : C(M, Z))
    (η η' : ∀ p, Path (g p) z₀) {p p' : M} (e : p = p') (h : (η p).Homotopic (η' p)) :
    holonomy φ g (η p) (η' p') ((Path.refl p).cast rfl e.symm) = 1 := by
  subst e
  rw [Path.cast_rfl_rfl, holonomy_congr φ g h (.refl _) (.refl _)]
  exact holonomy_refl φ g (η' p)

/-- **Systems with one simplicial rim have one rim sum.** -/
theorem systemSumWith_congr_rim (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {T₁ T₂ : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
    (hT₁ : T₁.IsGlued) (hor₁ : T₁.IsOriented W.orientation)
    (hT₂ : T₂.IsGlued) (hor₂ : T₂.IsOriented W.orientation)
    (hF : freeFaces T₁ = freeFaces T₂) {r : W.carrier → ℕ}
    (hrim : Orbifold.IsSimplicialRim (freeFaces T₁) r) (g : C(W.carrier, Z))
    (η₁ η₂ : ∀ p, Path (g p) z₀)
    (hη : ∀ a, T₁.mate a = none → ∀ l,
      (η₁ (faceMapping T₁ a (stdSimplex.vertex l))).Homotopic
        (η₂ (faceMapping T₁ a (stdSimplex.vertex l))))
    {Φ : (W.carrier → R.Label) → (W.carrier → ℕ) → k}
    (hΦ : IsRimFunctional ((𝓡∂ (2 + 1)).boundary W.carrier) Φ) :
    systemSumWith (pathsDegree φ g η₁) T₁ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) Φ =
      systemSumWith (pathsDegree φ g η₂) T₂ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) Φ := by
  rcases isEmpty_or_nonempty W.carrier with hW | hW
  · have h₁ : IsEmpty (Fin T₁.card) :=
      ⟨fun t => hW.false (T₁.cell t (stdSimplex.vertex 0))⟩
    have h₂ : IsEmpty (Fin T₂.card) :=
      ⟨fun t => hW.false (T₂.cell t (stdSimplex.vertex 0))⟩
    simp [systemSumWith, StateSum.assignSum, Finset.eq_empty_of_isEmpty]
  let : ChartedSpace (EuclideanHalfSpace 3) W.carrier := W.chartedSpace
  obtain ⟨U₁, S₁, σ₁, hU₁, hUor₁, hUF₁, hsum₁, hσ₁, hcover₁, hfull₁, hord₁⟩ :=
    exists_triangulation_rimSum R W.orientation (pathsDegree φ g η₁) rfl hγ hc hrim hT₁ hor₁
  obtain ⟨U₂, S₂, σ₂, hU₂, hUor₂, hUF₂, hsum₂, hσ₂, hcover₂, hfull₂, hord₂⟩ :=
    exists_triangulation_rimSum R W.orientation (pathsDegree φ g η₂) rfl hγ hc (hF ▸ hrim) hT₂
      hor₂
  have hUF : freeFaces U₁ = freeFaces U₂ := hUF₁.trans (hF.trans hUF₂.symm)
  obtain ⟨M, hpt, hfree, hlt⟩ := exists_boundaryMatch_of_freeFaces_eq hσ₁ hσ₂ hcover₁ hfull₁ hUF
    hcover₂ hfull₂ (hUF₁ ▸ hrim) hord₁ hord₂
  have hcycle : ∀ {U : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
      {S : TriangulationB W.carrier} {σ : Fin U.card ≃ S.Simplex 3},
      (∀ t, (σ t).toSingular = U.cell t) → U.IsOriented W.orientation →
      IsFundamentalCycle W.orientation
        (S.signedChain fun s => if U.positive (σ.symm s) then -1 else 1) :=
    fun {U S σ} hσ hor => by
      refine (congrArg (IsFundamentalCycle W.orientation) ?_).mpr hor
      refine (σ.sum_comp _).symm.trans (Finset.sum_congr rfl fun t _ => ?_)
      simp only [Equiv.symm_apply_apply, TriangulationB.Simplex.toSSet, hσ]
      cases U.positive t <;> rfl
  refine (hsum₁ Φ hΦ).symm.trans (Eq.trans ?_ (hsum₂ Φ hΦ))
  refine (systemSumWith_eq_sum_triangulation hσ₁ hcover₁ _ _ _ _ _ _ _ hU₁ _).trans
    (Eq.trans ?_ (systemSumWith_eq_sum_triangulation hσ₂ hcover₂ _ _ _ _ _ _ _ hU₂ _).symm)
  have key := RelTop.eq_of_boundaryMatch_degrees M φ
    (v := HQFTComparison.rimValue (W := W.carrier) (G := G) R.gp R.gn R.labelsOfDegree
      (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) Φ)
    (HQFTComparison.isChangeInvariant_rimValue (o := W.orientation) hΦ (labelsOfDegree_nonempty R)
      fun _ hP hP' => R.isPatternIdentity hγ hc hP hP')
    hlt (hcycle hσ₁ hUor₁) (hcycle hσ₂ hUor₂) g
    (fun a => η₁ (S₁.vertex a)) (fun a => η₂ (S₂.vertex a)) fun u => ⟨hpt u, ?_⟩
  · rw [← onEdges_pathsDegree φ g η₁ S₁, ← onEdges_pathsDegree φ g η₂ S₂] at key
    exact key.symm
  · refine holonomy_eq_one_of_homotopic φ g η₁ η₂ (hpt u) ?_
    obtain ⟨a, ha, l, hl⟩ := (Finset.mem_filter.1 (hfree u)).2
    obtain ⟨b, hb, e⟩ := hUF₁.subset (⟨a, ha, rfl⟩ : faceMapping U₁ a ∈ freeFaces U₁)
    rw [← hl, faceCorner, Orbifold.vertex_succAbove_eq hσ₁, ← e]
    exact hη b hb l

end FieldTheoryResults.RimSystem

end
