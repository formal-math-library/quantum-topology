/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Join

/-!
# The common points of a seam

Glued steps keep the centres of cells with their numbers of vertices.  So when every free face of
the first system of a seam is matched, the middles of edges, the middles of faces and the vertices
that the two systems have in common are those of these free faces.

## Main results

* `FieldTheoryResults.RimSystem.exists_cellCentre_of_eqvGen`: glued steps keep centres of cells.
* `FieldTheoryResults.RimSystem.IsSeam.mem_edgeCentres_common`, `mem_faceCentres_common`,
  `mem_vertexPoints_common`: the common points.
-/

open Set Function DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.Orbifold (faceMapping cellCentre)
open Relation (EqvGen)
open scoped Classical

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {W W₁ W₂ : Type} [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {B₁ : Set W₁} {B₂ : Set W₂} {T₁ : TetraSystem W₁ B₁} {T₂ : TetraSystem W₂ B₂}
  {i₁ : C(W₁, W)} {i₂ : C(W₂, W)}

/-- A point of a face that is the centre of a cell is that of a cell of the triangle. -/
theorem exists_of_map_succAbove_eq_cellCentre {j : Fin 4} {q : stdSimplex ℝ (Fin 3)}
    {K : Finset (Fin 4)} (hK : K.Nonempty) (e : stdSimplex.map j.succAbove q = cellCentre K) :
    ∃ S : Finset (Fin 3), S.card = K.card ∧ q = cellCentre S := by
  have hj : j ∉ K := fun hj => (Orbifold.cellCentre_pos hK).2 hj
    (e ▸ stdSimplex.map_succAbove_apply_self j q)
  obtain ⟨S, rfl⟩ := Orbifold.exists_map_succAboveEmb hj
  refine ⟨S, (Finset.card_map _).symm, ?_⟩
  rw [← Orbifold.map_cellCentre _ (Finset.map_nonempty.1 hK)] at e
  refine stdSimplex.ext (funext fun l => ?_)
  have := DFunLike.congr_fun e (j.succAbove l)
  exact (stdSimplex.map_succAbove_apply _ _ l).symm.trans
    (this.trans (stdSimplex.map_succAbove_apply _ _ l))

/-- **Glued steps keep the centres of cells** and their numbers of vertices. -/
theorem exists_cellCentre_of_eqvGen {V : Type} [TopologicalSpace V] {B : Set V}
    {T : TetraSystem V B} {x x' : Fin T.card × stdSimplex ℝ (Fin 4)} (h : EqvGen T.Glue x x')
    {n : ℕ} (hn : 0 < n) :
    (∃ K : Finset (Fin 4), K.card = n ∧ x.2 = cellCentre K) ↔
      ∃ K : Finset (Fin 4), K.card = n ∧ x'.2 = cellCentre K := by
  induction h with
  | rel x x' hxx' =>
    have move : ∀ {y y' : stdSimplex ℝ (Fin 4)} {j j' : Fin 4} {q : stdSimplex ℝ (Fin 3)},
        y = stdSimplex.map j.succAbove q → y' = stdSimplex.map j'.succAbove q →
        (∃ K : Finset (Fin 4), K.card = n ∧ y = cellCentre K) →
        ∃ K : Finset (Fin 4), K.card = n ∧ y' = cellCentre K := by
      intro y y' j j' q hy hy' ⟨K, hK, e⟩
      obtain ⟨S, hS, hq⟩ := exists_of_map_succAbove_eq_cellCentre
        (Finset.card_pos.1 (hn.trans_eq hK.symm)) (hy.symm.trans e)
      refine ⟨S.map (Fin.succAboveEmb j'), by rw [Finset.card_map, hS, hK], ?_⟩
      rw [hy', hq]
      exact Orbifold.map_cellCentre (Fin.succAboveEmb j') (Finset.card_pos.1 (by omega))
    obtain ⟨j, j', q, -, hx, hx'⟩ := hxx'
    exact ⟨move hx hx', move hx' hx⟩
  | refl x => rfl
  | symm x x' _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The middle of an edge is the centre of its two vertices. -/
theorem edgeMiddle_eq_cellCentre {n : ℕ} {a b : Fin (n + 1)} (h : a ≠ b) :
    edgeMiddle a b = cellCentre {a, b} :=
  stdSimplex.ext (funext fun i => by
    show edgeMiddle a b i = cellCentre {a, b} i
    rw [edgeMiddle_apply h, Orbifold.cellCentre_apply (Finset.insert_nonempty _ _),
      Finset.card_pair h]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat, one_div])

/-- The barycentre of a triangle is the centre of all its vertices. -/
theorem barycenter_eq_cellCentre :
    (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) = cellCentre Finset.univ :=
  stdSimplex.ext (funext fun i => by
    show (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).1 i = cellCentre Finset.univ i
    rw [Orbifold.cellCentre_apply Finset.univ_nonempty]
    simp [stdSimplex.barycenter_apply])

namespace IsSeam

/-- A centre of a cell that is common to the two systems is one of a matched face. -/
theorem exists_matched_cellCentre (h : IsSeam T₁ T₂ i₁ i₂) {t : Fin T₁.card}
    {y : stdSimplex ℝ (Fin 4)} {K : Finset (Fin 4)} (hK : K.Nonempty) (hy : y = cellCentre K)
    (hr : i₁ (T₁.cell t y) ∈ range i₂) :
    ∃ a, T₁.mate a = none ∧ ∃ S : Finset (Fin 3), S.card = K.card ∧
      faceMapping T₁ a (cellCentre S) = T₁.cell t y := by
  obtain ⟨a, b, w, hab, hw⟩ := h.reaches t y hr
  obtain ⟨L, hL, e⟩ := (exists_cellCentre_of_eqvGen hw hK.card_pos).1 ⟨K, rfl, hy⟩
  obtain ⟨S, hS, rfl⟩ :=
    exists_of_map_succAbove_eq_cellCentre (Finset.card_pos.1 (hK.card_pos.trans_eq hL.symm)) e
  exact ⟨a, hab.1, S, hS.trans hL, (eq_of_eqvGen_cell hw).symm⟩

variable (h : IsSeam T₁ T₂ i₁ i₂)
  (hall : ∀ a, T₁.mate a = none → ∃ b, IsMatched T₁ T₂ i₁ i₂ a b)

include h hall

/-- **The common middles of edges** of a seam are those of the free faces. -/
theorem mem_edgeCentres_common {x : W₁} :
    x ∈ T₁.edgeCentres ∧ i₁ x ∈ T₂.edgeCentres.image i₂ ↔
      ∃ a, T₁.mate a = none ∧ ∃ p q : Fin 3, p < q ∧ faceMapping T₁ a (edgeMiddle p q) = x := by
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨t, u, v, huv, rfl⟩ := T₁.mem_edgeCentres.1 hx
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hx'
    obtain ⟨a, ha, S, hS, e⟩ := h.exists_matched_cellCentre (Finset.insert_nonempty u {v})
      (edgeMiddle_eq_cellCentre huv.ne) ⟨z, hz⟩
    rw [Finset.card_pair huv.ne, Finset.card_eq_two] at hS
    obtain ⟨p, q, hpq, rfl⟩ := hS
    refine ⟨a, ha, ?_⟩
    rcases hpq.lt_or_gt with hlt | hlt
    · exact ⟨p, q, hlt, by rw [edgeMiddle_eq_cellCentre hpq]; exact e⟩
    · exact ⟨q, p, hlt, by rw [edgeMiddle_eq_cellCentre hpq.symm, Finset.pair_comm]; exact e⟩
  · rintro ⟨a, ha, p, q, hpq, rfl⟩
    obtain ⟨b, hb⟩ := hall a ha
    refine ⟨T₁.mem_edgeCentres.2 ⟨a.1, _, _, Fin.strictMono_succAbove a.2 hpq, ?_⟩,
      Finset.mem_image.2 ⟨_, T₂.mem_edgeCentres.2
        ⟨b.1, _, _, Fin.strictMono_succAbove b.2 hpq, ?_⟩, (hb.2.2 (edgeMiddle p q)).symm⟩⟩
    all_goals rw [edgeCentre, ← map_edgeMiddle]; rfl

/-- **The common middles of faces** of a seam are those of the free faces. -/
theorem mem_faceCentres_common {x : W₁} :
    x ∈ T₁.faceCentres ∧ i₁ x ∈ T₂.faceCentres.image i₂ ↔
      ∃ a, T₁.mate a = none ∧ faceMapping T₁ a stdSimplex.barycenter = x := by
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨t, j, rfl⟩ := T₁.mem_faceCentres.1 hx
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hx'
    have hj : faceMiddle j = cellCentre (Finset.univ.map (Fin.succAboveEmb j)) := by
      rw [← Orbifold.map_cellCentre _ Finset.univ_nonempty, ← barycenter_eq_cellCentre]
      rfl
    obtain ⟨a, ha, S, hS, e⟩ :=
      h.exists_matched_cellCentre Finset.univ_nonempty.map hj ⟨z, hz⟩
    rw [Finset.card_map, Finset.card_univ] at hS
    refine ⟨a, ha, ?_⟩
    rw [Finset.card_eq_iff_eq_univ] at hS
    rw [barycenter_eq_cellCentre, ← hS]
    exact e
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := hall a ha
    exact ⟨T₁.mem_faceCentres.2 ⟨a.1, a.2, rfl⟩, Finset.mem_image.2
      ⟨_, T₂.mem_faceCentres.2 ⟨b.1, b.2, rfl⟩, (hb.2.2 stdSimplex.barycenter).symm⟩⟩

/-- **The common vertices** of a seam are those of the free faces. -/
theorem mem_vertexPoints_common {x : W₁} :
    x ∈ T₁.vertexPoints ∧ i₁ x ∈ T₂.vertexPoints.image i₂ ↔
      ∃ a, T₁.mate a = none ∧ ∃ l : Fin 3, faceMapping T₁ a (stdSimplex.vertex l) = x := by
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨t, i, rfl⟩ := T₁.mem_vertexPoints.1 hx
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hx'
    obtain ⟨a, ha, S, hS, e⟩ := h.exists_matched_cellCentre (Finset.singleton_nonempty i)
      (Orbifold.cellCentre_singleton i).symm ⟨z, hz⟩
    rw [Finset.card_singleton, Finset.card_eq_one] at hS
    obtain ⟨l, rfl⟩ := hS
    exact ⟨a, ha, l, by rw [← Orbifold.cellCentre_singleton]; exact e⟩
  · rintro ⟨a, ha, l, rfl⟩
    obtain ⟨b, hb⟩ := hall a ha
    refine ⟨T₁.mem_vertexPoints.2 ⟨a.1, a.2.succAbove l, ?_⟩, Finset.mem_image.2
      ⟨_, T₂.mem_vertexPoints.2 ⟨b.1, b.2.succAbove l, ?_⟩,
        (hb.2.2 (stdSimplex.vertex l)).symm⟩⟩
    all_goals
      show _ = TetraSystem.cell _ _ _
      rw [stdSimplex.map_vertex]

end IsSeam

end FieldTheoryResults.RimSystem

end
