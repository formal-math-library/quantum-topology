/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemTriangulation
import Canon.Lemmas.SimplicialComplex.Gluing

/-!
# The triangulation of a glued system is a singular manifold

In the triangulation of a glued system without free faces every triangle lies on a tetrahedron and
on its mate, and the tetrahedra around an edge are joined by gluings, as the middle of the edge is
one point only by them.  So the links of triangles are two points and those of edges are circles.

## Main results

* `DefectTQFT.SurgeryHQFT.isSingularManifold_of_isGlued`: the singular manifold.
-/

open Function Set PreAbstractSimplicialComplex
open scoped Classical

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {S : TriangulationB W}
  {σ : Fin T.card ≃ S.Simplex 3} (hσ : ∀ t, (σ t).toSingular = T.cell t)

/-- A face of a tetrahedron is the image of the other three places. -/
theorem erase_vertex_eq_image (t : Fin T.card) (j : Fin 4) :
    (σ t).1.erase ((σ t).vertex j) =
      Finset.univ.image fun i : Fin 3 => (σ t).vertex (j.succAbove i) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hx⟩
    have : x ∈ Set.range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨a, rfl⟩ := this
    exact (Fin.exists_succAbove_eq fun e => hne (congrArg _ e)).imp fun i hi => congrArg _ hi
  · rintro ⟨i, rfl⟩
    exact ⟨fun e => Fin.succAbove_ne j i ((σ t).vertex.injective e),
      Finset.orderEmbOfFin_mem _ _ _⟩

include hσ in
/-- Glued faces span one triangle. -/
theorem erase_vertex_eq_of_mate {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    (σ a.1).1.erase ((σ a.1).vertex a.2) = (σ b.1).1.erase ((σ b.1).vertex b.2) := by
  have e := (faceCentre_eq_iff hσ (t := a.1) (t' := b.1) (j := a.2) (j' := b.2)).1
    (T.cell_face a b h _)
  rw [erase_vertex_eq_image, erase_vertex_eq_image]
  exact congrArg (fun f => Finset.image f Finset.univ) (funext e)

include hσ in
/-- Glued faces lie on two tetrahedra. -/
theorem simplex_ne_of_mate {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    (σ a.1).1 ≠ (σ b.1).1 := fun e => by
  obtain ⟨t, j⟩ := a
  obtain ⟨t', j'⟩ := b
  obtain rfl : t = t' := σ.injective (Subtype.ext e)
  have he := erase_vertex_eq_of_mate hσ h
  obtain rfl : j = j' := (σ t).vertex.injective ((Finset.erase_inj (σ t).1
    (Finset.orderEmbOfFin_mem _ _ _)).1 he)
  exact T.mate_ne _ h

include hσ in
/-- **The triangulation of a glued system without free faces is a singular manifold.** -/
theorem isSingularManifold_of_isGlued (hT : T.IsGlued) (hmate : ∀ a, ∃ b, T.mate a = some b)
    (hcover : ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1) :
    S.complex.toPreAbstractSimplicialComplex.IsSingularManifold := by
  let K := S.complex.toPreAbstractSimplicialComplex
  have hfin : K.faces.Finite := Set.toFinite _
  have hcard : ∀ s ∈ K.faces, s.card ≤ 4 := fun s hs => by
    obtain ⟨t, ht⟩ := hcover s hs
    exact (Finset.card_le_card ht).trans_eq (σ t).2.2
  have hall : ∀ u ∈ K.faces, u.card = 4 → ∃ t, (σ t).1 = u := fun u hu h4 => by
    obtain ⟨t, ht⟩ := hcover u hu
    exact ⟨t, (Finset.eq_of_subset_of_card_le ht (by rw [(σ t).2.2, h4])).symm⟩
  have hmem : ∀ {t : Fin T.card} {x}, x ∈ (σ t).1 → ∃ a, (σ t).vertex a = x := fun {t x} hx => by
    have : x ∈ Set.range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  have hface : ∀ {t : Fin T.card} {s : Finset (Fin S.numVertices)}, s ⊆ (σ t).1 → s.card = 3 →
      ∃ j, s = (σ t).1.erase ((σ t).vertex j) := fun {t s} hs h3 => by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show ((σ t).1 \ s).card = 1 by
      rw [Finset.card_sdiff_of_subset hs, (σ t).2.2, h3])
    have hx' := Finset.mem_sdiff.1 (hx.symm ▸ Finset.mem_singleton_self x : x ∈ (σ t).1 \ s)
    obtain ⟨j, rfl⟩ := hmem hx'.1
    exact ⟨j, Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨hs, hx'.2⟩)
      (by rw [Finset.card_erase_of_mem hx'.1, (σ t).2.2, h3])⟩
  have hsame : ∀ {a b : Fin T.card × Fin 4},
      (σ a.1).1.erase ((σ a.1).vertex a.2) = (σ b.1).1.erase ((σ b.1).vertex b.2) →
        T.faceCentre a.1 a.2 = T.faceCentre b.1 b.2 := fun h =>
    (faceCentre_eq_iff hσ).2 (TriangulationB.Simplex.vertex_succAbove_eq_of_erase_eq h)
  have htri : ∀ s ∈ K.faces, s.card = 3 →
      {u | u ∈ K.faces ∧ s ⊆ u ∧ u.card = 4}.ncard = 2 := fun s hs h3 => by
    obtain ⟨t, ht⟩ := hcover s hs
    obtain ⟨j, rfl⟩ := hface ht h3
    obtain ⟨b, hb⟩ := hmate (t, j)
    refine Set.ncard_eq_two.2 ⟨(σ t).1, (σ b.1).1, simplex_ne_of_mate hσ hb, ?_⟩
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hsu, h4⟩
      obtain ⟨t', rfl⟩ := hall u hu h4
      obtain ⟨j', hj'⟩ := hface hsu h3
      rcases T.eq_or_mate_of_faceCentre_eq (a := (t, j)) (b := (t', j')) (hsame hj') with e | e
      · exact Or.inl (congrArg (fun z => (σ z).1) (Prod.ext_iff.1 e).1.symm)
      · exact Or.inr (congrArg (fun z => (σ z.1).1) (Option.some_injective _ (e.symm.trans hb)))
    · rintro (rfl | rfl)
      · exact ⟨(σ t).2.1, Finset.erase_subset _ _, (σ t).2.2⟩
      · exact ⟨(σ b.1).2.1,
          (erase_vertex_eq_of_mate hσ hb).trans_subset (Finset.erase_subset _ _), (σ b.1).2.2⟩
  refine ⟨hfin, hcard, fun e he h2 => isCircle_link_of_glued hfin hcard (fun s hs => ?_) htri he h2
    fun u u' hu hu' h4 h4' heu heu' => ?_,
    fun s hs h3 => isTwoPoints_link_of_ncard hcard h3 (htri s hs h3)⟩
  · obtain ⟨t, ht⟩ := hcover s hs
    exact ⟨_, (σ t).2.1, (σ t).2.2, ht⟩
  obtain ⟨t, rfl⟩ := hall u hu h4
  obtain ⟨t', rfl⟩ := hall u' hu' h4'
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at heu heu'
  obtain ⟨a, rfl⟩ := hmem heu.1
  obtain ⟨b, rfl⟩ := hmem heu.2
  obtain ⟨a', ha'⟩ := hmem heu'.1
  obtain ⟨b', hb'⟩ := hmem heu'.2
  let m := edgeMiddle ((σ t).vertex a) ((σ t).vertex b)
  -- a tetrahedron with this middle has the edge
  have hsub : ∀ z : Fin T.card × stdSimplex ℝ (Fin 4),
      stdSimplex.map (σ z.1).vertex z.2 = m →
      {(σ t).vertex a, (σ t).vertex b} ⊆ (σ z.1).1 := fun z hz x hx => by
    have hne : m x ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp [m, edgeMiddle_apply hxy, hx]
    rw [← hz, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at hne
    obtain ⟨l, hl, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [← (Finset.mem_filter.1 hl).2]
    exact Finset.orderEmbOfFin_mem _ _ _
  let R : Finset (Fin S.numVertices) → Finset (Fin S.numVertices) → Prop := fun p q =>
    p ∈ K.faces ∧ q ∈ K.faces ∧ p.card = 4 ∧ q.card = 4 ∧
      {(σ t).vertex a, (σ t).vertex b} ⊆ p ∧ {(σ t).vertex a, (σ t).vertex b} ⊆ q ∧
      (p ∩ q).card = 3
  have hRsymm : ∀ {p q}, Relation.ReflTransGen R p q → Relation.ReflTransGen R q p :=
    fun {p q} h => by
      induction h with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
        exact .head ⟨h₂, h₁, h₄, h₃, h₆, h₅, by rwa [Finset.inter_comm]⟩ ih
  have key : ∀ z z' : Fin T.card × stdSimplex ℝ (Fin 4), Relation.EqvGen T.Glue z z' →
      (stdSimplex.map (σ z.1).vertex z.2 = m ↔ stdSimplex.map (σ z'.1).vertex z'.2 = m) ∧
        (stdSimplex.map (σ z.1).vertex z.2 = m →
          Relation.ReflTransGen R (σ z.1).1 (σ z'.1).1) := by
    intro z z' h
    induction h with
    | rel z z' h =>
      have e := (cell_eq_iff_map hσ).1 (T.cell_eq_of_glue h)
      refine ⟨by rw [e], fun hz => .single ?_⟩
      obtain ⟨j, j', q, hm, -, -⟩ := h
      refine ⟨(σ z.1).2.1, (σ z'.1).2.1, (σ z.1).2.2, (σ z'.1).2.2, hsub z hz,
        hsub z' (e ▸ hz), ?_⟩
      have hle : (σ z.1).1.erase ((σ z.1).vertex j) ⊆ (σ z.1).1 ∩ (σ z'.1).1 :=
        Finset.subset_inter (Finset.erase_subset _ _)
          ((erase_vertex_eq_of_mate hσ hm).trans_subset (Finset.erase_subset _ _))
      have h3 := Finset.card_le_card hle
      rw [Finset.card_erase_of_mem (show (σ z.1).vertex j ∈ (σ z.1).1 from
        Finset.orderEmbOfFin_mem _ _ _), (σ z.1).2.2] at h3
      refine le_antisymm (Nat.lt_succ_iff.1 ?_) h3
      refine lt_of_lt_of_le (Finset.card_lt_card ((Finset.inter_subset_left).ssubset_of_ne
        fun e => simplex_ne_of_mate hσ hm ?_)) (σ z.1).2.2.le
      exact Finset.eq_of_subset_of_card_le (e ▸ Finset.inter_subset_right)
        (by rw [(σ z.1).2.2, (σ z'.1).2.2])
    | refl z => exact ⟨Iff.rfl, fun _ => .refl⟩
    | symm z z' _ ih => exact ⟨ih.1.symm, fun hz' => hRsymm (ih.2 (ih.1.2 hz'))⟩
    | trans z z' z'' _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hz => (ih.2 hz).trans (ih'.2 (ih.1.1 hz))⟩
  refine (key (t, edgeMiddle a b) (t', edgeMiddle a' b') (hT _ _ ?_)).2 (map_edgeMiddle _ a b)
  rw [cell_eq_iff_map hσ, map_edgeMiddle, map_edgeMiddle, ha', hb']

end DefectTQFT.SurgeryHQFT

end
