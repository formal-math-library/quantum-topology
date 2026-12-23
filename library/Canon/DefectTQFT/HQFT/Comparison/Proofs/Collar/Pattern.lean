/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.LayerTetrahedron

/-!
# Triangles at two moving vertices

The two copies of a coupon segment of the page make a surface whose triangles all have a corner
at the bottom or at the top of the page, and whose free edges are the sides of the slits.  The
collar of this surface moves first the one vertex and then the other; it is as thick as the
weight of a point at the two vertices.

## Main definitions

* `FieldTheoryResults.PinchCollar.Pattern X`: glued triangles that cover `X`, with two marked vertices.
* `FieldTheoryResults.PinchCollar.Pattern.weight`: the weight of a point at a marked vertex.
* `FieldTheoryResults.PinchCollar.Pattern.moved`: the weight at both.

## Main results

* `FieldTheoryResults.PinchCollar.Pattern.cornerValue_eq_of_step`: the weight is the same across an edge.
* `FieldTheoryResults.PinchCollar.Pattern.weight_tri`: the weight in a triangle.
-/

open Set Function
open Relation (EqvGen)
open FieldTheoryResults.Orbifold (edgeTransfer edgeTransfer_self edgeTransfer_succAbove edgeTransfer_trans)

noncomputable section

namespace FieldTheoryResults.PinchCollar

/-- A point of a glued edge on the one side and on the other. -/
def EdgeStep {n : ℕ} (mate : Fin n × Fin 3 → Option (Fin n × Fin 3))
    (z z' : Fin n × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ k k' q, mate (z.1, k) = some (z'.1, k') ∧ z.2 = stdSimplex.map (Fin.succAbove k) q ∧
    z'.2 = stdSimplex.map (Fin.succAbove k') q

/-- A finite family of ordered triangles that covers `X`, glued in pairs along some edges, with
two marked vertices, `false` the first to move.  The free edges are those away from both. -/
structure Pattern (X : Type) [TopologicalSpace X] where
  /-- The number of triangles. -/
  card : ℕ
  /-- The triangles. -/
  tri : Fin card → C(stdSimplex ℝ (Fin 3), X)
  /-- Whether the order of the vertices agrees with the side away from the old system. -/
  positive : Fin card → Bool
  /-- The edge glued to an edge, an edge being known by the opposite corner. -/
  mate : Fin card × Fin 3 → Option (Fin card × Fin 3)
  /-- The gluing is mutual. -/
  mate_symm : ∀ a b, mate a = some b → mate b = some a
  /-- No edge is glued to itself. -/
  mate_ne : ∀ a, mate a ≠ some a
  /-- Glued edges agree, vertex by vertex in increasing order. -/
  tri_edge : ∀ a b, mate a = some b → ∀ q : stdSimplex ℝ (Fin 2),
    tri a.1 (stdSimplex.map a.2.succAbove q) = tri b.1 (stdSimplex.map b.2.succAbove q)
  /-- Glued edges are run through in opposite senses. -/
  direction : ∀ a b, mate a = some b →
    (positive a.1 == (a.2 == 1)) = !(positive b.1 == (b.2 == 1))
  /-- Equal points are identified by the gluing. -/
  glued : ∀ z z' : Fin card × stdSimplex ℝ (Fin 3), tri z.1 z.2 = tri z'.1 z'.2 →
    EqvGen (EdgeStep mate) z z'
  /-- The triangles cover the space. -/
  surjective : ∀ x, ∃ i q, tri i q = x
  /-- The corner of a triangle at a marked vertex. -/
  corner : Bool → Fin card → Option (Fin 3)
  /-- The two marked vertices are different. -/
  corner_ne : ∀ i k, corner false i = some k → corner true i ≠ some k
  /-- Each triangle is at a marked vertex. -/
  exists_corner : ∀ i, ∃ v, (corner v i).isSome = true
  /-- The glued edges are those at a marked vertex. -/
  isSome_mate_iff : ∀ i p, (mate (i, p)).isSome = true ↔ ∃ v k, corner v i = some k ∧ k ≠ p
  /-- A glued edge joins corners at the same vertex. -/
  corner_mate : ∀ i p b, mate (i, p) = some b → ∀ v k, corner v i = some k → k ≠ p →
    corner v b.1 = some (edgeTransfer p b.2 k)

namespace Pattern

variable {X : Type} [TopologicalSpace X] (P : Pattern X)

/-- Two triangles glued along an edge, as points. -/
abbrev Step : Fin P.card × stdSimplex ℝ (Fin 3) → Fin P.card × stdSimplex ℝ (Fin 3) → Prop :=
  EdgeStep P.mate

/-- Steps back are steps. -/
theorem step_symm {z z' : Fin P.card × stdSimplex ℝ (Fin 3)} (h : P.Step z z') : P.Step z' z := by
  obtain ⟨k, k', q, hm, hz, hz'⟩ := h
  exact ⟨k', k, q, P.mate_symm _ _ hm, hz', hz⟩

/-- A step does not move the point. -/
theorem tri_eq_of_step {z z' : Fin P.card × stdSimplex ℝ (Fin 3)} (h : P.Step z z') :
    P.tri z.1 z.2 = P.tri z'.1 z'.2 := by
  obtain ⟨k, k', q, hm, hz, hz'⟩ := h
  rw [hz, hz']
  exact P.tri_edge _ _ hm q

/-- A point of an edge read in the glued triangle. -/
theorem step_transfer {i : Fin P.card} {p : Fin 3} {b : Fin P.card × Fin 3}
    (hm : P.mate (i, p) = some b) {z : stdSimplex ℝ (Fin 3)} (hz : z p = 0) :
    P.Step (i, z) (b.1, stdSimplex.map (edgeTransfer p b.2) z) := by
  obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq p z hz
  refine ⟨p, b.2, q, hm, rfl, ?_⟩
  show stdSimplex.map _ (stdSimplex.map _ q) = _
  rw [stdSimplex.map_comp_apply]
  exact congrArg (fun f => stdSimplex.map f q) (funext fun l => edgeTransfer_succAbove _ _ l)

/-- The weight of a point of a triangle at a marked vertex. -/
def cornerValue (v : Bool) (z : Fin P.card × stdSimplex ℝ (Fin 3)) : ℝ :=
  (P.corner v z.1).elim 0 fun k => z.2 k

/-- In a triangle at the vertex the weight is the coordinate of the corner. -/
theorem cornerValue_of_corner {v : Bool} {i : Fin P.card} {k : Fin 3}
    (h : P.corner v i = some k) (z : stdSimplex ℝ (Fin 3)) : P.cornerValue v (i, z) = z k := by
  simp [cornerValue, h]

/-- The weight is not negative. -/
theorem cornerValue_nonneg (v : Bool) (z : Fin P.card × stdSimplex ℝ (Fin 3)) :
    0 ≤ P.cornerValue v z := by
  unfold cornerValue
  cases P.corner v z.1 with
  | none => exact le_rfl
  | some k => exact stdSimplex.zero_le z.2 k

/-- The weight is at most one. -/
theorem cornerValue_le_one (v : Bool) (z : Fin P.card × stdSimplex ℝ (Fin 3)) :
    P.cornerValue v z ≤ 1 := by
  unfold cornerValue
  cases P.corner v z.1 with
  | none => exact zero_le_one
  | some k => exact stdSimplex.le_one z.2 k

/-- The weight vanishes where the corner, if any, has none. -/
theorem cornerValue_eq_zero {v : Bool} {z : Fin P.card × stdSimplex ℝ (Fin 3)}
    (h : ∀ k, P.corner v z.1 = some k → z.2 k = 0) : P.cornerValue v z = 0 := by
  unfold cornerValue
  cases hk : P.corner v z.1 with
  | none => rfl
  | some k => exact h k hk

/-- **The weight is the same across an edge.** -/
theorem cornerValue_eq_of_step {v : Bool} {z z' : Fin P.card × stdSimplex ℝ (Fin 3)}
    (h : P.Step z z') : P.cornerValue v z = P.cornerValue v z' := by
  obtain ⟨i, x⟩ := z
  obtain ⟨i', x'⟩ := z'
  obtain ⟨p, p', q, hm, rfl, rfl⟩ := h
  by_cases hc : ∃ k, P.corner v i = some k ∧ k ≠ p
  · obtain ⟨k, hk, hp⟩ := hc
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hp
    have hk' := P.corner_mate i p (i', p') hm v _ hk hp
    rw [edgeTransfer_succAbove] at hk'
    rw [P.cornerValue_of_corner hk, P.cornerValue_of_corner hk']
    exact (stdSimplex.map_succAbove_apply p q m).trans
      (stdSimplex.map_succAbove_apply p' q m).symm
  · push Not at hc
    rw [P.cornerValue_eq_zero fun k hk => ?_, P.cornerValue_eq_zero fun k hk => ?_]
    · obtain rfl : k = p' := by
        by_contra hne
        have hb := P.corner_mate i' p' (i, p) (P.mate_symm _ _ hm) v k hk hne
        refine hne ((edgeTransfer p' p).injective ?_)
        exact (hc _ hb).trans (edgeTransfer_self p' p).symm
      exact stdSimplex.map_succAbove_apply_self _ q
    · rw [hc k hk]
      exact stdSimplex.map_succAbove_apply_self _ q

/-- The weight is the same along a chain of steps. -/
theorem cornerValue_eq_of_eqvGen {v : Bool} {z z' : Fin P.card × stdSimplex ℝ (Fin 3)}
    (h : EqvGen P.Step z z') : P.cornerValue v z = P.cornerValue v z' := by
  induction h with
  | rel a b hab => exact P.cornerValue_eq_of_step hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- All triangles as one map. -/
def triMap : C((Σ _ : Fin P.card, stdSimplex ℝ (Fin 3)), X) :=
  ⟨fun z => P.tri z.1 z.2, continuous_sigma fun i => (P.tri i).continuous⟩

/-- The weights at a marked vertex on all triangles. -/
def cornerValues (v : Bool) : C((Σ _ : Fin P.card, stdSimplex ℝ (Fin 3)), ℝ) :=
  ⟨fun z => P.cornerValue v (z.1, z.2), continuous_sigma fun i => by
    cases h : P.corner v i with
    | none =>
      simp only [cornerValue, h, Option.elim_none]
      exact continuous_const
    | some k =>
      simp only [cornerValue, h, Option.elim_some]
      exact (continuous_apply k).comp continuous_subtype_val⟩

/-- The weights agree at equal points. -/
theorem factorsThrough_cornerValues (v : Bool) : FactorsThrough (P.cornerValues v) P.triMap :=
  fun z z' h => P.cornerValue_eq_of_eqvGen (v := v) (P.glued (z.1, z.2) (z'.1, z'.2) h)

variable [T2Space X]

/-- The triangles map onto the space as a quotient. -/
theorem isQuotientMap_triMap : Topology.IsQuotientMap P.triMap :=
  Topology.IsQuotientMap.of_surjective_continuous
    (fun x => (P.surjective x).elim fun i h => h.elim fun q hq => ⟨⟨i, q⟩, hq⟩)
    P.triMap.continuous

/-- The weight of a point at a marked vertex. -/
def weight (v : Bool) : C(X, ℝ) :=
  P.isQuotientMap_triMap.lift (P.cornerValues v) (P.factorsThrough_cornerValues v)

/-- **The weight in a triangle.** -/
theorem weight_tri (v : Bool) (i : Fin P.card) (q : stdSimplex ℝ (Fin 3)) :
    P.weight v (P.tri i q) = P.cornerValue v (i, q) :=
  DFunLike.congr_fun (P.isQuotientMap_triMap.lift_comp (P.cornerValues v)
    (P.factorsThrough_cornerValues v)) ⟨i, q⟩

/-- The weight lies between zero and one. -/
theorem weight_mem (v : Bool) (x : X) : P.weight v x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨i, q, rfl⟩ := P.surjective x
  rw [P.weight_tri]
  exact ⟨P.cornerValue_nonneg v _, P.cornerValue_le_one v _⟩

/-- The weight of a point at both marked vertices. -/
def moved : C(X, ℝ) :=
  P.weight false + P.weight true

/-- The weight at both in a triangle. -/
theorem moved_tri (i : Fin P.card) (q : stdSimplex ℝ (Fin 3)) :
    P.moved (P.tri i q) = P.cornerValue false (i, q) + P.cornerValue true (i, q) := by
  simp only [moved, ContinuousMap.add_apply, P.weight_tri]

/-- It lies between zero and two. -/
theorem moved_mem (x : X) : P.moved x ∈ Icc (0 : ℝ) 2 := by
  have h₀ := P.weight_mem false x
  have h₁ := P.weight_mem true x
  simp only [moved, ContinuousMap.add_apply, mem_Icc]
  constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2]

end Pattern

end FieldTheoryResults.PinchCollar

end
