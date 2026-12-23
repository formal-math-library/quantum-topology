/-
The limit of a graph that collapses in the bulk under renumbering its vertices.
-/
import Canon.Lemmas.Supplements.BVBFV.RelabelledFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.RelabelGraph

/-!
# Renumbering the vertices that collapse in the bulk

The contributions of the graphs that collapse at a point of the bulk are read with numbered
vertices, the first of which fixes the translations.  Their sum does not depend on these choices:
the sign of the action and the orientation of the relative positions change in the same way.

## Main results

* `Supplements.sign_mul_graphFace_relabelGraph`: one graph.
* `Supplements.sum_graphFace_relabel`: the sum over the graphs.
* `Supplements.bulkFace_relabel`: **the face where a graph collapses in the bulk.**
-/

open Function MeasureTheory
open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

variable {n m j q : ℕ} {P : PolarisedManifold n} {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {η : P.PairForm n} {x : P.M} {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

/-- The limit of the product of the coefficients and edges of a graph, integrated over the relative
positions of its vertices. -/
def graphFace (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (x : P.M) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (Γ : BulkGraph V (j + 2)) : ℝ :=
  markedFace α α (coeffList V.toInteraction Γ.monomial x)
    ((Γ.edges.map fun e => (Γ.vertex e.1, Γ.vertex e.2)).map (Prod.mk false)) v

/-- **One graph** after renumbering its vertices. -/
theorem sign_mul_graphFace_relabelGraph (hη : IsSmoothOnTwoPoints P η)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hα : IsClusterEdgeLimit η x α)
    (p : Equiv.Perm (Fin (j + 2))) (Γ : BulkGraph V (j + 2))
    (σ : Fin m ≃ {h // Γ.partner h = none}) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    signValue ((relabelGraph p Γ).sign (σ.trans (oldLeaf p Γ).symm)) *
      graphFace α x v (relabelGraph p Γ) = signValue (Γ.sign σ) * graphFace α x v Γ := by
  set s := signValue ((relabelGraph p Γ).sign (σ.trans (oldLeaf p Γ).symm))
  set A := coeffList V.toInteraction Γ.monomial x
  set L := (Γ.edges.map fun e => (Γ.vertex e.1, Γ.vertex e.2)).map (Prod.mk false)
  set c : ℝ := ((Equiv.Perm.sign p : ℤ) : ℝ) ^ (n + 1)
  have hc : signValue (Equiv.Perm.sign p ^ (n + 1) * Γ.sign σ) = c * signValue (Γ.sign σ) := by
    simp [signValue, c]
  have hc2 : c * c = 1 := by
    rw [← mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  -- the products at given relative positions
  have h1 : ∀ ε u, s * markedValue α α (coeffList V.toInteraction (relabelGraph p Γ).monomial x)
      (((relabelGraph p Γ).edges.map fun e => ((relabelGraph p Γ).vertex e.1,
        (relabelGraph p Γ).vertex e.2)).map (Prod.mk false)) v ε u = c * signValue (Γ.sign σ) *
      markedValue α α A (L.map (Prod.map id (Prod.map p.symm p.symm))) v ε u := fun ε u => by
    have h := sign_mul_wedgeValue_relabelGraph p Γ
      (F := fun a =>
        (V.toInteraction.coeffAt (Γ.monomial a) x).comp (ContinuousLinearMap.fst ℝ _ _))
      (G := fun e => markedItemForm α α ε u
        (false, (p.symm (Γ.vertex e.1), p.symm (Γ.vertex e.2)))) (fun _ => rfl) (fun _ => rfl) σ
      (Fin.append (fun i => ((v i, 0) : InteriorSpace n j)) fun i => (0, interiorFrame n j i))
    simp only [bulkVertex_oldHalfEdge, Equiv.symm_apply_apply, hc] at h
    simp only [markedValue, A, L, coeffList, List.map_map]
    exact h
  have h2 : s * graphFace α x v (relabelGraph p Γ) = c * signValue (Γ.sign σ) *
      markedFace α α A (L.map (Prod.map id (Prod.map p.symm p.symm))) v := by
    simp only [graphFace, markedFace, mul_sub, ← integral_const_mul, h1]
  rw [h2, markedFace_relabel hη hη hx hα hα (fun e he => ?_) A v p.symm, Equiv.Perm.sign_symm]
  · rw [graphFace]
    linear_combination (signValue (Γ.sign σ) * markedFace α α A L v) * hc2
  · obtain ⟨_, h3, rfl⟩ := List.mem_map.1 he
    obtain ⟨e, h4, rfl⟩ := List.mem_map.1 h3
    exact BulkGraph.vertex_ne h4

open Classical in
/-- **The sum over the graphs** with given edges and leaves does not depend on the numbering of the
vertices: `a` is the old vertex `p a`. -/
theorem sum_graphFace_relabel (hη : IsSmoothOnTwoPoints P η)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hα : IsClusterEdgeLimit η x α)
    (p : Equiv.Perm (Fin (j + 2))) (E : Fin (j + 2) → Fin (j + 2) → ℕ) (w : Fin m → ι ⊕ ι)
    (place : Fin m → Fin (j + 2)) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (∑ Γ : BulkGraph V (j + 2), ∑ σ : Fin m ≃ {h // Γ.partner h = none},
      if (∀ a b, Γ.edges.countP (fun e => Γ.vertex e.1 = a ∧ Γ.vertex e.2 = b) = E (p a) (p b)) ∧
          ∀ i, (σ i).1.field = w i ∧ Γ.vertex (σ i).1 = p.symm (place i) then
        signValue (Γ.sign σ) * graphFace α x v Γ else 0) =
      ∑ Γ : BulkGraph V (j + 2), ∑ σ : Fin m ≃ {h // Γ.partner h = none},
        if (∀ a b, Γ.edges.countP (fun e => Γ.vertex e.1 = a ∧ Γ.vertex e.2 = b) = E a b) ∧
            ∀ i, (σ i).1.field = w i ∧ Γ.vertex (σ i).1 = place i then
          signValue (Γ.sign σ) * graphFace α x v Γ else 0 := by
  refine (sum_relabelGraph p _).trans
    (Finset.sum_congr rfl fun Γ _ => Finset.sum_congr rfl fun σ _ => ?_)
  have h1 : ∀ a b, Γ.edges.countP (fun e => Γ.vertex e.1 = p a ∧ Γ.vertex e.2 = p b) =
      (relabelGraph p Γ).edges.countP fun e =>
        (relabelGraph p Γ).vertex e.1 = a ∧ (relabelGraph p Γ).vertex e.2 = b := fun a b => by
    rw [← (edges_renumberGraph_perm p Γ).countP_eq, List.countP_map]
    refine List.countP_congr fun e _ => ?_
    simp [bulkVertex_oldHalfEdge]
  have h2 : ∀ i, oldHalfEdge p Γ (σ.trans (oldLeaf p Γ).symm i).1 = (σ i).1 := fun i =>
    congrArg Subtype.val ((oldLeaf p Γ).apply_symm_apply (σ i))
  refine if_congr (and_congr ?_ (forall_congr' fun i => ?_))
    (sign_mul_graphFace_relabelGraph hη hx hα p Γ σ v) rfl
  · simp only [← h1]
    exact ⟨fun h a b => by simpa using h (p.symm a) (p.symm b), fun h a b => h _ _⟩
  · rw [← h2, field_oldHalfEdge, bulkVertex_oldHalfEdge, Equiv.eq_symm_apply]

open Classical in
/-- The face at an interior point by the limit of the edges. -/
theorem bulkFace_eq_sum_graphFace (V : BFLikeTheory n P.M (1 : ι → ℤ)) (W : ResidualSpace P)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hα : IsClusterEdgeLimit W.propagator x α)
    (E : Fin (j + 2) → Fin (j + 2) → ℕ) (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 2))
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    W.bulkFace V E w place x v = chartSign P x ^ (j + 1) *
      ∑ Γ : BulkGraph V (j + 2), ∑ σ : Fin w.length ≃ {h // Γ.partner h = none},
        if (∀ a b, Γ.edges.countP (fun e => Γ.vertex e.1 = a ∧ Γ.vertex e.2 = b) = E a b) ∧
            ∀ i, (σ i).1.field = w.get i ∧ Γ.vertex (σ i).1 = place i then
          signValue (Γ.sign σ) * graphFace α x v Γ else 0 :=
  congrArg (_ * ·) (Finset.sum_congr rfl fun Γ _ => Finset.sum_congr rfl fun σ _ => by
    rw [W.bulkPiece_eq_markedFace hx hα]
    exact if_congr (and_iff_right hx) rfl rfl)

/-- **The face where a graph collapses in the bulk** does not depend on the numbering of its
vertices. -/
theorem bulkFace_relabel (V : BFLikeTheory n P.M (1 : ι → ℤ)) (W : ResidualSpace P)
    (p : Equiv.Perm (Fin (j + 2))) (E : Fin (j + 2) → Fin (j + 2) → ℕ) (w : List (ι ⊕ ι))
    (place : Fin w.length → Fin (j + 2)) (x : P.M)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    W.bulkFace V (fun a b => E (p a) (p b)) w (fun i => p.symm (place i)) x v =
      W.bulkFace V E w place x v := by
  by_cases hx : (𝓡∂ (n + 1)).IsInteriorPoint x
  · obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit W.smooth_propagator hx
    rw [bulkFace_eq_sum_graphFace V W hx hα, bulkFace_eq_sum_graphFace V W hx hα]
    exact congrArg (_ * ·) (sum_graphFace_relabel W.smooth_propagator hx hα p E w.get place v)
  · rw [W.bulkFace_of_not_isInteriorPoint V _ _ _ hx, W.bulkFace_of_not_isInteriorPoint V _ _ _ hx]

end Supplements
