/-
Feynman graphs with their bulk vertices renumbered.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GraphIsomorphisms
import Canon.Lemmas.FieldTheory.BVBFV.HalfEdges
import Canon.Lemmas.FieldTheory.BVBFV.ReorderingRules
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingDeterminant

/-!
# Renumbering the vertices of a Feynman graph

Renumbering the bulk vertices of a Feynman graph changes the order of its half-edges, edges and
leaves.  The product of the coefficients and edges changes by the Koszul sign of their new order.

## Main results

* `Supplements.edges_renumberGraph_perm`: the new order of the edges.
* `Supplements.leaves_renumberGraph_perm`: the new order of the leaves.
* `Supplements.wedgeValue_renumberGraph`: **the product of the coefficients and edges.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open BVBFV BVBFV.FeynmanGraph

variable {n k m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ} {V : BFLikeTheory n M s}
  {J : Fin m → Bool × List ι} (p : Equiv.Perm (Fin k)) (Γ : FeynmanGraph V k J)

/-- The half-edges of the old graph. -/
def oldHalfEdge : HalfEdge V (renumberGraph p Γ).monomial J ≃ HalfEdge V Γ.monomial J :=
  relabelHalfEdge Γ.monomial p

variable {p Γ}

theorem field_oldHalfEdge (h) : (oldHalfEdge p Γ h).field = h.field :=
  field_relabelHalfEdge _ _ _

theorem vertex_oldHalfEdge (h) : (oldHalfEdge p Γ h).vertex = h.vertex.map p id :=
  vertex_relabelHalfEdge _ _ _

theorem partner_oldHalfEdge (h) : Γ.partner (oldHalfEdge p Γ h) =
    ((renumberGraph p Γ).partner h).map (oldHalfEdge p Γ) :=
  (FeynmanDiagram.relabelIso p Γ.toFeynmanDiagram).partner_halfEdge h

variable (p Γ)

/-- Renumbering the vertices changes the order of the half-edges. -/
theorem halfEdges_renumberGraph_perm :
    ((renumberGraph p Γ).halfEdges.map (oldHalfEdge p Γ)).Perm Γ.halfEdges :=
  (List.perm_ext_iff_of_nodup ((renumberGraph p Γ).nodup_halfEdges.map (Equiv.injective _))
    Γ.nodup_halfEdges).2 fun h => iff_of_true (List.mem_map.2
      ⟨(oldHalfEdge p Γ).symm h, (renumberGraph p Γ).mem_halfEdges _,
        Equiv.apply_symm_apply _ _⟩) (Γ.mem_halfEdges h)

/-- Renumbering the vertices changes the order of the edges. -/
theorem edges_renumberGraph_perm :
    ((renumberGraph p Γ).edges.map (Prod.map (oldHalfEdge p Γ) (oldHalfEdge p Γ))).Perm
      Γ.edges := by
  refine List.Perm.trans (List.Perm.of_eq ?_) ((halfEdges_renumberGraph_perm p Γ).filterMap _)
  rw [FeynmanGraph.edges, List.map_filterMap, List.filterMap_map]
  refine List.filterMap_congr fun h _ => ?_
  rw [comp_apply, field_oldHalfEdge]
  split_ifs
  · rw [partner_oldHalfEdge, Option.map_map, Option.map_map]
    rfl
  · rfl

/-- Renumbering the vertices changes the order of the leaves. -/
theorem leaves_renumberGraph_perm :
    ((renumberGraph p Γ).leaves.map (oldHalfEdge p Γ)).Perm Γ.leaves := by
  refine List.Perm.trans (List.Perm.of_eq ?_) ((halfEdges_renumberGraph_perm p Γ).filter _)
  rw [FeynmanGraph.leaves, List.filter_map]
  refine congrArg _ (List.filter_congr fun h _ => ?_)
  rw [comp_apply, partner_oldHalfEdge, Option.isNone_map]

/-- Permuting factors of one degree. -/
theorem sortingSign_map_perm (d : ℕ) : sortingSign (keyed (fun _ => (d : ℤ))
    (fun i : Fin k => i.val) ((List.finRange k).map p)) = Equiv.Perm.sign p ^ d := by
  have h := sign_eq_sortingSign p
  rw [List.ofFn_eq_map] at h
  have hd : ∀ L : List (Fin k), sortingParity (keyed (fun _ => (d : ℤ)) (fun i => i.val) L) =
      d * d * sortingParity (keyed (fun _ => (1 : ℤ)) (fun i => i.val) L) := fun L => by
    induction L with
    | nil => simp [sortingParity]
    | cons a L ih =>
      simp only [keyed, List.map_cons, sortingParity] at ih ⊢
      rw [ih]
      simp [List.filter_map, Function.comp_def]
      ring
  have h2 : (d * d) % 2 = d % 2 := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [Nat.mul_mod, h]
  rw [h, sortingSign, sortingSign, hd, mul_comm, Int.negOnePow_def, zpow_mul, ← Nat.cast_mul,
    zpow_natCast, Int.units_pow_eq_pow_mod_two, h2, ← Int.units_pow_eq_pow_mod_two]
  rfl

theorem map_finRange_perm : ((List.finRange k).map p).Perm (List.finRange k) :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map p.injective)
    (List.nodup_finRange k)).2 fun a => iff_of_true (List.mem_map.2
      ⟨p.symm a, List.mem_finRange _, p.apply_symm_apply a⟩) (List.mem_finRange a)

/-- Permuting products of one degree. -/
theorem reorderingSign_flatMap_perm {X : Type} (deg : X → ℤ) {B : Fin k → List X} {d : ℕ}
    (hd : ∀ a, ((B a).map deg).sum = d) (hB : ((List.finRange k).flatMap B).Nodup) :
    reorderingSign deg (((List.finRange k).map p).flatMap B) ((List.finRange k).flatMap B) =
      Equiv.Perm.sign p ^ d := by
  rw [reorderingSign_flatMap deg B (map_finRange_perm p) (List.nodup_finRange k) hB, funext hd,
    reorderingSign_eq_sortingSign (key := Fin.val) _ (List.pairwise_lt_finRange k) fun a _ =>
      List.mem_finRange a]
  exact sortingSign_map_perm p d

variable {p} in
/-- The coefficients and edges of a graph, in order. -/
def productOrder : List (Fin k ⊕ HalfEdge V Γ.monomial J) :=
  (List.finRange k).map Sum.inl ++ Γ.edges.flatMap fun e => [Sum.inr e.1, Sum.inr e.2]

/-- The degree of a coefficient or field. -/
def productDegree : Fin k ⊕ HalfEdge V Γ.monomial J → ℤ :=
  Sum.elim (fun a => (V.coeffDegree (Γ.monomial a) : ℤ)) fun h => fieldDegree n h.field

theorem nodup_map_halfEdges : ((List.finRange k).map Sum.inl ++
    Γ.halfEdges.map Sum.inr : List (Fin k ⊕ HalfEdge V Γ.monomial J)).Nodup := by
  refine List.Nodup.append ((List.nodup_finRange k).map Sum.inl_injective)
    (Γ.nodup_halfEdges.map Sum.inr_injective) fun a ha ha' => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨b, -, hb⟩ := List.mem_map.1 ha'
  exact Sum.inr_ne_inl hb

/-- Each half-edge belongs to an edge or is a leaf. -/
theorem productOrder_append_perm {L : List (Fin k ⊕ HalfEdge V Γ.monomial J)}
    (hL : L.Perm (Γ.leaves.map Sum.inr)) : (productOrder Γ ++ L).Perm
      ((List.finRange k).map Sum.inl ++ Γ.halfEdges.map Sum.inr) := by
  have h := Γ.halfEdges_perm.symm.map (Sum.inr : _ → Fin k ⊕ HalfEdge V Γ.monomial J)
  rw [List.map_append, List.map_flatMap] at h
  rw [productOrder, List.append_assoc]
  exact ((hL.append_left _).trans h).append_left _

theorem nodup_productOrder : (productOrder Γ).Nodup :=
  ((productOrder_append_perm Γ (List.Perm.refl _)).nodup_iff.2
    (nodup_map_halfEdges Γ)).of_append_left

/-- Renumbering the vertices changes the order of the coefficients and edges. -/
theorem productOrder_renumberGraph_perm : ((productOrder (renumberGraph p Γ)).map
    (Sum.map p (oldHalfEdge p Γ))).Perm (productOrder Γ) := by
  rw [productOrder, List.map_append, List.map_map, List.map_flatMap]
  refine List.Perm.append ?_ ?_
  · have h := (map_finRange_perm p).map (Sum.inl : _ → Fin k ⊕ HalfEdge V Γ.monomial J)
    rwa [List.map_map] at h
  · have h := (edges_renumberGraph_perm p Γ).flatMap_right fun e =>
      [(Sum.inr e.1 : Fin k ⊕ HalfEdge V Γ.monomial J), Sum.inr e.2]
    rwa [List.flatMap_map] at h

/-- **The product of the coefficients and edges** after renumbering the bulk vertices. -/
theorem wedgeValue_renumberGraph {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Fin k → HomForm W} (hF : ∀ a, (F a).1 = V.coeffDegree (Γ.monomial a))
    {G : HalfEdge V Γ.monomial J × HalfEdge V Γ.monomial J → HomForm W} (hG : ∀ e, (G e).1 = n)
    {N : ℕ} (w : Fin N → W) :
    wedgeValue ((List.finRange k).map (F ∘ p) ++ (renumberGraph p Γ).edges.map
        fun e => G (oldHalfEdge p Γ e.1, oldHalfEdge p Γ e.2)) w =
      signValue (reorderingSign (productDegree Γ) ((productOrder (renumberGraph p Γ)).map
        (Sum.map p (oldHalfEdge p Γ))) (productOrder Γ)) *
          wedgeValue ((List.finRange k).map F ++ Γ.edges.map G) w := by
  let U : Type := Fin k ⊕ HalfEdge V Γ.monomial J × HalfEdge V Γ.monomial J
  let parts : U → List (Fin k ⊕ HalfEdge V Γ.monomial J) :=
    Sum.elim (fun a => [Sum.inl a]) fun e => [Sum.inr e.1, Sum.inr e.2]
  let items : List U := (List.finRange k).map Sum.inl ++ Γ.edges.map Sum.inr
  let items' : List U := (List.finRange k).map (Sum.inl ∘ p) ++ (renumberGraph p Γ).edges.map
    fun e => Sum.inr (oldHalfEdge p Γ e.1, oldHalfEdge p Γ e.2)
  have h1 : productOrder Γ = items.flatMap parts := by
    simp only [productOrder, items, parts, List.flatMap_append, List.flatMap_map, Sum.elim_inl,
      Sum.elim_inr, ← List.map_eq_flatMap]
  have h2 : (productOrder (renumberGraph p Γ)).map (Sum.map p (oldHalfEdge p Γ)) =
      items'.flatMap parts := by
    simp only [productOrder, items', parts, List.flatMap_append, List.flatMap_map, comp_apply,
      Sum.elim_inl, Sum.elim_inr, ← List.map_eq_flatMap, List.map_append, List.map_map,
      List.map_flatMap, List.map_cons, List.map_nil]
    rfl
  have hitems : items.Nodup := (List.nodup_flatMap.1 (h1 ▸ nodup_productOrder Γ)).2.imp
    fun {u u'} h e => by
      subst e
      rcases u with a | e <;> exact h List.mem_cons_self List.mem_cons_self
  have hperm : items'.Perm items := by
    refine List.Perm.append ?_ ?_
    · rw [← List.map_map]
      exact (map_finRange_perm p).map _
    · have h := (edges_renumberGraph_perm p Γ).map (Sum.inr : _ → U)
      rwa [List.map_map] at h
  have hdeg : ∀ u ∈ items, Even ((fun u => ((parts u).map (productDegree Γ)).sum) u -
      ((Sum.elim F G u).1 : ℤ)) := fun u hu => by
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hu
      simp [parts, productDegree, hF]
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
      have h := Γ.field_partner (FeynmanGraph.partner_of_mem_edges he).1
      simp only [parts, productDegree, Sum.elim_inr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, hG, h]
      rcases e.1.field with i | i <;> simp [fieldDegree]
  have key := wedgeValue_map_perm _ (fun u hu => hdeg u (hperm.mem_iff.1 hu)) hperm hitems w
  rw [h1, h2, reorderingSign_flatMap _ parts hperm hitems (h1 ▸ nodup_productOrder Γ)]
  simpa [items, items', Function.comp_def] using key

end Supplements
