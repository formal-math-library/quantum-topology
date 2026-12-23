/-
Feynman graphs without boundary vertices with their vertices renumbered.
-/
import Canon.Lemmas.FieldTheory.BVBFV.RenumberedGraph
import Canon.FieldTheoryResults.BVBFV.BulkFace

/-!
# Renumbering the vertices of a Feynman graph without boundary vertices

The action has total degree `d = n + 1` at each vertex of a Feynman graph.  So renumbering the
vertices by a permutation `p` multiplies the product of the coefficients and edges of a graph, with
its Koszul sign, by `sgn p ^ d`.

## Main results

* `Supplements.sum_relabelGraph`: sums over all graphs.
* `Supplements.sign_mul_wedgeValue_relabelGraph`: **the product of a graph.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open BVBFV FieldTheoryResults.BVBFV

variable {n k m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {V : BFLikeTheory n M (1 : ι → ℤ)}

/-- The half-edges of graphs without boundary vertices. -/
abbrev BulkHalfEdge (τ : Fin k → V.Monomial) : Type :=
  FeynmanGraph.HalfEdge V τ (![] : Fin 0 → Bool × List ι)

/-- A graph without boundary vertices with its vertices renumbered. -/
abbrev relabelGraph (p : Equiv.Perm (Fin k)) (Γ : BulkGraph V k) : BulkGraph V k :=
  renumberGraph p Γ

variable (p : Equiv.Perm (Fin k)) (Γ : BulkGraph V k)

variable {p Γ} in
theorem bulkVertex_oldHalfEdge (h) :
    Γ.vertex (oldHalfEdge p Γ h) = p ((relabelGraph p Γ).vertex h) := by
  rcases h with h | h
  exacts [rfl, h.1.elim0]

/-- The leaves of the old graph. -/
def oldLeaf : {h // (relabelGraph p Γ).partner h = none} ≃ {h // Γ.partner h = none} :=
  (oldHalfEdge p Γ).subtypeEquiv fun _ => by
    rw [partner_oldHalfEdge]
    exact Option.map_eq_none_iff.symm

/-- **Sums over graphs** after renumbering the vertices. -/
theorem sum_relabelGraph (F : (Γ : BulkGraph V k) → (Fin m ≃ {h // Γ.partner h = none}) → ℝ) :
    ∑ Γ : BulkGraph V k, ∑ σ : Fin m ≃ {h // Γ.partner h = none}, F Γ σ =
      ∑ Γ : BulkGraph V k, ∑ σ : Fin m ≃ {h // Γ.partner h = none},
        F (relabelGraph p Γ) (σ.trans (oldLeaf p Γ).symm) := by
  classical
  refine ((Equiv.ofBijective _ (Finite.injective_iff_bijective.1
    (renumberGraph_injective p))).sum_comp _).symm.trans (Finset.sum_congr rfl fun Γ _ => ?_)
  exact ((Equiv.equivCongr (Equiv.refl _) (oldLeaf p Γ).symm).sum_comp
    fun σ => F (relabelGraph p Γ) σ).symm

/-- The factors of the action at a vertex. -/
def vertexFactors (τ : Fin k → V.Monomial) (a : Fin k) : List (Fin k ⊕ BulkHalfEdge τ) :=
  Sum.inl a :: (FeynmanGraph.halfEdgesAt V τ _ (Sum.inl a)).map Sum.inr

/-- The total degree of the factors at a vertex is the dimension. -/
theorem sum_vertexFactors (a : Fin k) :
    ((vertexFactors Γ.monomial a).map (productDegree Γ)).sum = (n + 1 : ℕ) := by
  have h : ∀ i : ι ⊕ ι, fieldDegree n i = shiftedDegree n 1 i := by
    rintro (i | i) <;> rfl
  rw [vertexFactors, List.map_cons, List.sum_cons, Nat.cast_succ, ← V.degree_eq (Γ.monomial a),
    Fin.sum_univ_def]
  simp only [← h, FeynmanGraph.halfEdgesAt, List.map_map]
  rfl

/-- **The product of a graph** after renumbering its vertices. -/
theorem sign_mul_wedgeValue_relabelGraph {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Fin k → HomForm W} (hF : ∀ a, (F a).1 = V.coeffDegree (Γ.monomial a))
    {G : BulkHalfEdge Γ.monomial × BulkHalfEdge Γ.monomial → HomForm W} (hG : ∀ e, (G e).1 = n)
    (σ : Fin m ≃ {h // Γ.partner h = none}) {N : ℕ} (w : Fin N → W) :
    signValue ((relabelGraph p Γ).sign (σ.trans (oldLeaf p Γ).symm)) *
      wedgeValue ((List.finRange k).map (F ∘ p) ++ (relabelGraph p Γ).edges.map
        fun e => G (oldHalfEdge p Γ e.1, oldHalfEdge p Γ e.2)) w =
    signValue (Equiv.Perm.sign p ^ (n + 1) * Γ.sign σ) *
      wedgeValue ((List.finRange k).map F ++ Γ.edges.map G) w := by
  let ψ := Sum.map p (oldHalfEdge p Γ)
  have hψ : Injective ψ := p.injective.sumMap (Equiv.injective _)
  let A := (List.finRange k).flatMap (vertexFactors Γ.monomial)
  let A' := ((List.finRange k).map p).flatMap (vertexFactors Γ.monomial)
  let P' := (productOrder (relabelGraph p Γ)).map ψ
  let L : List (Fin k ⊕ BulkHalfEdge Γ.monomial) := (List.finRange m).map fun q => Sum.inr (σ q).1
  have hs : Γ.sign σ = reorderingSign (productDegree Γ) A (productOrder Γ ++ L) := rfl
  have hs' : (relabelGraph p Γ).sign (σ.trans (oldLeaf p Γ).symm) =
      reorderingSign (productDegree Γ) A' (P' ++ L) := by
    have h1 : A' =
        ((List.finRange k).flatMap (vertexFactors (relabelGraph p Γ).monomial)).map ψ := by
      simp only [A', List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun a _ => ?_
      simp only [vertexFactors, FeynmanGraph.halfEdgesAt, List.map_cons, List.map_map]
      rfl
    have h2 : L = ((List.finRange m).map fun q =>
        (Sum.inr ((σ.trans (oldLeaf p Γ).symm) q).1 : Fin k ⊕ BulkHalfEdge _)).map ψ := by
      rw [List.map_map]
      exact List.map_congr_left fun q _ => congrArg Sum.inr
        (congrArg Subtype.val ((oldLeaf p Γ).apply_symm_apply (σ q))).symm
    rw [h1, h2, ← List.map_append, reorderingSign_map _ hψ]
    refine congrArg (fun d => reorderingSign d _ _) (funext fun x => ?_)
    rcases x with a | h
    · rfl
    · exact congrArg (fieldDegree n) (field_oldHalfEdge h).symm
  have hL : L.Perm (Γ.leaves.map Sum.inr) := by
    have h : ((List.finRange m).map fun q => (σ q).1).Perm Γ.leaves := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).map
        (Subtype.val_injective.comp σ.injective)) (Γ.nodup_halfEdges.filter _)).2 fun h => ?_
      rw [List.mem_map, List.mem_filter, Option.isNone_iff_eq_none]
      exact ⟨fun ⟨q, _, hq⟩ => ⟨Γ.mem_halfEdges h, hq ▸ (σ q).2⟩, fun ⟨_, hh⟩ =>
        ⟨σ.symm ⟨h, hh⟩, List.mem_finRange _, congrArg Subtype.val (σ.apply_symm_apply ⟨h, hh⟩)⟩⟩
    have h' := h.map (Sum.inr : _ → Fin k ⊕ BulkHalfEdge Γ.monomial)
    rwa [List.map_map] at h'
  have hA : A.Perm (productOrder Γ ++ L) := by
    refine ((List.map_append_flatMap_perm _ _ _).symm.trans (List.Perm.of_eq ?_)).trans
      (productOrder_append_perm Γ hL).symm
    rw [FeynmanGraph.halfEdges, List.finRange_zero, List.map_nil, List.append_nil, List.flatMap_map,
      List.map_flatMap]
  have hA' : A'.Perm A := (map_finRange_perm p).flatMap_right _
  have hn : (productOrder Γ ++ L).Nodup :=
    (productOrder_append_perm Γ hL).nodup_iff.2 (nodup_map_halfEdges Γ)
  have hP : P'.Perm (productOrder Γ) := productOrder_renumberGraph_perm p Γ
  have h1 : reorderingSign (productDegree Γ) A' A = Equiv.Perm.sign p ^ (n + 1) :=
    reorderingSign_flatMap_perm p _ (sum_vertexFactors Γ) (hA.nodup_iff.2 hn)
  have h2 := reorderingSign_parts (productDegree Γ) (R := []) (C := []) hn
    ((List.Perm.of_eq (List.append_nil A)).trans hA) hA' hP (List.Perm.refl L)
  rw [List.nil_append, List.append_nil, List.append_nil, h1,
    reorderingSign_self _ hn.of_append_right, mul_one] at h2
  have h3 : ∀ a s r : ℤˣ, a * s * r * s = a * r := fun a s r => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [hs, hs', h2, wedgeValue_renumberGraph p Γ hF hG, ← mul_assoc, ← signValue_mul, h3]

end Supplements
