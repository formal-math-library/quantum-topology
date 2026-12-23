/-
The faces of all graphs with given numbers of vertices and edges.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace
import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# Collapses in the bulk in total

The faces where graphs with given external fields collapse in the bulk vanish in total if and only
if, for each number of vertices and each number of edges, the sum over all graphs with these does.

* `FieldTheoryResults.BVBFV.ResidualSpace.hiddenFaceTotal_eq_zero_iff_bulkFace`: more than two vertices.
* `FieldTheoryResults.BVBFV.ResidualSpace.twoVertexFacesVanish_iff_sum_bulkFace`: two vertices.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

section Joinings

variable {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} [DecidableEq ι]

open Classical in
/-- The faces of all graphs with `e` edges as a sum over the joinings. -/
theorem sum_collapsedGraphTotal_eq (j e : ℕ) (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (j + 2) × Fin (j + 2))) e,
      ∑ place : Fin w.length → Fin (j + 2),
        collapsedGraphTotal V G j (fun a b => E (a, b)) w place x v =
    ∑ τ : Fin (j + 2) → V.Monomial,
      ∑ Q ∈ Finset.univ.filter (IsJoining V G τ ([] : List (G.variables ι).Point)),
        ∑ σ : {h // Q h = none} → Fin w.length,
          if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
            if internalEdgeCount V G τ [] Q = e then
              ((sortingSign (actionOrder V G τ [] (collapsedRank V G τ [] Q fun h =>
                if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤ) : ℝ) *
                hiddenFaceIntegral V G τ Q x v
            else 0
          else 0 := by
  simp only [collapsedGraphTotal]
  rw [← Finset.sum_product', Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q
  swap
  · simp only [hQ, false_and, if_false, Finset.sum_const_zero]
  have hcount : ∑ z : Fin (j + 2) × Fin (j + 2), edgeMatrix Q z.1 z.2 =
      internalEdgeCount V G τ [] Q :=
    (Fintype.sum_prod_type _).trans (internalEdgeCount_eq_sum hQ).symm
  have hiff : ∀ E : Fin (j + 2) × Fin (j + 2) → ℕ,
      (∀ u u', edgeMatrix Q u u' = E (u, u')) ↔ E = fun z => edgeMatrix Q z.1 z.2 := fun E =>
    ⟨fun h => funext fun z => (h z.1 z.2).symm, fun h u u' => by rw [h]⟩
  simp only [edgeMatrix] at hiff
  rw [if_pos hQ, Finset.sum_product]
  simp only [hQ, true_and, hiff]
  by_cases hN : internalEdgeCount V G τ [] Q = e
  swap
  · simp only [hN, if_false, ite_self, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun E hE => Finset.sum_eq_zero fun p _ => if_neg ?_
    rintro rfl
    exact hN (hcount.symm.trans (Finset.mem_piAntidiag.1 hE).1)
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_piAntidiag.2
    ⟨hcount.trans hN, fun _ _ => Finset.mem_univ _⟩)
    fun E _ hE => Finset.sum_eq_zero fun p _ => if_neg hE]
  simp only [if_true, hN]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : Function.Bijective σ ∧ ∀ g, w.get (σ g) = g.1.field
  swap
  · rw [if_neg hσ]
    exact Finset.sum_eq_zero fun p _ => if_neg fun he => hσ ⟨he.1, he.2.1⟩
  rw [if_pos hσ, Finset.sum_eq_single_of_mem
    (fun b => collapseVertex V G ((Equiv.ofBijective σ hσ.1).symm b).1) (Finset.mem_univ _)
    fun p _ hp => if_neg fun he => hp (funext fun b => (congrArg p
        ((Equiv.ofBijective σ hσ.1).apply_symm_apply b).symm).trans (he.2.2 _))]
  rw [if_pos ⟨hσ.1, hσ.2, fun g => congrArg (collapseVertex V G ·.1)
      ((Equiv.ofBijective σ hσ.1).symm_apply_apply g)⟩]

/-- The coefficients of the total of three and more vertices. -/
theorem coeff_hiddenFaceTotal_succ (j e : ℕ) (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (hiddenFaceTotal V G (j + 1) w x v).coeff e = ((-1) ^ (n + 1) * Complex.I) ^ e *
      ((∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (j + 3) × Fin (j + 3))) e,
        ∑ place : Fin w.length → Fin (j + 3),
          collapsedGraphTotal V G (j + 1) (fun a b => E (a, b)) w place x v : ℝ) : ℂ) := by
  classical
  rw [sum_collapsedGraphTotal_eq, hiddenFaceTotal]
  simp only [Complex.ofReal_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr (Finset.filter_congr fun Q _ =>
    and_iff_left (Or.inl (Nat.le_add_left 1 j))) fun Q _ => Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with hσ hN
  · rw [coeff_hbarMonomial, if_pos (by rw [hN]), hN]
    push_cast
    ring
  · rw [coeff_hbarMonomial, if_neg fun h => hN (by exact_mod_cast h.symm)]
    simp
  · simp

/-- The faces of three and more vertices vanish in total if those with each number of edges do. -/
theorem hiddenFaceTotal_succ_eq_zero_iff (j : ℕ) (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceTotal V G (j + 1) w x v = 0 ↔ ∀ e : ℕ,
      ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (j + 3) × Fin (j + 3))) e,
        ∑ place : Fin w.length → Fin (j + 3),
          collapsedGraphTotal V G (j + 1) (fun a b => E (a, b)) w place x v = 0 := by
  classical
  constructor
  · intro h e
    have h1 := coeff_hiddenFaceTotal_succ (V := V) (G := G) j e w x v
    rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm, mul_eq_zero] at h1
    exact Complex.ofReal_eq_zero.1 (h1.resolve_left (pow_ne_zero _
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) Complex.I_ne_zero)))
  · intro h
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun e => ?_)
    rcases le_or_gt 0 e with he | he
    · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [coeff_hiddenFaceTotal_succ, h N]
      simp
    · rw [hiddenFaceTotal]
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q _ =>
        Finset.sum_eq_zero fun σ _ => ?_
      split_ifs
      · exact (coeff_hbarMonomial _ _ _).trans (if_neg (by omega))
      · rfl

end Joinings

namespace ResidualSpace

variable (W : ResidualSpace P) [Fintype ι] [DecidableEq ι] (V : BFLikeTheory n P.M (1 : ι → ℤ))

/-- The faces of all graphs with `e` edges vanish in total at every point if their collapses do at
every interior point. -/
theorem sum_bulkFace_eq_zero_iff {j : ℕ} (e : ℕ) (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (j + 2) × Fin (j + 2))) e,
        ∑ place : Fin w.length → Fin (j + 2), W.bulkFace V (fun a b => E (a, b)) w place x v = 0 ↔
      ((𝓡∂ (n + 1)).IsInteriorPoint x →
        ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (j + 2) × Fin (j + 2))) e,
          ∑ place : Fin w.length → Fin (j + 2), collapsedGraphTotal V.toInteraction W.gaugeData j
            (fun a b => E (a, b)) w place x v = 0) := by
  by_cases hx : (𝓡∂ (n + 1)).IsInteriorPoint x
  · simp only [W.bulkFace_eq_collapsedGraphTotal V _ w _ hx v, ← Finset.mul_sum, mul_eq_zero,
      pow_eq_zero_iff', chartSign_ne_zero x, false_and, false_or, hx, true_imp_iff]
  · exact iff_of_true (Finset.sum_eq_zero fun E _ => Finset.sum_eq_zero fun place _ =>
      W.bulkFace_of_not_isInteriorPoint V _ w place hx v) fun h => absurd h hx

/-- **The faces of more than two vertices vanish in total** if and only if, for each number of
vertices, each number of edges and all external fields, those of all graphs with these do. -/
theorem hiddenFaceTotal_eq_zero_iff_bulkFace :
    (∀ (j : ℕ) (w : List (ι ⊕ ι)) (x : P.M), (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        hiddenFaceTotal V.toInteraction W.gaugeData (j + 1) w x v = 0) ↔
      ∀ (j e : ℕ) (w : List (ι ⊕ ι)) (x : P.M) (q : ℕ)
        (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (j + 3) × Fin (j + 3))) e,
          ∑ place : Fin w.length → Fin (j + 3),
            W.bulkFace V (j := j + 1) (fun a b => E (a, b)) w place x v = 0 := by
  simp only [W.sum_bulkFace_eq_zero_iff V, hiddenFaceTotal_succ_eq_zero_iff]
  exact ⟨fun h j e w x q v hx => h j w x hx q v e, fun h j w x hx q v e => h j e w x q v hx⟩

/-- **The faces of two vertices vanish in total** if and only if, for each number of edges and all
external fields, those of all graphs with these do. -/
theorem twoVertexFacesVanish_iff_sum_bulkFace :
    TwoVertexFacesVanish V.toInteraction W.gaugeData ↔
      ∀ (e : ℕ) (w : List (ι ⊕ ι)) (x : P.M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2 × Fin 2)) e,
          ∑ place : Fin w.length → Fin 2, W.bulkFace V (fun a b => E (a, b)) w place x v = 0 := by
  have h : ∀ (e : ℕ) (w : List (ι ⊕ ι)) (x : P.M) (q : ℕ)
      (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), edgesTotal V.toInteraction W.gaugeData w x v e =
        ∑ E ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2 × Fin 2)) e,
          ∑ place : Fin w.length → Fin 2, collapsedGraphTotal V.toInteraction W.gaugeData 0
            (fun a b => E (a, b)) w place x v := fun e w x q v =>
    (edgesTotal_eq w x v e).trans (sum_collapsedGraphTotal_eq 0 e w x v).symm
  simp only [W.sum_bulkFace_eq_zero_iff V, TwoVertexFacesVanish, twoVertexFaceTotal_eq_zero_iff, h]
  exact ⟨fun h e w x q v hx => h w x hx q v e, fun h w x hx q v e => h e w x q v hx⟩

end ResidualSpace

end FieldTheoryResults.BVBFV
