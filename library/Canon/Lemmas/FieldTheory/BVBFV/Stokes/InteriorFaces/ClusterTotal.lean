/-
The total of the collapses with given external fields.
-/
import Canon.FieldTheory.BVBFV.Collapse

/-!
# The total of the collapses with given external fields

All subgraphs on given numbers of collapsing vertices and external fields cancel: those with at
least three vertices or two edges as the hidden faces vanish, the others by the master equation.

## Main definitions

* `BVBFV.clusterTerm`: the contribution of a numbered subgraph.

## Main results

* `BVBFV.sum_clusterTerm_eq_zero`: **the total vanishes.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)

open Classical in
/-- The contribution of a subgraph with numbered external insertions to the faces at an interior
point, on vectors of the standard basis. -/
def clusterTerm {j r : ℕ} (τ'' : Fin (j + 2) → V.Monomial)
    (Q : HalfEdge V G τ'' ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ'' ([] : List (G.variables ι).Point)))
    (σ : {h // Q h = none} → Fin r) (p : M) {q : ℕ} (i : Fin q → Fin (n + 1)) :
    LaurentPolynomial ℂ :=
  hbarMonomial
    (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ'' [] Q *
      (((sortingSign (actionOrder V G τ'' []
        (collapsedRank V G τ'' [] Q fun h =>
          if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
      (hiddenFaceIntegral V G τ'' Q p
        (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) : ℂ))
    (internalEdgeCount V G τ'' [] Q)

variable {V G} [Fintype ι] [DecidableEq ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
open Classical in
/-- **The collapses with given external fields cancel in total**, given that the hidden faces of
this number of vertices vanish and that two vertices joined by at most one edge cancel. -/
theorem sum_clusterTerm_eq_zero {j : ℕ} (hhidden : ∀ (w : List (ι ⊕ ι)) (x : M),
      (𝓡∂ (n + 1)).IsInteriorPoint x → ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        hiddenFaceTotal V G j w x v = 0) {p : M}
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) {q : ℕ} (i : Fin q → Fin (n + 1))
    (hsingle : ∀ w : List (ι ⊕ ι), (∑ τ'' : Fin (0 + 2) → V.Monomial,
      ∑ Q ∈ Finset.univ.filter (fun Q => IsJoining V G τ'' ([] : List (G.variables ι).Point) Q ∧
          internalEdgeCount V G τ'' [] Q < 2),
        ∑ σ : {h // Q h = none} → Fin w.length,
          if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
            clusterTerm V G τ'' Q σ p i
          else 0) = 0)
    {r : ℕ} (w : Fin r → ι ⊕ ι) :
    (∑ τ'' : Fin (j + 2) → V.Monomial,
      ∑ Q ∈ Finset.univ.filter (IsJoining V G τ'' ([] : List (G.variables ι).Point)),
        ∑ s : {h // Q h = none} ≃ Fin r,
          if ∀ g, w (s g) = g.1.field then clusterTerm V G τ'' Q s p i else 0) = 0 := by
  have hlen : (List.ofFn w).length = r := List.length_ofFn
  have hswitch : ∀ (τ'' : Fin (j + 2) → V.Monomial)
      (Q : HalfEdge V G τ'' ([] : List (G.variables ι).Point) →
        Option (HalfEdge V G τ'' ([] : List (G.variables ι).Point))),
      (∑ s : {h // Q h = none} ≃ Fin r,
        if ∀ g, w (s g) = g.1.field then clusterTerm V G τ'' Q s p i else 0) =
      ∑ σ : {h // Q h = none} → Fin (List.ofFn w).length,
        if Function.Bijective σ ∧ ∀ h, (List.ofFn w).get (σ h) = h.1.field then
          clusterTerm V G τ'' Q σ p i
        else 0 := by
    intro τ'' Q
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun s _ => Fin.cast hlen.symm ∘ s)
      (fun σ hσ => (Equiv.ofBijective σ (Finset.mem_filter.1 hσ).2.1).trans (finCongr hlen))
      (fun s hs => ?_) (fun σ hσ => ?_) (fun s _ => ?_) (fun σ _ => ?_) (fun s _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨(finCongr hlen.symm).bijective.comp s.bijective,
        fun h => by simpa [List.get_ofFn] using hs h⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact fun g => (List.get_ofFn w (σ g)).symm.trans (hσ.2 g)
    · exact Equiv.ext fun g => Fin.ext rfl
    · exact funext fun g => Fin.ext rfl
    · simp only [clusterTerm, Function.comp_apply, Fin.val_cast]
  simp only [hswitch]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h := hhidden (List.ofFn w) p hp q
      fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)
    refine Eq.trans ?_ ((congrArg₂ (· + ·) h (hsingle (List.ofFn w))).trans (add_zero 0))
    simp only [hiddenFaceTotal, clusterTerm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ'' _ => ?_
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun Q h1 h2 => by
      simp only [Finset.mem_filter] at h1 h2; omega)]
    refine Finset.sum_congr (Finset.ext fun Q => ?_) fun Q _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hQ
      rcases lt_or_ge (internalEdgeCount V G τ'' [] Q) 2 with h | h
      · exact Or.inr ⟨hQ, h⟩
      · exact Or.inl ⟨hQ, Or.inr h⟩
    · rintro (h | h) <;> exact h.1
  · refine Eq.trans ?_ (hhidden (List.ofFn w) p hp q
      fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a))
    rw [hiddenFaceTotal]
    refine Finset.sum_congr rfl fun τ'' _ => Finset.sum_congr (Finset.filter_congr fun Q _ =>
      (and_iff_left (Or.inl hj)).symm) fun Q _ => rfl

end BVBFV
