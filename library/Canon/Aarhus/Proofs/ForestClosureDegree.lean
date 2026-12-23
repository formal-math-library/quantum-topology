import Canon.Bridge.Proofs.Jacobi.Trivalent
import Canon.Aarhus.Proofs.JacobiIota
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaDegree

/-!
# The degree of the values of `j_n`

The map `j_n` lowers the degree of a diagram on `k` components by `n k`, so in the algebra
truncated above degree `n` only the degrees up to `n (k + 1)` of a series are seen.

## Main results

* `LMO.mk_jValue_eq_zero`: the class of the value vanishes above that degree.
* `LMO.mk_jMap_eq_zero`: the same for the elements of the part of one degree.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {k : ℕ}

/-- The value has the vertices of the diagram and of the forests. -/
theorem legged_jValue_mem_vertexPart (δ : R) (n : ℕ) (D : TangleDiagram (Fin k)) :
    Space.legged R Empty (jValue R δ n D) ∈
      vertexPart R Empty (Fintype.card D.V + ∑ i, (D.numLegs i - 2 * n)) := by
  rw [jValue, LinearEquiv.apply_symm_apply]
  refine pairCls_mem_vertexPart _ ?_ (mapLegsCls_mem_vertexPart _
    (familyCls_mem_vertexPart _ _ _ fun i => Canon.FiniteType.LMO.forest_mem_vertexPart n _))
  rw [Space.legged_cls]
  exact cls_mem_vertexPart _ rfl

/-- Above degree `n (k + 1)` the value vanishes in the truncated algebra. -/
theorem mk_jValue_eq_zero (δ : R) (n : ℕ) (D : TangleDiagram (Fin k))
    (h : n * (k + 1) < D.degree) : Space.Truncated.mk R n (jValue R δ n D) = 0 := by
  apply (Space.truncatedEquiv R n).injective
  rw [Space.truncatedEquiv_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  refine TrivalentSpace.ofLegged_mem_degreeGTIdeal ?_ (legged_jValue_mem_vertexPart δ n D)
  have hL : Fintype.card D.L = ∑ i, D.numLegs i := by
    rw [← Fintype.card_congr D.legPlaces, Fintype.card_sigma]
    simp
  have hd : D.degree = (Fintype.card D.V + Fintype.card D.L) / 2 := rfl
  have hle : ∑ i, D.numLegs i ≤
      (∑ i, (D.numLegs i - 2 * n)) + ∑ _i : Fin k, 2 * n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le_tsub_add
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  rw [hd, hL, Nat.mul_succ] at h
  rw [show k * (2 * n) = 2 * (n * k) by ring] at hle
  omega

/-- Above degree `n (k + 1)` the map `j_n` vanishes in the truncated algebra. -/
theorem mk_jMap_eq_zero {κ : Fin k → SiteKind} (δ : R) (n : ℕ)
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle) {d : ℕ} (hd : n * (k + 1) < d)
    {x : TangleSpace R κ} (hx : x ∈ TangleSpace.degreePart R κ d) :
    Space.Truncated.mk R n (jMap R κ δ n hκ x) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    rw [show jMap R κ δ n hκ (TangleSpace.of R κ D) = jValue R δ n D from TangleSpace.lift_of ..]
    exact mk_jValue_eq_zero δ n D (hD ▸ hd)
  · rw [map_zero, map_zero]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb, add_zero]
  · intro r a _ ha
    rw [map_smul, map_smul, ha, smul_zero]

end LMO

end
