import Canon.Lemmas.Skein.ChekhovFock
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Canon.Other.Proofs.Skein.ChekhovFock.Algebra
import Canon.Skein.ChekhovFock

/-!
# The edge form of a labelling and gluing data with the same sides

## Main results

* `Export.edgeForm_eq_dotProduct_skewAdjacency`.
-/

noncomputable section

namespace Export

/-- The edge form of a labelling is the pairing by the skew adjacency matrix of gluing data with
the same sides. -/
theorem edgeForm_eq_dotProduct_skewAdjacency {E F E' F' : Type*} [Fintype E] [Fintype F]
    [Fintype F'] (G : Canon.TriangleGluing E F) {side : F' → Fin 3 → E'} (eE : E ≃ E')
    (eF : F ≃ F') (h : ∀ f k, eE (G.side f k) = side (eF f) k) (a b : E → ℤ) :
    Surface.edgeForm side (a ∘ eE.symm) (b ∘ eE.symm) =
      dotProduct a (G.skewAdjacency.mulVec b) := by
  classical
  have hside : ∀ f k, eE.symm (side (eF f) k) = G.side f k := fun f k => by
    rw [← h, eE.symm_apply_apply]
  have hcard : ∀ i j, (G.cornerCount i j : ℤ) = ∑ f : F, ∑ k : Fin 3,
      (if G.side f (k + 1) = i then 1 else 0) * (if G.side f k = j then (1 : ℤ) else 0) :=
    fun i j => by
      simp only [ite_zero_mul_ite_zero, mul_one]
      rw [← Fintype.sum_prod_type', Finset.sum_boole, Canon.TriangleGluing.cornerCount,
        Set.ncard_eq_toFinset_card']
      congr 2
      ext x
      simp
  have expand : ∀ x y : E → ℤ, ∑ i, ∑ j, x i * y j * (G.cornerCount i j : ℤ) =
      ∑ f : F, ∑ k : Fin 3, x (G.side f (k + 1)) * y (G.side f k) := fun x y => by
    simp only [hcard, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_ite]
  simp only [Surface.edgeForm, AddMonoidHom.mk'_apply, Function.comp_apply]
  rw [← eF.sum_comp]
  simp only [hside, Finset.sum_sub_distrib]
  rw [← expand a b, ← show ∑ i, ∑ j, a i * b j * (G.cornerCount j i : ℤ) =
    ∑ f : F, ∑ k : Fin 3, a (G.side f k) * b (G.side f (k + 1)) from ?_]
  · simp only [dotProduct, Matrix.mulVec, Canon.TriangleGluing.skewAdjacency, Matrix.of_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm, ← Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ =>
      mul_comm (b (G.side f (k + 1))) (a (G.side f k)), ← expand b a]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Export

end
