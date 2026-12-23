/-
The faces in the interior of a single graph.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Vanishing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.MasterFaces

/-!
# The faces in the interior of a single graph

The face where a cluster of vertices of a graph meets at an interior point is an integral of fibre
integrals of the cluster.  If these vanish, as they do one by one in BF theory, the face does.

## Main results

* `BVBFV.interiorClusterFace_eq_zero`: the integrand of the face.
* `BVBFV.graphFaceValue_eq_zero_of_integral`: **the face.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {K j o : ℕ} {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point}
  {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- **The face of a cluster without fibre integrals** has the integrand zero. -/
theorem interiorClusterFace_eq_zero (hG : IsStokesGaugeData P G) (hΓ : IsGraph V G τ l Γ)
    (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {x' : Fin (o + 1) → P.M} {y : Fin (boundaryCount G l) → P.N}
    (h : ∀ (τ : Fin (j + 2) → V.Monomial) (Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))),
      IsJoining V G τ ([] : List (G.variables ι).Point) Q → ∀ (q : ℕ)
        (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), hiddenFaceIntegral V G τ Q (x' 0) v = 0)
    (hx : Injective x') (hy : Injective y) (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    (v : Fin ((o + 1) * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n (o + 1) (boundaryCount G l)) :
    interiorClusterFace e P.orientation (valueList G (graphPointFactors Γ)) x' y v = 0 := by
  classical
  let s : {g // innerJoins e Γ g = none} ≃ Fin _ := Fintype.equivFin _
  have hQ := isJoining_innerJoins e hΓ
  obtain ⟨q, coef, hc⟩ := exists_isFaceCoefficient (m := boundaryCount G l) j
    (outerForms (fun i => (s.symm i).1.field) (outerJoins e s Γ) x' y) v
  have key := graphSign_mul_interiorClusterFace_glue e hG s hQ (fun g => by simp)
    (isOuterGraph_outerJoins e s hΓ rfl) hx hy hint v (fun L => rfl) hc
  rw [glueGraph_outerJoins e s hΓ rfl, Finset.sum_eq_zero fun i _ => by
    rw [h _ _ hQ, mul_zero, mul_zero]] at key
  exact (mul_eq_zero.1 key).resolve_left (left_ne_zero_of_mul_eq_one (signValue_mul_self _))

/-- **The face of a graph where more than two vertices meet at an interior point** is zero if all
fibre integrals of as many vertices are. -/
theorem graphFaceValue_eq_zero_of_integral (hG : IsStokesGaugeData P G)
    (h : ∀ (j : ℕ) (x : P.M), (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (τ : Fin (j + 1 + 2) → V.Monomial) Q,
        IsJoining V G τ ([] : List (G.variables ι).Point) Q →
          ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
            hiddenFaceIntegral V G τ Q x v = 0)
    (hΓ : IsGraph V G τ l Γ) (T : InteriorStratum K) (hT : 2 < T.1.card) :
    graphFaceValue Γ (Sum.inr T) = 0 := by
  have hj : T.1.card - 2 = T.1.card - 3 + 1 := by omega
  refine mul_eq_zero_of_right _ ((configurationIntegral_congr (F' := fun _ _ _ => (0 : ℂ))
    fun x y hx hy hint w => ?_).2.trans (by simp [configurationIntegral, configurationIntegrand]))
  rw [interiorClusterFace_eq_zero hG hΓ T.points (hj ▸ h (T.1.card - 3) (x 0) (hint 0)) hx hy hint]
  simp

end BVBFV
