import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.Examples.PointDual

/-!
# The conditions of an orbifold datum for points on lines

The decorated duals in the conditions of an orbifold datum, in the computable form.
-/

noncomputable section

namespace DefectTQFT.PointModel

open StratifiedComplex Finset

variable {q : Bool}

theorem sphereComplex_eq (A : OrbifoldLabels pointData) (ε : ℤˣ) :
    A.sphereComplex ε = A.dualComplex 0 (simplexBoundaryBall 1 univ) (boundarySign ε) := by
  rw [OrbifoldLabels.sphereComplex]
  congr 1
  funext s
  rw [boundarySign, sort_eq_listing]

theorem seamComplex_eq (A : OrbifoldLabels pointData) (S : Finset (Fin 3)) (ε : ℤˣ) :
    A.seamComplex S ε = A.dualComplex 1 (simplexBoundarySeam 1 S) (endSign S ε) := by
  rw [OrbifoldLabels.seamComplex]
  congr 1
  funext f
  rw [endSign, seamSign, sort_eq_listing, sort_eq_listing]

theorem ballComplex_eq (A : OrbifoldLabels pointData) (S : Finset (Fin 3)) (ε : ℤˣ) :
    A.ballComplex S ε = A.dualComplex 0 (simplexBoundaryBall 1 S) (boundarySign ε) := by
  rw [OrbifoldLabels.ballComplex]
  congr 1
  funext s
  rw [boundarySign, sort_eq_listing]

/-- The dual of the boundary of the triangle is modelled on the data. -/
theorem isModelledAt_sphere (ε : ℤˣ) {v : ℕ}
    (hv : v ∈ ((lineTuple true q).sphereComplex ε).vertices) :
    StratifiedComplex.IsModelledAt pointData.adjacency ((lineTuple true q).sphereComplex ε) v := by
  rw [sphereComplex_eq] at hv ⊢
  exact isModelledAt_boundary ε hv

/-- With the second label on lines the first edge's middle has no neighbourhood of the data. -/
theorem not_isModelledAt_sphere (ε : ℤˣ) :
    ¬ StratifiedComplex.IsModelledAt pointData.adjacency
      ((lineTuple false).sphereComplex ε) 3 := by
  rw [sphereComplex_eq]
  exact not_isModelledAt_boundary ε

/-- A side that ends on the common boundary is a bordism to it from any empty manifold. -/
theorem exists_bordism_seam {S S₁ : Finset (Fin 3)} {ε ε₁ : ℤˣ} (h : EndsAt S ε S₁ ε₁)
    (M : DefectObj pointData) (hM : M.complex.vertices = ∅) :
    ∃ B : DefectBordism M (objOf ((lineTuple true q).seamComplex S ε)),
      B.complex = (lineTuple true q).ballComplex S₁ ε₁ ∧ B.outMap = id := by
  rw [seamComplex_eq, ballComplex_eq]
  exact exists_bordism_of_endsAt h (fun _ => Iff.rfl) M hM

end DefectTQFT.PointModel
