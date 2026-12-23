/-
The Lee spectral sequence of an oriented link diagram.
-/
import Canon.Homology.SpectralSequence
import Canon.Khovanov.BigradedCohomology
import Canon.Khovanov.Rasmussen
import Canon.Lemmas.Lee.PlanarCube

/-!
# The Lee spectral sequence

Lee's differential on the rational Khovanov chains of a diagram raises the homological degree by
one and never lowers the quantum degree.  The quantum filtration of the chains therefore has a
spectral sequence.  Since the components of the differential shift the quantum degree by `0` and
by `4` only, its pages are usually renumbered: the page `E_k` here is the page with the index `4k`
of the filtration by single steps of the quantum degree.

## Main definitions

* `KhovanovB.leePage D o k i j`: the space `E_k^{i,j}`;
* `KhovanovB.leePageDifferential D o k i j`: the differential `E_k^{i,j} → E_k^{i+1,j+4k}`.
-/

namespace KhovanovB

open Diagram FilteredComplex

/-- The chains of homological degree `i` that are combinations of generators of quantum degree at
least `p`: the term of degree `i` of the quantum filtration of Lee's complex. -/
def qFiltrationDegree (D : PD) (o : D.Orientation) (i p : ℤ) :
    Submodule ℚ (EnhancedState D → ℚ) :=
  qFiltration D o p ⊓ homologicalGrading ℚ D o i

/-- Lee's differential of a diagram squares to zero, the planarity being part of the code. -/
theorem leeDifferential_comp_leeDifferential (D : PD) :
    leeDifferential D ∘ₗ leeDifferential D = 0 := by
  have h := lee_mul_self_of_isPlanar D.isPlanar leeMulCoeff leeComulCoeff (by decide) (by decide)
    (Matrix.of fun x y => (leeIncidence D x y : ℚ)) (fun _ _ => rfl)
  refine LinearMap.ext fun v => ?_
  show Matrix.vecMul (Matrix.vecMul v _) _ = 0
  rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_zero]

/-- The space `E_k^{i,j}` of the Lee spectral sequence of the oriented diagram `(D, o)`, in
homological degree `i` and quantum degree `j`: the term of index `4k` at the filtration degree `j`
of the spectral sequence of Lee's complex with rational coefficients, filtered by quantum degree,
at its chains of homological degree `i`.  In this numbering `E_1` is the rational Khovanov
homology and the differential of `E_k` has bidegree `(1, 4k)`.

See more: manolescu-marengon-knight-move-conjecture p.3
Convention: the page numbered k is the page of index 4k of the filtration by single steps of the quantum degree, whose pages between two consecutive multiples of 4 agree; k = 0 gives the associated graded chains; a diagram is a code `Diagram.PD` with an orientation. -/
def leePage (D : PD) (o : D.Orientation) (k : ℕ) (i j : ℤ) : Type :=
  page (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o (i - 1))
    (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1)) (4 * k) j
deriving AddCommGroup, Module ℚ

/-- The differential `d_k : E_k^{i,j} → E_k^{i+1,j+4k}` of the Lee spectral sequence: the map that
Lee's differential induces on representatives, with the target written in the degree `i + 1`.

See more: manolescu-marengon-knight-move-conjecture p.3
Convention: numbered as `KhovanovB.leePage`; rational coefficients. -/
def leePageDifferential (D : PD) (o : D.Orientation) (k : ℕ) (i j : ℤ) :
    leePage D o k i j →ₗ[ℚ] leePage D o k (i + 1) (j + 4 * k) :=
  (Submodule.mapQ _ _ LinearMap.id (by rw [add_sub_cancel_right]; rfl)) ∘ₗ
    pageDifferential (leeDifferential D) (leeDifferential D) (leeDifferential D)
      (qFiltrationDegree D o (i - 1)) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
      (qFiltrationDegree D o (i + 1 + 1)) (leeDifferential_comp_leeDifferential D)
      (leeDifferential_comp_leeDifferential D) (4 * k) j

end KhovanovB
