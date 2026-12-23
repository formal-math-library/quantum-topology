import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Canon.Topology.VectorBundle.StringStructure
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The J-map and the Arf invariant in the stable stems

## Main definitions

* `Matrix.specialOrthogonalGroup.unstableJ`: the based homeomorphism of `Sᵐ` given by an element
  of `SO(m)`, the unstable J-map.
* `LinearMap.BilinForm.QuadraticRefinement`: a quadratic form over `ℤ/2` with a given polar form.
* `QuadraticMap.arf`: the Arf invariant of a quadratic form on a finite `ℤ/2`-vector space.
-/

open OnePoint Matrix

noncomputable section

namespace Matrix.specialOrthogonalGroup

/-- The linear homeomorphism `v ↦ A v` of `ℝᵐ` defined by `A ∈ SO(m)`, with inverse `v ↦ Aᵀ v`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §11.11, prose (p. 500).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.2.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Chapter 11, §6.2, before (130).
Catalogue: ht-def-j-homomorphism-2. -/
def toHomeomorph {m : ℕ} (A : specialOrthogonalGroup (Fin m) ℝ) :
    (Fin m → ℝ) ≃ₜ (Fin m → ℝ) where
  toFun v := A.1 *ᵥ v
  invFun v := star A.1 *ᵥ v
  left_inv v := by
    change star A.1 *ᵥ (A.1 *ᵥ v) = v
    rw [mulVec_mulVec, mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp A.2).1,
      one_mulVec]
  right_inv v := by
    change A.1 *ᵥ (star A.1 *ᵥ v) = v
    rw [mulVec_mulVec, mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp A.2).1,
      one_mulVec]
  continuous_toFun := continuous_const.matrix_mulVec continuous_id
  continuous_invFun := continuous_const.matrix_mulVec continuous_id

/-- The unstable J-map `J_m : SO(m) → ΩᵐSᵐ`: an orientation-preserving isometry `A` of `ℝᵐ` goes to
its one-point compactification `A⁺ : Sᵐ → Sᵐ`, a based homeomorphism of degree `+1` (before the
loop sum with a fixed degree `-1` map that moves it to the base component).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §11.11, prose (p. 500).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.2.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Chapter 11, §6.2, before (130).
Catalogue: ht-def-j-homomorphism-2. -/
def unstableJ (m : ℕ) (A : specialOrthogonalGroup (Fin m) ℝ) : sphere m ≃ₜ sphere m :=
  (toHomeomorph A).onePointCongr

/-- `J_m(A)` is `v ↦ A v` away from `∞`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §11.11, prose (p. 500).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.2.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Chapter 11, §6.2, before (130).
Catalogue: ht-def-j-homomorphism-2. -/
@[simp]
lemma unstableJ_coe (m : ℕ) (A : specialOrthogonalGroup (Fin m) ℝ) (v : Fin m → ℝ) :
    unstableJ m A (v : OnePoint (Fin m → ℝ)) = ((A.1 *ᵥ v : Fin m → ℝ) : OnePoint (Fin m → ℝ)) :=
  rfl

/-- `J_m(A)` fixes the basepoint `∞`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §11.11, prose (p. 500).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.2.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Chapter 11, §6.2, before (130).
Catalogue: ht-def-j-homomorphism-2. -/
@[simp]
lemma unstableJ_infty (m : ℕ) (A : specialOrthogonalGroup (Fin m) ℝ) :
    unstableJ m A (∞ : OnePoint (Fin m → ℝ)) = ∞ :=
  rfl

end Matrix.specialOrthogonalGroup

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A quadratic refinement of a bilinear form `b` over `ℤ/2`: a quadratic form `q` whose polar
form is `b`, i.e. `q (x + y) = q x + q y + b x y`. This is the algebraic kind of object to which
the form `φ` of a stably framed surface belongs, with `b` the cup product on `H¹(Σ; ℤ/2)`; the
surface and its framing are not part of this structure.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §2, prose (p. 285).
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
structure QuadraticRefinement (b : LinearMap.BilinForm (ZMod 2) V) where
  /-- The quadratic form `q`. -/
  toQuadraticForm : QuadraticForm (ZMod 2) V
  /-- Its polar form `(x, y) ↦ q (x + y) - q x - q y` is `b`. -/
  polarBilin_eq : toQuadraticForm.polarBilin = b

end LinearMap.BilinForm

namespace QuadraticMap

/-- The Arf invariant of a quadratic form `q` on a finite `ℤ/2`-vector space: the value `q` takes
on the majority of vectors (`1` exactly when `q x = 1` for more than half of the `x`, and `0`
otherwise, also when the two values are taken equally often). On the hyperbolic plane it is
the product `q(a) q(b)` over the standard symplectic basis (`arf_hyperbolic_refinement` in the
tests).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §2, prose (p. 285).
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
def arf {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (q : QuadraticForm (ZMod 2) V) : ZMod 2 :=
  if (Finset.univ.filter fun x => q x = 0).card < (Finset.univ.filter fun x => q x = 1).card then 1
  else 0

end QuadraticMap

end
