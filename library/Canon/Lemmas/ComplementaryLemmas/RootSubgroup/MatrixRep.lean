import Canon.Lemmas.ComplementaryLemmas.RootSubgroup.Expansion
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Representations by matrices

A representation of an affine group scheme `G` on `kⁿ` is a homomorphism from the points of `G` to
invertible matrices, natural in the ring of values.

## Main definitions and results

* `matrixRep`: the representation on `kⁿ` with given matrices.
* `coords_act_matrixRep`: a point acts on a vector by its matrix.
-/

universe u

open CategoryTheory TensorProduct HopfAlgebra AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace ComplementaryLemmas.RootSubgroup

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : Type u}
  [Fintype n] [DecidableEq n]

variable (k n) in
/-- The base change of `kⁿ` to `R` is `Rⁿ`. -/
abbrev coords (R : Type u) [CommRing R] [Algebra k R] : R ⊗[k] (n → k) ≃ₗ[R] (n → R) :=
  TensorProduct.piScalarRight k R R n

variable (k) in
/-- The endomorphism of the base change of `kⁿ` with a given matrix. -/
def matrixEnd (R : Type u) [CommRing R] [Algebra k R] :
    Matrix n n R →* Module.End R (R ⊗[k] (n → k)) where
  toFun A := (coords k n R).symm ∘ₗ Matrix.toLin' A ∘ₗ (coords k n R).toLinearMap
  map_one' := by
    ext
    simp
  map_mul' A B := by
    refine LinearMap.ext fun x => (coords k n R).injective ?_
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Module.End.mul_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

lemma coords_matrixEnd (R : Type u) [CommRing R] [Algebra k R] (A : Matrix n n R)
    (x : R ⊗[k] (n → k)) :
    coords k n R (matrixEnd k R A x) = A.mulVec (coords k n R x) := by
  simp only [matrixEnd, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply]

/-- The endomorphism of a matrix commutes with changes of the ring. -/
lemma matrixEnd_map {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (A : Matrix n n R) :
    matrixEnd k S (A.map φ) = Module.End.baseChangeAlgHom φ (matrixEnd k R A) := by
  have hφ (y : R ⊗[k] (n → k)) (i : n) :
      coords k n S (φ.toLinearMap.rTensor _ y) i = φ (coords k n R y i) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul r v => simp [piScalarRightHom_tmul]
  refine LinearMap.ext fun x => (coords k n S).injective ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s v =>
    have h : (s ⊗ₜ[k] v) = s • ((1 : S) ⊗ₜ[k] v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, map_smul, map_smul, map_smul]
    congr 1
    funext i
    simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply, mk_apply,
      LinearMap.restrictScalars_apply]
    rw [hφ, coords_matrixEnd, coords_matrixEnd]
    simp [Matrix.mulVec, dotProduct, piScalarRightHom_tmul]

variable (f : ∀ (R : Type u) [CommRing R] [Algebra k R], Points k H R →* Matrix n n R)
  (hf : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : Points k H R), f S (pointsMap k H φ g) = (f R g).map φ)

/-- The representation on `kⁿ` in which each point acts by a given matrix. -/
def matrixRep : Representation (convPointsFunctor k H) (n → k) where
  app R := GrpCat.ofHom ((matrixEnd k R).comp (f R)).toHomUnits
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun g => Units.ext
    ((congrArg (matrixEnd k S) (hf φ.hom g)).trans (matrixEnd_map φ.hom (f R g))))

/-- A point acts on a vector by its matrix. -/
theorem coords_act_matrixRep (R : Type u) [CommRing R] [Algebra k R] (g : Points k H R)
    (v : n → k) : coords k n R (act (matrixRep f hf) R g (1 ⊗ₜ v)) =
      (f R g).mulVec fun i => algebraMap k R (v i) := by
  refine (coords_matrixEnd R (f R g) _).trans ?_
  congr 1
  funext i
  simp [piScalarRightHom_tmul, Algebra.algebraMap_eq_smul_one]

/-- If the torus acts by diagonal matrices with the characters `χ i`, then the vectors of weight `μ`
are those whose entries at all `i` with `χ i ≠ μ` are zero. -/
theorem mem_weightSpace_matrixRep_iff {ι M Y : Type u} [Finite ι] [AddCommGroup M]
    [AddCommGroup Y] [Module.Finite ℤ M] [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι M Y)
    {χ : n → M} (hχ : f (AddMonoidAlgebra k M) (torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k M)
      (AddMonoidAlgebra.of k M)) = .diagonal fun i => AddMonoidAlgebra.single (χ i) 1)
    {μ : M} {v : n → k} :
    v ∈ G.weightSpace (matrixRep f hf) μ ↔ ∀ i, v i ≠ 0 → χ i = μ := by
  rw [mem_weightSpace_iff, ← (coords k n (AddMonoidAlgebra k M)).injective.eq_iff,
    coords_act_matrixRep, hχ, funext_iff]
  refine forall_congr' fun i => ?_
  have h : coords k n (AddMonoidAlgebra k M) (AddMonoidAlgebra.single μ 1 ⊗ₜ v) i =
      AddMonoidAlgebra.single μ (v i) := by
    simp [piScalarRightHom_tmul]
  rw [h, Matrix.mulVec_diagonal, AddMonoidAlgebra.coe_algebraMap]
  simp only [Function.comp_apply, AddMonoidAlgebra.single_mul_single, one_mul, add_zero]
  by_cases hi : v i = 0
  · simp [hi]
  · simp [hi, AddMonoidAlgebra.single_left_inj hi]

end ComplementaryLemmas.RootSubgroup
