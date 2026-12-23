/-
Frobenius–Perron dimensions as the largest eigenvalues of the fusion matrices.
-/
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.PerronFrobenius.LeftMul
import Canon.TensorCat.FPdim

/-!
# The largest eigenvalue of a fusion matrix

Rowell and Wang (subsection 2.4.3) attach to an object `X` of a fusion category the fusion matrix
`N_X`, whose entry in row `Z` and column `Y` is the dimension of the space of morphisms from `Z` to
`X ⊗ Y` for simple objects `Y` and `Z`, and call its largest real eigenvalue the Frobenius–Perron
dimension of `X`.  `TensorCat.FPdim` reads the eigenvalue off the Grothendieck ring and looks only
at the non-negative ones.

* `isGreatest_eigenvalue_fusionMatrix`: the two numbers agree, for every object.
* `FPdimCat_eq_sum_sq`: the Frobenius–Perron dimension of the category is the sum of the squares of
  the largest eigenvalues of the fusion matrices of the simple objects.
-/

universe w v u

open CategoryTheory MonoidalCategory Module TensorCat

namespace Checks.FusionMatrix

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] [Fintype (SimpleClass C)]

/-- The fusion matrix of the object `X`: its entry in row `Z` and column `Y`, for simple objects `Y`
and `Z`, is the dimension of the space of morphisms `Z ⟶ X ⊗ Y`. -/
noncomputable def fusionMatrix (X : C) : Matrix (SimpleClass C) (SimpleClass C) ℝ :=
  Matrix.of fun c a => (finrank k (c.out ⟶ X ⊗ a.out) : ℝ)

/-- The real eigenvalues of the fusion matrix of `X` are those of left multiplication by the class
of `X` on the Grothendieck ring tensored with `ℝ`. -/
theorem hasEigenvalue_fusionMatrix_iff [DecidableEq (SimpleClass C)] (X : C) (r : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (fusionMatrix k X)) r ↔
      Module.End.HasEigenvalue
        ((LinearMap.mul ℤ (GrothendieckRing C) (GrothendieckRing.mk X)).baseChange ℝ) r := by
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  have : Module.Finite ℤ (GrothendieckRing C) := Module.Finite.of_basis b
  have : Module.Free ℤ (GrothendieckRing C) := Module.Free.of_basis b
  have hmat : LinearMap.toMatrix (Algebra.TensorProduct.basis ℝ b)
      (Algebra.TensorProduct.basis ℝ b)
      ((LinearMap.mul ℤ (GrothendieckRing C) (GrothendieckRing.mk X)).baseChange ℝ) =
      fusionMatrix k X := by
    rw [LinearMap.toMatrix_baseChange]
    ext c a
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply', hb a,
      ← GrothendieckRing.mk_tensor,
      GrothendieckRing.repr_mk_eq_finrank_hom k b (X := fun a => a.out) inferInstance hb]
    simp [fusionMatrix]
  rw [End.hasEigenvalue_iff_isRoot_charpoly, End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', ← hmat, LinearMap.charpoly_toMatrix]

/-- **The Frobenius–Perron dimension of `X` is the largest real eigenvalue of its fusion matrix**,
as in Rowell and Wang, subsection 2.4.3. -/
theorem isGreatest_eigenvalue_fusionMatrix [DecidableEq (SimpleClass C)] (X : C) :
    IsGreatest {r : ℝ | Module.End.HasEigenvalue (Matrix.toLin' (fusionMatrix k X)) r}
      (FPdim X) := by
  obtain ⟨b, -, hb, hz, -⟩ := GrothendieckRing.exists_basis_isTransitiveZPlusRing k (C := C)
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  have h := ZPlusRingB.isGreatest_eigenvalues_mul b (GrothendieckRing.mk X) fun j l =>
    ZPlusRingB.repr_mul_basis_nonneg b hz
      (GrothendieckRing.repr_mk_nonneg_of_isFusion k b hb X) j l
  refine ⟨(hasEigenvalue_fusionMatrix_iff k X _).2 h.1.2, fun r hr => ?_⟩
  rcases le_or_gt 0 r with h0 | h0
  · exact h.2 ⟨h0, (hasEigenvalue_fusionMatrix_iff k X r).1 hr⟩
  · exact h0.le.trans h.1.1

/-- The Frobenius–Perron dimension of a fusion category is the sum, over its simple objects, of the
squares of the largest real eigenvalues `d` of the fusion matrices. -/
theorem FPdimCat_eq_sum_sq [DecidableEq (SimpleClass C)] (d : SimpleClass C → ℝ)
    (hd : ∀ a, IsGreatest {r : ℝ | Module.End.HasEigenvalue
      (Matrix.toLin' (fusionMatrix k a.out)) r} (d a)) :
    FPdimCat k C = ∑ a, d a ^ 2 := by
  rw [FPdimCat, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun a _ => by
    rw [(isGreatest_eigenvalue_fusionMatrix k a.out).unique (hd a)]

end Checks.FusionMatrix
