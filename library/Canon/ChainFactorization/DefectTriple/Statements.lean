/-
Algebras over framed disks with a framed linear subspace: statement.
-/
import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.ChainFactorization.CollarAlgebra
import Canon.ChainFactorization.DefectTriple
import Canon.ChainFactorization.DeligneCentre
import Canon.ChainFactorization.MarkedCubes
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.TensorPresentable

/-!
# Algebras over `Disk^fr_{d⊂n}` as triples: statement

* `ChainFactorization.exists_equivalence_defectTriples`: for a ⊗-presentable target such an
  algebra is an `E_n`-algebra acting on an `E_d`-algebra through the collar of the subspace.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open FactorizationHomology

namespace ChainFactorization

/-- **Defect algebras of codimension `k = n - d` are bulk algebras acting on defect algebras.**
Let `V` be ⊗-presentable and `0 ≤ d < n`.  The ∞-groupoid of symmetric monoidal functors from
`Disk^fr_{d⊂n}` to `V` is equivalent to that of triples `(A, B, α)`: an `E_n`-algebra `A`, an
`E_d`-algebra `B` and a map of `E_(d+1)`-algebras `α` from the factorization homology of `A` over
`S^(k-1) × ℝ^(d+1)` to the higher Hochschild cohomology of `B`.  Factorization homology is the
topological chiral homology functor: the left adjoint of restriction, its value at each algebra
computed on every manifold by the colimit over the cubes inside.  The triples are the comma object
of these two maps from the ∞-groupoids of algebras: its simplices are a simplex of algebras `A`,
one of algebras `B` and one of arrows of `E_(d+1)`-algebras between their values.  The equivalence
takes a functor to a triple whose algebras are, naturally, equivalent to its restrictions to the
two basic pieces: the plain cubes, giving `A`, and the slices of the marked cubes, giving `B`.

Catalogue: qt-thm-w-codimension-k-defect-algebras-as-bulk-e-n-algebr
Convention: E_m-algebras are symmetric monoidal functors on cube unions and rectilinear embeddings; factorization homology and centre are functors with their defining properties, asserted to exist, the centre on the ∞-groupoid only; small: in the lower universe; ⊗-presentable: for some cardinal.
First proved or stated (we believe): Ayala, Francis, Tanaka (2012), Structured singular manifolds and factorization homology; Ayala, Francis, Tanaka (2017), Factorization homology of stratified spaces. -/
theorem exists_equivalence_defectTriples (d n : ℕ) (h : d < n)
    (C : SymmetricMonoidalInfinityCategory.{1}) (κ : Cardinal.{0})
    (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C) :
    IsSymmetricMonoidal (markedDiskOp.proj d n) ∧
    ∃ (rn : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}))
      (rd : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}))
      (rc : (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}))
      (G : (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}) ⟶
        (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1}))
      (HC : (core (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) : SSet.{1}) ⟶
        (core (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}) : SSet.{1})),
      IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) C.proj (plainCubes d n) rn ∧
      IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) C.proj
        (markedSlices h.le) rd ∧
      IsRestrictionAlong (cubeFamilies.proj (d + 1)) (FrOp.proj n) C.proj (collarCubes h.le) rc ∧
      IsFactorizationHomology C.proj G ∧
      FieldTheoryResults.DefectTriple.IsPointwiseChiralHomology C.proj G ∧
      IsHigherHochschildCohomology C.proj d HC ∧
      ∃ Φ : (core (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) : SSet.{1}) ⟶
          SSet.comma ((core (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1})).ι ≫ G ≫ rc)
            (HC ≫ (core (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1})).ι),
        IsEquivalence Φ ∧
          AreNaturallyEquivalentOver
            (toUnit (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}))
            (Φ ≫ SSet.comma.toProd _ _ ≫ fst _ _ ≫
              (core (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1})).ι)
            ((core (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1})).ι ≫ rn) ∧
          AreNaturallyEquivalentOver
            (toUnit (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}))
            (Φ ≫ SSet.comma.toProd _ _ ≫ snd _ _ ≫
              (core (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1})).ι)
            ((core (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1})).ι ≫ rd) :=
  sorry

end ChainFactorization
