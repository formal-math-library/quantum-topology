/-
Disk algebras with the values of a balanced braided category up to equivalence.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalenceStrict
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentEdges
import Canon.FactorizationHomology.Coefficient

/-!
# The values of a disk algebra may be taken strictly

The disk algebra of a balanced braided category has the tensor product functor and the unit
object themselves as its values on the standard embeddings.  This is no restriction: an algebra
over the oriented disks whose values on the standard cells are equivalent to these, naturally and
over the finite pointed sets, is equivalent over the finite pointed sets to the disk algebra of the
category.

## Main results

* `Checks.DiskAlgebraStrict.exists_isDiskAlgebraOf`
-/

open CategoryTheory MonoidalCategory InfinityCat FactorizationHomology
open PrTensor (PrOp)
open scoped Simplicial

universe w

namespace Checks.DiskAlgebraStrict

variable {k : Type w} [CommRing k]
  {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- **The values of a disk algebra may be taken strictly.** -/
theorem exists_isDiskAlgebraOf (h : IsDiskAlgebra false false (PrOp.proj k) 𝔸)
    (W : (Disk2Op.{w + 1} false false : SSet.{w + 2}).Subcomplex)
    (hu : Disk2Op.embeddingEdge Disk2Op.unitMap ∈ W.obj _)
    (hc : ∀ i, Disk2Op.relationCells i ∈ W.obj _) {v : (W : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (hv : IsBalancedBraidedImage v A θ ⟨_, hu⟩ fun i ↦ ⟨_, hc i⟩)
    (e : AreNaturallyEquivalentOver (PrOp.proj k) (W.ι ≫ 𝔸) v) :
    ∃ 𝔹, AreNaturallyEquivalentOver (PrOp.proj k) 𝔸 𝔹 ∧ IsDiskAlgebraOf 𝔹 A θ := by
  have hin := e.innerFibration
  have : SSet.Quasicategory (PrOp.{w} k) :=
    @SSet.quasicategory_of_innerFibration _ _ (PrOp.proj k) hin
      (inferInstanceAs (nerve FinPtd.{w + 2}).Quasicategory)
  obtain ⟨𝔹, h𝔹, rfl⟩ := e.exists_extension
  refine ⟨𝔹, h𝔹, ⟨h.1, ?_, fun x hx ↦ h𝔹.isCoCartesianEdge hin (h.2.2 x hx)⟩, hv⟩
  obtain ⟨-, H, -, h₁, hH, -⟩ := h𝔹
  exact (congrArg (· ≫ PrOp.proj k) h₁).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (SSet.ι₁ ≫ ·) hH).trans ((SSet.ι₁_fst_assoc _ _).trans h.2.1)))

end Checks.DiskAlgebraStrict
