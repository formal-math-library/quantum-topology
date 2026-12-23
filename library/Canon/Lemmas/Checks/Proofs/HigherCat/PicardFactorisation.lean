/-
Invertible theories are those that factor through the maximal Picard subgroupoid.
-/
import Canon.CobordismLurie.FunctorCategory.Proofs.Transfer
import Canon.CobordismProgram.InvertibleTheories.Witnesses.PicardFactor
import Canon.HigherCat.PicardFactor

/-!
# Invertible theories factor through the maximal Picard subgroupoid

A theory is invertible when its values at the objects and at the morphisms of every dimension are
invertible, and this means that it factors through the maximal Picard subgroupoid of its target.
Here the two conditions are shown to agree for every symmetric monoidal functor, not only for the
strict ones, when the target is a symmetric monoidal `(∞, n)`-category.  In one direction the
values lie in the subgroupoid on the nose; in the other the equivalence of the two functors is a
path, by completeness of the `(∞, n)`-category of symmetric monoidal functors, and invertibility
does not change along paths.

## Main results

* `Checks.factorsThroughPicard_iff_isInvertibleTheory`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

namespace Checks

variable {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Theories in one path component of the space of symmetric monoidal functors are invertible
together. -/
theorem isInvertibleTheory_of_π₀_mk_eq (hC : IsSymmetricMonoidalComplete C)
    {Z Z' : (symmMonoidalFun A C).Obj}
    (h : SSet.π₀.mk (X := (symmMonoidalFun A C).core) Z = SSet.π₀.mk Z')
    (hZ : symmMonoidalFun.IsInvertibleTheory Z) : symmMonoidalFun.IsInvertibleTheory Z' := by
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  · exact (CobordismProgram.isInvertibleObj_congr_of_π₀_mk_eq (hC.1.1 _)
      (congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt C (op (zeroIndex n)) x)) h)).1 (hZ.1 x)
  · exact (CobordismProgram.isInvertible_cellLine_congr_of_π₀_mk_eq (hC.2 _) j
      (congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt C _ f)) h)).1 (hZ.2 j hj hjn f)

/-- **Invertible theories and the maximal Picard subgroupoid.**  A symmetric monoidal functor to a
symmetric monoidal `(∞, n)`-category has invertible values at all objects and at all morphisms
exactly when it factors, up to equivalence, through the maximal Picard subgroupoid. -/
theorem factorsThroughPicard_iff_isInvertibleTheory (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun A C).Obj) :
    symmMonoidalFun.FactorsThroughPicard Z ↔ symmMonoidalFun.IsInvertibleTheory Z := by
  constructor
  · rintro ⟨W, hW⟩
    exact isInvertibleTheory_of_π₀_mk_eq hC
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (CobordismLurie.FunctorCategory.isCompleteNFoldSegal_symmMonoidalFun A hC) _ _).1 hW)
      (CobordismProgram.Picard.isInvertibleTheory_postcomp_inclusion C W)
  · intro hZ
    obtain ⟨W, hW⟩ := (CobordismProgram.mem_range_postcomp_inclusion_iff hC (q := ⦋0⦌) Z).2
      fun v => by
        obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
        rw [op_id, CategoryTheory.Functor.map_id]
        exact hZ
    exact ⟨W, (congrArg (fun P => IsEquivalentObj (symmMonoidalFun A C) P Z) hW).mpr
      (IsEquivalentObj.refl _ Z)⟩

end Checks
