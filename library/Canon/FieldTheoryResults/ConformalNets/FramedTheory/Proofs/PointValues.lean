/-
Framed field theories with a given value at the point.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Framed field theories with a given value at the point

When the framed cobordism hypothesis holds for a symmetric monoidal complete n-fold Segal space, a
fully dualizable object is, up to equivalence, the value at the point of a framed field theory,
unique up to a path.

## Main results

* `FieldTheoryResults.exists_framedTheory_of_isFullyDualizable`
* `FieldTheoryResults.π₀_mk_framedTheory_eq_of_isEquivalentObj`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord
open FurtherTheory.FusionLoops.HigherCat (isEquivalentObj_iff_of_isCompleteNFoldSegal)

namespace FieldTheoryResults

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hA : IsSymmetricMonoidalComplete A)
  {f : (symmMonoidalFun (PBordFrGamma n n) A).core ⟶ (fullyDualizableCore A hA : SSet.{0})}
  (hf : f ≫ (fullyDualizableCore A hA).ι = PBordFrGamma.evalPoint n A) (hw : IsWeakEquivalence f)

include hf hw

/-- A fully dualizable object is, up to equivalence, the value at the point of a framed field
theory. -/
theorem exists_framedTheory_of_isFullyDualizable {x : (A.obj (1 : ℕ)).Obj}
    (hx : IsFullyDualizable A x) : ∃ Z : (symmMonoidalFun (PBordFrGamma n n) A).Obj,
      IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌) Z) x := by
  let y : (fullyDualizableCore A hA : SSet.{0}) _⦋0⦌ :=
    ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff (P := {x | IsFullyDualizable A x}) x).2 hx⟩
  obtain ⟨z, hz⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective z
  refine ⟨Z, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2 ?_⟩
  have e := congrArg (SSet.mapπ₀ (fullyDualizableCore A hA).ι) hz
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact (congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) Z) hf)).symm.trans e

/-- Framed field theories with equivalent values at the point lie in one path component. -/
theorem π₀_mk_framedTheory_eq_of_isEquivalentObj {Z Z' : (symmMonoidalFun (PBordFrGamma n n) A).Obj}
    (h : IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌) Z)
      ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌) Z')) :
    SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma n n) A).core) Z = SSet.π₀.mk Z' := by
  have hv W : (f.app (op ⦋0⦌) W).1 = (PBordFrGamma.evalPoint n A).app (op ⦋0⦌) W :=
    congrArg (fun g => g.app (op ⦋0⦌) W) hf
  have : SSet.KanComplex (A.obj (1 : ℕ)).core := (hA.2 (1 : ℕ)).2.1 (zeroIndex n)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ ((congrArg SSet.π₀.mk (hv Z)).trans
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 h).trans
      (congrArg SSet.π₀.mk (hv Z')).symm))
  refine hw.bijective_mapπ₀.1 ((SSet.mapπ₀_mk f _).trans (Eq.trans ?_ (SSet.mapπ₀_mk f _).symm))
  have mem W : IsFullyDualizable A (f.app (op ⦋0⦌) W).1 :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff (P := {x | IsFullyDualizable A x}) _).1
      (f.app (op ⦋0⦌) W).2
  have h₀ := e.src_eq
  have h₁ := e.tgt_eq
  rw [SimplicialObject.δ, SimplexCategory.δ_one_eq_const] at h₀
  rw [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const] at h₁
  refine SSet.π₀.sound (SSet.Edge.mk (⟨e.edge, fun w => ?_⟩ :
    (fullyDualizableCore A hA : SSet.{0}) _⦋1⦌) (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))
  obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero w
  fin_cases j
  exacts [(congrArg (IsFullyDualizable A) h₀).mpr (mem Z),
    (congrArg (IsFullyDualizable A) h₁).mpr (mem Z')]

end FieldTheoryResults
