/-
The value of a symmetric monoidal functor on a closed cell exists and is unique, in every dimension.
-/
import Canon.HigherCat.ClosedValue
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalEquivalentObj
import Canon.Lemmas.HigherFusion.GappedBoundary.CellSeparation

/-!
# Values on closed cells of any dimension

Let `A` be a functor from Segal's category to fold Segal spaces with Kan levels, for example a
symmetric monoidal fold Segal space with at least one direction.  Its closed cells of dimension `k`
form a fold Segal space, and a homotopy coherent map `Z` into `A` takes every closed cell to exactly
one closed cell of `A` up to equivalence, also when the dimension `k` is not the top one.

## Main statements

* `Checks.ClosedValues.isNFoldSegal_closedCells`
* `Checks.ClosedValues.existsUnique_forall_isClosedValue_iff`
* `Checks.ClosedValues.isEquivalentObj_of_isClosedValue`, `Checks.ClosedValues.exists_isClosedValue`
-/

universe u

open CategoryTheory Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Checks.ClosedValues

open FurtherTheory.FusionLoops.HigherCat

/-- The closed cells relative to a map of fold Segal spaces form a fold Segal space. -/
theorem isNFoldSegal_relLooping : ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)}
    (u : U ⟶ X), IsNFoldSegal U → IsNFoldSegal X → IsNFoldSegal (relLooping k u)
  | 0, _, _, _, _, _, hX => hX
  | k + 1, _, _, _, u, hU, hX => isNFoldSegal_relLooping k (relUnit u) (hU.curry_obj _)
      (HigherFusion.CellSeparation.isNFoldSegal_relHom u hU hX)

variable {n k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- The closed cells of a functor from Segal's category to fold Segal spaces form a fold Segal
space. -/
theorem isNFoldSegal_closedCells (hA : ∀ m, IsNFoldSegal (A.obj m)) :
    IsNFoldSegal (closedCells k A) :=
  isNFoldSegal_relLooping k _ (hA _) (hA _)

/-- The values of `Z` at a closed cell are the closed cells of exactly one class up to
equivalence. -/
theorem existsUnique_forall_isClosedValue_iff (hA : ∀ m, IsNFoldSegal (A.obj m))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (Z : (symmMonoidalFun F A).Obj)
    (c : (closedCells k F).Obj) :
    ∃! w : Quot (IsEquivalentObj (closedCells k A)),
      ∀ ω : (closedCells k A).Obj, symmMonoidalFun.IsClosedValue k Z c ω ↔ Quot.mk _ ω = w := by
  have hR : ∀ m, IsNFoldSegal ((symmMonoidalFun.resolution A).obj m) := fun m =>
    (isNFoldSegal_iff_of_levelwise ((symmMonoidalFun.resolutionUnit A).app m) (kA m)
      (fun _ => inferInstance)
      fun M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m M).1 (hA m)
  have sR := isNFoldSegal_closedCells (k := k) hR
  have sA := isNFoldSegal_closedCells (k := k) hA
  have hf : IsDwyerKanEquivalence (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) :=
    isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kanComplex_closedCells_obj k A kA)
      (kanComplex_closedCells_obj k _ fun _ _ => inferInstance)
      (isWeakEquivalence_closedCellsMap_app k _ kA (fun _ _ => inferInstance)
        fun m M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m M)
  have hb := IsDwyerKanEquivalence.bijective_quot_map hf sA sR
  obtain ⟨w, hw⟩ := hb.2 (Quot.mk _ (objMap (closedCellsMap k (symmMonoidalFun.strictify Z)) c))
  have key : ∀ ω : (closedCells k A).Obj,
      symmMonoidalFun.IsClosedValue k Z c ω ↔ Quot.mk _ ω = w := fun ω => by
    refine Iff.trans ?_ hb.1.eq_iff
    rw [hw]
    exact ((equivalence_isEquivalentObj sR).quot_mk_eq_iff _ _).symm.trans eq_comm
  refine ⟨w, key, fun w' h => ?_⟩
  obtain ⟨ω, rfl⟩ := Quot.exists_rep w'
  exact (key ω).1 ((h ω).2 rfl)

/-- Two values of `Z` at one closed cell are equivalent. -/
theorem isEquivalentObj_of_isClosedValue (hA : ∀ m, IsNFoldSegal (A.obj m))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) {Z : (symmMonoidalFun F A).Obj}
    {c : (closedCells k F).Obj} {ω ω' : (closedCells k A).Obj}
    (h : symmMonoidalFun.IsClosedValue k Z c ω) (h' : symmMonoidalFun.IsClosedValue k Z c ω') :
    IsEquivalentObj (closedCells k A) ω ω' := by
  obtain ⟨w, hw, -⟩ := existsUnique_forall_isClosedValue_iff hA kA Z c
  exact ((equivalence_isEquivalentObj (isNFoldSegal_closedCells hA)).quot_mk_eq_iff _ _).1
    (((hw ω).1 h).trans ((hw ω').1 h').symm)

/-- Every closed cell has a value. -/
theorem exists_isClosedValue (hA : ∀ m, IsNFoldSegal (A.obj m))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (Z : (symmMonoidalFun F A).Obj)
    (c : (closedCells k F).Obj) :
    ∃ ω : (closedCells k A).Obj, symmMonoidalFun.IsClosedValue k Z c ω := by
  obtain ⟨w, hw, -⟩ := existsUnique_forall_isClosedValue_iff hA kA Z c
  obtain ⟨ω, rfl⟩ := Quot.exists_rep w
  exact ⟨ω, (hw ω).2 rfl⟩

end Checks.ClosedValues
