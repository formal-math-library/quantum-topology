import Canon.Bordism.Higher.DBrane
import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.Lemmas.CobordismSingularities.Structured.RestrictedValues
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.FusionFieldTheory.ClosedValue.Homotopy
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.StrictificationPrecomp

/-!
# Boundary conditions and the invariants of closed manifolds

A boundary condition of a field theory restricts, on the bordisms without coloured boundary, to a
field theory equivalent to the given one.  The space of field theories with values in a complete
target is complete, so equivalent theories lie in one path component: they have the same values at
bordisms up to a path, and the same invariants of closed manifolds.

## Main results

* `Checks.BoundaryConditions.isDBrane_iff_π₀_mk_eq`: boundary conditions in terms of paths.
* `Checks.BoundaryConditions.π₀_mk_evalAt_eq`: the values at bordisms agree.
* `Checks.BoundaryConditions.isLoopValue_iff`: the invariants of closed manifolds agree.
* `Checks.BoundaryConditions.exists_invariant`: manifolds with boundary have invariants.
-/

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

namespace Checks.BoundaryConditions

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ}

section Bordisms

variable {d : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
  {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj}
  {Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj}

/-- For a symmetric monoidal complete target, `Zb` is a boundary condition of `Z` exactly when its
restriction to the bordisms without coloured boundary lies in the path component of `Z`. -/
theorem isDBrane_iff_π₀_mk_eq (hB : IsSymmetricMonoidalComplete B) :
    IsDBrane Zb Z ↔
      @SSet.π₀.mk (symmMonoidalFun (PBordStrGamma F E n d) B).core
        (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion F E n d) B) Zb) =
          SSet.π₀.mk Z :=
  (and_iff_right hB).trans
    (FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
      (FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun _ hB.2) _ _)

/-- A boundary condition of `Z` has at every bordism without coloured boundary, of any shape, the
value of `Z` up to a path. -/
theorem π₀_mk_evalAt_eq (h : IsDBrane Zb Z) (k : (Fin d → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma F E n d).obj (1 : ℕ)).obj k) _⦋0⦌) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt B k ((((PBordStrBdryGamma.inclusion F E n d).app
        (1 : ℕ)).app k).app (op ⦋0⦌) p)).app (op ⦋0⦌) Zb) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) Z) := by
  have h₁ := congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt B k p)) ((isDBrane_iff_π₀_mk_eq h.1).1 h)
  refine Eq.trans (congrArg SSet.π₀.mk ?_)
    ((SSet.mapπ₀_mk _ _).symm.trans (h₁.trans (SSet.mapπ₀_mk _ _)))
  exact (symmMonoidalFun.evalAt_precomp_image (PBordStrBdryGamma.inclusion F E n d)
    ((1 : ℕ), k) p Zb).symm

end Bordisms

section ClosedManifolds

variable {k : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + k)}
  {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n (0 + k)) B).Obj}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (0 + k)) B).Obj}

/-- A boundary condition of `Z` has the same values as `Z` at closed cells. -/
theorem isClosedValue_iff (h : IsDBrane Zb Z)
    (c : (closedCells k (PBordStrGamma F E n (0 + k))).Obj) (ω : (closedCells k B).Obj) :
    symmMonoidalFun.IsClosedValue k Zb
        (objMap (closedCellsMap k (PBordStrBdryGamma.inclusion F E n (0 + k))) c) ω ↔
      symmMonoidalFun.IsClosedValue k Z c ω := by
  rw [← FusionFieldTheory.isClosedValue_iff_of_π₀_mk_eq ((isDBrane_iff_π₀_mk_eq h.1).1 h) c ω,
    symmMonoidalFun.isClosedValue_iff, symmMonoidalFun.isClosedValue_iff,
    symmMonoidalFun.closedCellsMap_strictify_precomp]
  rfl

/-- **On closed manifolds the invariant of a boundary condition is that of the field theory.**  The
bordism `p` of a closed manifold is a `k`-fold endomorphism of the unit. -/
theorem isLoopValue_iff (h : IsDBrane Zb Z)
    {p : (((PBordStrGamma F E n (0 + k)).obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k (PBordStrGamma F E n (0 + k)) (zeroIndex 0) p)
    (e : (B.obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping k (B.obj (1 : ℕ)) (gammaBase B e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k Zb ((((PBordStrBdryGamma.inclusion F E n (0 + k)).app
        (1 : ℕ)).app _).app (op ⦋0⦌) p) e ℓ ↔
      symmMonoidalFun.IsLoopValue k Z p e ℓ := by
  rw [symmMonoidalFun.isLoopValue_iff Z p hp, ← isClosedValue_iff h,
    symmMonoidalFun.isLoopValue_iff Zb _ (hp.app _), ← closedCellsMap_app_ofCell]

/-- A boundary condition assigns an invariant, one path component of `k`-fold loops in the target,
to every manifold with boundary, a `k`-fold endomorphism of the unit of the bordisms with coloured
boundary. -/
theorem exists_invariant (hB : IsSymmetricMonoidalComplete B)
    (Zb : (symmMonoidalFun (PBordStrBdryGamma F E n (0 + k)) B).Obj)
    {p : (((PBordStrBdryGamma F E n (0 + k)).obj (1 : ℕ)).obj
      (op (loopIndex k (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k (PBordStrBdryGamma F E n (0 + k)) (zeroIndex 0) p)
    (e : (B.obj (0 : ℕ)).Obj) :
    ∃ ℓ, ∀ ℓ', symmMonoidalFun.IsLoopValue k Zb p e ℓ' ↔ SSet.π₀.mk ℓ' = SSet.π₀.mk ℓ := by
  have kB : ∀ (m : SegalGamma) M, SSet.KanComplex ((B.obj m).obj M) := fun m M => (hB.2 m).2.1 _
  obtain ⟨ℓ, hℓ⟩ := symmMonoidalFun.exists_isLoopValue Zb p kB
    hB.1.isWeakEquivalence_toUnit_obj_zero e hp
  exact ⟨ℓ, fun ℓ' => ⟨fun h => h.π₀_mk_eq kB hB.1.isWeakEquivalence_toUnit_obj_zero hℓ,
    fun h => (symmMonoidalFun.isLoopValue_congr Zb p h).2 hℓ⟩⟩

end ClosedManifolds

end Checks.BoundaryConditions
