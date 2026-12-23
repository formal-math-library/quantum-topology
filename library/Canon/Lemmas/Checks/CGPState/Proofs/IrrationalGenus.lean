/-
Every genus has irrational classes.
-/
import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Lemmas.Checks.CGPState.IrrationalSurface
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType

/-!
# Every genus has irrational classes

## Main statements

* `Checks.CGPState.exists_isIrrational_of_isOfType`
* `Checks.CGPState.exists_isIrrational_genus`
-/

open AlgebraicTopology BordismB CGP Surface
open scoped Manifold ContDiff

noncomputable section

namespace Checks.CGPState

/-- The standard surface of genus `g` as a closed oriented manifold. -/
def standardSurface (g : ℕ) : ClosedOrientedManifold 2 where
  carrier := standard g
  compactSpace := isCompact_iff_compactSpace.1 (isCompact_standard g)
  orientation := standardOrientation g

/-- **Every closed surface has irrational classes** without marked points. -/
theorem exists_isIrrational_of_isOfType (r : ℕ) {g : ℕ} {F : ClosedOrientedManifold 2}
    (hF : IsOfType F.carrier g 0 0) : ∃ S : DecoratedSurface r,
      S.surface = F ∧ S.marks = ∅ ∧ S.IsIrrational := by
  obtain ⟨L, hL⟩ := F.exists_isLagrangianB
  have := hF.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty F.carrier := inferInstance
  obtain ⟨e⟩ := hF.nonempty_addEquiv_abelianization_of_closed x
  let e' : FirstHomology F.carrier ≃+ (Fin (2 * g) → ℤ) :=
    (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
      x).symm.trans e
  obtain ⟨α, hα⟩ := (dense_setOf_isIrrational r ⟨F, L, hL⟩ (fun _ : Fin 1 => x) (fun y =>
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      fun j _ => Subsingleton.elim j 0⟩)
    (Module.Basis.ofEquivFun e'.toIntLinearEquiv)).nonempty
  exact ⟨_, rfl, rfl, hα⟩

/-- **Every genus has irrational classes** on surfaces without marked points. -/
theorem exists_isIrrational_genus (r g : ℕ) : ∃ S : DecoratedSurface r,
    IsOfType S.surface.carrier g 0 0 ∧ S.marks = ∅ ∧ S.IsIrrational := by
  have hF : IsOfType (standardSurface g).carrier g 0 0 :=
    isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))
  obtain ⟨S, hS, h⟩ := exists_isIrrational_of_isOfType r hF
  exact ⟨S, hS ▸ hF, h⟩

end Checks.CGPState
