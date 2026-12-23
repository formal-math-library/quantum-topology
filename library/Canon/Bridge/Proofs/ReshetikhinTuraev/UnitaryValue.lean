/-
Surgery values and state sums of modular categories with a unitary model.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.EquivalenceSurgery
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Components.StateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LevelInvariant

/-!
# The invariants of a modular category with a unitary model

A braided linear equivalence of modular categories with positive dimensions keeps the values of
surgery presentations.  If the source is unitary, the value of the target at the opposite
orientation is therefore the complex conjugate, and its state sum is the squared absolute value
of its value, for every closed oriented three-manifold.

## Main results

* `Canon.exists_norm_sq_eq_stateSum_of_unitaryModel`: the invariant of a manifold and its
  state sum in a category with a unitary model.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff ComplexConjugate

universe v₁ v₂ u₁ u₂

namespace Canon

variable {U : Type u₁} [Category.{v₁} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
  [RibbonCategory U] [IsModularCategory ℂ U] [Fintype (SimpleClass U)]
  {Q : Type u₂} [Category.{v₂} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [RibbonCategory Q] [IsModularCategory ℂ Q] [Fintype (SimpleClass Q)]
  (F : U ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]

include F in
/-- A category with positive dimensions and a unitary model has one value on every closed oriented
three-manifold, which depends on its oriented homeomorphism type only and whose squared absolute
value is the state sum of every oriented triangulation. -/
theorem exists_norm_sq_eq_stateSum_of_unitaryModel (hpU : HasPositiveDimensions U)
    (hU : IsUnitary U) (hpQ : HasPositiveDimensions Q) {D : ℂ} (hD : D ^ 2 = sphericalDim ℂ Q)
    (M : ClosedOrientedManifold 3) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := Q)
    ∃ x, IsMultiplicativeReshetikhinTuraevValue ℂ Q D M x ∧
      (∀ N : ClosedOrientedManifold 3, AreOrientedHomeomorphic M.orientation N.orientation →
        ∀ y, IsMultiplicativeReshetikhinTuraevValue ℂ Q D N y ↔ y = x) ∧
      ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
        (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier),
        T.IsOrientedTriangulation h M.orientation →
          ∃ hJ : IsCompleteSimpleFamily ℂ (fun s : SimpleClass Q => s.rep),
            StateSum.stateSum ℂ T (fun s : SimpleClass Q => s.rep) hJ =
              ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := Q)
  have hDU : D ^ 2 = sphericalDim ℂ U := hD.trans (sphericalDim_eq_of_equivalence F hpU hpQ)
  refine IsMultiplicativeReshetikhinTuraevValue.exists_norm_sq_eq_stateSum
    (isCompleteSimpleFamily_rep ℂ) hD (fun Y _ => ?_) M
  obtain ⟨x, hx, huniq⟩ :=
    Modular.exists_forall_isReshetikhinTuraevValue_iff (k := ℂ) (M := Y) hD
  obtain ⟨u, hu⟩ := Modular.exists_isReshetikhinTuraevValue (C := U) Y.carrier Y.orientation hDU
  obtain ⟨x', hx'⟩ :=
    Modular.exists_isReshetikhinTuraevValue (C := Q) Y.carrier (-Y.orientation) hD
  refine ⟨x, hx, huniq, fun n T h hT => ⟨isCompleteSimpleFamily_rep ℂ, ?_⟩⟩
  rw [stateSum_eq_mul_of_isOrientedTriangulation hD Y.carrier hx hx' T h hT,
    (hu.conj_neg hpU hU).eq_of_equivalence F hpU hpQ hx', hu.eq_of_equivalence F hpU hpQ hx,
    Complex.mul_conj']
  norm_cast

end Canon

end
