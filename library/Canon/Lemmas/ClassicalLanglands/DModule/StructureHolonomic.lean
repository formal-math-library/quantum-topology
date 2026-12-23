import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionHolonomic
import Canon.Lemmas.ClassicalLanglands.DModule.FunctionsCyclic

/-!
# The structure sheaf of a smooth scheme is holonomic

Over a field of characteristic zero its sections on an affine open are finite over the functions.

## Main results

* `ClassicalLanglands.isHolonomicDModule_structureModule`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry

attribute [local instance] sectionsAlgebra operatorsRing

/-- On a smooth scheme over a field of characteristic zero `O` is holonomic. -/
theorem isHolonomicDModule_structureModule {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] :
    IsHolonomicDModule (structureModule X) := by
  refine isHolonomicDModule_iff.2 ⟨isCoherentDModule_iff_forall_finite.2
    ⟨(DModule.structureSheaf X).property, fun U hU => ⟨Submodule.fg_def.2
      ⟨{(1 : Γ(X.left, U))}, Set.finite_singleton _, eq_top_iff.2 fun (s : Γ(X.left, U)) _ =>
        Submodule.mem_span_singleton.2 ⟨mulOn X U s, ?_⟩⟩⟩⟩, fun U m c => ?_⟩
  · change restrictSections X le_rfl s * 1 = s
    rw [mul_one, restrictSections_self]
  · have : Algebra.Smooth k Γ(X.left, U.1) := smooth_sections (k := k) U.2
    let : Module Γ(X.left, U.1) (dSections (structureModule X) U.1) :=
      inferInstanceAs (Module Γ(X.left, U.1) Γ(X.left, U.1))
    have : Module.Finite Γ(X.left, U.1) (dSections (structureModule X) U.1) :=
      inferInstanceAs (Module.Finite Γ(X.left, U.1) Γ(X.left, U.1))
    refine (differentialFrameOn X U.2 c).hasCharDimLE_of_finite (fun a x => ?_)
      (ringKrullDim_le_of_forall_minimalPrimes fun q hq =>
        (c.ringKrullDim_quotient_minimalPrime hq).le)
    refine Eq.trans ?_ (congrArg (fun P : differentialOperatorsOn X U.1 => P • x)
      (coe_differentialFrameOn_coeff X U.2 c a).symm)
    exact (congrArg (· * (show Γ(X.left, U.1) from x))
      (restrictSections_self X U.1 a).symm :)

end ClassicalLanglands

end
