/-
The monodromy representations of the Knizhnik–Zamolodchikov equations exist.
-/
import Canon.Bridge.Proofs.KZ.DrinfeldKohnoComplex
import Canon.Bridge.Proofs.KZ.FormalClause

/-!
# The monodromy representations of the Knizhnik–Zamolodchikov equations

For every complex Lie algebra with a symmetric invariant tensor, every representation of finite
dimension and every number `n` of points the Knizhnik–Zamolodchikov equations have a monodromy
representation of the braid group, for a complex and for a formal parameter.  So the loops of the
generators satisfy the relations of the braid group: the equations are a flat connection on the
space of sets of `n` points.

## Main results

* `Checks.KZMonodromy.exists_isMonodromyRep_iff`: a complex parameter.
* `Checks.KZMonodromy.exists_isFormalMonodromyRep_iff`: a formal parameter.
-/

open scoped TensorProduct

namespace Checks.KZMonodromy

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (V : Type u) [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] (t : g ⊗[ℂ] g) (n : ℕ)

/-- **The monodromy representation exists** for every complex parameter. -/
theorem exists_isMonodromyRep_iff (ħ : ℂ) :
    (∃ ρ, KZ.IsMonodromyRep V ħ t n ρ) ↔ LieAlgebra.IsSymmInvariantTensor ℂ t :=
  ⟨fun ⟨_, h⟩ => h.1, fun ht =>
    let ⟨_, h⟩ := Canon.FiniteType.KZ.exists_isMonodromy (V := V)
      (Bridge.KZ.isQuasitriangularTensor_iff.2 ht) n ħ
    ⟨_, Bridge.KZ.isMonodromyRep_of_isMonodromy ht h⟩⟩

/-- **The formal monodromy representation exists.** -/
theorem exists_isFormalMonodromyRep_iff :
    (∃ ρ, KZ.IsFormalMonodromyRep V t n ρ) ↔ LieAlgebra.IsSymmInvariantTensor ℂ t :=
  ⟨fun ⟨_, h⟩ => h.1, fun ht =>
    let ⟨_, h⟩ := Canon.FiniteType.KZ.exists_isFormalMonodromy (V := V)
      (Bridge.KZ.isQuasitriangularTensor_iff.2 ht) n
    ⟨_, Bridge.KZ.isFormalMonodromyRep_of_isFormalMonodromy ht h⟩⟩

end Checks.KZMonodromy
