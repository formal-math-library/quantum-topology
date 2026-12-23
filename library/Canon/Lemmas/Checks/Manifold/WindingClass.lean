/-
The class of a map to the circle in first cohomology.
-/
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti
import Canon.Lemmas.Manifold.PeriodLift

/-!
# The class of a map to the circle exists and is unique

The winding numbers of a continuous map `F` from a space to the unit circle along the loops of the
space are the values of a homomorphism on the first homology group.  As the classes of loops
generate this group, there is only one such homomorphism.

## Main result

* `Checks.WindingClass.existsUnique_isWindingHom`
-/

open AlgebraicTopology

namespace Checks.WindingClass

variable {X : Type} [TopologicalSpace X] {F : X → ℂ}

/-- **A continuous map to the unit circle has exactly one class**, whether or not the space is
path-connected. -/
theorem existsUnique_isWindingHom (hF : Continuous F) (h1 : ∀ x, ‖F x‖ = 1) :
    ∃! α, IsWindingHom F α := by
  obtain ⟨α, hα⟩ := exists_isWindingHom hF h1
  refine ⟨α, hα, fun β hβ => sub_eq_zero.1 ((isWindingHom_div hβ hα).eq_zero_of_forall_eq
    fun x y => ?_)⟩
  have hne : ∀ z, F z ≠ 0 := fun z h => by simpa [h] using h1 z
  rw [div_self (hne x), div_self (hne y)]

end Checks.WindingClass
