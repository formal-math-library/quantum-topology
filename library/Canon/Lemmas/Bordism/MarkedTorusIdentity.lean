/-
The identity of a torus as a morphism between two Lagrangian subgroups.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.Bordism.MarkedTorus

/-!
# The identity of the torus between two Lagrangian subgroups

The identity of the torus is a morphism between the marked tori of any two Lagrangian subgroups, for
each integer.

* `BordismB.MarkedSurface.torusIdentity`: the morphism.
* `BordismB.MarkedSurface.push_torusIdentity`: it carries every subgroup to itself.
-/

open AlgebraicTopology Manifold.FlatTorus
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.MarkedSurface

variable {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
  (hL : flatTorus.IsCupLagrangian L) (hL' : flatTorus.IsCupLagrangian L') (s : ℤ)

/-- The identity of the torus with the integer `s`, from one Lagrangian subgroup to another. -/
def torusIdentity : (markedTorus ∅ single_zero_one_ne_zero hL).Morphism
    (markedTorus ∅ single_zero_one_ne_zero hL') :=
  ⟨Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞,
    Morphism.isMarkedDiffeo_refl (markedTorus ∅ single_zero_one_ne_zero hL)⟩, s⟩

/-- The identity of the torus carries every subgroup to itself. -/
theorem push_torusIdentity : Morphism.push (torusIdentity hL hL' s).isotopyClass L = L := by
  change L.comap (singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.id _)) = L
  rw [singularCohomologyB.map_id]
  exact Submodule.comap_id L

end BordismB.MarkedSurface

end
