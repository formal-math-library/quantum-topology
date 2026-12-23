import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# Topological groups as group objects

A topological group is a group object of the category of topological spaces, and a continuous
action of it on a space is an action of this group object.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.EquivariantDerived

/-- A topological group as a group object of the category of topological spaces. -/
abbrev grpObjTop (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    GrpObj (TopCat.of G) where
  one := TopCat.ofHom ⟨fun _ => (1 : G), continuous_const⟩
  mul := TopCat.ofHom ⟨fun p : G × G => p.1 * p.2, continuous_mul⟩
  inv := TopCat.ofHom ⟨fun g : G => g⁻¹, continuous_inv⟩
  one_mul := by ext p; exact one_mul (M := G) p.2
  mul_one := by ext p; exact mul_one (M := G) p.1
  mul_assoc := by ext p; exact mul_assoc (G := G) p.1.1 p.1.2 p.2
  left_inv := by ext g; exact inv_mul_cancel (G := G) g
  right_inv := by ext g; exact mul_inv_cancel (G := G) g

attribute [local instance] grpObjTop

/-- A continuous action of a topological group as an action of the group object. -/
abbrev modObjTop (G P : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] :
    ModObj (TopCat.of G) (TopCat.of P) where
  smul := TopCat.ofHom ⟨fun p : G × P => p.1 • p.2, continuous_smul⟩
  one_smul := by ext p; exact one_smul G (p.2 : P)
  mul_smul := by ext p; exact mul_smul (p.1.1 : G) (p.1.2 : G) (p.2 : P)

end ComplementaryLemmas.EquivariantDerived
