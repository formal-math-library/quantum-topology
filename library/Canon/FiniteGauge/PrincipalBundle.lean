/-
Principal bundles with a discrete structure group, and their morphisms.
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.CategoryTheory.Category.Basic

/-!
# Principal bundles with discrete structure group

The fields of finite gauge theory are the principal `Γ`-bundles over a space `X`, for a
finite group `Γ`: regular covering spaces of `X` with group `Γ`.  This file defines

* `FiniteGauge.PrincipalBundleB Γ X`, a total space with a right action of `Γ` whose quotient
  map onto `X` is a covering (Mathlib's `IsQuotientCoveringMap`);
* `FiniteGauge.PrincipalBundleB.Hom`, the maps of bundles over the identity of `X`;
* the category they form.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

/-- A principal `Γ`-bundle over the space `X`, the group `Γ` being discrete: a space
`TotalSpace` with a right action of `Γ`, written as an action of the opposite group `Γᵐᵒᵖ`,
and a map `proj` onto `X` which is the quotient by that action in the sense of Mathlib's
`IsQuotientCoveringMap`: `proj` is a quotient map, every group element acts continuously, two
points have the same image exactly when they lie in one orbit, and every point has a
neighbourhood that meets none of its translates by elements other than `1`.  The last
condition makes the action free and `proj` a regular covering with group `Γ`.

See more: freed-quinn-finite-gauge-group p.4
Convention: bundles are topological (any base space, total space a topological space, no smoothness), which over a manifold and for finite `Γ` gives back free actions with quotient the base. -/
structure PrincipalBundleB (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X] where
  /-- The total space of the bundle. -/
  TotalSpace : Type (max u v)
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace TotalSpace]
  /-- The right action of the structure group on the total space. -/
  [mulAction : MulAction Γᵐᵒᵖ TotalSpace]
  /-- The projection onto the base. -/
  proj : TotalSpace → X
  /-- The projection is the quotient by a free, properly discontinuous action. -/
  isQuotientCoveringMap : IsQuotientCoveringMap proj Γᵐᵒᵖ

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

instance instTopologicalSpaceTotalSpace (P : PrincipalBundleB Γ X) :
    TopologicalSpace P.TotalSpace :=
  P.topologicalSpace

instance instMulActionTotalSpace (P : PrincipalBundleB Γ X) : MulAction Γᵐᵒᵖ P.TotalSpace :=
  P.mulAction

/-- A morphism from the principal `Γ`-bundle `P` to the principal `Γ`-bundle `Q` over the same
base: a continuous map of total spaces which commutes with the action of `Γ` and induces the
identity on the base.

See more: freed-quinn-finite-gauge-group p.4
Convention: bundles being topological, a morphism is a continuous map where the source says smooth; a continuous map of covering spaces of a manifold over the identity is smooth for the smooth structures lifted from the base, so over manifolds the morphisms are the same. -/
@[ext]
structure Hom (P Q : PrincipalBundleB Γ X) where
  /-- The map of total spaces. -/
  toFun : P.TotalSpace → Q.TotalSpace
  /-- The map is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The map commutes with the action of the structure group. -/
  map_smul' : ∀ (g : Γᵐᵒᵖ) (p : P.TotalSpace), toFun (g • p) = g • toFun p
  /-- The map covers the identity of the base. -/
  proj_toFun : ∀ p : P.TotalSpace, Q.proj (toFun p) = P.proj p

/-- Principal `Γ`-bundles over `X` and their morphisms form a category. -/
instance category : Category (PrincipalBundleB Γ X) where
  Hom P Q := P.Hom Q
  id P := ⟨id, continuous_id, fun _ _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.continuous_toFun.comp f.continuous_toFun,
    fun a p => by simp only [Function.comp_apply, f.map_smul', g.map_smul'],
    fun p => by simp only [Function.comp_apply, g.proj_toFun, f.proj_toFun]⟩

end PrincipalBundleB

end FiniteGauge
