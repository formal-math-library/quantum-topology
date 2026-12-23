import Canon.ClassicalLanglands.StackLineBundle
import Canon.ClassicalLanglands.StackLineBundle.Tensor
import Canon.Lemmas.AlgebraicGeometry.PullbackComparison

/-!
# Equalities of inverse images of modules on stacks

The inverse image of modules on stacks is strictly compatible with composites, tensor products and
constant modules.

## Main results

* `AlgebraicGeometry.StackModule.ext_map`.
* `AlgebraicGeometry.StackModule.pullback_comp`, `AlgebraicGeometry.StackModule.pullback_tensor` and
  `AlgebraicGeometry.StackModule.pullback_const`.
-/

universe u v v' v'' w w' w''

open CategoryTheory

namespace AlgebraicGeometry.StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {Z : Type w'}
  [Category.{v'} Z] {W : Type w''} [Category.{v''} W]

/-- Modules on a stack with the same values and comparison maps are equal. -/
theorem ext_map {L M : StackModule π} (obj : L.obj = M.obj)
    (map : ∀ {a b : Y} (f : a ⟶ b), HEq (L.map f) (M.map f)) : L = M := by
  obtain ⟨o, m, _, _, _⟩ := L
  obtain ⟨o', m', _, _, _⟩ := M
  obtain rfl : o = o' := obj
  obtain rfl : @m = @m' := by
    funext a b f
    exact eq_of_heq (map f)
  rfl

/-- The inverse image along a composite. -/
theorem pullback_comp (L : StackModule π) (F : W ⥤ Z) (G : Z ⥤ Y) :
    L.pullback (F ⋙ G) = (L.pullback G).pullback F :=
  ext_map rfl fun _ => HEq.rfl

/-- The inverse image of a tensor product. -/
theorem pullback_tensor (L M : StackModule π) (F : Z ⥤ Y) :
    (L.tensor M).pullback F = (L.pullback F).tensor (M.pullback F) :=
  ext_map rfl fun _ => HEq.rfl

/-- The inverse image of a constant module. -/
theorem pullback_const (M : B.Modules) [M.IsQuasicoherent] (F : Z ⥤ Y) :
    (const π M).pullback F = const (F ⋙ π) M := by
  refine ext_map ?_ fun f => Scheme.Modules.heq_comparison M ?_ ?_ ?_ ?_ _ _
  all_goals rfl

end AlgebraicGeometry.StackModule
