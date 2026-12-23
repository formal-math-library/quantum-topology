import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The comparison of inverse images along equal maps

The isomorphism of the inverse images along two equal maps depends on the maps alone, not on how
they are written.

## Main results

* `AlgebraicGeometry.Scheme.Modules.heq_pullbackCongr`.
* `AlgebraicGeometry.Scheme.Modules.heq_comparison`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

/-- The isomorphisms of inverse images along two pairs of equal maps agree if the maps do. -/
theorem heq_pullbackCongr {X X' Y : Scheme.{u}} (M : Y.Modules) (hX : X = X') {f g : X ⟶ Y}
    {f' g' : X' ⟶ Y} (hf : f ≍ f') (w : f = g) (w' : f' = g') :
    (pullbackCongr w).hom.app M ≍ (pullbackCongr w').hom.app M := by
  subst hX hf w
  obtain rfl := w'
  rfl

/-- Along equal maps the comparisons `f^* g^* M ⟶ p^* M` are equal. -/
theorem heq_comparison {X Y X' Y' Z : Scheme.{u}} (M : Z.Modules) (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z} {p : X ⟶ Z} {p' : X' ⟶ Z}
    (hf : f ≍ f') (hg : g ≍ g') (w : f ≫ g = p) (w' : f' ≫ g' = p') :
    (pullbackComp f g).hom.app M ≫ (pullbackCongr w).hom.app M ≍
      (pullbackComp f' g').hom.app M ≫ (pullbackCongr w').hom.app M := by
  subst hX hY hf hg w
  obtain rfl := w'
  rfl

end AlgebraicGeometry.Scheme.Modules
