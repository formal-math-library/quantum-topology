import Canon.ClassicalLanglands.QuasiCoherentFamily
import Canon.DerivedGeometry.DModuleTuples
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The family of derived categories of D-modules

The category of operators of complexes of left D-modules on smooth schemes, with the
quasi-isomorphisms in its fibres inverted, is the family of derived infinity-categories of left
D-modules with derived tensor product and derived inverse image.

## Main definitions

* `DerivedGeometry.IsDerivedDModuleFamily`: a map is the family of derived categories.
-/

universe u

open CategoryTheory Simplicial InfinityCat AlgebraicGeometry

namespace DerivedGeometry

/-- A map `q : E ⟶ N(Smᵒᵖ × Fin_*)`, with `L : N(DModuleTuple) ⟶ E` over the base, is the *family
of derived infinity-categories of left D-modules* on smooth schemes over a field of characteristic
zero if `L` exhibits the quasicategory `E` as a localisation at the quasi-isomorphisms in the
fibres.  Over a scheme that is also quasi-compact and separated the fibre of such a map is the
derived category; derived tensor product and inverse image are its coCartesian transport.

See more: standard textbooks
Convention: derived categories are presented by complexes of D-modules with quasi-coherent terms, K-flat over `O`, which resolve every complex on quasi-compact separated smooth schemes; on others this is a default. The family is their localisation; that it is a coCartesian fibration is a theorem, not assumed. -/
structure IsDerivedDModuleFamily {k : Type u} [Field k] [CharZero k]
    {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    [∀ X : P.FullSubcategory, Smooth X.obj.hom] {E : SSet.{u + 1}} (L : nerve (DModuleTuple P) ⟶ E)
    (q : E ⟶ Scheme.operatorBase P) : Prop where
  /-- The localisation lies over the base. -/
  comp_proj : L ≫ q = nerveMap (DModuleTuple.proj (P := P))
  /-- The map is a localisation at the fibrewise quasi-isomorphisms; in particular its target is a
  quasicategory. -/
  isLocalization : InfinityCat.IsLocalization L
    {e | DModuleTuple.quasiIso P (e : ComposableArrows (DModuleTuple P) 1).hom}

end DerivedGeometry
