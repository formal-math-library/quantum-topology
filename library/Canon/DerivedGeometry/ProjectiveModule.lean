import Canon.DerivedGeometry.Derivation
import Canon.DerivedGeometry.FreeModule
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Zero modules and finitely generated projective modules

A connective module over an animated algebra, given as a pair, is zero when it is a zero object
among the modules over the same algebra, and finitely generated projective when it is a retract of
a free module of finite rank among them.

## Main definitions

* `DerivedGeometry.animatedModules.IsZero X`.
* `DerivedGeometry.animatedModules.IsFiniteProjective X`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry.animatedModules

variable {k : Type u} [CommRing k]

/-- A pair, as a module over its algebra. -/
def overSelf (X : (animatedModules k) _⦋0⦌) :
    (modulesOver ((animatedModules.toAlgebra k).app _ X)) _⦋0⦌ :=
  ⟨X, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- The module of a pair `(B, M)` is zero: it is a zero object, that is an initial and final
object, of the infinity-category of connective modules over `B`.

See more: standard textbooks
Convention: the module is tested among connective modules over B, a full subcategory of the stable infinity-category of all modules over B that contains its zero objects. -/
def IsZero (X : (animatedModules k) _⦋0⦌) : Prop :=
  SSet.IsZeroVertex (modulesOver ((animatedModules.toAlgebra k).app _ X)) (overSelf X)

/-- The free module of rank `m` over `B`, among the modules over `B`. -/
def freeOver (m : ℕ) (B : (animatedAlgebras k) _⦋0⦌) : (modulesOver B) _⦋0⦌ :=
  ⟨free m B, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 (toAlgebra_free m B)⟩

/-- The module of a pair `(B, M)` is finitely generated projective: it is a direct summand of a
free module `B^m` of finite rank in degree zero, that is, a retract of one among the connective
modules over `B`.

See more: standard textbooks
Convention: direct summands are read as retracts, the same thing in a stable infinity-category of modules, and are taken among connective modules, a full subcategory containing all free ones. -/
def IsFiniteProjective (X : (animatedModules k) _⦋0⦌) : Prop :=
  ∃ (m : ℕ) (i : SSet.Edge (overSelf X) (freeOver m ((animatedModules.toAlgebra k).app _ X)))
    (r : SSet.Edge (freeOver m ((animatedModules.toAlgebra k).app _ X)) (overSelf X)),
    Nonempty (SSet.Edge.CompStruct i r (SSet.Edge.id (overSelf X)))

end DerivedGeometry.animatedModules

end
