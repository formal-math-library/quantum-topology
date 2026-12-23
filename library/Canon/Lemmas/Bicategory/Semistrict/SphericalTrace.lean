import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.Bicategory.Semistrict.PlanarTrace

/-!
# The 2-spherical traces of a spherical 2-category agree on all 2-endomorphisms

A pivotal 2-category is spherical when the front and the back 2-spherical trace agree on the
2-endomorphisms of the identity 1-morphisms of its objects.  They then agree on the
2-endomorphisms of every 1-morphism `f : A ⟶ X`: each of the two traces of `α : f ⟹ f` is the
same trace of the right planar trace of `α`, a 2-endomorphism of the identity of `X`.

## Main results

* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.backTrace_rightTrace`,
  `frontTrace_rightTrace`: a 2-spherical trace of a 2-endomorphism is the same trace of its
  right planar trace.
* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.IsSpherical.frontTrace_eq_backTrace`:
  in a spherical 2-category the two 2-spherical traces of every 2-endomorphism agree.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P)

/-- The back 2-spherical trace of a 2-endomorphism `α` of a 1-morphism with target `X` is the
back 2-spherical trace of the right planar trace of `α`, a 2-endomorphism of the identity
of `X`. -/
theorem backTrace_rightTrace {A X : B} {f : A ⟶ X} (α : f ⟶ f) :
    V.backTrace (P.rightTrace α) = V.backTrace α :=
  P.rightTrace_tensorRight_whiskerRight (V.dualObj X) α (V.ev X)

/-- The front 2-spherical trace of a 2-endomorphism `α` of a 1-morphism with target `X` is
the front 2-spherical trace of the right planar trace of `α`, a 2-endomorphism of the identity
of `X`. -/
theorem frontTrace_rightTrace {A X : B} {f : A ⟶ X} (α : f ⟶ f) :
    V.frontTrace (P.rightTrace α) = V.frontTrace α :=
  P.rightTrace_tensorLeft_whiskerRight (V.dualObj X) α (V.evDual X)

/-- In a spherical 2-category the front and the back 2-spherical trace of a 2-endomorphism of
any 1-morphism are equal. -/
theorem IsSpherical.frontTrace_eq_backTrace (hS : V.IsSpherical) {A X : B} {f : A ⟶ X}
    (α : f ⟶ f) : V.frontTrace α = V.backTrace α := by
  rw [← V.frontTrace_rightTrace α, ← V.backTrace_rightTrace α]
  exact hS X _

/-- A pivotal 2-category is spherical if and only if the front and the back 2-spherical trace
agree on the 2-endomorphisms of all 1-morphisms. -/
theorem isSpherical_iff_forall_frontTrace_eq_backTrace :
    V.IsSpherical ↔ ∀ {A X : B} {f : A ⟶ X} (α : f ⟶ f), V.frontTrace α = V.backTrace α :=
  ⟨fun hS _ _ _ α => hS.frontTrace_eq_backTrace V α, fun h _ α => h α⟩

end CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal
