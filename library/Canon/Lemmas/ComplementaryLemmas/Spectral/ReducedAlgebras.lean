import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# The reduction of a commutative algebra

The quotient of a commutative algebra by its nilradical is the universal map to a reduced algebra:
the reduced algebras are a reflective subcategory.

## Main definitions

* `ComplementaryLemmas.Spectral.reduce`: the functor `A ↦ A / nil A`.
* `ComplementaryLemmas.Spectral.reduceAdjunction`: it is left adjoint to the inclusion.

## Main results

* `ComplementaryLemmas.isUnitTransformation_nerveHomotopy`: the unit of an adjunction of functors, in the
  infinity-categories that they are.
-/

universe v u

open CategoryTheory InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- **The unit of an adjunction of functors is a unit transformation of their nerves.** -/
theorem isUnitTransformation_nerveHomotopy {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) :
    IsUnitTransformation (nerveMap F) (nerveMap G) (nerveHomotopy a.unit) :=
  InfinityCat.Adjunction.isUnitTransformation (F := nerveQCatMap F) (G := nerveQCatMap G)
    { unit := nerveHomotopy a.unit
      counit := nerveHomotopy a.counit
      ι₀_unit := ι₀_nerveHomotopy a.unit
      ι₁_unit := ι₁_nerveHomotopy a.unit
      ι₀_counit := ι₀_nerveHomotopy a.counit
      ι₁_counit := ι₁_nerveHomotopy a.counit
      left_triangle := (exists_prisms_of_adjunction a).1
      right_triangle := (exists_prisms_of_adjunction a).2 }

namespace Spectral

variable (R : CommRingCat.{u})

/-- The reduced algebras over a commutative ring. -/
abbrev ReducedAlgebra : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun A : CommAlgCat.{u} R => IsReduced A

variable {R} in
/-- The maps from the quotient by the nilradical to a reduced algebra. -/
def reduceHomEquiv (A : CommAlgCat.{u} R) (B : ReducedAlgebra R) :
    ((⟨CommAlgCat.of R (A ⧸ nilradical A),
      (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)⟩ :
        ReducedAlgebra R) ⟶ B) ≃ (A ⟶ B.obj) where
  toFun f := CommAlgCat.ofHom (f.hom.hom.comp (Ideal.Quotient.mkₐ R (nilradical A)))
  invFun g := ObjectProperty.homMk (CommAlgCat.ofHom
    (Ideal.Quotient.liftₐ (nilradical A) g.hom fun _ ha =>
      have := B.property
      ((mem_nilradical.1 ha).map g.hom).eq_zero))
  left_inv f := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  right_inv g := rfl

/-- The reduction `A ↦ A / nil A`. -/
def reduce : CommAlgCat.{u} R ⥤ ReducedAlgebra R :=
  Adjunction.leftAdjointOfEquiv (G := ObjectProperty.ι _) reduceHomEquiv fun _ _ _ _ _ => rfl

/-- The reduction is left adjoint to the inclusion of the reduced algebras. -/
def reduceAdjunction : reduce R ⊣ ObjectProperty.ι _ :=
  Adjunction.adjunctionOfEquivLeft (G := ObjectProperty.ι _) reduceHomEquiv fun _ _ _ _ _ => rfl

end Spectral

end ComplementaryLemmas
