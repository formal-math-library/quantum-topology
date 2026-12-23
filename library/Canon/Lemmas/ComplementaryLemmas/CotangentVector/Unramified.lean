import Canon.AlgebraicGeometry.Perverse.CotangentVector
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Cotangent vectors of unramified schemes

A scheme that is unramified over a field, for example a finite disjoint union of points, has only
the zero cotangent vectors.

## Main results

* `ComplementaryLemmas.CotangentSpace.instSubsingleton`: all cotangent spaces are zero.
* `ComplementaryLemmas.CotangentVector.instUnique`: the cotangent bundle of a point is a point.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {Y : Over (Spec (.of k))}

attribute [local instance] stalkAlgebra

theorem surjective_algebraMap_stalk [IsIso Y.hom] (y : Y.left) :
    Function.Surjective (algebraMap k (Y.left.presheaf.stalk y)) := by
  have : Subsingleton Y.left := (Scheme.homeoOfIso (asIso Y.hom)).injective.subsingleton
  intro a
  obtain ⟨U, hy, s, rfl⟩ := Y.left.presheaf.exists_germ_eq a
  obtain rfl : U = ⊤ := by
    ext x
    simp [Subsingleton.elim x y, hy]
  have h : IsIso Y.hom.appTop := inferInstanceAs (IsIso (Y.hom.app ⊤))
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso Y.hom.appTop).2 s
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2 t
  exact ⟨c, rfl⟩

theorem formallyUnramified_algebraMap_stalk [FormallyUnramified Y.hom] (y : Y.left) :
    (algebraMap k (Y.left.presheaf.stalk y)).FormallyUnramified := by
  let P : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
  have : IsIso P.hom := inferInstanceAs (IsIso (𝟙 _))
  have h₁ : (algebraMap k (P.left.presheaf.stalk (Y.hom y))).FormallyUnramified :=
    .of_surjective (surjective_algebraMap_stalk _)
  have h₂ := h₁.comp (FormallyUnramified.stalkMap Y.hom y)
  convert h₂ using 1
  ext c
  exact (Scheme.Hom.germ_stalkMap_apply Y.hom ⊤ y trivial _).symm

/-- The cotangent spaces of a scheme that is unramified over `k` are zero. -/
instance CotangentSpace.instSubsingleton [FormallyUnramified Y.hom] (y : RationalPoint Y) :
    Subsingleton (CotangentSpace y) :=
  have : Algebra.FormallyUnramified k (Y.left.presheaf.stalk y.image) :=
    formallyUnramified_algebraMap_stalk y.image
  inferInstanceAs (Subsingleton (_ ⧸ _))

/-- The point has one rational point. -/
instance RationalPoint.instUnique [IsIso Y.hom] : Unique (RationalPoint Y) where
  default := Over.homMk (inv Y.hom)
  uniq y := by
    ext1
    rw [← cancel_mono Y.hom]
    exact (Over.w y).trans (IsIso.inv_hom_id Y.hom).symm

/-- A scheme whose structure morphism is a monomorphism has at most one rational point. -/
instance RationalPoint.instSubsingleton [Mono Y.hom] : Subsingleton (RationalPoint Y) where
  allEq y y' := Over.OverMorphism.ext ((cancel_mono Y.hom).1 ((Over.w y).trans (Over.w y').symm))

/-- An open subscheme of the point has at most one cotangent vector. -/
instance CotangentVector.instSubsingleton [Mono Y.hom] [FormallyUnramified Y.hom] :
    Subsingleton (CotangentVector Y) where
  allEq v v' := by
    obtain ⟨y, ξ⟩ := v
    obtain ⟨y', ξ'⟩ := v'
    obtain rfl := Subsingleton.elim y y'
    rw [Subsingleton.elim ξ ξ']

/-- The cotangent bundle of the point is a point. -/
instance CotangentVector.instUnique [IsIso Y.hom] : Unique (CotangentVector Y) where
  default := ⟨default, 0⟩
  uniq v := by
    obtain ⟨y, ξ⟩ := v
    obtain rfl := Unique.eq_default y
    rw [Subsingleton.elim ξ 0]

end ComplementaryLemmas
