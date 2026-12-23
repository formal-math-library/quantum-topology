import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.CategoryTheory.Abelian.LocallyFinite.Socle.Sanity
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder

universe v u v' u' w

namespace CategoryTheory.SocleWidening

open Limits

/-- For an exact additive functor `F` between locally finite `k`-linear abelian categories, `Y`
lies in `Im F` exactly when it is the target of an epimorphism from a subobject of some `F X`. -/
theorem subquotientImage_iff_of_isLocallyFiniteAbelian (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [IsLocallyFiniteAbelian k C] {D : Type u'}
    [Category.{v'} D] [Abelian D] [Linear k D] [IsLocallyFiniteAbelian k D] (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (Y : D) :
    F.subquotientImage Y ↔
      ∃ (X : C) (W : Subobject (F.obj X)) (p : (W : D) ⟶ Y), Epi p := by
  constructor
  · rintro ⟨X, W, i, p, hi, hp⟩
    exact ⟨X, Subobject.mk i, (Subobject.underlyingIso i).hom ≫ p, epi_comp _ _⟩
  · rintro ⟨X, W, p, hp⟩
    exact ⟨X, W, W.arrow, p, inferInstance, hp⟩

/-- In the poset `{⊥, a, b}` (not a preadditive category), `b` lies in the image of the constant
functor at `a`: it is a quotient of the subobject `⊥` of `a`. -/
theorem subquotientImage_poset_outside :
    ((Functor.const (WithBot (Unit ⊕ Unit))).obj
        ((Sum.inl () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))).subquotientImage
      ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit)) :=
  inr_mem_subquotientImage_const_inl

end CategoryTheory.SocleWidening
