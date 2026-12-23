import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.CategoryTheory.Abelian.LocallyFinite.Socle.Sanity
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder

universe v u u'

namespace CategoryTheory.SocleWidening

/-- In a locally finite abelian category the class of `X` lies in `O(C)` exactly when `X` is a
simple object. -/
theorem mk_mem_simpleIsoClasses_iff_of_isLocallyFiniteAbelian (k : Type u') [Field k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [IsLocallyFiniteAbelian k C] (X : C) :
    Quotient.mk (isIsomorphicSetoid C) X ∈ simpleIsoClasses C ↔ Simple X :=
  mk_mem_simpleIsoClasses_iff X

section Outside

attribute [local instance] isNoetherianObject_fgModuleCat_int

/-- In `FGModuleCat ℤ` not every object has finite length (some object is not Artinian); there the
class of `ℤ/2` lies in `O(C)` and the class of `ℤ` does not. -/
theorem simpleIsoClasses_int_fg_outside :
    (¬ ∀ Y : FGModuleCat.{0} ℤ, IsArtinianObject Y) ∧
      Quotient.mk (isIsomorphicSetoid (FGModuleCat.{0} ℤ)) (FGModuleCat.of ℤ (ZMod 2)) ∈
        simpleIsoClasses (FGModuleCat.{0} ℤ) ∧
      Quotient.mk (isIsomorphicSetoid (FGModuleCat.{0} ℤ)) (FGModuleCat.of ℤ ℤ) ∉
        simpleIsoClasses (FGModuleCat.{0} ℤ) :=
  ⟨fun h => by
    have := h
    exact loewyLength_ne_top (FGModuleCat.of ℤ ℤ) loewyLength_junk_at_int,
    (mk_mem_simpleIsoClasses_iff _).2 simple_zmod_two_int_fg,
    fun h => not_simple_of_mono_int_fg (𝟙 _) ((mk_mem_simpleIsoClasses_iff _).1 h)⟩

end Outside

end CategoryTheory.SocleWidening
