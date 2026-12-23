import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.CategoryTheory.Abelian.LocallyFinite.Socle.Sanity
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder

universe v u u'

namespace CategoryTheory.SocleWidening

/-- In a locally finite abelian category the socle of `X` is the least upper bound of the simple
subobjects of `X`. -/
theorem isLUB_socle_of_isLocallyFiniteAbelian (k : Type u') [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [IsLocallyFiniteAbelian k C] (X : C) :
    haveI : IsNoetherianObject X :=
      (IsLocallyFiniteAbelian.isFiniteLengthObject k X).isNoetherianObject
    IsLUB {T : Subobject X | Simple (T : C)} (socle X) := by
  have : IsNoetherianObject X :=
    (IsLocallyFiniteAbelian.isFiniteLengthObject k X).isNoetherianObject
  exact ⟨fun T (hT : Simple (T : C)) => le_socle T, fun S hS => socle_le S fun T hT => hS hT⟩

section Outside

attribute [local instance] isNoetherianObject_fgModuleCat_int

/-- In `FGModuleCat ℤ` not every object has finite length (some object is not Artinian), and the
socle of `ℤ` is `0`. -/
theorem socle_int_fg_outside :
    (¬ ∀ Y : FGModuleCat.{0} ℤ, IsArtinianObject Y) ∧ socle (FGModuleCat.of ℤ ℤ) = ⊥ :=
  ⟨fun h => by
    have := h
    exact loewyLength_ne_top (FGModuleCat.of ℤ ℤ) loewyLength_junk_at_int,
    socle_int_fg_eq_bot⟩

end Outside

end CategoryTheory.SocleWidening
