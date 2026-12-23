import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.CategoryTheory.Abelian.LocallyFinite.Socle.Sanity
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder

universe v u u'

namespace CategoryTheory.SocleWidening

open Limits

/-- An object of finite length is a Noetherian object. -/
theorem isNoetherianObject_of_isFiniteLengthObject {C : Type u} [Category.{v} C] {X : C}
    (h : IsFiniteLengthObject X) : IsNoetherianObject X :=
  h.isNoetherianObject

/-- In a locally finite abelian category every object is a Noetherian object, since every object
has finite length. -/
theorem isNoetherianObject_of_isLocallyFiniteAbelian (k : Type u') [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [IsLocallyFiniteAbelian k C] (X : C) :
    IsNoetherianObject X :=
  isNoetherianObject_of_isFiniteLengthObject (IsLocallyFiniteAbelian.isFiniteLengthObject k X)

/-- In a locally finite abelian category the socle filtration of every object is the printed
finite chain: it reaches `X` at some step, and each step before that is strict. -/
theorem socleFiltration_printed_of_isLocallyFiniteAbelian (k : Type u') [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [IsLocallyFiniteAbelian k C] (X : C) :
    haveI : ∀ Y : C, IsNoetherianObject Y := isNoetherianObject_of_isLocallyFiniteAbelian k
    (∃ n, socleFiltration X n = ⊤) ∧
      ∀ n, socleFiltration X n ≠ ⊤ → socleFiltration X n < socleFiltration X (n + 1) := by
  have : ∀ Y : C, IsNoetherianObject Y := isNoetherianObject_of_isLocallyFiniteAbelian k
  have : ∀ Y : C, IsArtinianObject Y :=
    fun Y => (IsLocallyFiniteAbelian.isFiniteLengthObject k Y).isArtinianObject
  exact ⟨exists_socleFiltration_eq_top_univ X, fun _ hn => socleFiltration_lt_succ hn⟩

section Outside

attribute [local instance] isNoetherianObject_fgModuleCat_int

/-- In `FGModuleCat ℤ` not every object has finite length (some object is not Artinian), and the
socle filtration of `ℤ` is `0` at every step, so it never reaches the nonzero object `ℤ`. -/
theorem socleFiltration_int_fg_outside :
    (¬ ∀ Y : FGModuleCat.{0} ℤ, IsArtinianObject Y) ∧
      ∀ n, socleFiltration (FGModuleCat.of ℤ ℤ) n = ⊥ :=
  ⟨fun h => by
    have := h
    exact loewyLength_ne_top (FGModuleCat.of ℤ ℤ) loewyLength_junk_at_int,
    socleFiltration_int_fg⟩

end Outside

end CategoryTheory.SocleWidening
