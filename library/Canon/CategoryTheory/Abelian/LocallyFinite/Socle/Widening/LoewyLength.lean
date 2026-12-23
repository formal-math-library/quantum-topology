import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.CategoryTheory.Abelian.LocallyFinite.Socle.Sanity
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder

universe v u u'

namespace CategoryTheory.SocleWidening

/-- In a locally finite abelian category the Loewy length of `X` is a natural number, and it is
at most `n` exactly when the socle filtration has reached `X` at step `n`. -/
theorem loewyLength_printed_of_isLocallyFiniteAbelian (k : Type u') [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [IsLocallyFiniteAbelian k C] (X : C) :
    haveI : ∀ Y : C, IsNoetherianObject Y :=
      fun Y => (IsLocallyFiniteAbelian.isFiniteLengthObject k Y).isNoetherianObject
    loewyLength X ≠ ⊤ ∧ ∀ n : ℕ, loewyLength X ≤ n ↔ socleFiltration X n = ⊤ := by
  have : ∀ Y : C, IsNoetherianObject Y :=
    fun Y => (IsLocallyFiniteAbelian.isFiniteLengthObject k Y).isNoetherianObject
  have : ∀ Y : C, IsArtinianObject Y :=
    fun Y => (IsLocallyFiniteAbelian.isFiniteLengthObject k Y).isArtinianObject
  exact ⟨loewyLength_ne_top X, loewyLength_le_iff X⟩

section Outside

attribute [local instance] isNoetherianObject_fgModuleCat_int

/-- In `FGModuleCat ℤ` not every object has finite length (some object is not Artinian), and the
nonzero object `ℤ` has Loewy length `⊤`. -/
theorem loewyLength_int_fg_outside :
    (¬ ∀ Y : FGModuleCat.{0} ℤ, IsArtinianObject Y) ∧ loewyLength (FGModuleCat.of ℤ ℤ) = ⊤ :=
  ⟨fun h => by
    have := h
    exact loewyLength_ne_top (FGModuleCat.of ℤ ℤ) loewyLength_junk_at_int,
    loewyLength_junk_at_int⟩

end Outside

end CategoryTheory.SocleWidening
