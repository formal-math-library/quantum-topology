import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.CategoryTheory.Abelian.LocallyFinite.Socle.Sanity
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder

universe v u u'

namespace CategoryTheory.SocleWidening

/-- In a locally finite abelian category every object lies in some step `C_i` of the coradical
filtration. -/
theorem exists_coradicalFiltration_of_isLocallyFiniteAbelian (k : Type u') [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [IsLocallyFiniteAbelian k C] (X : C) :
    haveI : ∀ Y : C, IsNoetherianObject Y :=
      fun Y => (IsLocallyFiniteAbelian.isFiniteLengthObject k Y).isNoetherianObject
    ∃ i : ℕ, coradicalFiltration C i X := by
  have : ∀ Y : C, IsNoetherianObject Y :=
    fun Y => (IsLocallyFiniteAbelian.isFiniteLengthObject k Y).isNoetherianObject
  have : ∀ Y : C, IsArtinianObject Y :=
    fun Y => (IsLocallyFiniteAbelian.isFiniteLengthObject k Y).isArtinianObject
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (loewyLength_ne_top X)
  refine ⟨n, ?_⟩
  change loewyLength X ≤ (n : ℕ∞) + 1
  rw [← hn]
  exact le_self_add

section Outside

attribute [local instance] isNoetherianObject_fgModuleCat_int

/-- In `FGModuleCat ℤ` not every object has finite length (some object is not Artinian), and the
nonzero object `ℤ` lies in no `C_i`. -/
theorem coradicalFiltration_int_fg_outside :
    (¬ ∀ Y : FGModuleCat.{0} ℤ, IsArtinianObject Y) ∧
      ∀ i : ℕ, ¬ coradicalFiltration (FGModuleCat.{0} ℤ) i (FGModuleCat.of ℤ ℤ) :=
  ⟨fun h => by
    have := h
    exact loewyLength_ne_top (FGModuleCat.of ℤ ℤ) loewyLength_junk_at_int,
    not_coradicalFiltration_int_fg⟩

end Outside

end CategoryTheory.SocleWidening
