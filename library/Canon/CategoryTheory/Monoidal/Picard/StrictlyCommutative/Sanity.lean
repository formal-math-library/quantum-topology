import Canon.CategoryTheory.Monoidal.Picard.StrictlyCommutative
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete

namespace D1150Probe

open CategoryTheory MonoidalCategory

/-- Test-side instance: Mathlib's braiding on `Discrete M` (`Braided/Basic.lean`, line 588) is
symmetric; only the Prop field `symmetry` is supplied here, no data. -/
instance discreteSymmetric (M : Type) [CommMonoid M] : SymmetricCategory (Discrete M) where
  symmetry _ _ := rfl

/-- The defining unfolding. -/
example (P : Type) [Category P] [MonoidalCategory P] [SymmetricCategory P] :
    IsStrictlyCommutativePicard P ↔
      (IsGroupoid P ∧ ∀ X : P, ∃ Y : P, Nonempty (X ⊗ Y ≅ 𝟙_ P)) ∧
        ∀ X : P, (β_ X X).hom = 𝟙 (X ⊗ X) :=
  and_congr_left' ⟨fun h => ⟨h.toIsGroupoid, h.exists_tensor_iso_unit⟩,
    fun h => { toIsGroupoid := h.1, exists_tensor_iso_unit := h.2 }⟩

/-- A strictly commutative Picard category is a Picard category. -/
theorem isPicardCategory_of {P : Type} [Category P] [MonoidalCategory P] [SymmetricCategory P]
    (h : IsStrictlyCommutativePicard P) : IsPicardCategory P :=
  h.1

/-- The discrete symmetric monoidal category of an abelian group is a strictly commutative
Picard category. -/
theorem discrete_isStrictlyCommutativePicard (G : Type) [CommGroup G] :
    IsStrictlyCommutativePicard (Discrete G) := by
  refine ⟨{ exists_tensor_iso_unit := fun X => ⟨⟨X.as⁻¹⟩, ⟨Discrete.eqToIso (by simp)⟩⟩ },
    fun X => ?_⟩
  rfl

/-- The discrete symmetric monoidal category of `Multiplicative ℤ` (the
π₀-shadow of `Z tors(X)`) is a strictly commutative Picard category. -/
theorem discrete_multiplicative_int_isStrictlyCommutativePicard :
    IsStrictlyCommutativePicard (Discrete (Multiplicative ℤ)) :=
  discrete_isStrictlyCommutativePicard _

/-- The trivial one-object category. -/
theorem punit_isStrictlyCommutativePicard :
    IsStrictlyCommutativePicard (Discrete (Multiplicative (ZMod 1))) :=
  discrete_isStrictlyCommutativePicard _

/-- `(ℕ, +)` is not group-like, so `Discrete (Multiplicative ℕ)` is no
strictly commutative Picard category (the object `1` has no `⊗`-inverse). -/
theorem not_isStrictlyCommutativePicard_nat :
    ¬ IsStrictlyCommutativePicard (Discrete (Multiplicative ℕ)) := by
  rintro ⟨hP, _⟩
  have hinv := hP.exists_tensor_iso_unit
  obtain ⟨Y, ⟨e⟩⟩ := hinv ⟨Multiplicative.ofAdd 1⟩
  have h := congrArg Multiplicative.toAdd (Discrete.eq_of_hom e.hom)
  simp [MonoidalCategory.tensorObj] at h

end D1150Probe
