import Canon.Geometry.Manifold.GenericMap.SheetData

/-!
# Oriented sheet data

The sheets of an oriented surface over the plane carry signs.

* `GenericMap.OrientedFoldsSheetData`: signed sheet data at crossing folds; the first cases are a
  region and a single fold.
* `GenericMap.OrientedCuspSheetData`: signed sheet data at a cusp.
-/

open Set

namespace GenericMap

/-- Oriented sheet data at `n` crossing folds: fold sheet data with a sign on each sheet of `S`
and, in each pair `T k`, one positive and one negative sheet.

See more: standard textbooks
Convention: as for `FoldsSheetData`, `S` is the region below every arc; another region has the sheets `FoldsSheetData.Region`, each with the sign of its summand, so no second sheet set is stored. -/
structure OrientedFoldsSheetData (n : ℕ) extends FoldsSheetData n where
  sign : S → ℤˣ
  signT : ∀ k, T k ≃ ℤˣ

/-- Oriented sheet data at a cusp: cusp sheet data with a sign on each sheet outside and inside the
cusp, which both maps keep, such that of the two sheets added by the first fold arc, those missed
by `i₀`, one is positive and one is negative. The two sheets missed by `i₁` then have opposite
signs too.

See more: standard textbooks
Convention: that one added sheet is positive and one negative is asked in the source of a fold region; here it is a law of the cusp as well, whose two fold arcs lie in such regions. Maps of pairs of sets are maps that keep the signs. -/
structure OrientedCuspSheetData (S S'' : Type) extends CuspSheetData S S'' where
  sign : S → ℤˣ
  sign'' : S'' → ℤˣ
  sign_i₀ : ∀ s, sign'' (i₀ s) = sign s
  sign_i₁ : ∀ s, sign'' (i₁ s) = sign s
  injOn_sign'' : InjOn sign'' (range i₀)ᶜ

end GenericMap
