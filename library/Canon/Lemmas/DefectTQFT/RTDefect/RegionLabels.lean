/-
The labels of the regions of a theory with surface defects.
-/
import Canon.DefectTQFT.RTDefect.Data
import Canon.DefectTQFT.RTDefect.Data.Sides
import Canon.Lemmas.DefectTQFT.RTDefect.PointSigns

/-!
# The labels of the regions

## Main results

* `DefectTQFT.RTDefect.leadsBetween_bulkLabel_iff`: a surface leads from the label of `i` to the
  label of `j` if and only if it is one between these two categories.
* `DefectTQFT.RTDefect.eq_bulkLabel`: one category has one label of regions.
-/

open CategoryTheory MonoidalCategory

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- A surface leads from the label of the category `i` to that of the category `j` if and only if
it is labelled by an algebra between these two categories. -/
theorem leadsBetween_bulkLabel_iff (w : WallLabel P) (i j : ι) :
    LeadsBetween (D := rtDefectData P E) w (bulkLabel P E i) (bulkLabel P E j) ↔
      w.source = i ∧ w.target = j :=
  twoPointSphere_eq_iff (L := (rtDefectData P E).Label)

/-- For one category `C` the set of labels of regions is `{C}`, whichever surfaces are admitted. -/
theorem eq_bulkLabel [Subsingleton ι] (i : ι) (W : Option (Set (WallLabel P)))
    (x : (rtDefectData P E W).Label 3) : x = bulkLabel P E i W :=
  match W with
  | none => Subsingleton.elim (α := ι) x i
  | some _ => Subtype.ext (Subsingleton.elim (α := ι) x.1 i)

end DefectTQFT.RTDefect
