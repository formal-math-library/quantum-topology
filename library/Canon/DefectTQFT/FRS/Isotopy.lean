/-
Isotopies of isomorphisms of world sheets.
-/
import Canon.DefectTQFT.FRS.Symmetry

/-!
# Isotopic isomorphisms of world sheets

Two isomorphisms of world sheets give the same mapping class when an isotopy joins them through
isomorphisms.

## Main definitions

* `DefectTQFT.FRS.WorldSheet.Iso.IsIsotopic f g`: the isomorphisms are isotopic.
-/

open CategoryTheory MonoidalCategory MonObj
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A}

/-- The isomorphisms `f` and `g` of world sheets represent the same class of `Map(X, Y)`: a
smooth family of isomorphisms, so each keeping all the markings, leads from `f` to `g`.
By `DefectTQFT.FRS.WorldSheet.Iso.exists_equiv_quot_isIsotopic` the classes are the source's: the
homotopy classes of the orientation preserving homeomorphisms that map each marked arc to an arc
with the same marking and each boundary segment to one with the same module.  For two isomorphisms
see `DefectTQFT.FRS.WorldSheet.Iso.isIsotopic_iff_exists_homotopy_arcs`.

See more: ffrs-tft-construction-rcft p.10
Convention: oriented world sheets; homotopy through the marked homeomorphisms is read as smooth isotopy through isomorphisms, indexed by the line with the ends at `0` and `1`. -/
def WorldSheet.Iso.IsIsotopic (f g : WorldSheet.Iso X Y) : Prop :=
  ∃ F : ℝ → WorldSheet.Iso X Y, F 0 = f ∧ F 1 = g ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × X.carrier => (F p.1).toDiffeomorph p.2

end DefectTQFT.FRS

end
