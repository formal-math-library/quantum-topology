/-
Values of evident pastings in charts by circles.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.ProductCharts
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.EvidentPastings

/-!
# Values of evident pastings in charts by circles

When the values of chains have comparisons with circles of framed Frobenius data, a product of
chains has a chart by a list of circles. If the rotation of each chain is read as a rotation of its
circle, the evident pastings are read as composites of circle operations, the braidings being the
exchanges.

## Main definitions

* `CobordismLow.FreeFramed.circlesChart`: the chart of the circles of chains.

## Main results

* `CobordismLow.FreeFramed.IsEvident.generated`: evident pastings are composites of operations.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory MonoidalCategory Canon Canon.SymmetricMonoidalComputad
  Canon.SymmetricMonoidalPresentation Canon.SymmetricMonoidalPresentation.Free
  Canon.SymmetricMonoidalBicategory
open Canon.SymmetricMonoidalBicategoryData (unit)

universe w v u

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Y Y' X X' P P' L L' : C}

/-- A morphism of the second factors, read through comparisons of both. -/
theorem tensorIso_inv_whiskerLeft (c : Y ≅ X) (a : P ≅ L) (a' : P' ≅ L') (f : P ⟶ P') :
    (c ⊗ᵢ a).inv ≫ Y ◁ f ≫ (c ⊗ᵢ a').hom = X ◁ (a.inv ≫ f ≫ a'.hom) := by
  simp [← id_tensorHom]

/-- A morphism of the first factors, read through comparisons of both. -/
theorem tensorIso_inv_whiskerRight (c : Y ≅ X) (c' : Y' ≅ X') (a : P ≅ L) (g : Y ⟶ Y') :
    (c ⊗ᵢ a).inv ≫ g ▷ P ≫ (c' ⊗ᵢ a).hom = (c.inv ≫ g ≫ c'.hom) ▷ L := by
  simp [← tensorHom_id]

/-- An exchange, read through comparisons of the three factors. -/
theorem tensorIso_inv_crossing [BraidedCategory C] (c : Y ≅ X) (c' : Y' ≅ X') (a : P ≅ L) :
    (c ⊗ᵢ c' ⊗ᵢ a).inv ≫ tensorCrossing Y Y' P ≫ (c' ⊗ᵢ c ⊗ᵢ a).hom =
      tensorCrossing X X' L := by
  rw [Iso.inv_comp_eq]
  exact (tensorCrossing_naturality c.hom c'.hom a.hom).symm

end Monoidal

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {ι : Type}
  {J : (colouredPresentation ι).Model M} {F : FramedFrobenius ((unit : M) ⟶ unit)}
  {q : List ι → ℤ} (χ : ∀ l, J.evalHom (chainCircle l) ≅ F.X (q l))

/-- The circles of chains as a list of circles. -/
def circlesChart : ∀ ls : List (List ι), J.evalHom (circlesHom ls) ≅ F.legsObj (ls.map q)
  | [] => Iso.refl _
  | l :: ls => MonoidalCategory.tensorIso (χ l) (circlesChart ls)

/-- Where rotations of chains are read as rotations of circles, evident pastings are read as
composites of circle operations. -/
theorem IsEvident.generated {R : ∀ a b : List ι, chainCircle (a ++ b) ≅ chainCircle (b ++ a)}
    (hR : ∀ a b : List ι, ∃ (n : ℤ) (h : q (a ++ b) = q (b ++ a)),
      (χ (a ++ b)).inv ≫ evalCell J (R a b).hom ≫ (χ (b ++ a)).hom =
        F.spin (q (a ++ b)) n ≫ eqToHom (congrArg F.X h))
    {ls ls' : List (List ι)} {e : circlesHom ls ≅ circlesHom ls'} (he : IsEvident R e) :
    F.Generated (ls.map q) (ls'.map q)
      ((circlesChart χ ls).inv ≫ evalCell J e.hom ≫ (circlesChart χ ls').hom) := by
  have key : ∀ {ps qs : List ℤ} {g g' : F.legsObj ps ⟶ F.legsObj qs},
      F.Generated ps qs g → g' = g → F.Generated ps qs g' := fun h e ↦ e ▸ h
  induction he with
  | refl ls =>
    rw [Iso.refl_hom, evalCell_id, Category.id_comp, Iso.inv_hom_id]
    exact .swaps (.refl _)
  | @trans _ ls' _ e e' _ _ ih ih' =>
    refine key (ih.comp ih') ?_
    rw [Iso.trans_hom, evalCell_comp]
    simp
  | @cons l ls ls' e _ ih =>
    refine key (ih.lift (q l)) ?_
    erw [evalCell_whiskerLeft]
    exact tensorIso_inv_whiskerLeft (C := (unit : M) ⟶ unit) (χ l) _ _ _
  | swap l m ls =>
    refine key (FramedFrobenius.Generated.swaps
      (FramedFrobenius.Swaps.head (F := F) (q l) (q m) (ls.map q))) ?_
    erw [evalCell_comp, evalCell_comp, evalCell_whiskerRight, evalCell_endUnitBraiding]
    exact tensorIso_inv_crossing (C := (unit : M) ⟶ unit) (χ l) (χ m) _
  | rotate a b ls =>
    obtain ⟨n, h, hn⟩ := hR a b
    refine key ((FramedFrobenius.Generated.spin (F := F) (q (a ++ b)) n (ls.map q)).congr rfl
      (congrArg (fun p ↦ p :: ls.map q) h)) ?_
    erw [evalCell_whiskerRight]
    refine (tensorIso_inv_whiskerRight (C := (unit : M) ⟶ unit)
      (χ (a ++ b)) (χ (b ++ a)) _ _).trans ?_
    rw [hn, comp_whiskerRight, eqToHom_whiskerRight]
    simp

end CobordismLow.FreeFramed
