/-
The identity of a smoothing without circles and marks is not its own negative.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ColourSum
import Canon.Lemmas.Export.LinkHom.EmptyComparison

/-!
# Signs on the empty smoothing

Over the field with seventeen elements the identity of a smoothing without circles and marks
differs from its negative.

## Main result

* `Export.EmptyComparison.neg_id_ne_id`.
-/

noncomputable section

namespace Export.EmptyComparison

open CategoryTheory BarNatan ClarkMorrisonWalker ColourSum

open scoped Classical in
/-- Twice the empty surface is not zero in characteristic seventeen. -/
theorem two_smul_id_empty_ne_zero :
    (2 : Seventeen) • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob Seventeen 1) ≠ 0 := by
  let Y := DisorientedSurface.product DisorientedSmoothing.empty
  have hY : Y.gradedSum = 1 := by
    have hR : IsEmpty Y.Region := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
    have hC : IsEmpty Y.Component := ⟨fun k => Quot.inductionOn k fun r => hR.elim r⟩
    have := Fintype.ofFinite Y.Component
    have hd : Y.degree = 0 := by
      simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, finsum_of_isEmpty]
    rw [DisorientedSurface.gradedSum, if_pos hd]
    simp [DisorientedSurface.colourSum, DisorientedSurface.colourWeight, finsum_eq_sum_of_fintype,
      finprod_of_isEmpty]
  rw [← DisCob.ofSurface_product]
  exact smul_ofSurface_ne_zero Y 2 (by rw [hY, mul_one]; decide)

/-- The identity of a bare smoothing differs from its negative in characteristic seventeen. -/
theorem neg_id_ne_id {S : DisorientedSmoothing} (hS : Bare S) :
    -𝟙 (DisCob.of S : DisCob Seventeen 1) ≠ 𝟙 _ := fun h => by
  have hE : Bare DisorientedSmoothing.empty :=
    ⟨inferInstanceAs (IsEmpty PEmpty), inferInstanceAs (IsEmpty PEmpty),
      inferInstanceAs (IsEmpty PEmpty)⟩
  have e := congrArg (fun z => DisCob.ofSurface (surface hE hS) ≫ z ≫
    DisCob.ofSurface (surface hS hE)) h
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, surface_comp] at e
  exact two_smul_id_empty_ne_zero ((two_smul _ _).trans (neg_eq_iff_add_eq_zero.1 e))

end Export.EmptyComparison
