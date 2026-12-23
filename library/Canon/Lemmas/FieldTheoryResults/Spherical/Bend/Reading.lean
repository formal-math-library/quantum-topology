/-
The zigzag of the evaluation fixes every right module category.
-/
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.CoevaluationComposite
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.EvaluationComposite
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.ReadingUnit

/-!
# The zigzag on module categories

In a monoidal reading, following a right `C`-module category `M` by the zigzag of the evaluation
and the coevaluation is bending `M` twice, so it gives `M` back. No associator is computed.

* `FieldTheoryResults.Spherical.one_comp_zigzagSnd`.
-/

namespace FieldTheoryResults.Spherical

open CategoryTheory MonoidalCategory TensorCat

open FusionFieldTheory.Dualizable

open TensorCat.FinTensorCat (vect)

universe w v u

variable {k : Type w} [Field k] {W : Type u} [Category.{v} W] [MonoidalCategory W]
  (R : MonoidalReading k W) {C E : FinTensorCat.{w, w, w + 1} k}
  (P : FinTensorCat.Product C C.mop E)

include R in
/-- **A double bend is the identity**: every right module category is fixed by the zigzag. -/
theorem one_comp_zigzagSnd (M : FinBimodCat k (vect k) C) :
    R.one M ≫ zigzagSnd (R.copairing P.swap P.swap.coevaluation) (R.pairing P P.evaluation) =
      R.one M := by
  obtain ⟨U, hU⟩ := C.mop.exists_product_isLeftUnit
  obtain ⟨U', hU'⟩ := C.exists_product_isLeftUnit
  obtain ⟨Q, ⟨e⟩⟩ := FinBimodCat.exists_externalProduct M (FinBimodCat.regular C.mop) U P
  obtain ⟨c⟩ := nonempty_composite_evaluation hU e
  obtain ⟨Q', ⟨e'⟩⟩ :=
    FinBimodCat.exists_externalProduct (transpose M) (FinBimodCat.regular C) P.swap U'
  obtain ⟨c'⟩ := nonempty_composite_coevaluation hU' e'
  -- the inner bend
  have h₁ : (λ_ (R.pt C.mop)).inv ≫ (R.unit.hom ≫ R.one M) ▷ R.pt C.mop ≫
      R.pairing P P.evaluation = R.one (transpose M) ≫ R.unit.inv := by
    simp only [MonoidalReading.pairing, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (R.whiskerRight_one e), ← reassoc_of% (R.one_comp c),
      reassoc_of% (prod_comp_one_of_isLeftUnit R hU (transpose M))]
    simp
  rw [← cancel_epi R.unit.hom, ← Category.assoc, comp_zigzagSnd, h₁]
  simp only [MonoidalReading.copairing, comp_whiskerRight, Category.assoc]
  have h₂ : (R.prod P.swap).inv ≫ R.one (transpose M) ▷ R.pt C =
      R.one Q' ≫ (R.prod U').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← R.whiskerRight_one e', Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% h₂, ← reassoc_of% (R.one_comp c')]
  congr 1
  exact one_comp_prod_of_isLeftUnit R hU' M

end FieldTheoryResults.Spherical
