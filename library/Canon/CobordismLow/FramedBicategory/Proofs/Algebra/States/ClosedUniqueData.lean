import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Colours

/-!
# The cusps of fully dual data as those of coloured elbows

The swallowtail of fully dual data, with the creation of the zigzag carried to the other side, and
the values of the coloured cusps in such data.

## Main results

* `CobordismLow.FullyDualData.zigzagCoevIso_whiskerLeft`: the swallowtail as an equation of the two
  cusps.
* `CobordismLow.FreeFramed.hom₂_colourData`: the values of the coloured cusps.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The swallowtail of fully dual data as an equation of its two cusps. -/
theorem FullyDualData.zigzagCoevIso_whiskerLeft (D : FullyDualData M) :
    (zigzagCoevIso D.ev (D.coev ≫ braiding D.plus D.minus)).hom ≫
        (D.coev ≫ braiding D.plus D.minus) ◁ tensorHom₂ D.cuspMinus.hom (𝟙 (𝟙 D.plus)) =
      (D.coev ≫ braiding D.plus D.minus) ◁ tensorHom₂ (𝟙 (𝟙 D.minus)) D.cuspPlus.hom := by
  have h := D.swallowtail
  dsimp only [swallowtailCell] at h
  generalize tensorId D.minus D.plus = t at h
  rw [Iso.inv_comp_eq, Category.comp_id, ← Category.assoc, ← Category.assoc,
    ← Iso.eq_comp_inv, Iso.hom_inv_id] at h
  simp only [Bicategory.whiskerLeft_comp, Category.assoc] at h
  rw [← cancel_epi (whiskerLeftIso (D.coev ≫ braiding D.plus D.minus)
      (tensorIso (Iso.refl (𝟙 D.minus)) D.cuspPlus)).inv]
  refine Eq.trans ?_ (whiskerLeftIso (D.coev ≫ braiding D.plus D.minus)
    (tensorIso (Iso.refl (𝟙 D.minus)) D.cuspPlus)).inv_hom_id.symm
  rw [← cancel_epi (whiskerLeftIso (D.coev ≫ braiding D.plus D.minus) t).inv,
    ← cancel_mono (whiskerLeftIso (D.coev ≫ braiding D.plus D.minus) t).hom]
  simpa [tensorIso] using h

namespace FreeFramed

variable {ι : Type} (kind : ι → Bool) (D : FullyDualData M)

/-- In fully dual data the coloured cusps are its two cusps and their inverses. -/
theorem hom₂_colourData :
    (colourData kind D).hom₂ ColouredCusp.plusDeath = D.cuspPlus.hom ∧
      (colourData kind D).hom₂ ColouredCusp.plusBirth = D.cuspPlus.inv ∧
      (colourData kind D).hom₂ ColouredCusp.minusDeath = D.cuspMinus.hom ∧
      (colourData kind D).hom₂ ColouredCusp.minusBirth = D.cuspMinus.inv :=
  ⟨rfl, rfl, rfl, rfl⟩

end FreeFramed

end CobordismLow
