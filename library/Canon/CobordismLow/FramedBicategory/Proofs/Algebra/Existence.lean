import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Presentation
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Swallowtail
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation

/-!
# Every fully dualizable object is a value of the free bicategory on a fully dual pair

## Main results

* `CobordismLow.exists_fullyDualData`: a fully dualizable object is part of fully dual data.
* `CobordismLow.FreeFramed.exists_value`: it is a value at the positive point.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

open Canon Canon.SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A fully dualizable object is the positive object of fully dual data. -/
theorem exists_fullyDualData {X : M} (h : Canon.IsFullyDualizableObject X) :
    ∃ D : FullyDualData M, D.plus = X := by
  obtain ⟨d, p, -, l, r, ⟨adjL⟩, ⟨adjR⟩, -, -⟩ := exists_cusps_and_adjoints h
  let c : (unit : M) ⟶ tensorObj X d.dual := d.coev ≫ braiding d.dual X
  let i : d.coev ≅ c ≫ braiding X d.dual := Bord2.coevBraidTwice d.coev
  obtain ⟨q⟩ := d.zigzag'
  let d' : DualData X :=
    { dual := d.dual
      ev := d.ev
      coev := c ≫ braiding X d.dual
      zigzag := ⟨(Bord2.zigzagFstCongr (Iso.refl _) i).symm ≪≫ p⟩
      zigzag' := ⟨(Bord2.zigzagSndCongr (Iso.refl _) i).symm ≪≫ q⟩ }
  let p' : zigzagFst d'.ev d'.coev ≅ 𝟙 X :=
    (Bord2.zigzagFstCongr (Iso.refl _) i).symm ≪≫ p
  obtain ⟨q', hq, -⟩ := exists_cusp_swallowtail d' p'
  exact ⟨⟨X, d.dual, d.ev, c, r, l, p', q', adjR, adjL, hq⟩, rfl⟩

namespace FreeFramed

open Canon.SymmetricMonoidalPresentation

/-- The positive point of the presented bicategory is sent to every fully dualizable object by
some symmetric monoidal homomorphism, up to equivalence. -/
theorem exists_value (y : M) (h : Canon.IsFullyDualizableObject y) :
    ∃ Z : SymmetricMonoidalHomomorphism presentation.Free M,
      AreEquivalentObjects (Z.obj (Free.mk (.of Canon.Bord2.Oriented.Point.plus))) y := by
  obtain ⟨D, rfl⟩ := exists_fullyDualData h
  exact ⟨Free.evalHomomorphism D.toModel, 𝟙 D.plus, 𝟙 D.plus, ⟨(ρ_ _).symm⟩, ⟨ρ_ _⟩⟩

end FreeFramed

end CobordismLow
