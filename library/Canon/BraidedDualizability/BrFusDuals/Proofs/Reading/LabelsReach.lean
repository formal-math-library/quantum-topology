/-
The labels of a presented space reach every 1- and 2-morphism.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsTwo

/-!
# Labels reach every class

Every 1-morphism between two labelled objects is isomorphic to a labelled one, and so is every
2-morphism between two labelled 1-morphisms.

* `BraidedDualizability.Reading.exists_iso_oneLabel`, `exists_iso_twoLabel`
-/

noncomputable section

universe v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

/-- Every arrow between two labelled objects is a labelled one. -/
theorem exists_iso_oneLabel (X Y : S.Obj)
    (p : hoCat ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y))) :
    ∃ C : S.One X Y, Nonempty (hoCat.mk (P.one C) ≅ p) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨C, hC⟩ := P.one_essSurj x
  exact ⟨C, hoCat.nonempty_iso_of_isEquivalentObj hC⟩

/-- Every arrow between two labelled 1-morphisms is a labelled one. -/
theorem exists_iso_twoLabel {X Y : S.Obj} (C D : S.One X Y)
    (p : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D))) :
    ∃ M : S.Two C D, Nonempty (hoCat.mk (P.two M) ≅ p) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨M, hM⟩ := P.two_essSurj x
  exact ⟨M, hoCat.nonempty_iso_of_isEquivalentObj hM⟩

end BraidedDualizability.Reading

end
