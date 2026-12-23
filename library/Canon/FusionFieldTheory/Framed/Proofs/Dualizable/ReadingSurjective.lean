/-
Every 1-morphism between labelled objects is read from a bimodule category.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TCReading

/-!
# The reading of a presentation is essentially surjective

* `FusionFieldTheory.Dualizable.exists_reading_one_iso`: a 1-morphism between the objects of two
  finite tensor categories is, up to an invertible 2-morphism, read from a bimodule category.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}

/-- A 1-morphism between labelled objects is read from a bimodule category, up to an invertible
2-morphism. -/
theorem exists_reading_one_iso (f : (reading P).pt C ⟶ (reading P).pt D) :
    ∃ M : FinBimodCat k C D, Nonempty ((reading P).one M ≅ f) := by
  obtain ⟨p, rfl⟩ := exists_arrFunctor_obj_eq P.complete (P.obj C) (P.obj D) f
  obtain ⟨M, hM⟩ := P.one_essSurj p
  obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj hM
  exact ⟨M, ⟨(arrFunctor P.complete (P.obj C) (P.obj D)).mapIso i⟩⟩

end FusionFieldTheory.Dualizable
