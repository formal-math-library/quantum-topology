/-
Natural endomorphisms of labels that fix a point and a copoint are invertible.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CompositeRestrict
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Core
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreGenerators
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.LabelData

/-!
# Invertibility of natural endomorphisms of labels

* `BraidedDualizability.TensBridge.LabelData.isIso_of_natural`: an endomorphism of every label
  that commutes with the labels of functors and fixes, for every tensor category, the label of
  some functor into it and of some functor out of it read backwards, is an isomorphism.
-/

universe w v u

open CategoryTheory MonoidalCategory PrTensor

namespace BraidedDualizability.TensBridge.LabelData

variable {k : Type u} [Field k] {H : Type w} [Category.{v} H] [MonoidalCategory H]

/-- A natural endomorphism of labels that fixes a point and a copoint of every tensor category
is invertible. -/
theorem isIso_of_natural (L : LabelData k H) (Z : ∀ C, L.obj C ⟶ L.obj C)
    (hnat : ∀ (A B : TensCat k) (F : A.carrier ⥤ B.carrier) [F.Monoidal]
      (hF : IsCocontinuousLinear k F),
      L.hom (restrictLeft F hF (BimodCatB.regular B)) ≫ Z B =
        Z A ≫ L.hom (restrictLeft F hF (BimodCatB.regular B)))
    (hpoint : ∀ C : TensCat k, ∃ (A : TensCat k) (F : A.carrier ⥤ C.carrier) (_ : F.Monoidal)
      (hF : IsCocontinuousLinear k F),
      L.hom (restrictLeft F hF (BimodCatB.regular C)) ≫ Z C =
        L.hom (restrictLeft F hF (BimodCatB.regular C)))
    (hcopoint : ∀ C : TensCat k, ∃ (A : TensCat k) (F : A.carrier ⥤ C.carrier) (_ : F.Monoidal)
      (hF : IsCocontinuousLinear k F),
      Z C ≫ L.hom (restrictRight F hF (BimodCatB.regular C)) =
        L.hom (restrictRight F hF (BimodCatB.regular C)))
    (C : TensCat k) : IsIso (Z C) := by
  choose η hη using fun D => L.hom_surjective (Z D)
  have hcomm : CommutesWithFunctors η := fun A B F _ hF => by
    obtain ⟨Q, ⟨c⟩⟩ :=
      exists_bimodComposite (η A) (restrictLeft F hF (BimodCatB.regular B))
    obtain ⟨Q', ⟨c'⟩⟩ :=
      exists_bimodComposite (restrictLeft F hF (BimodCatB.regular B)) (η B)
    refine ⟨Q, Q', ⟨c⟩, ⟨c'⟩, (L.hom_eq_iff Q Q').1 ?_⟩
    rw [L.hom_composite c, L.hom_composite c', hη, hη, hnat A B F hF]
  have hright : ∀ D : TensCat k, ∃ g : (η D).carrier,
      ((MonoidalRightAction.curriedAction D.carrier (η D).carrier).flip.obj g).IsEquivalence :=
    fun D => by
      obtain ⟨A, F, _, hF, hfix⟩ := hpoint D
      obtain ⟨c⟩ := nonempty_composite_restrictLeft_regular (F := F) (hF := hF) (η D)
      refine exists_rightGenerator_of_restrictLeft (F := F) (hF := hF)
        ((L.hom_eq_iff _ _).1 ?_)
      rw [L.hom_composite c, hη, hfix]
  have hleft : ∀ D : TensCat k, ∃ g : (η D).carrier,
      ((MonoidalLeftAction.curriedAction D.carrier (η D).carrier).flip.obj g).IsEquivalence :=
    fun D => by
      obtain ⟨A, F, _, hF, hfix⟩ := hcopoint D
      obtain ⟨c⟩ := nonempty_composite_restrictRight_regular F hF (η D)
      refine exists_leftGenerator_of_restrictRight (F := F) (hF := hF)
        ((L.hom_eq_iff _ _).1 ?_)
      rw [L.hom_composite c, hη, hfix]
  obtain ⟨M, N, Q, Q', hM, ⟨c⟩, ⟨c'⟩, hQ, hQ'⟩ :=
    exists_inverse_of_commutesWithFunctors hcomm hright hleft C
  have hMZ : L.hom M = Z C := ((L.hom_eq_iff _ _).2 hM).trans (hη C)
  exact ⟨⟨L.hom N,
    by rw [← hMZ, ← L.hom_composite c, (L.hom_eq_iff _ _).2 hQ, L.hom_regular],
    by rw [← hMZ, ← L.hom_composite c', (L.hom_eq_iff _ _).2 hQ', L.hom_regular]⟩⟩

end BraidedDualizability.TensBridge.LabelData
