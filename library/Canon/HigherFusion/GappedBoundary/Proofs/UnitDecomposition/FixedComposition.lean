/-
Composition with a fixed arrow whose 1-morphism has adjoints on both sides.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Transpose
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.ArrowSplitting
import Canon.Lemmas.HigherFusion.GappedBoundary.InductionFromAdjunction

/-!
# Composition with a fixed arrow

Composition with a fixed arrow last is read in the homotopy bicategory as composition with its
1-morphism, so it is an adjoint on the side on which that has one.

* `HigherFusion.nonempty_compRight_markedHom`
* `HigherFusion.adjoints_compRight`: a left and a right adjoint.
* `HigherFusion.adjoints_of_comp`, `HigherFusion.adjoints_of_comp_left`: being both passes through
  composition with equivalences.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  {a b c : Y.Obj}

/-- Composition with a fixed arrow last is composition with its 1-morphism. -/
theorem nonempty_compRight_markedHom (k : hoCat (Y.homSpace b c)) :
    Nonempty (compRight hY a k ⋙ markedHom hY a c ≅ markedHom hY a b ⋙
      Bicategory.postcomp (markedObj hY a) ((markedHom hY b c).obj k)) :=
  ⟨NatIso.ofComponents (fun p => markedCompIsoApp hY p k) fun {p p'} φ => by
    have h := markedCompIso_natural hY φ (𝟙 k)
    rw [(markedHom hY b c).map_id, Bicategory.whiskerLeft_id, Category.comp_id] at h
    exact h⟩

variable {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]

/-- A functor is an adjoint on both sides when its composite with an equivalence is. -/
theorem adjoints_of_comp {W : 𝒞 ⥤ 𝒟} {T : 𝒟 ⥤ ℰ} [T.IsEquivalence] {L : 𝒞 ⥤ ℰ} (i : W ⋙ T ≅ L)
    (h : L.IsLeftAdjoint ∧ L.IsRightAdjoint) : W.IsLeftAdjoint ∧ W.IsRightAdjoint := by
  let j : L ⋙ T.inv ≅ W := Functor.isoWhiskerRight i.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft W T.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor W
  obtain ⟨_, _⟩ := h
  exact ⟨Functor.isLeftAdjoint_of_iso j, Functor.isRightAdjoint_of_iso j⟩

/-- A functor is an adjoint on both sides when an equivalence followed by it is. -/
theorem adjoints_of_comp_left {T : 𝒞 ⥤ 𝒟} [T.IsEquivalence] {W : 𝒟 ⥤ ℰ} {L : 𝒞 ⥤ ℰ}
    (i : T ⋙ W ≅ L) (h : L.IsLeftAdjoint ∧ L.IsRightAdjoint) :
    W.IsLeftAdjoint ∧ W.IsRightAdjoint := by
  let j : T.inv ⋙ L ≅ W := Functor.isoWhiskerLeft _ i.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight T.asEquivalence.counitIso W ≪≫ Functor.leftUnitor W
  obtain ⟨_, _⟩ := h
  exact ⟨Functor.isLeftAdjoint_of_iso j, Functor.isRightAdjoint_of_iso j⟩

/-- Composition with an arrow whose 1-morphism has adjoints is an adjoint on both sides. -/
theorem adjoints_compRight (k : hoCat (Y.homSpace b c))
    {l r : markedObj hY c ⟶ markedObj hY b}
    (adjl : Bicategory.Adjunction l ((markedHom hY b c).obj k))
    (adjr : Bicategory.Adjunction ((markedHom hY b c).obj k) r) :
    (compRight hY a k).IsLeftAdjoint ∧ (compRight hY a k).IsRightAdjoint := by
  obtain ⟨i⟩ := nonempty_compRight_markedHom hY (a := a) k
  have := (postcompAdjunction adjr (markedObj hY a)).isLeftAdjoint
  have := (postcompAdjunction adjl (markedObj hY a)).isRightAdjoint
  exact adjoints_of_comp i ⟨inferInstance, inferInstance⟩

end HigherFusion
