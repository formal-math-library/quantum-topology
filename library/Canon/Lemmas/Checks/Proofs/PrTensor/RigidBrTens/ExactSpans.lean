/-
Witnesses of composition with the given labels as their sides.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsOne
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.RelativeComposite
import Canon.Lemmas.PrTensor.BrTensLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.SubCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ProductSquares
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictSpans

/-!
# Witnesses with labels as their sides

The composites of the labels of a presented space are known up to natural identifications. In the
spaces made from Morita grids the witnesses of composition can be taken to have the labels
themselves as their sides, and the map from the cp-rigid cells to all cells carries such
witnesses to such witnesses.

* `BraidedDualizability.IsExactSpan`: witnesses with given images.
* `BraidedDualizability.isExactSpan_triangles`: strict triangles give them.
* `BraidedDualizability.CarriesComposites`: a map of presented spaces carries witnesses for the
  composites of labels to such witnesses.
-/

universe v u

open CategoryTheory HigherCat PrTensor
open HigherCat.NUpleSimplicialSpace (objMap homSpaceMapOfEq)
open FurtherTheory.FusionLoops.HigherFusion (compSpaceMapTo)

namespace BraidedDualizability

section Spans

variable {m : ℕ} {P A B C : NUpleSimplicialSpace.{v} (m + 1)}

/-- Points `t τ` of `P` are witnesses of a family when `α`, `β` and `γ` carry them to its members
and, for each arrow of the family, carry one arrow of `P` to its three members. -/
structure IsExactSpan (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C) {T : Type*} {S : T → T → Type*}
    (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj)
    (t : T → P.Obj) : Prop where
  first (τ : T) : objMap α (t τ) = (F τ).1
  second (τ : T) : objMap β (t τ) = (F τ).2.1
  third (τ : T) : objMap γ (t τ) = (F τ).2.2
  arrow {τ τ' : T} (s : S τ τ') : ∃ u : (P.homSpace (t τ) (t τ')).Obj,
    objMap (homSpaceMapOfEq α (first τ) (first τ')) u = (Fm s).1 ∧
      objMap (homSpaceMapOfEq β (second τ) (second τ')) u = (Fm s).2.1 ∧
      objMap (homSpaceMapOfEq γ (third τ) (third τ')) u = (Fm s).2.2

end Spans

section Triangles

open BrTensModel
open Canon.MultiSimplicialSpace (Hom mapHom mapCell₁ faceMap cell Simplices IsComposite)

variable {G W : NUpleSimplicialSpace.{v} 4} (φ : G ⟶ W) (x y z : G.Obj)

/-- Strict triangles with given sides, and morphisms between them with given faces, have witnesses
with the images of the sides as their sides. -/
theorem isExactSpan_triangles {T : Type*} {S : T → T → Type*}
    (a : T → (Hom x y).Object) (b : T → (Hom y z).Object) (c : T → (Hom x z).Object)
    (Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object)
    (Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object)
    (Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object)
    (σ : T → Simplices G 2) (hσ : ∀ τ, IsComposite (a τ) (b τ) (c τ) (σ τ))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ ω : (Hom (σ τ) (σ τ')).Object,
      mapCell₁ (faceMap G 2) ω.1 = cell (Fa s) ∧ mapCell₁ (faceMap G 0) ω.1 = cell (Fb s) ∧
        mapCell₁ (faceMap G 1) ω.1 = cell (Fc s)) :
    IsExactSpan (W.compFirst (objMap φ x) (objMap φ y) (objMap φ z))
      (W.compSecond (objMap φ x) (objMap φ y) (objMap φ z))
      (W.compComposite (objMap φ x) (objMap φ y) (objMap φ z))
      (T := T) (S := S)
      (fun τ ↦ (objMap (homToMap φ x y) (a τ), objMap (homToMap φ y z) (b τ),
        objMap (homToMap φ x z) (c τ)))
      (fun s ↦ (objMap (homToMap (homToMap φ x y) _ _) (Fa s),
        objMap (homToMap (homToMap φ y z) _ _) (Fb s),
        objMap (homToMap (homToMap φ x z) _ _) (Fc s)))
      fun τ ↦ objMap (triWitness φ x y z) (triObj (σ τ) (hσ τ)) where
  first τ := (congrArg (fun f ↦ objMap f (triObj (σ τ) (hσ τ))) (triWitness_first φ x y z)).trans
    (congrArg (objMap (homToMap φ x y)) (objMap_triFace₂_triObj _ (hσ τ)))
  second τ := (congrArg (fun f ↦ objMap f (triObj (σ τ) (hσ τ)))
    (triWitness_second φ x y z)).trans
      (congrArg (objMap (homToMap φ y z)) (objMap_triFace₀_triObj _ (hσ τ)))
  third τ := (congrArg (fun f ↦ objMap f (triObj (σ τ) (hσ τ)))
    (triWitness_composite φ x y z)).trans
      (congrArg (objMap (homToMap φ x z)) (objMap_triFace₁_triObj _ (hσ τ)))
  arrow {τ τ'} s := by
    obtain ⟨ω, e₂, e₀, e₁⟩ := hs s
    obtain ⟨w, -, h₂, h₀, h₁⟩ := exists_triHom (triObj (σ τ) (hσ τ)) (triObj (σ τ') (hσ τ')) ω
      e₂ e₀ e₁
    exact ⟨objMap (homSpaceMapOfEq (triWitness φ x y z) rfl rfl) (objMap (homTo _ _ _) w),
      objMap_homSpaceMapOfEq_homTo_square (triWitness_first φ x y z)
        (objMap_triFace₂_triObj _ (hσ τ)) (objMap_triFace₂_triObj _ (hσ τ')) _ _ _ _ w _ h₂,
      objMap_homSpaceMapOfEq_homTo_square (triWitness_second φ x y z)
        (objMap_triFace₀_triObj _ (hσ τ)) (objMap_triFace₀_triObj _ (hσ τ')) _ _ _ _ w _ h₀,
      objMap_homSpaceMapOfEq_homTo_square (triWitness_composite φ x y z)
        (objMap_triFace₁_triObj _ (hσ τ)) (objMap_triFace₁_triObj _ (hσ τ')) _ _ _ _ w _ h₁⟩

end Triangles

section Composites

open Reading (OneTriple)

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A' A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}

/-- A composite of 1-morphisms of a sub-4-category, as one in `BrTens`. -/
def Reading.OneTriple.toTop {X Y Z : S.Obj} (τ : OneTriple X Y Z) :
    OneTriple (topObj X) (topObj Y) (topObj Z) :=
  ⟨(topOne τ.1.1, topOne τ.1.2.1, topOne τ.1.2.2), τ.2⟩

/-- Witnesses for the composites of labelled 1-morphisms, natural in the 2-morphisms, with the
labels themselves as their sides. -/
def IsOneWitness (P' : BrTensLabels S A') (X Y Z : S.Obj) (t : OneTriple X Y Z →
    ((A'.obj (1 : ℕ)).compSpace (P'.obj X) (P'.obj Y) (P'.obj Z)).Obj) : Prop :=
  IsExactSpan ((A'.obj (1 : ℕ)).compFirst (P'.obj X) (P'.obj Y) (P'.obj Z))
    ((A'.obj (1 : ℕ)).compSecond (P'.obj X) (P'.obj Y) (P'.obj Z))
    ((A'.obj (1 : ℕ)).compComposite (P'.obj X) (P'.obj Y) (P'.obj Z))
    (S := fun τ τ' ↦ Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 × S.Two τ.1.2.2 τ'.1.2.2,
      CenteredBimod.HComposite s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
    (fun τ ↦ (P'.one τ.1.1, P'.one τ.1.2.1, P'.one τ.1.2.2))
    (fun s ↦ (P'.two s.1.1, P'.two s.1.2.1, P'.two s.1.2.2)) t

/-- A map of labelled spaces that carries labels to labels carries witnesses for the composites of
labelled 1-morphisms to such witnesses. -/
def CarriesComposites {P' : BrTensLabels S A'} {P : BrTensLabels (⊤ : SubBrTens k) A} {F : A' ⟶ A}
    (h : P'.IsCarried P F) : Prop :=
  ∀ X Y Z : S.Obj, ∃ t' t, IsOneWitness P' X Y Z t' ∧
    IsOneWitness P (topObj X) (topObj Y) (topObj Z) t ∧
      ∀ τ, objMap (compSpaceMapTo (F.app (1 : ℕ)) (h.obj X) (h.obj Y) (h.obj Z)) (t' τ) =
        t τ.toTop

end Composites

end BraidedDualizability
