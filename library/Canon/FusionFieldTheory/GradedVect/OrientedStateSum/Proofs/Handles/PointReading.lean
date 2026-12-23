/-
The reading of the circle of a point in the loops of a row.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedVectors
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Triangles

/-!
# Reading the circle of a point

An invertible 1-morphism out of the object at the ends of a row, carried to the hub, gives the
last mark of the row an equivalence with the image of the regular bimodule category, and the
reading of the row at these marks sends it to the identity.  The loops read through a model are
the inverse of the looped target read in the loops of the resolution.

## Main results

* `FusionFieldTheory.Handles.exists_pointReading`: **the circle is read as the identity.**
* `FusionFieldTheory.Handles.nonempty_map_comp_inv_iso`: inverses of composites.
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart TensorCat
open FusionFieldTheory.Dualizable (pt isMarked_cells twoPt)
open FusionFieldTheory.CosliceTwo.SimplexFamily (homMap)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

/-- The second functor followed by an inverse of a composite is an inverse of the first. -/
theorem nonempty_map_comp_inv_iso {A B C : Type*} [Category A] [Category B] [Category C]
    (a : A ⥤ B) [a.IsEquivalence] (b : B ⥤ C) [(a ⋙ b).IsEquivalence] {Λ : B ⥤ A}
    (hΛ : Λ ≅ a.inv) : Nonempty (b ⋙ (a ⋙ b).inv ≅ Λ) :=
  ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight a.asEquivalence.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft a.inv ((Functor.associator a b _).symm ≪≫
      (a ⋙ b).asEquivalence.unitIso.symm) ≪≫ Functor.rightUnitor _ ≪≫ hΛ.symm⟩

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶ H)
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K)) {x : H.Obj}
  (e' : Bicategory.Equivalence (pt hH x) ((hubMap P hH Φ).pseudofunctor.obj
    (twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))))
  {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {τ : W _⦋0⦌ ⟶ discreteSpace S}
  {h : IsMarked τ} (M : MarkMap h (isMarked_cells hH)) {a b : MarkedBicat h}
  (ha : M.pseudofunctor.obj a = pt hH x) {c : a ⟶ b}

include hΦ in
/-- **The circle is read as the identity**, for one equivalence of its end with the image of the
regular bimodule category, whatever the middle marks of the row. -/
theorem exists_pointReading (hc : CobordismLow.DimensionTwo.DualPart.IsInvertible c) :
    ∃ eo : Bicategory.Equivalence (M.pseudofunctor.obj b) ((hubMap P hH Φ).pseudofunctor.obj
        (twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))),
      ∀ {Q₂ : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
        {u v : MarkedBicat (isMarked_cells hH)}
        (eu : Bicategory.Equivalence u ((hubMap P hH Φ).pseudofunctor.obj (twoPt P Q₂)))
        (ev : Bicategory.Equivalence v ((hubMap P hH Φ).pseudofunctor.obj (twoPt P Q₂))),
        Nonempty (((rowReading P hH Φ hΦ (rowEquivs P hH Φ e' eo eu ev)).hom
            (some 3) none).obj ((homMap M ha rfl).obj c) ≅
          𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) := by
  have hc' : CobordismLow.DimensionTwo.DualPart.IsInvertible ((homMap M ha rfl).obj c) := by
    have key : ∀ {a' : MarkedBicat (isMarked_cells hH)} (ha' : M.pseudofunctor.obj a = a'),
        CobordismLow.DimensionTwo.DualPart.IsInvertible ((homMap M ha' rfl).obj c) := by
      rintro _ rfl
      exact BicatCoslice.isInvertible_map M.pseudofunctor hc
    exact key ha
  obtain ⟨g, ⟨η⟩, ⟨ε₀⟩⟩ := hc'
  let f := (homMap M ha rfl).obj c
  let eo : Bicategory.Equivalence (M.pseudofunctor.obj b) ((hubMap P hH Φ).pseudofunctor.obj
      (twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))) :=
    Bicategory.Equivalence.mkOfAdjointifyCounit (f := g ≫ e'.hom) (g := e'.inv ≫ f)
      (ε₀.symm ≪≫ whiskerLeftIso g ((λ_ f).symm ≪≫ whiskerRightIso e'.unit f ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm)
      (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso η.symm _ ≪≫ λ_ _) ≪≫
        e'.counit)
  refine ⟨eo, fun {Q₂ u v} eu ev => ?_⟩
  let F := (rowImage P hH Φ (rowEquivs P hH Φ e' eo eu ev)).hom (some 3) none
  have := isEquivalence_rowImage P hH Φ hΦ (rowEquivs P hH Φ e' eo eu ev) (some 3) none
  let i₁ : 𝟙 ((hubMap P hH Φ).pseudofunctor.obj
      (twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))) ≅
      (hubMap P hH Φ).pseudofunctor.map (((twoReading P
        (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂)).hom none none).obj (𝟙 _)) :=
    ((hubMap P hH Φ).pseudofunctor.mapId _).symm ≪≫
      (hubMap P hH Φ).pseudofunctor.map₂Iso ((twoReading P
        (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂)).idIso none)
  let i : f ≅ F.obj (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) :=
    (λ_ f).symm ≪≫ whiskerRightIso e'.unit f ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso e'.hom ((λ_ _).symm ≪≫ whiskerRightIso i₁ _)
  exact ⟨F.inv.mapIso i ≪≫ (F.asEquivalence.unitIso.app _).symm⟩

end FusionFieldTheory.Handles
