/-
Universal units for bimodule categories whose classes come from a part with adjoints.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ImageAdjunctions
import Canon.FusionFieldTheory.Framed.Proofs.Converse.UniversalOfLeft
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TCReading
import Canon.FusionFieldTheory.Framed.Proofs.Labels

/-!
# Universal units over a part with adjoints

Let `f` be levelwise the inclusion of a union of path components of `A⟨1⟩` that admits adjoints
for 1-morphisms.  A bimodule category with `Vect` on one side whose class is an image under `f`
has a composite with an object that is universal, the value at the one-dimensional space of a
bimodule functor whose 2-morphism lies over the image.

* `FusionFieldTheory.exists_isUniversal_of_isImageClass_right`: out of `E` into `Vect`.
* `FusionFieldTheory.exists_isUniversal_of_isImageClass_left`: out of `Vect` into `E`.
-/

universe w

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  TensorCat.FinBimodCat CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable

open scoped MonoidalCategory

namespace FusionFieldTheory

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {X : NUpleSimplicialSpace.{w} 3} (hX : IsCompleteNFoldSegal X)
  {f : X ⟶ A.obj (1 : ℕ)} (hf : ∀ K, CobordismLow.DualLink.IsComponentInclusion (f.app K))
  (hd : AdmitsAdjoints 1 X) {E : FinTensorCat.{w, w, w + 1} k}

include hX hf hd in
/-- A bimodule category into `Vect` whose class is an image has a universal unit over the
image. -/
theorem exists_isUniversal_of_isImageClass_right (M : FinBimodCat k E (FinTensorCat.vect k))
    (h : IsImageClass f (oneClass P M)) :
    ∃ (L : FinBimodCat k (FinTensorCat.vect k) E)
      (GF : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)) (c : Composite L M GF)
      (η : FinBimodCat.regular (FinTensorCat.vect k) ⟶ GF),
      IsOverImage P.complete f ((reading P).two η) ∧
        IsUniversalRight c (η.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
  obtain ⟨⟨g, adj, hu⟩, -⟩ := exists_adjunction_arrFunctor hX P.complete hf hd (P.one M) h
  let Φ (x y : (A.obj (1 : ℕ)).Obj) :
      hoCat ((A.obj (1 : ℕ)).homSpace x y) ⥤ (pt P.complete x ⟶ pt P.complete y) :=
    arrFunctor P.complete x y
  have : ∀ x y, (Φ x y).Full := fun x y => inferInstanceAs (arrFunctor P.complete x y).Full
  have : ∀ x y, (Φ x y).Faithful := fun x y => inferInstanceAs (arrFunctor P.complete x y).Faithful
  have : ∀ x y, (Φ x y).EssSurj := fun x y => inferInstanceAs (arrFunctor P.complete x y).EssSurj
  obtain ⟨L, GF, c, η, i, e, hη, hU, -⟩ := exists_isUniversal_of_adjunction_iso P
    (Φ _ _) (Φ _ _) (Φ _ _) (arrIdIso P.complete _) (fun t => compIso P.complete t.as)
    (fun m => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (horHom_eq P.complete _ _).symm).trans (compIso_natural P.complete m)))
    adj (M := M) (Iso.refl _)
  refine ⟨L, GF, c, η, ?_, hU⟩
  change IsOverImage P.complete f ((Φ _ _).map (twoClass P η))
  rw [hη]
  exact (isOverImage_iff_comp P.complete f i _ e).2 hu

include hX hf hd in
/-- A bimodule category out of `Vect` whose class is an image has a universal unit over the
image. -/
theorem exists_isUniversal_of_isImageClass_left (N : FinBimodCat k (FinTensorCat.vect k) E)
    (h : IsImageClass f (oneClass P N)) :
    ∃ (M : FinBimodCat k E (FinTensorCat.vect k))
      (GF : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)) (c : Composite N M GF)
      (η : FinBimodCat.regular (FinTensorCat.vect k) ⟶ GF),
      IsOverImage P.complete f ((reading P).two η) ∧
        IsUniversalLeft c (η.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
  obtain ⟨-, g, adj, hu⟩ := exists_adjunction_arrFunctor hX P.complete hf hd (P.one N) h
  let Φ (x y : (A.obj (1 : ℕ)).Obj) :
      hoCat ((A.obj (1 : ℕ)).homSpace x y) ⥤ (pt P.complete x ⟶ pt P.complete y) :=
    arrFunctor P.complete x y
  have : ∀ x y, (Φ x y).Full := fun x y => inferInstanceAs (arrFunctor P.complete x y).Full
  have : ∀ x y, (Φ x y).Faithful := fun x y => inferInstanceAs (arrFunctor P.complete x y).Faithful
  have : ∀ x y, (Φ x y).EssSurj := fun x y => inferInstanceAs (arrFunctor P.complete x y).EssSurj
  obtain ⟨M, GF, c, η, i, e, hη, -, hU⟩ := exists_isUniversal_of_adjunction_iso_left P
    (Φ _ _) (Φ _ _) (Φ _ _) (arrIdIso P.complete _) (fun t => compIso P.complete t.as)
    (fun m => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (horHom_eq P.complete _ _).symm).trans (compIso_natural P.complete m)))
    adj (L := N) (Iso.refl _)
  refine ⟨M, GF, c, η, ?_, hU⟩
  change IsOverImage P.complete f ((Φ _ _).map (twoClass P η))
  rw [hη]
  exact (isOverImage_iff_comp P.complete f i _ e).2 hu

end FusionFieldTheory
