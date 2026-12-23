/-
Universal units of adjunctions whose left adjoint is labelled up to isomorphism.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.UniversalOfAdjunction

/-!
# Universal units with a given left adjoint

The mirror of `FusionFieldTheory.exists_isUniversal_of_adjunction_iso`: the left adjoint of an
adjunction is given up to isomorphism by a label and the right adjoint is found among the labels.

* `FusionFieldTheory.exists_isUniversal_of_adjunction_iso_left`: the statement.
-/

namespace FusionFieldTheory

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  TensorCat.FinBimodCat

open scoped MonoidalCategory

universe w u v

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {E : FinTensorCat.{w, w, w + 1} k}
  {B : Type u} [Bicategory.{v} B] {a b : B}
  (Φ : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj E)) ⥤ (a ⟶ b))
  (Φ' : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj E) (P.obj (FinTensorCat.vect k))) ⥤ (b ⟶ a))
  (Φ₀ : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
    (P.obj (FinTensorCat.vect k))) ⥤ (a ⟶ a))
  [Φ.Full] [Φ'.Full] [Φ₀.Full] [Φ₀.Faithful]
  (ι : Φ₀.obj (hoCat.mk ((A.obj (1 : ℕ)).idHom (P.obj (FinTensorCat.vect k)))) ≅ 𝟙 a)
  (θ : ∀ t : hoCat ((A.obj (1 : ℕ)).compSpace (P.obj (FinTensorCat.vect k)) (P.obj E)
      (P.obj (FinTensorCat.vect k))),
    Φ.obj ((hoCat.map ((A.obj (1 : ℕ)).compFirst _ _ _)).obj t) ≫
        Φ'.obj ((hoCat.map ((A.obj (1 : ℕ)).compSecond _ _ _)).obj t) ≅
      Φ₀.obj ((hoCat.map ((A.obj (1 : ℕ)).compComposite _ _ _)).obj t))
  (hθ : ∀ {t t' : hoCat ((A.obj (1 : ℕ)).compSpace (P.obj (FinTensorCat.vect k)) (P.obj E)
      (P.obj (FinTensorCat.vect k)))} (m : t ⟶ t'),
    Φ.map ((hoCat.map ((A.obj (1 : ℕ)).compFirst _ _ _)).map m) ▷ _ ≫
        _ ◁ Φ'.map ((hoCat.map ((A.obj (1 : ℕ)).compSecond _ _ _)).map m) ≫ (θ t').hom =
      (θ t).hom ≫ Φ₀.map ((hoCat.map ((A.obj (1 : ℕ)).compComposite _ _ _)).map m))

include ι hθ in
/-- An adjunction whose left adjoint is isomorphic to a labelled 1-morphism gives a universal
object, when every 1-morphism in the other direction is isomorphic to a labelled one. -/
theorem exists_isUniversal_of_adjunction_iso_left [Φ'.EssSurj] {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) {L : FinBimodCat k (FinTensorCat.vect k) E}
    (p : f ≅ Φ.obj (hoCat.mk (P.one L))) :
    ∃ (M : FinBimodCat k E (FinTensorCat.vect k))
      (GF : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)) (c : Composite L M GF)
      (η : FinBimodCat.regular (FinTensorCat.vect k) ⟶ GF)
      (i : Φ₀.obj (hoCat.mk (P.one (FinBimodCat.regular (FinTensorCat.vect k)))) ≅ 𝟙 a)
      (e : f ≫ g ≅ Φ₀.obj (hoCat.mk (P.one GF))),
      Φ₀.map (twoClass P η) = i.hom ≫ adj.unit ≫ e.hom ∧
        IsUniversalRight c (η.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) ∧
        IsUniversalLeft c (η.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
  obtain ⟨M, ⟨m⟩⟩ := exists_iso_one P (Φ'.objPreimage g)
  let j : g ≅ Φ'.obj (hoCat.mk (P.one M)) := (Φ'.objObjPreimageIso g).symm ≪≫ Φ'.mapIso m.symm
  obtain ⟨adj', hadj⟩ := exists_adjunction_of_iso adj p j
  obtain ⟨GF, c, η, i, e, h⟩ := exists_isUniversal_of_adjunction P Φ Φ' Φ₀ ι θ hθ adj'
  exact ⟨M, GF, c, η, i, whiskerRightIso p g ≪≫ whiskerLeftIso _ j ≪≫ e,
    h.1.trans (by simp [hadj]), h.2⟩

end FusionFieldTheory
