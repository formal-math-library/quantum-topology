import Canon.AlgebraicTopology.EllipticCohomology.TMF.LevelStructure
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# The inverse image of the sheaf of elliptic cohomology theories

The inverse image of `O^top` on a category of elliptic curves is a homotopy left Kan extension.  On
curves that belong to the étale site it exists, and is `O^top` itself.

## Main results

* `ComplementaryLemmas.isRightAdjoint_precompLocalized`, `ComplementaryLemmas.nonempty_inverseImageSheaf_iso`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry.EllipticCurve

namespace ComplementaryLemmas

section Comma

variable {J A B : Type*} [Category* J] [Category* A] [Category* B] (ι : A ⥤ B) (σ : J ⥤ A)

/-- The functor `j ↦ (j, σ j, 𝟙)` to the comma category of `σ ⋙ ι` and `ι`. -/
def commaSection : J ⥤ Comma (σ ⋙ ι) ι where
  obj j := ⟨j, σ.obj j, 𝟙 _⟩
  map f := ⟨f, σ.map f, by simp⟩

variable {ι} in
/-- For a fully faithful `ι` the functor `j ↦ (j, σ j, 𝟙)` is left adjoint to the projection. -/
def commaSectionAdjunction (hι : ι.FullyFaithful) :
    commaSection ι σ ⊣ Comma.fst (σ ⋙ ι) ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv j X :=
        { toFun f := f.left
          invFun f := ⟨f, hι.preimage (ι.map (σ.map f) ≫ X.hom), by simp [commaSection]⟩
          left_inv f := by
            ext
            · rfl
            · apply hι.map_injective
              have := f.w
              simpa [commaSection] using this
          right_inv f := rfl }
      homEquiv_naturality_left_symm {_ _ Y} f g := by
        ext
        · rfl
        · have h : ι.map (σ.map (f ≫ g)) ≫ Y.hom = ι.map (σ.map f) ≫ ι.map (σ.map g) ≫ Y.hom := by
            simp
          exact hι.map_injective ((hι.map_preimage _).trans (h.trans
            ((congrArg (_ ≫ ·) (hι.map_preimage _).symm).trans (ι.map_comp _ _).symm)))
      homEquiv_naturality_right f g := rfl }

end Comma

variable (M : EInfinityModel.{u})

/-- Restriction of diagrams commutes with localization. -/
instance catCommSqPrecomp {J K : Type*} [Category* J] [Category* K] (π : J ⥤ K) :
    CatCommSq ((Functor.whiskeringLeft J K M.Obj).obj π) (M.W.functorCategory K).Q
      (M.W.functorCategory J).Q (M.precompLocalized π) :=
  ⟨(Localization.fac _ _ (M.W.functorCategory K).Q).symm⟩

/-- Restrictions of diagrams along adjoint functors are adjoint on homotopy categories. -/
def precompLocalizedAdjunction {J K : Type*} [Category* J] [Category* K] {F : J ⥤ K} {G : K ⥤ J}
    (adj : F ⊣ G) : M.precompLocalized G ⊣ M.precompLocalized F :=
  (adj.whiskerLeft M.Obj).localization (M.W.functorCategory J).Q (M.W.functorCategory J)
    (M.W.functorCategory K).Q (M.W.functorCategory K) _ _

variable {J : Type*} [Category* J] (σ : J ⥤ EtaleSite.{u})

/-- The homotopy left Kan extension in the inverse image exists for curves of the étale site. -/
instance isRightAdjoint_precompLocalized :
    (M.precompLocalized (Comma.fst (σ ⋙ IsEtaleClassified.ι)
      IsEtaleClassified.ι).op).IsRightAdjoint :=
  (precompLocalizedAdjunction M
    (commaSectionAdjunction σ IsEtaleClassified.fullyFaithfulι).op).isRightAdjoint

variable {M} {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} {O : HomotopyPresheaf P μ} (L : O.Lift M)

/-- On curves of the étale site the inverse image of `O^top` is `O^top`. -/
theorem nonempty_inverseImageSheaf_iso :
    Nonempty (inverseImageSheaf L (σ ⋙ IsEtaleClassified.ι) ≅
      (M.W.functorCategory _).Q.obj (σ.op ⋙ L.obj)) :=
  ⟨((Adjunction.ofIsRightAdjoint _).leftAdjointUniq (precompLocalizedAdjunction M
      (commaSectionAdjunction σ IsEtaleClassified.fullyFaithfulι).op)).app _ ≪≫
    (CatCommSq.iso ((Functor.whiskeringLeft _ _ M.Obj).obj
      (commaSection IsEtaleClassified.ι σ).op) (M.W.functorCategory _).Q (M.W.functorCategory _).Q
      (M.precompLocalized (commaSection IsEtaleClassified.ι σ).op)).symm.app
      ((Comma.snd (σ ⋙ IsEtaleClassified.ι) IsEtaleClassified.ι).op ⋙ L.obj)⟩

end ComplementaryLemmas
