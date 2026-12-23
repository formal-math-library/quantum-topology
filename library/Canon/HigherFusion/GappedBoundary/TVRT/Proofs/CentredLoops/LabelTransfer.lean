import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsThree
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TwoReading
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CentredLoops.ModelFunctors
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer

/-!
# The 2-endomorphisms of the identity of the vector spaces in a presented space

In a space presented by `BrFus` the categories of morphisms between 2-endomorphisms of the identity
of the vector spaces are those of bimodule functors between their finite models, compatibly with
composition.

## Main results

* `FurtherNotions.CentredLoops.modelArr`: the equivalences.
* `FurtherNotions.CentredLoops.labelTransfer`: them, with composites.
* `FurtherNotions.CentredLoops.exists_transfer_two`: the finite models of any family are semisimple,
  that of the identity being the finite-dimensional vector spaces.
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor TensorCat
open BraidedDualizability BraidedDualizability.Reading FusionFieldTheory.Dualizable
open FurtherProofs.WittPowers
open CobordismLow.DimensionTwo.DualPart

universe v

noncomputable section

namespace FurtherNotions.CentredLoops

/-- Composition given naturally over spaces equal to those of composable arrows gives, naturally,
composites of 1-morphisms. -/
theorem exists_compIso_of_isNaturalSpan {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    {W V₁ V₂ V₃ : NUpleSimplicialSpace.{v} (n + 1)} {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃}
    (hW : W = X.compSpace x y z) (hV₁ : V₁ = X.homSpace x y) (hV₂ : V₂ = X.homSpace y z)
    (hV₃ : V₃ = X.homSpace x z) (hφ₁ : φ₁ ≍ X.compFirst x y z) (hφ₂ : φ₂ ≍ X.compSecond x y z)
    (hφ₃ : φ₃ ≍ X.compComposite x y z) {T : Type*} {S : T → T → Type*}
    {F : T → V₁.Obj × V₂.Obj × V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ).1 (F τ').1).Obj ×
      (V₂.homSpace (F τ).2.1 (F τ').2.1).Obj × (V₃.homSpace (F τ).2.2 (F τ').2.2).Obj}
    (h : BrTensPresentation.IsNaturalSpan φ₁ φ₂ φ₃ F Fm)
    {Φ₁ : hoCat V₁ ⥤ (pt hX x ⟶ pt hX y)} {Φ₂ : hoCat V₂ ⥤ (pt hX y ⟶ pt hX z)}
    {Φ₃ : hoCat V₃ ⥤ (pt hX x ⟶ pt hX z)} (h₁ : Φ₁ ≍ arrFunctor hX x y)
    (h₂ : Φ₂ ≍ arrFunctor hX y z) (h₃ : Φ₃ ≍ arrFunctor hX x z) :
    ∃ e : ∀ τ, compArr (Φ₁.obj (hoCat.mk (F τ).1)) (Φ₂.obj (hoCat.mk (F τ).2.1)) ≅
        Φ₃.obj (hoCat.mk (F τ).2.2),
      ∀ {τ τ' : T} (s : S τ τ'),
        horHom hX (Φ₁.map (hoCat.homMk (Fm s).1)) (Φ₂.map (hoCat.homMk (Fm s).2.1)) ≫ (e τ').hom =
          (e τ).hom ≫ Φ₃.map (hoCat.homMk (Fm s).2.2) :=
  have ⟨_, ht⟩ := h
  exists_compIso_of_eq hX hW hV₁ hV₂ hV₃ hφ₁ hφ₂ hφ₃ ht h₁ h₂ h₃

variable {S : SubBrTens ℂ} (hS : S.IsBrFus) {D : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation S D) {N N' N'' : S.Two (unitOne S) (unitOne S)} (m : FiniteModel N)
  (m' : FiniteModel N') (m'' : FiniteModel N'')

/-- A 3-morphism that extends a bimodule functor of the models. -/
def threeOf (f : m.cat ⟶ m'.cat) : S.Three N N' :=
  (m.exists_three m' hS f).choose

/-- It extends the bimodule functor. -/
def extendsThreeOf (f : m.cat ⟶ m'.cat) : m.Extends m' f (threeOf hS m m' f) :=
  (m.exists_three m' hS f).choose_spec.some

/-- Isomorphic 3-morphisms have isomorphic classes. -/
def classIso {F F' : S.Three N N'} (e : F.1 ≅ F'.1) :
    hoCat.mk (P.three F) ≅ hoCat.mk (P.three F') where
  hom := fourClass P e.hom
  inv := fourClass P e.inv
  hom_inv_id := by rw [fourClass_comp, e.hom_inv_id, fourClass_id]
  inv_hom_id := by rw [fourClass_comp, e.inv_hom_id, fourClass_id]

/-- The class of the extension of a bimodule functor of the models. -/
def modelClass : (m.cat ⟶ m'.cat) ⥤
    hoCat ((threeSpace P (unitOne S) (unitOne S)).homSpace (P.two N) (P.two N')) where
  obj f := hoCat.mk (P.three (threeOf hS m m' f))
  map φ := fourClass P (FiniteModel.four (extendsThreeOf hS m m' _) (extendsThreeOf hS m m' _) φ)
  map_id _ := (congrArg (fourClass P) (FiniteModel.four_id _)).trans (fourClass_id P _)
  map_comp _ _ := (congrArg (fourClass P) (FiniteModel.four_comp _
    (extendsThreeOf hS m m' _) _ _ _)).trans (fourClass_comp P _ _).symm

instance : (modelClass hS P m m').Faithful where
  map_injective {f g} _ _ h :=
    (FiniteModel.bijective_four (extendsThreeOf hS m m' f) (extendsThreeOf hS m m' g)).1
      ((bijective_fourClass P (threeOf hS m m' f) (threeOf hS m m' g)).1 h)

instance : (modelClass hS P m m').Full where
  map_surjective {f g} φ := by
    obtain ⟨Φ, rfl⟩ := (bijective_fourClass P (threeOf hS m m' f) (threeOf hS m m' g)).2 φ
    obtain ⟨φ, rfl⟩ :=
      (FiniteModel.bijective_four (extendsThreeOf hS m m' f) (extendsThreeOf hS m m' g)).2 Φ
    exact ⟨φ, rfl⟩

instance : (modelClass hS P m m').EssSurj where
  mem_essImage x := by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 x
    obtain ⟨F, h⟩ := P.three_essSurj x
    obtain ⟨f, ⟨σ⟩⟩ := m.exists_hom m' hS F
    exact ⟨f, ⟨classIso P (FiniteModel.threeIso (extendsThreeOf hS m m' f) σ) ≪≫
      (hoCat.nonempty_iso_of_isEquivalentObj h).some⟩⟩

/-- The classes of the extensions of bimodule functors are all morphisms. -/
instance : (modelClass hS P m m').IsEquivalence where

/-- A 2-endomorphism of the identity of the vector spaces as an object of the homotopy bicategory
of the cells of the presented space. -/
abbrev labelPt (N : S.Two (unitOne S) (unitOne S)) :
    MarkedBicat (isMarked_cells (isComplete_twoHom P (unitOne S) (unitOne S))) :=
  pt (isComplete_twoHom P (unitOne S) (unitOne S)) (P.two N)

/-- The morphisms of the 3-morphisms between two labels. -/
abbrev labelArr (N N' : S.Two (unitOne S) (unitOne S)) :
    hoCat ((threeSpace P (unitOne S) (unitOne S)).homSpace (P.two N) (P.two N')) ⥤
      (labelPt P N ⟶ labelPt P N') :=
  arrFunctor (isComplete_twoHom P (unitOne S) (unitOne S)) (P.two N) (P.two N')

/-- Composition of 3-morphisms is, naturally, composition of their morphisms. -/
theorem exists_labelCompIso (N N' N'' : S.Two (unitOne S) (unitOne S)) :
    ∃ e : ∀ (F : S.Three N N') (G : S.Three N' N''),
        compArr ((labelArr P N N').obj (hoCat.mk (P.three F)))
            ((labelArr P N' N'').obj (hoCat.mk (P.three G))) ≅
          (labelArr P N N'').obj (hoCat.mk (P.three ⟨F.1 ≫ G.1, S.three_comp F.2 G.2⟩)),
      ∀ {F F' : S.Three N N'} {G G' : S.Three N' N''} (η : F.1 ⟶ F'.1) (θ : G.1 ⟶ G'.1),
        horHom (isComplete_twoHom P (unitOne S) (unitOne S))
            ((labelArr P N N').map (fourClass P η)) ((labelArr P N' N'').map (fourClass P θ)) ≫
              (e F' G').hom =
          (e F G).hom ≫ (labelArr P N N'').map (fourClass P
            (f := ⟨F.1 ≫ G.1, S.three_comp F.2 G.2⟩) (g := ⟨F'.1 ≫ G'.1, S.three_comp F'.2 G'.2⟩)
              (η ▷ G.1 ≫ F'.1 ◁ θ)) := by
  have h := P.three_hcomp N N' N''
  let X := threeSpace P (unitOne S) (unitOne S)
  obtain ⟨e, he⟩ := @exists_compIso_of_isNaturalSpan 0 X
    (isComplete_twoHom P (unitOne S) (unitOne S)) (P.two N) (P.two N') (P.two N'') _ _ _ _
    (X.compFirst (P.two N) (P.two N') (P.two N'')) (X.compSecond (P.two N) (P.two N') (P.two N''))
    (X.compComposite (P.two N) (P.two N') (P.two N'')) rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl
    _ _ _ _ h (labelArr P N N') (labelArr P N' N'') (labelArr P N N'') HEq.rfl HEq.rfl HEq.rfl
  exact ⟨fun F G => e (F, G), fun {F F' G G'} η θ => he (τ := (F, G)) (τ' := (F', G')) (η, θ)⟩

/-- The morphism of a bimodule functor of the models between the points of the two labels. -/
def modelArr : (m.cat ⟶ m'.cat) ⥤ (labelPt P N ⟶ labelPt P N') :=
  modelClass hS P m m' ⋙ labelArr P N N'

instance : (modelArr hS P m m').IsEquivalence :=
  Functor.isEquivalence_trans (modelClass hS P m m')
    (arrFunctor (isComplete_twoHom P (unitOne S) (unitOne S)) (P.two N) (P.two N'))

/-- The extension of a composite is the composite of the extensions. -/
def compThreeIso (f : m.cat ⟶ m'.cat) (g : m'.cat ⟶ m''.cat) :
    (threeOf hS m m' f).1 ≫ (threeOf hS m' m'' g).1 ≅ (threeOf hS m m'' (f ≫ g)).1 :=
  FiniteModel.threeIso (FiniteModel.compExtends (extendsThreeOf hS m m' f)
    (extendsThreeOf hS m' m'' g)) (extendsThreeOf hS m m'' (f ≫ g))

/-- The comparisons of composites are natural. -/
theorem four_comp_compThreeIso {f f' : m.cat ⟶ m'.cat} {g g' : m'.cat ⟶ m''.cat} (φ : f ⟶ f')
    (ψ : g ⟶ g') :
    (FiniteModel.four (extendsThreeOf hS m m' f) (extendsThreeOf hS m m' f') φ ▷ _ ≫
        _ ◁ FiniteModel.four (extendsThreeOf hS m' m'' g) (extendsThreeOf hS m' m'' g') ψ) ≫
          (compThreeIso hS m m' m'' f' g').hom =
      (compThreeIso hS m m' m'' f g).hom ≫ FiniteModel.four (extendsThreeOf hS m m'' (f ≫ g))
        (extendsThreeOf hS m m'' (f' ≫ g')) (φ ▷ g ≫ f' ◁ ψ) := by
  refine (congrArg (· ≫ _) (FiniteModel.four_hcomp _ _ _ _ φ ψ).symm).trans ?_
  refine (FiniteModel.four_comp _ _ _ _ _).symm.trans (Eq.trans ?_
    (FiniteModel.four_comp _ _ _ _ _))
  rw [Category.comp_id, Category.id_comp]

/-- Composition of bimodule functors of the models is, naturally, composition of morphisms. -/
theorem exists_modelCompIso :
    ∃ e : ∀ (f : m.cat ⟶ m'.cat) (g : m'.cat ⟶ m''.cat),
        compArr ((modelArr hS P m m').obj f) ((modelArr hS P m' m'').obj g) ≅
          (modelArr hS P m m'').obj (f ≫ g),
      ∀ {f f' : m.cat ⟶ m'.cat} {g g' : m'.cat ⟶ m''.cat} (φ : f ⟶ f') (ψ : g ⟶ g'),
        horHom (isComplete_twoHom P (unitOne S) (unitOne S)) ((modelArr hS P m m').map φ)
            ((modelArr hS P m' m'').map ψ) ≫ (e f' g').hom =
          (e f g).hom ≫ (modelArr hS P m m'').map (φ ▷ g ≫ f' ◁ ψ) := by
  obtain ⟨e, he⟩ := exists_labelCompIso P N N' N''
  refine ⟨fun f g => e (threeOf hS m m' f) (threeOf hS m' m'' g) ≪≫
    (labelArr P N N'').mapIso (classIso P (compThreeIso hS m m' m'' f g)),
      fun {f f' g g'} φ ψ => ?_⟩
  have h := he (FiniteModel.four (extendsThreeOf hS m m' f) (extendsThreeOf hS m m' f') φ)
    (FiniteModel.four (extendsThreeOf hS m' m'' g) (extendsThreeOf hS m' m'' g') ψ)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    (Eq.trans (congrArg (CategoryStruct.comp _) ?_) (Category.assoc _ _ _).symm)))
  refine ((labelArr P N N'').map_comp _ _).symm.trans (Eq.trans (congrArg (labelArr P N N'').map ?_)
    ((labelArr P N N'').map_comp _ _))
  refine (fourClass_comp P _ _).trans (Eq.trans (congrArg (fourClass P) ?_)
    (fourClass_comp P _ _).symm)
  exact four_comp_compThreeIso hS m m' m'' φ ψ

/-- The identity extends the identity. -/
def idThreeIso : (threeOf hS m m (𝟙 m.cat)).1 ≅ 𝟙 N.1 :=
  FiniteModel.threeIso (extendsThreeOf hS m m (𝟙 m.cat)) (F' := ⟨𝟙 N.1, S.three_id N.2⟩) m.idExtends

/-- **The transfer of bimodule functors between finite models to the presented space.** -/
def labelTransfer {κ : Type} {N : κ → S.Two (unitOne S) (unitOne S)}
    (m : ∀ i, FiniteModel (N i)) : HomTransfer (fun i => (m i).cat) fun i => labelPt P (N i) where
  equiv i j := (modelArr hS P (m i) (m j)).asEquivalence
  compIso f g := (exists_modelCompIso hS P _ _ _).choose f g
  idIso i := (arrIdIso (isComplete_twoHom P (unitOne S) (unitOne S)) (P.two (N i))).symm ≪≫
    (labelArr P (N i) (N i)).mapIso
      ((hoCat.nonempty_iso_of_isEquivalentObj (P.three_id (N i))).some.symm ≪≫
        (classIso P (idThreeIso hS (m i))).symm)
  compIso_natural_left {i j l f f'} φ g :=
    (congrArg (fun u => horHom (isComplete_twoHom P (unitOne S) (unitOne S))
        ((modelArr hS P (m i) (m j)).map φ) u ≫ _)
          ((modelArr hS P (m j) (m l)).map_id g).symm).trans
      (((exists_modelCompIso hS P (m i) (m j) (m l)).choose_spec φ (𝟙 g)).trans
        (congrArg (fun u => _ ≫ (modelArr hS P (m i) (m l)).map u)
          (by rw [whiskerLeft_id, Category.comp_id])))
  compIso_natural_right {i j l} f {g g'} ψ :=
    (congrArg (fun u => horHom (isComplete_twoHom P (unitOne S) (unitOne S)) u
        ((modelArr hS P (m j) (m l)).map ψ) ≫ _) ((modelArr hS P (m i) (m j)).map_id f).symm).trans
      (((exists_modelCompIso hS P (m i) (m j) (m l)).choose_spec (𝟙 f) ψ).trans
        (congrArg (fun u => _ ≫ (modelArr hS P (m i) (m l)).map u)
          (by rw [id_whiskerRight, Category.id_comp])))

include hS in
/-- **The 2-endomorphisms of the identity of the vector spaces.** The morphisms between any family
of them in the presented space are, with their composites, bimodule functors between semisimple
bimodule categories over the vector spaces; the identity is the category of vector spaces. -/
theorem exists_transfer_two {κ : Type} (N : κ → S.Two (unitOne S) (unitOne S)) :
    ∃ M : κ → FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      (∀ i, TensorCat.IsSemisimple (M i).carrier) ∧
      (∀ i, N i = unitTwo S → M i = FinBimodCat.regular (FinTensorCat.vect ℂ)) ∧
      Nonempty (HomTransfer M fun i => labelPt P (N i)) := by
  have key (i) : ∃ m : FiniteModel (N i),
      N i = unitTwo S → m.cat = FinBimodCat.regular (FinTensorCat.vect ℂ) := by
    by_cases h : N i = unitTwo S
    · rw [h]
      exact ⟨unitModel, fun _ => rfl⟩
    · exact ⟨(nonempty_finiteModel hS (N i)).some, fun h' => absurd h' h⟩
  choose m hm using key
  exact ⟨fun i => (m i).cat, fun i => (m i).isSemisimple, hm, ⟨labelTransfer hS P m⟩⟩

end FurtherNotions.CentredLoops
