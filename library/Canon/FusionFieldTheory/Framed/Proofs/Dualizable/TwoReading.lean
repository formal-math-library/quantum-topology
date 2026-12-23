/-
Bimodule functors read in the homotopy bicategory of the cells of a space of 1-morphisms.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TCReading
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer

/-!
# Bimodule functors as 1-morphisms of a homotopy bicategory

For a presentation `P` of `A` and finite tensor categories `C` and `D`, the bimodule categories
between them are objects of the homotopy bicategory of the cells of the space of 1-morphisms from
`C` to `D`, and the categories of bimodule functors between them are equivalent to its categories
of 1-morphisms, with composition and identities kept naturally up to isomorphism.

## Main definitions

* `FusionFieldTheory.Dualizable.twoLabelFunctor`: the equivalences.
* `FusionFieldTheory.Dualizable.twoTransfer`: them, compatible with composition.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}

/-- A bimodule category as an object of the homotopy bicategory of the space of 1-morphisms. -/
noncomputable abbrev twoPt (M : FinBimodCat k C D) :
    MarkedBicat (isMarked_cells (isCompleteNFoldSegal_oneHom P C D)) :=
  pt (isCompleteNFoldSegal_oneHom P C D) (P.one M)

/-- The bimodule functors between two bimodule categories as 1-morphisms between them. -/
noncomputable def twoLabelFunctor (M N : FinBimodCat k C D) :
    (M ⟶ N) ⥤ (twoPt P M ⟶ twoPt P N) :=
  threeFunctor P M N ⋙ arrFunctor (isCompleteNFoldSegal_oneHom P C D) (P.one M) (P.one N)

instance (M N : FinBimodCat k C D) : (twoLabelFunctor P M N).IsEquivalence :=
  have := isEquivalence_threeFunctor P M N
  Functor.isEquivalence_trans (threeFunctor P M N)
    (arrFunctor (isCompleteNFoldSegal_oneHom P C D) (P.one M) (P.one N))

/-- Composition given naturally over spaces equal to those of composable arrows gives, naturally,
composites of 1-morphisms. -/
theorem exists_compIso_of_eq {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    {W V₁ V₂ V₃ : NUpleSimplicialSpace.{w} (n + 1)} {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃}
    (hW : W = X.compSpace x y z) (hV₁ : V₁ = X.homSpace x y) (hV₂ : V₂ = X.homSpace y z)
    (hV₃ : V₃ = X.homSpace x z) (hφ₁ : φ₁ ≍ X.compFirst x y z) (hφ₂ : φ₂ ≍ X.compSecond x y z)
    (hφ₃ : φ₃ ≍ X.compComposite x y z)
    {T : Type*} {S : T → T → Type*} {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj}
    {t : T → W.Obj} (h : TCPresentation.IsNaturalCompositeAt φ₁ φ₂ φ₃ F G K Fm Gm Km t)
    {Φ₁ : hoCat V₁ ⥤ (pt hX x ⟶ pt hX y)} {Φ₂ : hoCat V₂ ⥤ (pt hX y ⟶ pt hX z)}
    {Φ₃ : hoCat V₃ ⥤ (pt hX x ⟶ pt hX z)} (h₁ : Φ₁ ≍ arrFunctor hX x y)
    (h₂ : Φ₂ ≍ arrFunctor hX y z) (h₃ : Φ₃ ≍ arrFunctor hX x z) :
    ∃ e : ∀ τ, compArr (Φ₁.obj (hoCat.mk (F τ))) (Φ₂.obj (hoCat.mk (G τ))) ≅
        Φ₃.obj (hoCat.mk (K τ)),
      ∀ {τ τ' : T} (s : S τ τ'),
        horHom hX (Φ₁.map (hoCat.homMk (Fm s))) (Φ₂.map (hoCat.homMk (Gm s))) ≫ (e τ').hom =
          (e τ).hom ≫ Φ₃.map (hoCat.homMk (Km s)) := by
  subst hW hV₁ hV₂ hV₃
  cases hφ₁; cases hφ₂; cases hφ₃; cases h₁; cases h₂; cases h₃
  exact exists_compIso hX ⟨t, h⟩

/-- Composition of bimodule functors is, naturally, composition of their 1-morphisms. -/
theorem exists_twoCompIso (M N Q : FinBimodCat k C D) :
    ∃ e : ∀ (f : M ⟶ N) (g : N ⟶ Q),
        compArr ((twoLabelFunctor P M N).obj f) ((twoLabelFunctor P N Q).obj g) ≅
          (twoLabelFunctor P M Q).obj (f ≫ g),
      ∀ {f f' : M ⟶ N} {g g' : N ⟶ Q} (φ : f ⟶ f') (ψ : g ⟶ g'),
        horHom (isCompleteNFoldSegal_oneHom P C D) ((twoLabelFunctor P M N).map φ)
            ((twoLabelFunctor P N Q).map ψ) ≫ (e f' g').hom =
          (e f g).hom ≫ (twoLabelFunctor P M Q).map (φ ▷ g ≫ f' ◁ ψ) := by
  obtain ⟨t, ht⟩ := P.three_hcomp M N Q
  let X := (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D))
  obtain ⟨e, he⟩ := exists_compIso_of_eq (isCompleteNFoldSegal_oneHom P C D)
    (φ₁ := X.compFirst (P.one M) (P.one N) (P.one Q))
    (φ₂ := X.compSecond (P.one M) (P.one N) (P.one Q))
    (φ₃ := X.compComposite (P.one M) (P.one N) (P.one Q)) rfl rfl rfl rfl
    HEq.rfl HEq.rfl HEq.rfl ht
    (Φ₁ := arrFunctor (isCompleteNFoldSegal_oneHom P C D) (P.one M) (P.one N))
    (Φ₂ := arrFunctor (isCompleteNFoldSegal_oneHom P C D) (P.one N) (P.one Q))
    (Φ₃ := arrFunctor (isCompleteNFoldSegal_oneHom P C D) (P.one M) (P.one Q))
    HEq.rfl HEq.rfl HEq.rfl
  exact ⟨fun f g => e (f, g), fun {f f' g g'} φ ψ => he (τ := (f, g)) (τ' := (f', g')) (φ, ψ)⟩

/-- **The transfer of bimodule functors to the homotopy bicategory of 1-morphisms.** -/
noncomputable def twoTransfer {ι : Type} (q : ι → FinBimodCat k C D) :
    HomTransfer q fun i => twoPt P (q i) where
  equiv i j := (twoLabelFunctor P (q i) (q j)).asEquivalence
  compIso f g := (exists_twoCompIso P _ _ _).choose f g
  idIso i :=
    (arrIdIso (isCompleteNFoldSegal_oneHom P C D) (P.one (q i))).symm ≪≫
      (arrFunctor (isCompleteNFoldSegal_oneHom P C D) (P.one (q i)) (P.one (q i))).mapIso
        (HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (P.two_id (q i))).some.symm
  compIso_natural_left {i j l f f'} φ g :=
    (congrArg (fun u => horHom (isCompleteNFoldSegal_oneHom P C D)
        ((twoLabelFunctor P (q i) (q j)).map φ) u ≫ _)
      ((twoLabelFunctor P (q j) (q l)).map_id g).symm).trans
      (((exists_twoCompIso P (q i) (q j) (q l)).choose_spec φ (𝟙 g)).trans
        (congrArg (fun u => _ ≫ (twoLabelFunctor P (q i) (q l)).map u)
          (by rw [whiskerLeft_id, Category.comp_id])))
  compIso_natural_right {i j l} f {g g'} ψ :=
    (congrArg (fun u => horHom (isCompleteNFoldSegal_oneHom P C D) u
        ((twoLabelFunctor P (q j) (q l)).map ψ) ≫ _)
      ((twoLabelFunctor P (q i) (q j)).map_id f).symm).trans
      (((exists_twoCompIso P (q i) (q j) (q l)).choose_spec (𝟙 f) ψ).trans
        (congrArg (fun u => _ ≫ (twoLabelFunctor P (q i) (q l)).map u)
          (by rw [id_whiskerRight, Category.id_comp])))

end FusionFieldTheory.Dualizable
