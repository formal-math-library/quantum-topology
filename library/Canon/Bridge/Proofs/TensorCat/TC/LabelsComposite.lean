import Canon.Bridge.Proofs.TensorCat.TC.Universe.Cells.DoubleTriangle
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Cells.TriangleComposite
import Canon.Bridge.Proofs.TensorCat.TC.LabelsHigher
import Canon.Bridge.Proofs.TensorCat.TC.ModelComposites

/-!
# Composition along objects of a model

The labels of finite bimodule categories, bimodule functors and bimodule transformations in a
model of the Morita 3-category compose along objects by relative Deligne tensor products,
naturally, as `TensorCat.TCPresentation` asks: one family of strict triangles of the model serves
all composites, in all three dimensions.

* `Canon.TensorMoritaModel.isNaturalComposite_composition`
-/

universe w

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom Simplices cell cell₃ faceMap mapCell₁ mapCell₂)
open TensorCat.TCPresentation (homSpaceArrow)
open TensorCat (oneHom)

variable {X : NUpleSimplicialSpace.{u} 3} (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}

include hX

/-- Strict triangles and cells between them, all with given faces, give a natural composite of the
images in the spaces of arrows. -/
theorem isNaturalCompositeAt_triTo {T : Type*} {S : T → T → Type*} {F : T → (Hom x y).Object}
    {G : T → (Hom y z).Object} {K : T → (Hom x z).Object} (σ : T → Simplices X 2)
    (hσ : ∀ τ, Canon.MultiSimplicialSpace.IsComposite (F τ) (G τ) (K τ) (σ τ))
    {Fm : ∀ {τ τ' : T}, S τ τ' → (Hom (F τ) (F τ')).Object}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (Hom (G τ) (G τ')).Object}
    {Km : ∀ {τ τ' : T}, S τ τ' → (Hom (K τ) (K τ')).Object}
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (Hom (σ τ) (σ τ')).Object,
      mapCell₁ (faceMap X 2) u.1 = cell (Fm s) ∧ mapCell₁ (faceMap X 0) u.1 = cell (Gm s) ∧
        mapCell₁ (faceMap X 1) u.1 = cell (Km s)) :
    TensorCat.TCPresentation.IsNaturalCompositeAt (compFirst X x y z) (compSecond X x y z)
      (compComposite X x y z) (fun τ => objMap (homTo X x y) (F τ))
      (fun τ => objMap (homTo X y z) (G τ)) (fun τ => objMap (homTo X x z) (K τ))
      (fun s => objMap (homTo₂ X _ _) (Fm s)) (fun s => objMap (homTo₂ X _ _) (Gm s))
      (fun s => objMap (homTo₂ X _ _) (Km s))
      (fun τ => objMap (triTo x y z) (triObj (σ τ) (hσ τ))) :=
  isNaturalCompositeAt_image_of_triangles (triTo_comp_compFirst x y z) (triTo_comp_compSecond x y z)
    (triTo_comp_compComposite x y z) (isCompleteNFoldSegal_homSpace hX _ _)
    (isCompleteNFoldSegal_homSpace hX _ _) (isCompleteNFoldSegal_homSpace hX _ _)
    (χ₁ := homTo₂ X) (χ₂ := homTo₂ X) (χ₃ := homTo₂ X) rfl rfl rfl σ hσ fun s =>
      let ⟨u, h₂, h₀, h₁⟩ := hs s
      ⟨u, _, h₂, h₀, h₁, rfl⟩

/-- Cells between two strict triangles and cells between these, with given faces, give a natural
composite in the spaces of all 2-morphisms. -/
theorem isNaturalComposite_homSpaceArrow {M M' : (Hom x y).Object} {N N' : (Hom y z).Object}
    {P P' : (Hom x z).Object} {σ σ' : Simplices X 2}
    (hσ : Canon.MultiSimplicialSpace.IsComposite M N P σ)
    (hσ' : Canon.MultiSimplicialSpace.IsComposite M' N' P' σ') {t t' : (X.compSpace x y z).Obj}
    (ht : t = objMap (triTo x y z) (triObj σ hσ)) (ht' : t' = objMap (triTo x y z) (triObj σ' hσ'))
    {J : Type*} {S : J → J → Type*} {F : J → (Hom M M').Object} {G : J → (Hom N N').Object}
    {K : J → (Hom P P').Object} {Fm : ∀ {i j : J}, S i j → (Hom (F i) (F j)).Object}
    {Gm : ∀ {i j : J}, S i j → (Hom (G i) (G j)).Object}
    {Km : ∀ {i j : J}, S i j → (Hom (K i) (K j)).Object} {u : J → (Hom σ σ').Object}
    (hu : ∀ j, mapCell₁ (faceMap _ 2) (u j).1 = cell (F j) ∧
      mapCell₁ (faceMap _ 0) (u j).1 = cell (G j) ∧ mapCell₁ (faceMap _ 1) (u j).1 = cell (K j))
    (hω : ∀ {i j : J} (s : S i j), ∃ (ω : (Hom (u i) (u j)).Object) (w : (Hom (K i) (K j)).Object),
      mapCell₂ (faceMap _ 2) (cell ω) = cell₃ (Fm s) ∧
        mapCell₂ (faceMap _ 0) (cell ω) = cell₃ (Gm s) ∧
        mapCell₂ (faceMap _ 1) (cell ω) = cell₃ w ∧ SSet.π₀.mk w = SSet.π₀.mk (Km s)) :
    TensorCat.TCPresentation.IsNaturalComposite
      (homSpaceArrow (X.compSpace x y z) t t' ≫ (curryMap (compFirst X x y z)).app (op ⦋1⦌))
      (homSpaceArrow (X.compSpace x y z) t t' ≫ (curryMap (compSecond X x y z)).app (op ⦋1⦌))
      (homSpaceArrow (X.compSpace x y z) t t' ≫ (curryMap (compComposite X x y z)).app (op ⦋1⦌))
      (fun j => objMap (homSpaceArrow (oneHom X x y) _ _) (objMap (homTo₂ X M M') (F j)))
      (fun j => objMap (homSpaceArrow (oneHom X y z) _ _) (objMap (homTo₂ X N N') (G j)))
      (fun j => objMap (homSpaceArrow (oneHom X x z) _ _) (objMap (homTo₂ X P P') (K j)))
      (fun s => objMap (homSpaceMap (homSpaceArrow (oneHom X x y) _ _) _ _)
        (objMap (homTo₃ X _ _) (Fm s)))
      (fun s => objMap (homSpaceMap (homSpaceArrow (oneHom X y z) _ _) _ _)
        (objMap (homTo₃ X _ _) (Gm s)))
      (fun s => objMap (homSpaceMap (homSpaceArrow (oneHom X x z) _ _) _ _)
        (objMap (homTo₃ X _ _) (Km s))) :=
  isNaturalComposite_curry_of_cells (V₁ := oneHom X x y) (V₂ := oneHom X y z) (V₃ := oneHom X x z)
    (isCompleteNFoldSegal_homSpace hX _ _) (isCompleteNFoldSegal_homSpace hX _ _)
    (isCompleteNFoldSegal_homSpace hX _ _) (triTo_comp_compFirst x y z)
    (triTo_comp_compSecond x y z) (triTo_comp_compComposite x y z) (χ₁ := homTo₂ X M M')
    (χ₂ := homTo₂ X N N') (χ₃ := homTo₂ X P P') rfl rfl rfl (ξ₁ := homTo₃ X) (ξ₂ := homTo₃ X)
    (ξ₃ := homTo₃ X) rfl rfl rfl hσ hσ' ht ht' u hu hω

end HigherCat.Bridge

namespace Canon.TensorMoritaModel

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)
open TensorCat.TCPresentation (homSpaceArrow)
open TensorCat (FinTensorCat FinBimodCat)

variable {k : Type w} [Field k] (T : TensorMoritaModel k)

/-- Composition along objects of the labels of bimodule categories, of bimodule functors and of
bimodule transformations is given by the relative Deligne tensor product, naturally, through one
family of witnesses: those of a diagram induced on two composites are arrows between theirs. -/
theorem isNaturalComposite_composition (B C D : FinTensorCat.{w, w, w + 1} k) :
    ∃ t : (Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (P : FinBimodCat k B D),
        FinBimodCat.Composite M N P) →
        (compSpace ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj B.toOther)
          (T.cells.obj C.toOther) (T.cells.obj D.toOther)).Obj,
      TensorCat.TCPresentation.IsNaturalCompositeAt
        (compFirst ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj B.toOther)
          (T.cells.obj C.toOther) (T.cells.obj D.toOther))
        (compSecond ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj B.toOther)
          (T.cells.obj C.toOther) (T.cells.obj D.toOther))
        (compComposite ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj B.toOther)
          (T.cells.obj C.toOther) (T.cells.obj D.toOther))
        (T := Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (P : FinBimodCat k B D),
          FinBimodCat.Composite M N P)
        (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
          τ.2.2.2.IsInduced τ'.2.2.2 s.1 s.2.1 s.2.2})
        (fun τ => objMap (homTo _ _ _) (T.cells.bimodule τ.1.toOther))
        (fun τ => objMap (homTo _ _ _) (T.cells.bimodule τ.2.1.toOther))
        (fun τ => objMap (homTo _ _ _) (T.cells.bimodule τ.2.2.1.toOther))
        (fun s => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor s.1.1)))
        (fun s => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor s.1.2.1)))
        (fun s => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor s.1.2.2))) t ∧
      ∀ {M M' : FinBimodCat k B C} {N N' : FinBimodCat k C D} {P P' : FinBimodCat k B D}
        {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'} {J : Type (w + 1)}
        [Category.{w + 1} J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (P ⟶ P')},
        TensorCat.SubThreeCat.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ →
          TensorCat.TCPresentation.IsNaturalComposite
            (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
              (curryMap (compFirst ((ofGammaSpace T.category.space).obj (1 : ℕ))
                (T.cells.obj B.toOther) (T.cells.obj C.toOther) (T.cells.obj D.toOther))).app
                  (op ⦋1⦌))
            (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
              (curryMap (compSecond ((ofGammaSpace T.category.space).obj (1 : ℕ))
                (T.cells.obj B.toOther) (T.cells.obj C.toOther) (T.cells.obj D.toOther))).app
                  (op ⦋1⦌))
            (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
              (curryMap (compComposite ((ofGammaSpace T.category.space).obj (1 : ℕ))
                (T.cells.obj B.toOther) (T.cells.obj C.toOther) (T.cells.obj D.toOther))).app
                  (op ⦋1⦌))
            (T := J) (S := fun i j => i ⟶ j)
            (fun j => objMap (homSpaceArrow
                (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _) _ _)
              (objMap (m := 1) (homTo₂ _ _ _)
                (T.cells.functor (toOtherFunctor (Φ₁.obj j)))))
            (fun j => objMap (homSpaceArrow
                (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _) _ _)
              (objMap (m := 1) (homTo₂ _ _ _)
                (T.cells.functor (toOtherFunctor (Φ₂.obj j)))))
            (fun j => objMap (homSpaceArrow
                (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _) _ _)
              (objMap (m := 1) (homTo₂ _ _ _)
                (T.cells.functor (toOtherFunctor (Φ₃.obj j)))))
            (fun s => objMap (homSpaceMap (homSpaceArrow
                (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _) _ _) _ _)
              (objMap (m := 0) (homTo₃ _ _ _)
                (T.cells.transformation (toOtherTransformation (Φ₁.map s)))))
            (fun s => objMap (homSpaceMap (homSpaceArrow
                (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _) _ _) _ _)
              (objMap (m := 0) (homTo₃ _ _ _)
                (T.cells.transformation (toOtherTransformation (Φ₂.map s)))))
            (fun s => objMap (homSpaceMap (homSpaceArrow
                (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _) _ _) _ _)
              (objMap (m := 0) (homTo₃ _ _ _)
                (T.cells.transformation (toOtherTransformation (Φ₃.map s))))) := by
  refine T.exists_compositeSimplices.elim fun t ht =>
    ⟨fun τ => objMap (triTo (T.cells.obj B.toOther) (T.cells.obj C.toOther)
      (T.cells.obj D.toOther)) (triObj (t τ.2.2.2) (ht τ.2.2.2).1), ?_, ?_⟩
  · exact isNaturalCompositeAt_triTo (T := Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D)
        (P : FinBimodCat k B D), FinBimodCat.Composite M N P) T.isCompleteNFoldSegal_one
      (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
          τ.2.2.2.IsInduced τ'.2.2.2 s.1 s.2.1 s.2.2})
      (F := fun τ => T.cells.bimodule τ.1.toOther) (G := fun τ => T.cells.bimodule τ.2.1.toOther)
      (K := fun τ => T.cells.bimodule τ.2.2.1.toOther)
      (Fm := fun s => T.cells.functor (toOtherFunctor s.1.1))
      (Gm := fun s => T.cells.functor (toOtherFunctor s.1.2.1))
      (Km := fun s => T.cells.functor (toOtherFunctor s.1.2.2)) (fun τ => t τ.2.2.2)
      (fun τ => (ht τ.2.2.2).1) fun {τ τ'} s => ((ht τ.2.2.2).2 τ'.2.2.2).1 s.2
  · intro M M' N N' P P' c c' J _ Φ₁ Φ₂ Φ₃ hd
    exact (((ht c).2 c').2 hd).elim fun u hu =>
      isNaturalComposite_homSpaceArrow T.isCompleteNFoldSegal_one (ht c).1 (ht c').1 rfl rfl
      (S := fun i j : J => i ⟶ j)
      (F := fun j => T.cells.functor (toOtherFunctor (Φ₁.obj j)))
      (G := fun j => T.cells.functor (toOtherFunctor (Φ₂.obj j)))
      (K := fun j => T.cells.functor (toOtherFunctor (Φ₃.obj j)))
      (Fm := fun s => T.cells.transformation (toOtherTransformation (Φ₁.map s)))
      (Gm := fun s => T.cells.transformation (toOtherTransformation (Φ₂.map s)))
      (Km := fun s => T.cells.transformation (toOtherTransformation (Φ₃.map s))) hu.1 hu.2

end Canon.TensorMoritaModel

end
