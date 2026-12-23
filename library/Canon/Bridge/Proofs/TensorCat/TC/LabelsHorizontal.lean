/-
Horizontal composition of bimodule transformations in a model of the Morita 3-category.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Cells.TriangleComposite
import Canon.Bridge.Proofs.TensorCat.TC.LabelsHigher
import Canon.Bridge.Proofs.TensorCat.TC.ModelComposites

/-!
# Horizontal composition of 3-morphisms of a model

Strict triangles of the space of morphisms between two objects of a model, and cells between
them, show that composition of the labels of bimodule functors is composition of functors and
that horizontal composition of the labels of transformations is horizontal composition of
transformations, naturally in the sense of `TensorCat.TCPresentation.IsNaturalComposite`.

* `HigherCat.Bridge.isNaturalComposite_homTo`: the images of triangles and of cells between them
  in the iterated space of arrows;
* `Canon.TensorMoritaModel.isNaturalComposite_horizontal`: horizontal composition.
-/

universe w

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom Simplices cell faceMap mapCell₁)

section Map

variable {n : ℕ} {A Y : NUpleSimplicialSpace.{u} (n + 2)} (φ : A ⟶ Y) (x y z : A.Obj)

/-- The first side of the witness of a strict triangle along a map. -/
theorem triTo_comp_compSpaceMap_comp_compFirst :
    (triTo x y z ≫ compSpaceMap φ x y z) ≫ Y.compFirst (objMap φ x) (objMap φ y) (objMap φ z) =
      triFace₂ x y z ≫ homToMap φ x y := by
  rw [Category.assoc, compSpaceMap_comp_compFirst, ← Category.assoc, triTo_comp_compFirst,
    Category.assoc]
  rfl

/-- The second side of the witness of a strict triangle along a map. -/
theorem triTo_comp_compSpaceMap_comp_compSecond :
    (triTo x y z ≫ compSpaceMap φ x y z) ≫ Y.compSecond (objMap φ x) (objMap φ y) (objMap φ z) =
      triFace₀ x y z ≫ homToMap φ y z := by
  rw [Category.assoc, compSpaceMap_comp_compSecond, ← Category.assoc, triTo_comp_compSecond,
    Category.assoc]
  rfl

/-- The composite of the witness of a strict triangle along a map. -/
theorem triTo_comp_compSpaceMap_comp_compComposite :
    (triTo x y z ≫ compSpaceMap φ x y z) ≫
        Y.compComposite (objMap φ x) (objMap φ y) (objMap φ z) =
      triFace₁ x y z ≫ homToMap φ x z := by
  rw [Category.assoc, compSpaceMap_comp_compComposite, ← Category.assoc, triTo_comp_compComposite,
    Category.assoc]
  rfl

end Map

/-- Strict triangles of the space of morphisms between two objects and cells between them, with
given outer faces and, up to a path, a given remaining face, give a natural composite of the images
in the iterated space of arrows. -/
theorem isNaturalComposite_homTo {X : NUpleSimplicialSpace.{u} 3} {x y : X.Obj}
    (hX : IsCompleteNFoldSegal (X.homSpace x y)) {M N Q : (Hom x y).Object}
    {T : Type*} {S : T → T → Type*} (F : T → (Hom M N).Object) (G : T → (Hom N Q).Object)
    (K : T → (Hom M Q).Object) (σ : T → Simplices (Hom x y) 2)
    (hσ : ∀ τ, Canon.MultiSimplicialSpace.IsComposite (F τ) (G τ) (K τ) (σ τ))
    (Fm : ∀ {τ τ' : T}, S τ τ' → (Hom (F τ) (F τ')).Object)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (Hom (G τ) (G τ')).Object)
    (Km : ∀ {τ τ' : T}, S τ τ' → (Hom (K τ) (K τ')).Object)
    (hs : ∀ {τ τ' : T} (s : S τ τ'),
      ∃ (ω : (Hom (σ τ) (σ τ')).Object) (w : (Hom (K τ) (K τ')).Object),
        mapCell₁ (faceMap (Hom x y) 2) ω.1 = cell (Fm s) ∧
          mapCell₁ (faceMap (Hom x y) 0) ω.1 = cell (Gm s) ∧
            mapCell₁ (faceMap (Hom x y) 1) ω.1 = cell w ∧ SSet.π₀.mk w = SSet.π₀.mk (Km s)) :
    TensorCat.TCPresentation.IsNaturalComposite
      ((TensorCat.oneHom X x y).compFirst (objMap (homTo X x y) M) (objMap (homTo X x y) N)
        (objMap (homTo X x y) Q))
      ((TensorCat.oneHom X x y).compSecond (objMap (homTo X x y) M) (objMap (homTo X x y) N)
        (objMap (homTo X x y) Q))
      ((TensorCat.oneHom X x y).compComposite (objMap (homTo X x y) M) (objMap (homTo X x y) N)
        (objMap (homTo X x y) Q))
      (fun τ => objMap (homTo₂ X M N) (F τ)) (fun τ => objMap (homTo₂ X N Q) (G τ))
      (fun τ => objMap (homTo₂ X M Q) (K τ)) (fun s => objMap (homTo₃ X _ _) (Fm s))
      (fun s => objMap (homTo₃ X _ _) (Gm s)) (fun s => objMap (homTo₃ X _ _) (Km s)) :=
  ⟨_, isNaturalCompositeAt_image_of_triangles (W := (TensorCat.oneHom X x y).compSpace _ _ _)
    (ψ₁ := homTo₂ X M N) (ψ₂ := homTo₂ X N Q) (ψ₃ := homTo₂ X M Q)
    (triTo_comp_compSpaceMap_comp_compFirst (homTo X x y) M N Q)
    (triTo_comp_compSpaceMap_comp_compSecond (homTo X x y) M N Q)
    (triTo_comp_compSpaceMap_comp_compComposite (homTo X x y) M N Q)
    (isCompleteNFoldSegal_homSpace hX _ _) (isCompleteNFoldSegal_homSpace hX _ _)
    (isCompleteNFoldSegal_homSpace hX _ _)
    (χ₁ := homTo₃ X) (χ₂ := homTo₃ X) (χ₃ := homTo₃ X) rfl rfl rfl (F := F) (G := G) (K := K)
    σ hσ (Fm := Fm) (Gm := Gm) (Km := Km) hs⟩

end HigherCat.Bridge

namespace Canon.TensorMoritaModel

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)
open scoped CategoryTheory.Bicategory

variable {k : Type w} [Field k] (T : TensorMoritaModel k)

/-- Composition of the labels of bimodule functors is composition of functors, and horizontal
composition of the labels of transformations is horizontal composition of transformations,
naturally. -/
theorem isNaturalComposite_horizontal {C D : TensorCat.FinTensorCat.{w, w, w + 1} k}
    (M N Q : TensorCat.FinBimodCat k C D) :
    TensorCat.TCPresentation.IsNaturalComposite
      ((TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _).compFirst
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule Q.toOther)))
      ((TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _).compSecond
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule Q.toOther)))
      ((TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _).compComposite
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule Q.toOther)))
      (T := (M ⟶ N) × (N ⟶ Q)) (S := fun p q => (p.1 ⟶ q.1) × (p.2 ⟶ q.2))
      (fun p => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor p.1)))
      (fun p => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor p.2)))
      (fun p => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor (p.1 ≫ p.2))))
      (fun s => objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation s.1)))
      (fun s => objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation s.2)))
      (fun {p q} s => objMap (homTo₃ _ _ _)
        (T.cells.transformation (toOtherTransformation ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2))))) := by
  obtain ⟨t, ht⟩ := T.exists_functorSimplices M N Q
  exact isNaturalComposite_homTo (X := (ofGammaSpace T.category.space).obj (1 : ℕ))
    (S := fun p q : (M ⟶ N) × (N ⟶ Q) => (p.1 ⟶ q.1) × (p.2 ⟶ q.2))
    (isCompleteNFoldSegal_homSpace T.isCompleteNFoldSegal_one _ _)
    (fun p => T.cells.functor (toOtherFunctor p.1)) (fun p => T.cells.functor (toOtherFunctor p.2))
    (fun p => T.cells.functor (toOtherFunctor (p.1 ≫ p.2))) (fun p => t p.1 p.2)
    (fun p => (ht p.1 p.2).1) (fun s => T.cells.transformation (toOtherTransformation s.1))
    (fun s => T.cells.transformation (toOtherTransformation s.2))
    (fun {p q} s => T.cells.transformation
      (toOtherTransformation ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2))))
    (fun {p _} s => (ht p.1 p.2).2 s.1 s.2)

end Canon.TensorMoritaModel

end
