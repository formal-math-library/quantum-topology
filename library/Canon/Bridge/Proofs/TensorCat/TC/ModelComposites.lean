import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.TensorMorita.Model

/-!
# The composition laws of a model in the cell types of `TensorCat`

A model of the Morita 3-category exhibits composites by strict simplices and cells between them,
indexed by the bimodule balanced functors and horizontal composites of the library `Canon`. Here
they are indexed by `TensorCat.FinBimodCat.Composite`, by induced functors and by induced
diagrams: one family of simplices serves all composites along objects, and one family of cells
between two of them serves a whole diagram.

* `Canon.TensorMoritaModel.exists_compositeSimplices`: composition along objects;
* `Canon.TensorMoritaModel.exists_functorSimplices`: composition along 1-morphisms;
* `Canon.TensorMoritaModel.exists_transformationSimplex`: composition along 2-morphisms.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon.TensorMoritaModel

open MultiSimplicialSpace
open TensorCat (FinTensorCat FinBimodCat)
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)

variable {k : Type w} [Field k] (T : TensorMoritaModel k)

/-- One family of 2-simplices exhibits all composites of bimodule categories. For an induced
functor some morphism between two of them has the three given functors as faces; for an induced
diagram such morphisms can be chosen together with 3-cells between them for its arrows, whose
faces are the given transformations, the third up to a path. -/
theorem exists_compositeSimplices :
    ∃ t : ∀ {B C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k B C} {N : FinBimodCat k C D}
        {P : FinBimodCat k B D},
        FinBimodCat.Composite M N P → (T.category.space.level 1).Simplices 2,
      ∀ {B C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k B C} {N : FinBimodCat k C D}
        {P : FinBimodCat k B D} (c : FinBimodCat.Composite M N P),
        IsComposite (T.cells.bimodule M.toOther) (T.cells.bimodule N.toOther)
          (T.cells.bimodule P.toOther) (t c) ∧
        ∀ {M' : FinBimodCat k B C} {N' : FinBimodCat k C D} {P' : FinBimodCat k B D}
          (c' : FinBimodCat.Composite M' N' P'),
          (∀ {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}, c.IsInduced c' F G H →
            ∃ u : (Hom (t c) (t c')).Object,
              mapCell₁ (faceMap _ 2) u.1 = cell (T.cells.functor (toOtherFunctor F)) ∧
                mapCell₁ (faceMap _ 0) u.1 = cell (T.cells.functor (toOtherFunctor G)) ∧
                mapCell₁ (faceMap _ 1) u.1 = cell (T.cells.functor (toOtherFunctor H))) ∧
          ∀ {J : Type (w + 1)} [Category.{w + 1} J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
            {Φ₃ : J ⥤ (P ⟶ P')}, TensorCat.SubThreeCat.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ →
            ∃ u : J → (Hom (t c) (t c')).Object,
              (∀ j, mapCell₁ (faceMap _ 2) (u j).1 =
                    cell (T.cells.functor (toOtherFunctor (Φ₁.obj j))) ∧
                  mapCell₁ (faceMap _ 0) (u j).1 =
                    cell (T.cells.functor (toOtherFunctor (Φ₂.obj j))) ∧
                  mapCell₁ (faceMap _ 1) (u j).1 =
                    cell (T.cells.functor (toOtherFunctor (Φ₃.obj j)))) ∧
              ∀ {i j : J} (s : i ⟶ j),
                ∃ (ω : (Hom (u i) (u j)).Object)
                  (w : (Hom (T.cells.functor (toOtherFunctor (Φ₃.obj i)))
                    (T.cells.functor (toOtherFunctor (Φ₃.obj j)))).Object),
                  mapCell₂ (faceMap _ 2) (cell ω) =
                      cell₃ (T.cells.transformation (toOtherTransformation (Φ₁.map s))) ∧
                    mapCell₂ (faceMap _ 0) (cell ω) =
                      cell₃ (T.cells.transformation (toOtherTransformation (Φ₂.map s))) ∧
                    mapCell₂ (faceMap _ 1) (cell ω) = cell₃ w ∧
                    SSet.π₀.mk w =
                      SSet.π₀.mk
                        (T.cells.transformation (toOtherTransformation (Φ₃.map s))) := by
  obtain ⟨t, ht, fc, hfc, htr⟩ := T.bimoduleComposition.2
  refine ⟨fun c => t c.toOther c.isRelativeTensor_toOther, fun c =>
    ⟨ht c.toOther c.isRelativeTensor_toOther, fun c' => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · obtain ⟨e, he⟩ := h
    exact ⟨fc (c.toHorizontalComposite c' e he), hfc _⟩
  · obtain ⟨e, he⟩ := h
    refine ⟨fun j => fc (c.toHorizontalComposite c' (e j) (he (𝟙 j)).1), fun j => hfc _,
      fun {i j} s => ?_⟩
    exact htr _ _ _ _ _
      (TensorCat.FinBimodCat.isHorizontalTransformation_of_isInducedTransformation c c' (e i)
        (e j) (he s))

/-- One family of 2-simplices exhibits the composites of bimodule functors between three
bimodule categories. For two transformations some cell between two of them has these as outer
faces and their horizontal composite, up to a path, as the remaining one. -/
theorem exists_functorSimplices {C D : FinTensorCat.{w, w, w + 1} k} (M N Q : FinBimodCat k C D) :
    ∃ t : (M ⟶ N) → (N ⟶ Q) →
        (Hom (T.cells.obj C.toOther) (T.cells.obj D.toOther)).Simplices 2,
      ∀ (f : M ⟶ N) (g : N ⟶ Q),
        IsComposite (T.cells.functor (toOtherFunctor f)) (T.cells.functor (toOtherFunctor g))
          (T.cells.functor (toOtherFunctor (f ≫ g))) (t f g) ∧
        ∀ {f' : M ⟶ N} {g' : N ⟶ Q} (η : f ⟶ f') (θ : g ⟶ g'),
          ∃ (ω : (Hom (t f g) (t f' g')).Object)
            (w : (Hom (T.cells.functor (toOtherFunctor (f ≫ g)))
              (T.cells.functor (toOtherFunctor (f' ≫ g')))).Object),
            mapCell₁ (faceMap _ 2) ω.1 = cell (T.cells.transformation (toOtherTransformation η)) ∧
              mapCell₁ (faceMap _ 0) ω.1 =
                cell (T.cells.transformation (toOtherTransformation θ)) ∧
              mapCell₁ (faceMap _ 1) ω.1 = cell w ∧
              SSet.π₀.mk w = SSet.π₀.mk (T.cells.transformation
                (toOtherTransformation (Bicategory.whiskerRight η g ≫
                  Bicategory.whiskerLeft f' θ))) := by
  obtain ⟨fc, hfc⟩ := T.functorComposition.2.2
  refine ⟨fun f g => fc (toOtherFunctor f) (toOtherFunctor g), fun f g =>
    ⟨(hfc (toOtherFunctor f) (toOtherFunctor g)).1, fun η θ => ?_⟩⟩
  exact (hfc (toOtherFunctor f) (toOtherFunctor g)).2.2 (toOtherTransformation η)
    (toOtherTransformation θ) _ fun m => rfl

/-- The composite of two transformations is exhibited by a 2-simplex. -/
theorem exists_transformationSimplex {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}
    {f g h : M ⟶ N} (η : f ⟶ g) (θ : g ⟶ h) :
    ∃ σ, IsComposite (T.cells.transformation (toOtherTransformation η))
      (T.cells.transformation (toOtherTransformation θ))
      (T.cells.transformation (toOtherTransformation (η ≫ θ))) σ :=
  (T.functorComposition.1 (toOtherFunctor f)).2 (toOtherTransformation η)
    (toOtherTransformation θ)

end Canon.TensorMoritaModel

end
