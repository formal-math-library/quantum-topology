/-
Bimodule functors and bimodule transformations as cells of a model of the Morita 3-category.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.Bridge.Proofs.HigherCat.Components
import Canon.Bridge.Proofs.TensorCat.TC.Labels
import Canon.Lemmas.HigherCat.ToComponents

/-!
# 2-morphisms and 3-morphisms of a model

In a model of the Morita 3-category a right exact bimodule functor `f` of `TensorCat` labels the
image under `HigherCat.homTo₂` of the cell of its translation, and a bimodule transformation the
image under `HigherCat.homTo₃`. These labels exhaust the 2- and 3-morphisms, reflect equivalences,
take identities to identities up to equivalence, and leave the spaces of 3-morphisms homotopy
discrete.

* `HigherCat.Bridge.isEquivalentObj_homTo₃_iff`, `exists_isEquivalentObj_homTo₃`: strict
  3-morphisms and arrows of the iterated space of arrows;
* `Canon.TensorMoritaModel.exists_isEquivalentObj_functor`, `isEquivalentObj_functor_iff`;
* `Canon.TensorMoritaModel.exists_isEquivalentObj_transformation`,
  `isEquivalentObj_transformation_iff`, `isHomotopyDiscrete_transformations`.
-/

universe w

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom identity)

variable {X : NUpleSimplicialSpace.{u} 3} (hX : IsCompleteNFoldSegal X)
  (hf : Canon.IsInjectivelyFibrant X) {x y : X.Obj} {M N : (Hom x y).Object}

include hX hf

/-- Strict 3-morphisms have equivalent images in the iterated space of arrows exactly when they
lie in one path component. -/
theorem isEquivalentObj_homTo₃_iff {F G : (Hom M N).Object} (a b : (Hom F G).Object) :
    IsEquivalentObj
        ((TensorCat.twoHom X (objMap (homTo X x y) M) (objMap (homTo X x y) N)).homSpace
          (objMap (homTo₂ X M N) F) (objMap (homTo₂ X M N) G))
        (objMap (homTo₃ X F G) a) (objMap (homTo₃ X F G) b) ↔
      SSet.π₀.mk a = SSet.π₀.mk b :=
  isEquivalentObj_objMap_iff (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace
    (isCompleteNFoldSegal_homSpace hX _ _) _ _) _ _) _ (isWeakEquivalence_homTo₃ hf F G _) a b

/-- Strict 3-morphisms that meet every path component give every arrow between the images of two
strict 2-morphisms up to equivalence. -/
theorem exists_isEquivalentObj_homTo₃ {F G : (Hom M N).Object} {ι : Sort*}
    {v : ι → (Hom F G).Object} (hv : Function.Surjective fun i => SSet.π₀.mk (v i))
    (z : ((TensorCat.twoHom X (objMap (homTo X x y) M) (objMap (homTo X x y) N)).homSpace
      (objMap (homTo₂ X M N) F) (objMap (homTo₂ X M N) G)).Obj) :
    ∃ i, IsEquivalentObj
      ((TensorCat.twoHom X (objMap (homTo X x y) M) (objMap (homTo X x y) N)).homSpace
        (objMap (homTo₂ X M N) F) (objMap (homTo₂ X M N) G)) (objMap (homTo₃ X F G) (v i)) z :=
  exists_isEquivalentObj_objMap (B := (TensorCat.twoHom X _ _).homSpace _ _)
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace hX _ _) _ _) _ _) (homTo₃ X F G)
    (isWeakEquivalence_homTo₃ hf F G _) hv z

/-- A strict 3-morphism in the path component of an identity has an image equivalent to the
identity arrow. -/
theorem isEquivalentObj_homTo₃_idHom {F : (Hom M N).Object} {a : (Hom F F).Object}
    (ha : SSet.π₀.mk a = SSet.π₀.mk (identity F)) :
    IsEquivalentObj
      ((TensorCat.twoHom X (objMap (homTo X x y) M) (objMap (homTo X x y) N)).homSpace
        (objMap (homTo₂ X M N) F) (objMap (homTo₂ X M N) F))
      (objMap (homTo₃ X F F) a)
      ((TensorCat.twoHom X (objMap (homTo X x y) M) (objMap (homTo X x y) N)).idHom
        (objMap (homTo₂ X M N) F)) :=
  (congrArg (IsEquivalentObj _ _) ((congrArg (fun φ => objMap φ (identity F))
    (rfl : homTo₃ X F F = homToMap (homTo₂ X M N) F F)).trans
      (objMap_homToMap_identity _ _))).mp ((isEquivalentObj_homTo₃_iff hX hf _ _).2 ha)

end HigherCat.Bridge

namespace Canon.TensorMoritaModel

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat.FinBimodCat
open MultiSimplicialSpace (Hom identity)

variable {k : Type w} [Field k] (T : TensorMoritaModel k)
  {C D : TensorCat.FinTensorCat.{w, w, w + 1} k} {M N : TensorCat.FinBimodCat k C D}

/-- The space of arrows between two arrows is a complete Segal space. -/
theorem isCompleteNFoldSegal_two {x y : ((ofGammaSpace T.category.space).obj (1 : ℕ)).Obj}
    (f g : (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) x y).Obj) :
    IsCompleteNFoldSegal (TensorCat.twoHom _ f g) :=
  isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace T.isCompleteNFoldSegal_one x y) f g

/-- Every arrow between labelled arrows is equivalent to that of a bimodule functor. -/
theorem exists_isEquivalentObj_functor
    (x : (TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
      (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
      (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).Obj) :
    ∃ f : M ⟶ N, IsEquivalentObj (TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther)))
      (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f))) x := by
  obtain ⟨F, hF⟩ := exists_isEquivalentObj_objMap (T.isCompleteNFoldSegal_two _ _) _
    (isWeakEquivalence_homTo₂ T.isInjectivelyFibrant_one _ _ _)
    (T.exhaustive.2.1.2.2.1 M.toOther N.toOther) x
  exact ⟨ofOtherFunctor F, hF⟩

/-- Bimodule functors have equivalent cells exactly when they are isomorphic. -/
theorem isEquivalentObj_functor_iff (f g : M ⟶ N) :
    IsEquivalentObj (TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther)))
      (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
      (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor g))) ↔ Nonempty (f ≅ g) :=
  (isEquivalentObj_objMap_iff (T.isCompleteNFoldSegal_two _ _) _
    (isWeakEquivalence_homTo₂ T.isInjectivelyFibrant_one _ _ _) _ _).trans
    ((T.exhaustive.2.2.2.2 (toOtherFunctor f) (toOtherFunctor g)).trans
      nonempty_iso_toOtherFunctor_iff)

/-- The identity functor labels an arrow equivalent to the identity arrow. -/
theorem isEquivalentObj_functor_id (M : TensorCat.FinBimodCat k C D) :
    IsEquivalentObj (TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther)))
      (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor (𝟙 M))))
      ((TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _).idHom
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))) :=
  (congrArg (IsEquivalentObj _ _) (objMap_homToMap_identity _ _)).mp
    ((isEquivalentObj_objMap_iff (T.isCompleteNFoldSegal_two _ _) _
      (isWeakEquivalence_homTo₂ T.isInjectivelyFibrant_one _ _ _) _ _).2
      (T.functorComposition.2.1 M.toOther).symm)

/-- Every arrow between labelled 2-morphisms is equivalent to that of a bimodule
transformation. -/
theorem exists_isEquivalentObj_transformation {f g : M ⟶ N}
    (x : ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
      (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
      (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).homSpace
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor g)))).Obj) :
    ∃ η : f ⟶ g, IsEquivalentObj ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).homSpace
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor g))))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation η))) x := by
  exact exists_isEquivalentObj_homTo₃ T.isCompleteNFoldSegal_one T.isInjectivelyFibrant_one
    ((T.exhaustive.2.1.2.2.2.1 (toOtherFunctor f) (toOtherFunctor g)).2.comp
      toOtherTransformation.surjective) x

/-- Bimodule transformations have equivalent cells exactly when they are equal. -/
theorem isEquivalentObj_transformation_iff {f g : M ⟶ N} (η θ : f ⟶ g) :
    IsEquivalentObj ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).homSpace
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor g))))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation η)))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation θ))) ↔ η = θ :=
  (isEquivalentObj_homTo₃_iff T.isCompleteNFoldSegal_one T.isInjectivelyFibrant_one _ _).trans
    ((T.exhaustive.2.1.2.2.2.1 (toOtherFunctor f) (toOtherFunctor g)).1.eq_iff.trans
      toOtherTransformation.injective.eq_iff)

/-- The identity transformation labels an arrow equivalent to the identity arrow. -/
theorem isEquivalentObj_transformation_id (f : M ⟶ N) :
    IsEquivalentObj ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).homSpace
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f))))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation (𝟙 f))))
      ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).idHom
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))) :=
  isEquivalentObj_homTo₃_idHom T.isCompleteNFoldSegal_one T.isInjectivelyFibrant_one
    (T.functorComposition.1 (toOtherFunctor f)).1.symm

/-- The spaces of arrows between labelled 2-morphisms are homotopy discrete. -/
theorem isHomotopyDiscrete_transformations (f g : M ⟶ N) :
    TensorCat.IsHomotopyDiscrete ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
      (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
      (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).homSpace
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor g)))).core := by
  refine (isWeakEquivalence_toComponents_iff_exists _).1
    ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
      (isWeakEquivalence_homTo₃ T.isInjectivelyFibrant_one
        (T.cells.functor (toOtherFunctor f)) (T.cells.functor (toOtherFunctor g))
        (op (zeroIndex 0)))).1
      (@isWeakEquivalence_toComponents_of_components _ ?_ fun c => ?_))
  · exact kanComplex_of_isInjectivelyFibrant (MultiSimplicialSpace.isInjectivelyFibrant_hom _ _
      (MultiSimplicialSpace.isInjectivelyFibrant_hom _ _
        (MultiSimplicialSpace.isInjectivelyFibrant_hom _ _ T.isInjectivelyFibrant_one))) _
  obtain ⟨θ, hθ⟩ := (T.exhaustive.2.1.2.2.2.1 (toOtherFunctor f) (toOtherFunctor g)).2 c
  exact (congrArg (fun c => Canon.IsWeakEquivalence
    (Limits.terminal.from (componentsSubcomplex _ {c} : SSet.{w}))) hθ).mp
      (T.exhaustive.2.1.2.2.2.2 θ)

end Canon.TensorMoritaModel

end
