/-
The braiding of a triple product is braided for both bracketings.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.PrTensor.Cells
import Canon.TensorCat.ProdBraided

/-!
# Associated presentations of a braided triple product

* `BraidedDualizability.isProdBraided_of_isAssociatedProduct`: if the presentations of `A ⊠ B`,
  of `B ⊠ C` and of `W` as `A ⊠ (B ⊠ C)` are braided and an associated cocontinuous bilinear
  functor brackets `W` as `(A ⊠ B) ⊠ C`, then that functor is braided.
-/

universe u

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor TensDual
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k] {A B C P Q W : BrTensCat k}

/-- If the presentations of `A ⊠ B`, of `B ⊠ C` and of `W` as `A ⊠ (B ⊠ C)` are braided, so is
an associated presentation of `W` as `(A ⊠ B) ⊠ C`. -/
theorem isProdBraided_of_isAssociatedProduct (π : BrTensCat.Product A B P)
    (ρ : BrTensCat.Product B C Q) (T : BrTensCat.Product A Q W)
    (T' : P.carrier × C.carrier ⥤ W.carrier) [T'.Monoidal]
    (hT' : IsCocontinuousBilinear k (Functor.curry.obj T'))
    (h : IsAssociatedProduct π.functor ρ.functor T.functor T') :
    TensorCat.IsProdBraided T' := by
  have := W.isPrTensor.locallyPresentable
  have hC := P.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hW := W.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hd : IsCocontDense k π.functor := by
    have h := isCocontDense_product π.isDeligneKellyProduct
    rwa [Functor.uncurry_obj_curry_obj] at h
  obtain ⟨φ, hn, hμ, -⟩ := h
  intro p p' c c'
  have key : ∀ (a : A.carrier) (b : B.carrier) (a' : A.carrier) (b' : B.carrier),
      μ T' (π.functor.obj (a, b), c) (π.functor.obj (a', b'), c') ≫
          T'.map (Prod.mkHom (β_ (π.functor.obj (a, b)) (π.functor.obj (a', b'))).hom
            (β_ c c').hom) =
        (β_ (T'.obj (π.functor.obj (a, b), c)) (T'.obj (π.functor.obj (a', b'), c'))).hom ≫
          μ T' (π.functor.obj (a', b'), c') (π.functor.obj (a, b), c) := by
    intro a b a' b'
    have hπ := π.isProdBraided a a' b b'
    have hρ := ρ.isProdBraided b b' c c'
    have hT := T.isProdBraided a a' (ρ.functor.obj (b, c)) (ρ.functor.obj (b', c'))
    have : IsIso (T'.map (Prod.mkHom (μ π.functor (a', b') (a, b)) (𝟙 (c' ⊗ c)))) :=
      (T'.mapIso (Iso.prod (Functor.Monoidal.μIso π.functor (a', b') (a, b))
        (Iso.refl _))).isIso_hom
    rw [← cancel_mono (T'.map (Prod.mkHom (μ π.functor (a', b') (a, b)) (𝟙 (c' ⊗ c)))),
      Category.assoc, Category.assoc, ← Functor.map_comp, prod_comp, ← hπ, Category.comp_id,
      ← cancel_epi ((φ a b c).hom ⊗ₘ (φ a' b' c').hom)]
    have e : T'.map (Prod.mkHom (μ π.functor (a, b) (a', b') ≫
          π.functor.map (Prod.mkHom (β_ a a').hom (β_ b b').hom)) (β_ c c').hom) =
        T'.map (Prod.mkHom (μ π.functor (a, b) (a', b')) (𝟙 (c ⊗ c'))) ≫
          T'.map (Prod.mkHom (π.functor.map (Prod.mkHom (β_ a a').hom (β_ b b').hom))
            (β_ c c').hom) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp]
    rw [e, ← reassoc_of% (hμ a a' b b' c c'), ← hn, ← Functor.map_comp_assoc, prod_comp,
      Category.id_comp, hρ, BraidedCategory.braiding_naturality_assoc, ← hμ a' a b' b c' c]
    have e' : T.functor.map (Prod.mkHom (β_ a a').hom
          ((β_ (ρ.functor.obj (b, c)) (ρ.functor.obj (b', c'))).hom ≫
            μ ρ.functor (b', c') (b, c))) =
        T.functor.map (Prod.mkHom (β_ a a').hom
            (β_ (ρ.functor.obj (b, c)) (ρ.functor.obj (b', c'))).hom) ≫
          T.functor.map (Prod.mkHom (𝟙 (a' ⊗ a)) (μ ρ.functor (b', c') (b, c))) := by
      rw [← Functor.map_comp, prod_comp, Category.comp_id]
    rw [e', Category.assoc, reassoc_of% hT]
  have hl : ∀ (x : C.carrier), IsCocontinuousLinear k ((Functor.curry.obj T').flip.obj x) :=
    fun x => hT'.2 x
  have step : ∀ (a' : A.carrier) (b' : B.carrier) (p : P.carrier),
      μ T' (p, c) (π.functor.obj (a', b'), c') ≫
          T'.map (Prod.mkHom (β_ p (π.functor.obj (a', b'))).hom (β_ c c').hom) =
        (β_ (T'.obj (p, c)) (T'.obj (π.functor.obj (a', b'), c'))).hom ≫
          μ T' (π.functor.obj (a', b'), c') (p, c) := by
    intro a' b' p
    let p' := π.functor.obj (a', b')
    let F := (Functor.curry.obj T').flip.obj c ⋙
      (curriedTensor W.carrier).flip.obj (T'.obj (p', c'))
    let G := (curriedTensor P.carrier).obj p' ⋙ (Functor.curry.obj T').flip.obj (c' ⊗ c)
    have nat₁ : ∀ ⦃x y : P.carrier⦄ (f : x ⟶ y), F.map f ≫
          μ T' (y, c) (p', c') ≫ T'.map (Prod.mkHom (β_ y p').hom (β_ c c').hom) =
        (μ T' (x, c) (p', c') ≫ T'.map (Prod.mkHom (β_ x p').hom (β_ c c').hom)) ≫ G.map f := by
      intro x y f
      change T'.map (Prod.mkHom f (𝟙 c)) ▷ T'.obj (p', c') ≫ _ =
        _ ≫ T'.map (Prod.mkHom (p' ◁ f) (𝟙 (c' ⊗ c)))
      rw [μ_natural_left_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (fun t => _ ≫ T'.map t) (Prod.ext ?_ ?_)
      · exact BraidedCategory.braiding_naturality_left f p'
      · exact (BraidedCategory.braiding_naturality_left (𝟙 c) c').trans
          (by simp [MonoidalCategory.whiskerLeft_id])
    have nat₂ : ∀ ⦃x y : P.carrier⦄ (f : x ⟶ y), F.map f ≫
          (β_ (T'.obj (y, c)) (T'.obj (p', c'))).hom ≫ μ T' (p', c') (y, c) =
        ((β_ (T'.obj (x, c)) (T'.obj (p', c'))).hom ≫ μ T' (p', c') (x, c)) ≫ G.map f := by
      intro x y f
      change T'.map (Prod.mkHom f (𝟙 c)) ▷ T'.obj (p', c') ≫ _ =
        _ ≫ T'.map (Prod.mkHom (p' ◁ f) (𝟙 (c' ⊗ c)))
      rw [BraidedCategory.braiding_naturality_left_assoc, μ_natural_right, Category.assoc]
      refine congrArg (fun t => _ ≫ _ ≫ T'.map t) (Prod.ext rfl ?_)
      exact (MonoidalCategory.whiskerLeft_id c' c)
    have hext := hd.natTrans_ext (F := F) (G := G) ((hl c).comp k (hW.2 _))
      ((hC.1 p').comp k (hl (c' ⊗ c))) (γ := { app := _, naturality := nat₁ })
      (γ' := { app := _, naturality := nat₂ }) fun x => key x.1 x.2 a' b'
    exact congrArg (fun t => NatTrans.app t p) hext
  let F := (Functor.curry.obj T').flip.obj c' ⋙ (curriedTensor W.carrier).obj (T'.obj (p, c))
  let G := (curriedTensor P.carrier).flip.obj p ⋙ (Functor.curry.obj T').flip.obj (c' ⊗ c)
  have nat₁ : ∀ ⦃x y : P.carrier⦄ (f : x ⟶ y), F.map f ≫
        μ T' (p, c) (y, c') ≫ T'.map (Prod.mkHom (β_ p y).hom (β_ c c').hom) =
      (μ T' (p, c) (x, c') ≫ T'.map (Prod.mkHom (β_ p x).hom (β_ c c').hom)) ≫ G.map f := by
    intro x y f
    change T'.obj (p, c) ◁ T'.map (Prod.mkHom f (𝟙 c')) ≫ _ =
      _ ≫ T'.map (Prod.mkHom (f ▷ p) (𝟙 (c' ⊗ c)))
    rw [μ_natural_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun t => _ ≫ T'.map t) (Prod.ext ?_ ?_)
    · exact BraidedCategory.braiding_naturality_right p f
    · exact (BraidedCategory.braiding_naturality_right c (𝟙 c')).trans
        (by simp [MonoidalCategory.id_whiskerRight])
  have nat₂ : ∀ ⦃x y : P.carrier⦄ (f : x ⟶ y), F.map f ≫
        (β_ (T'.obj (p, c)) (T'.obj (y, c'))).hom ≫ μ T' (y, c') (p, c) =
      ((β_ (T'.obj (p, c)) (T'.obj (x, c'))).hom ≫ μ T' (x, c') (p, c)) ≫ G.map f := by
    intro x y f
    change T'.obj (p, c) ◁ T'.map (Prod.mkHom f (𝟙 c')) ≫ _ =
      _ ≫ T'.map (Prod.mkHom (f ▷ p) (𝟙 (c' ⊗ c)))
    rw [BraidedCategory.braiding_naturality_right_assoc, μ_natural_left, Category.assoc]
    refine congrArg (fun t => _ ≫ _ ≫ T'.map t) (Prod.ext rfl ?_)
    exact (MonoidalCategory.id_whiskerRight c' c)
  have hext := hd.natTrans_ext (F := F) (G := G) ((hl c').comp k (hW.1 _))
    ((hC.2 p).comp k (hl (c' ⊗ c))) (γ := { app := _, naturality := nat₁ })
    (γ' := { app := _, naturality := nat₂ }) fun x => step x.1 x.2 p
  exact congrArg (fun t => NatTrans.app t p') hext

end BraidedDualizability
