/-
A bimodule functor that is a product of two centered bimodule functors is centered.
-/
import Canon.Lemmas.PrTensor.CenteredCompositeExistence
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.TensorCat.CurriedMonoidal
import Canon.PrTensor.CentralProduct

/-!
# Products of centered bimodule functors are centered

* `BraidedDualizability.centering_comm_of_isProductVia`: the product commutes with the centered
  structures at the pairs `(x ⊠ x', y ⊠ y')` on the objects `m ⊠ m'`, where these structures
  are those of the factors.
* `BraidedDualizability.exists_centeredHom_of_isProductFunctor`: it commutes with them
  everywhere, as those pairs and objects detect transformations of cocontinuous functors, and
  so underlies a centered bimodule functor.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {X X' XX Y Y' YY : BrTensCat k} {C D : CentralAlg X Y}
  {C' D' : CentralAlg X' Y'} {CC DD : CentralAlg XX YY} {PX : BrTensCat.Product X X' XX}
  {PY : BrTensCat.Product Y Y' YY} {PC : CentralAlg.Product C C' PX PY CC}
  {PD : CentralAlg.Product D D' PX PY DD} {M N : CenteredBimod C D}
  {M' N' : CenteredBimod C' D'} {Q R : CenteredBimod CC DD}

/-- A product of two centered bimodule functors commutes with the centered structures at the
pairs `(x ⊠ x', y ⊠ y')` on the objects `m ⊠ m'`. -/
theorem centering_comm_of_isProductVia (E : CenteredBimod.Product M M' PC PD Q)
    (E' : CenteredBimod.Product N N' PC PD R) (F : M ⟶ N) (G : M' ⟶ N')
    (H : Q.toBimodCatB ⟶ R.toBimodCatB)
    {e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F.toHom G.toHom H}
    (he : BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct F.toHom G.toHom H e)
    (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier) (m : M.carrier)
    (m' : M'.carrier) :
    H.toBimoduleFunctor.toFunctor.map
          (Q.centering (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))
            ((E.toExternalProduct.functor.obj m).obj m')).hom ≫
        δᵣ H.toBimoduleFunctor.toFunctor ((E.toExternalProduct.functor.obj m).obj m')
          (DD.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1 =
      δₗ H.toBimoduleFunctor.toFunctor
          (CC.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1
          ((E.toExternalProduct.functor.obj m).obj m') ≫
        (R.centering (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))
          (H.toBimoduleFunctor.toFunctor.obj
            ((E.toExternalProduct.functor.obj m).obj m'))).hom := by
  obtain ⟨hnat, hl, hr⟩ := he
  let T := E.toExternalProduct
  let T' := E'.toExternalProduct
  let h₀ := H.toBimoduleFunctor.toFunctor
  let a := PC.toProduct.functor.obj ((C.functor.obj p).1, (C'.functor.obj p').1)
  have h8 := CenteredBimod.actionHomRight_comp_centering R
    (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) (e m m').hom
  have hF := TensorCat.curry_map_square T'.functor (F.centering_comm p m)
    (G.centering_comm p' m')
  simp only [Category.assoc] at hF
  have hn := hnat (M.centering p m).hom (M'.centering p' m').hom
  simp only [Functor.map_comp, Category.assoc] at hn
  have hr' := hr m m' (D.functor.obj p).1 (D'.functor.obj p').1
  have hl' : (e ((C.functor.obj p).1 ⊙ₗ m) ((C'.functor.obj p').1 ⊙ₗ m')).hom ≫
      (T'.functor.map (δₗ F.toHom.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m)).app _ ≫
        (T'.functor.obj _).map (δₗ G.toHom.toBimoduleFunctor.toFunctor (C'.functor.obj p').1 m') =
      h₀.map (T.leftIso (C.functor.obj p).1 (C'.functor.obj p').1 m m').hom ≫
        δₗ h₀ a ((T.functor.obj m).obj m') ≫ (a ⊴ₗ (e m m').hom) ≫
          (T'.leftIso (C.functor.obj p).1 (C'.functor.obj p').1 _ _).inv := by
    simp only [← Category.assoc]
    rw [Iso.eq_comp_inv]
    simp only [Category.assoc]
    exact (hl _ _ m m').symm
  rw [← cancel_mono ((e m m').hom ⊵ᵣ
      (DD.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1),
    Category.assoc, Category.assoc, ← h8, E.centering_eq, E'.centering_eq]
  simp only [Functor.map_comp, Category.assoc]
  rw [δᵣ_naturality_right_assoc, MonoidalRightAction.action_exchange, reassoc_of% hr',
    reassoc_of% hn, reassoc_of% hF, reassoc_of% hl', Iso.map_inv_hom_id_assoc,
    δₗ_naturality_left_assoc, ← MonoidalLeftAction.action_exchange_assoc]

/-- A bimodule functor that is a product of two centered bimodule functors, between products of
centered bimodule categories, is the bimodule functor of a centered bimodule functor. -/
theorem exists_centeredHom_of_isProductFunctor (E : CenteredBimod.Product M M' PC PD Q)
    (E' : CenteredBimod.Product N N' PC PD R) (F : M ⟶ N) (G : M' ⟶ N')
    (H : Q.toBimodCatB ⟶ R.toBimodCatB)
    (h : BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct F.toHom G.toHom H) :
    ∃ K : Q ⟶ R, K.toHom = H := by
  obtain ⟨e, he⟩ := h
  have := R.toBimodCatB.isLocallyPresentable
  let h₀ := H.toBimoduleFunctor.toFunctor
  have hH : IsCocontinuousLinear k h₀ :=
    ⟨H.toBimoduleFunctor.isRightExactLinear.1, H.toBimoduleFunctor.isRightExactLinear.2.1,
      H.preservesColimits⟩
  refine ⟨⟨H, fun a q => ?_⟩, rfl⟩
  let l (a : XX.carrier × YY.bop.carrier) (q : Q.carrier) :=
    h₀.map (Q.centering a q).hom ≫ δᵣ h₀ q (DD.functor.obj a).1
  let r (a : XX.carrier × YY.bop.carrier) (q : Q.carrier) :=
    δₗ h₀ (CC.functor.obj a).1 q ≫ (R.centering a (h₀.obj q)).hom
  change l a q = r a q
  have hlq : ∀ {a a' : XX.carrier × YY.bop.carrier} {q q' : Q.carrier} (f : a ⟶ a')
      (g : q ⟶ q'), h₀.map ((CC.functor.map f).f ⊙ₗₘ g) ≫ l a' q' =
        l a q ≫ (h₀.map g ⊙ᵣₘ (DD.functor.map f).f) := by
    intro a a' q q' f g
    dsimp only [l]
    rw [← Functor.map_comp_assoc, Q.centering_naturality, Functor.map_comp_assoc, Category.assoc,
      MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def, Functor.map_comp,
      Category.assoc, δᵣ_naturality_right, δᵣ_naturality_left_assoc]
  have hrq : ∀ {a a' : XX.carrier × YY.bop.carrier} {q q' : Q.carrier} (f : a ⟶ a')
      (g : q ⟶ q'), h₀.map ((CC.functor.map f).f ⊙ₗₘ g) ≫ r a' q' =
        r a q ≫ (h₀.map g ⊙ᵣₘ (DD.functor.map f).f) := by
    intro a a' q q' f g
    dsimp only [r]
    rw [Category.assoc, ← R.centering_naturality, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, Functor.map_comp, Category.assoc, Category.assoc,
      δₗ_naturality_right_assoc, δₗ_naturality_left_assoc]
  have pure : ∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier)
      (q : Q.carrier), l (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) q =
        r (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) q := by
    intro p p' q
    let b : XX.carrier × YY.bop.carrier :=
      (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))
    let S := (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj (CC.functor.obj b).1 ⋙ h₀
    let S' := h₀ ⋙
      (MonoidalRightAction.curriedAction DD.carrier R.carrier).obj (DD.functor.obj b).1
    let τ₁ : S ⟶ S' :=
      { app := l b
        naturality := fun q q' g => by
          have := hlq (𝟙 b) g
          simp only [CategoryTheory.Functor.map_id, Center.id_f,
            MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at this
          exact this }
    let τ₂ : S ⟶ S' :=
      { app := r b
        naturality := fun q q' g => by
          have := hrq (𝟙 b) g
          simp only [CategoryTheory.Functor.map_id, Center.id_f,
            MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at this
          exact this }
    have key : τ₁ = τ₂ := E.toExternalProduct.isDeligneKellyProduct.natTrans_ext
      ((Q.toBimodCatB.leftAction_bilinear.1 _).comp k hH)
      (hH.comp k (R.toBimodCatB.rightAction_bilinear.1 _)) fun m m' =>
        centering_comm_of_isProductVia E E' F G H he p p' m m'
    exact congrArg (fun t => t.app q) key
  let L := Functor.curry.obj (CC.functor ⋙ Center.forget CC.carrier)
  let L' := Functor.curry.obj (DD.functor ⋙ Center.forget DD.carrier)
  let A := (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).flip.obj q ⋙ h₀
  let A' := (MonoidalRightAction.curriedAction DD.carrier R.carrier).flip.obj (h₀.obj q)
  have hA : IsCocontinuousLinear k A := (Q.toBimodCatB.leftAction_bilinear.2 q).comp k hH
  have hA' : IsCocontinuousLinear k A' := R.toBimodCatB.rightAction_bilinear.2 (h₀.obj q)
  have right : ∀ (x : X.carrier) (x' : X'.carrier) (v : YY.bop.carrier),
      l (PX.functor.obj (x, x'), v) q = r (PX.functor.obj (x, x'), v) q := by
    intro x x' v
    let u := PX.functor.obj (x, x')
    let K : YY.carrier ⥤ R.carrier := L.obj u ⋙ A
    let K' : YY.carrier ⥤ R.carrier := L'.obj u ⋙ A'
    let γ₁ : K ⟶ K' :=
      { app := fun v => l (u, v) q
        naturality := fun v v' g => by
          have := hlq (Prod.mkHom (𝟙 u) g : ((u, v) : XX.carrier × YY.bop.carrier) ⟶ (u, v'))
            (𝟙 q)
          simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id,
            MonoidalRightAction.id_actionHom] at this
          exact this }
    let γ₂ : K ⟶ K' :=
      { app := fun v => r (u, v) q
        naturality := fun v v' g => by
          have := hrq (Prod.mkHom (𝟙 u) g : ((u, v) : XX.carrier × YY.bop.carrier) ⟶ (u, v'))
            (𝟙 q)
          simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id,
            MonoidalRightAction.id_actionHom] at this
          exact this }
    have key : γ₁ = γ₂ := PY.isDeligneKellyProduct.natTrans_ext
      ((CC.isCocontinuousBilinear.1 u).comp k hA) ((DD.isCocontinuousBilinear.1 u).comp k hA')
      fun y y' => pure (x, y) (x', y') q
    exact congrArg (fun t => t.app v) key
  let v := a.2
  let K : XX.carrier ⥤ R.carrier := L.flip.obj v ⋙ A
  let K' : XX.carrier ⥤ R.carrier := L'.flip.obj v ⋙ A'
  let γ₁ : K ⟶ K' :=
    { app := fun u => l (u, v) q
      naturality := fun u u' g => by
        have := hlq (Prod.mkHom g (𝟙 v) : ((u, v) : XX.carrier × YY.bop.carrier) ⟶ (u', v))
          (𝟙 q)
        simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id,
          MonoidalRightAction.id_actionHom] at this
        exact this }
  let γ₂ : K ⟶ K' :=
    { app := fun u => r (u, v) q
      naturality := fun u u' g => by
        have := hrq (Prod.mkHom g (𝟙 v) : ((u, v) : XX.carrier × YY.bop.carrier) ⟶ (u', v))
          (𝟙 q)
        simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id,
          MonoidalRightAction.id_actionHom] at this
        exact this }
  have key : γ₁ = γ₂ := PX.isDeligneKellyProduct.natTrans_ext
    ((CC.isCocontinuousBilinear.2 v).comp k hA) ((DD.isCocontinuousBilinear.2 v).comp k hA')
    fun x x' => right x x' v
  exact congrArg (fun t => t.app a.1) key

end BraidedDualizability
