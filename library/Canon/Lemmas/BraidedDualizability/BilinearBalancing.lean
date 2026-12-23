/-
Balancings over the vector spaces of cocontinuous bilinear functors.
-/
import Canon.Lemmas.PrTensor.EilenbergWatts
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Bimodule

/-!
# Bilinear functors are balanced over the vector spaces

* `BraidedDualizability.exists_balancedFunctor_of_bilinear`: for categories on which the vector
  spaces act cocontinuously and linearly, every cocontinuous bilinear functor of two variables
  has a balancing over the vector spaces, the one that is given by the unitors at `k`.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (ModuleCat.{u} k) M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (ModuleCat.{u} k) N]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- Transformations out of a cocontinuous linear functor on vector spaces agree when their
components at the unit do. -/
theorem natTrans_ext_at_tensorUnit {G G' : ModuleCat.{u} k ⥤ L} (hG : IsCocontinuousLinear k G)
    {α β : G ⟶ G'} (h : α.app (𝟙_ (ModuleCat.{u} k)) = β.app (𝟙_ (ModuleCat.{u} k))) : α = β := by
  have := hG.2.2
  exact PrTensorLemmas.natTrans_ext_of_app_unit h

/-- An isomorphism at the unit of cocontinuous linear functors on vector spaces extends. -/
theorem exists_iso_app_tensorUnit {G G' : ModuleCat.{u} k ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G')
    (e : G.obj (𝟙_ (ModuleCat.{u} k)) ≅ G'.obj (𝟙_ (ModuleCat.{u} k))) :
    ∃ θ : G ≅ G', θ.hom.app (𝟙_ (ModuleCat.{u} k)) = e.hom := by
  have := hG.1
  have := hG.2.1
  have := hG.2.2
  have := hG'.1
  have := hG'.2.1
  have := hG'.2.2
  obtain ⟨α, hα⟩ := PrTensorLemmas.exists_natTrans_app_unit G G' e.hom
  obtain ⟨β, hβ⟩ := PrTensorLemmas.exists_natTrans_app_unit G' G e.inv
  refine ⟨⟨α, β, natTrans_ext_at_tensorUnit hG ?_, natTrans_ext_at_tensorUnit hG' ?_⟩, hα⟩
  · exact (congrArg₂ (fun a b => a ≫ b) hα hβ).trans e.hom_inv_id
  · exact (congrArg₂ (fun a b => a ≫ b) hβ hα).trans e.inv_hom_id

/-- Every cocontinuous bilinear functor of two variables between categories with cocontinuous
linear actions of the vector spaces has a balancing over the vector spaces. -/
theorem exists_balancedFunctor_of_bilinear
    (hM : ∀ x : M, IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj x))
    (hN : ∀ y : N, IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj y))
    {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F) :
    ∃ B : TensorCat.BalancedFunctor k (ModuleCat.{u} k) M N L, B.functor = F := by
  let G : M → N → (ModuleCat.{u} k ⥤ L) := fun x y =>
    (MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj x ⋙ F.flip.obj y
  let G' : M → N → (ModuleCat.{u} k ⥤ L) := fun x y =>
    (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj y ⋙ F.obj x
  have hG : ∀ x y, IsCocontinuousLinear k (G x y) := fun x y => (hM x).comp k (hF.2 y)
  have hG' : ∀ x y, IsCocontinuousLinear k (G' x y) := fun x y => (hN y).comp k (hF.1 x)
  have hθ : ∀ x y, ∃ θ : G x y ≅ G' x y, θ.hom.app (𝟙_ (ModuleCat.{u} k)) =
      (F.map (ρᵣ x).hom).app y ≫ (F.obj x).map (λₗ y).inv := fun x y =>
    exists_iso_app_tensorUnit (hG x y) (hG' x y)
      ((F.mapIso (ρᵣ x)).app y ≪≫ (F.obj x).mapIso (λₗ y).symm)
  choose θ hθ using hθ
  let b : ∀ (x : M) (a : ModuleCat.{u} k) (y : N),
      (F.obj (x ⊙ᵣ a)).obj y ≅ (F.obj x).obj (a ⊙ₗ y) := fun x a y => (θ x y).app a
  have hb : ∀ x y, (b x (𝟙_ (ModuleCat.{u} k)) y).hom =
      (F.map (ρᵣ x).hom).app y ≫ (F.obj x).map (λₗ y).inv := hθ
  have natA : ∀ (x : M) (y : N) {a a' : ModuleCat.{u} k} (g : a ⟶ a'),
      (F.map (x ⊴ᵣ g)).app y ≫ (b x a' y).hom =
        (b x a y).hom ≫ (F.obj x).map (g ⊵ₗ y) := fun x y {_ _} g =>
    (θ x y).hom.naturality g
  have natX : ∀ {x x' : M} (f : x ⟶ x') (y : N) (a : ModuleCat.{u} k),
      (F.map (f ⊵ᵣ a)).app y ≫ (b x' a y).hom =
        (b x a y).hom ≫ (F.map f).app (a ⊙ₗ y) := by
    intro x x' f y a
    let τ : G x y ⟶ G x' y := Functor.whiskerRight
      ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.map f) (F.flip.obj y)
    let τ' : G' x y ⟶ G' x' y := Functor.whiskerLeft
      ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj y) (F.map f)
    have h : τ ≫ (θ x' y).hom = (θ x y).hom ≫ τ' := natTrans_ext_at_tensorUnit (hG x y) (by
      change (F.map (f ⊵ᵣ 𝟙_ _)).app y ≫ (b x' _ y).hom =
        (b x _ y).hom ≫ (F.map f).app (𝟙_ (ModuleCat.{u} k) ⊙ₗ y)
      rw [hb, hb, Category.assoc, (F.map f).naturality, ← NatTrans.comp_app_assoc,
        ← NatTrans.comp_app_assoc, ← F.map_comp, ← F.map_comp,
        ← MonoidalRightAction.actionUnitIso_hom_naturality])
    exact congrArg (fun t => t.app a) h
  have natY : ∀ (x : M) {y y' : N} (h : y ⟶ y') (a : ModuleCat.{u} k),
      (F.obj (x ⊙ᵣ a)).map h ≫ (b x a y').hom =
        (b x a y).hom ≫ (F.obj x).map (a ⊴ₗ h) := by
    intro x y y' h a
    let τ : G x y ⟶ G x y' := Functor.whiskerLeft
      ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj x) (F.flip.map h)
    let τ' : G' x y ⟶ G' x y' := Functor.whiskerRight
      ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.map h) (F.obj x)
    have e : τ ≫ (θ x y').hom = (θ x y).hom ≫ τ' := natTrans_ext_at_tensorUnit (hG x y) (by
      change (F.obj (x ⊙ᵣ 𝟙_ _)).map h ≫ (b x _ y').hom =
        (b x _ y).hom ≫ (F.obj x).map (𝟙_ (ModuleCat.{u} k) ⊴ₗ h)
      rw [hb, hb, Category.assoc, ← Functor.map_comp,
        MonoidalLeftAction.actionUnitIso_inv_naturality, Functor.map_comp,
        ← NatTrans.naturality_assoc])
    exact congrArg (fun t => t.app a) e
  have nat3 : ∀ {x x' : M} {a a' : ModuleCat.{u} k} {y y' : N} (f : x ⟶ x') (g : a ⟶ a')
      (h : y ⟶ y'),
      (F.map (f ⊙ᵣₘ g)).app y ≫ (F.obj (x' ⊙ᵣ a')).map h ≫ (b x' a' y').hom =
        (b x a y).hom ≫ (F.map f).app (a ⊙ₗ y) ≫ (F.obj x').map (g ⊙ₗₘ h) := by
    intro x x' a a' y y' f g h
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def, natY, F.map_comp,
      NatTrans.comp_app, Category.assoc, reassoc_of% (natA x' y g), ← Functor.map_comp,
      reassoc_of% (natX f y a)]
  refine ⟨{ functor := F
            isRightExactBilinear := hF.isRightExactBilinear
            balancing := b
            balancing_naturality := fun f g h => nat3 f g h
            pentagon := ?_
            triangle := ?_ }, rfl⟩
  · intro m c c' n
    let R : ModuleCat.{u} k ⥤ ModuleCat.{u} k :=
      (curriedTensor (ModuleCat.{u} k)).flip.obj c'
    have hR : IsCocontinuousLinear k R :=
      (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.2 c'
    have natL : ∀ {a a' : ModuleCat.{u} k} (g : a ⟶ a'),
        (F.map (m ⊴ᵣ (g ▷ c'))).app n ≫ ((F.map (αᵣ m a' c').hom).app n ≫
            (b (m ⊙ᵣ a') c' n).hom ≫ (b m a' (c' ⊙ₗ n)).hom) =
          ((F.map (αᵣ m a c').hom).app n ≫ (b (m ⊙ᵣ a) c' n).hom ≫
            (b m a (c' ⊙ₗ n)).hom) ≫ (F.obj m).map (g ⊵ₗ (c' ⊙ₗ n)) := fun {a a'} g => by
      rw [← NatTrans.comp_app_assoc, ← F.map_comp,
        MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, F.map_comp, NatTrans.comp_app, Category.assoc,
        reassoc_of% (natX (m ⊴ᵣ g) n c'), natA m (c' ⊙ₗ n) g]
      simp only [Category.assoc]
    have natR : ∀ {a a' : ModuleCat.{u} k} (g : a ⟶ a'),
        (F.map (m ⊴ᵣ (g ▷ c'))).app n ≫
            ((b m (a' ⊗ c') n).hom ≫ (F.obj m).map (αₗ a' c' n).hom) =
          ((b m (a ⊗ c') n).hom ≫ (F.obj m).map (αₗ a c' n).hom) ≫
            (F.obj m).map (g ⊵ₗ (c' ⊙ₗ n)) := fun {a a'} g => by
      rw [reassoc_of% (natA m n (g ▷ c')), Category.assoc, ← Functor.map_comp,
        ← Functor.map_comp, MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    let lhs : R ⋙ G m n ⟶
        (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj (c' ⊙ₗ n) ⋙ F.obj m :=
      { app := fun a => (F.map (αᵣ m a c').hom).app n ≫ (b (m ⊙ᵣ a) c' n).hom ≫
          (b m a (c' ⊙ₗ n)).hom
        naturality := fun _ _ g => natL g }
    let rhs : R ⋙ G m n ⟶
        (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj (c' ⊙ₗ n) ⋙ F.obj m :=
      { app := fun a => (b m (a ⊗ c') n).hom ≫ (F.obj m).map (αₗ a c' n).hom
        naturality := fun _ _ g => natR g }
    have e : lhs = rhs := natTrans_ext_at_tensorUnit (hR.comp k (hG m n)) (by
      change (F.map (αᵣ m (𝟙_ _) c').hom).app n ≫ (b (m ⊙ᵣ 𝟙_ _) c' n).hom ≫
          (b m (𝟙_ _) (c' ⊙ₗ n)).hom =
        (b m (𝟙_ _ ⊗ c') n).hom ≫ (F.obj m).map (αₗ (𝟙_ _) c' n).hom
      have hl : (αₗ (𝟙_ (ModuleCat.{u} k)) c' n).hom =
          (λ_ c').hom ⊵ₗ n ≫ (λₗ (c' ⊙ₗ n)).inv := by
        rw [MonoidalLeftAction.leftUnitor_actionHom, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      rw [hb, hl, Functor.map_comp, ← reassoc_of% (natA m n (λ_ c').hom),
        MonoidalRightAction.actionHom_leftUnitor, F.map_comp, NatTrans.comp_app, Category.assoc,
        reassoc_of% (natX (ρᵣ m).hom n c')])
    exact congrArg (fun t => t.app c) e
  · intro m n
    change (b m (𝟙_ _) n).hom ≫ (F.obj m).map (λₗ n).hom = _
    rw [hb, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

end BraidedDualizability
