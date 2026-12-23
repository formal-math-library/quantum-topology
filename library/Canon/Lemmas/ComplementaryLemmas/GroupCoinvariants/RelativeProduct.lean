import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.Universal
import Canon.Lemmas.PrOperad.ModuleCat

/-!
# The relative tensor product of vector spaces over the comodules of a Hopf algebra

For a Hopf algebra `H` over a field `k` the category of `H`-modules, with the free modules
`H ⊗ (V ⊗ W)`, is the relative tensor product of the category of vector spaces with itself over the
comodules of `H`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorProduct Coalgebra

open ComplementaryLemmas.ModuleFunctors ComplementaryLemmas.ComoduleAction ComplementaryLemmas.FreeModules

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace ComplementaryLemmas.BalancedAction

attribute [local instance] leftAction rightAction

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {F F' : TensorCat.BalancedFunctor k (ComodCat.{u} k H) (ModuleCat.{u} k) (ModuleCat.{u} k) L}

/-- A transformation that commutes with the actions of `H` at the ground field commutes with the
maps given by a vector. -/
theorem coefficient_id_comp (φ : F.functor ⟶ F'.functor)
    (h : ∀ a : H, act F a ≫ (φ.app (ModuleCat.of k k)).app (ModuleCat.of k k) =
      (φ.app (ModuleCat.of k k)).app (ModuleCat.of k k) ≫ act F' a)
    {c : ComodCat.{u} k H} (x : c.carrier) :
    coefficient F x (𝟙 c.carrier) ≫ (φ.app c.carrier).app (ModuleCat.of k k) =
      (φ.app (ModuleCat.of k k)).app (ModuleCat.of k k) ≫ coefficient F' x (𝟙 c.carrier) := by
  rw [coefficient_id, coefficient_id]
  have key : Linear.rightComp k (value F) ((φ.app c.carrier).app (ModuleCat.of k k)) ∘ₗ
      coefficientLinear F (cofree H c.carrier) (cofreeCounit c.carrier) =
    Linear.leftComp k _ ((φ.app (ModuleCat.of k k)).app (ModuleCat.of k k)) ∘ₗ
      coefficientLinear F' (cofree H c.carrier) (cofreeCounit c.carrier) := by
    refine TensorProduct.ext' fun (a : H) (y : c.carrier) => ?_
    change coefficient F (c := cofree H c.carrier) (a ⊗ₜ[k] y : H ⊗[k] c.carrier)
      (cofreeCounit c.carrier) ≫ _ = _ ≫ coefficient F' (c := cofree H c.carrier)
        (a ⊗ₜ[k] y : H ⊗[k] c.carrier) (cofreeCounit c.carrier)
    have n : (F.functor.map (element y)).app (ModuleCat.of k k) ≫
        (φ.app c.carrier).app (ModuleCat.of k k) =
          (φ.app (ModuleCat.of k k)).app (ModuleCat.of k k) ≫
            (F'.functor.map (element y)).app (ModuleCat.of k k) :=
      congrArg (fun θ => θ.app (ModuleCat.of k k)) (φ.naturality (element y))
    rw [coefficient_cofree, coefficient_cofree, Category.assoc, n, reassoc_of% (h a)]
  exact LinearMap.congr_fun key (c.comodule.coact x)

variable (F) in
/-- The inverse of the balancing at a comodule `c`, as a transformation of functors of two vector
spaces. -/
def balancingInv (c : ComodCat.{u} k H) :
    F.functor ⋙ (Functor.whiskeringLeft _ _ _).obj (tensorLeft c.carrier) ⟶
      tensorRight c.carrier ⋙ F.functor where
  app V :=
    { app := fun W => (F.balancing V c W).inv
      naturality := fun _ _ g => map_actionHomRight_balancing_inv F V c g }
  naturality _ _ f := NatTrans.ext (funext fun W => map_app_balancing_inv F f c W)

/-- A transformation that commutes with the actions of `H` at the ground field is balanced. -/
theorem balancing_hom_comp_app (hF : IsCocontinuousBilinear k F.functor)
    (φ : F.functor ⟶ F'.functor)
    (h : ∀ a : H, act F a ≫ (φ.app (ModuleCat.of k k)).app (ModuleCat.of k k) =
      (φ.app (ModuleCat.of k k)).app (ModuleCat.of k k) ≫ act F' a)
    (V : ModuleCat.{u} k) (c : ComodCat.{u} k H) (W : ModuleCat.{u} k) :
    (F.balancing V c W).hom ≫ (φ.app V).app (c ⊙ₗ W) =
      (φ.app (V ⊙ᵣ c)).app W ≫ (F'.balancing V c W).hom := by
  have hT : IsCocontinuousBilinear k
      (F.functor ⋙ (Functor.whiskeringLeft _ _ _).obj (tensorLeft c.carrier)) :=
    ⟨fun V => IsCocontinuousLinear.comp k
      (additive_linear_preservesColimits_curriedTensor_obj k c.carrier) (hF.1 V),
      fun W => hF.2 (c.carrier ⊗ W)⟩
  have key : balancingInv F c ≫ Functor.whiskerLeft (tensorRight c.carrier) φ =
      Functor.whiskerRight φ _ ≫ balancingInv F' c := by
    refine TwoVariables.natTrans_ext hT ?_
    change (F.balancing (ModuleCat.of k k) c (ModuleCat.of k k)).inv ≫
        (φ.app (ModuleCat.of k k ⊙ᵣ c)).app (ModuleCat.of k k) =
      (φ.app (ModuleCat.of k k)).app (c ⊙ₗ ModuleCat.of k k) ≫
        (F'.balancing (ModuleCat.of k k) c (ModuleCat.of k k)).inv
    rw [← cancel_epi ((F.functor.obj (ModuleCat.of k k)).map (ρ_ c.carrier).inv),
      ← cancel_mono ((F'.functor.map (λ_ c.carrier).hom).app (ModuleCat.of k k))]
    refine TwoVariables.hom_ext_of_element (hF.1 (ModuleCat.of k k)) fun x => ?_
    have n₁ : (F.functor.map (λ_ c.carrier).hom).app (ModuleCat.of k k) ≫
        (φ.app c.carrier).app (ModuleCat.of k k) =
          (φ.app (ModuleCat.of k k ⊙ᵣ c)).app (ModuleCat.of k k) ≫
            (F'.functor.map (λ_ c.carrier).hom).app (ModuleCat.of k k) :=
      congrArg (fun θ => θ.app (ModuleCat.of k k)) (φ.naturality (λ_ c.carrier).hom)
    have n₂ : (F.functor.obj (ModuleCat.of k k)).map (element x ≫ (ρ_ c.carrier).inv) ≫
        (φ.app (ModuleCat.of k k)).app (c ⊙ₗ ModuleCat.of k k) =
          (φ.app (ModuleCat.of k k)).app (ModuleCat.of k k) ≫
            (F'.functor.obj (ModuleCat.of k k)).map (element x ≫ (ρ_ c.carrier).inv) :=
      (φ.app (ModuleCat.of k k)).naturality (element x ≫ (ρ_ c.carrier).inv)
    have e := coefficient_id_comp φ h x
    rw [coefficient, coefficient, Category.comp_id] at e
    simp only [Category.assoc] at e
    rw [n₁, ← reassoc_of% n₂, Functor.map_comp, Category.assoc] at e
    simp only [Category.assoc]
    exact e.trans (Category.assoc _ _ _)
  have := congrArg (fun θ => (θ.app V).app W) key
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq]
  exact this.symm

variable (k H) in
/-- For a Hopf algebra `H` over a field `k` the category of `H`-modules is the relative tensor
product of the vector spaces with themselves over the comodules of `H`. -/
theorem isRelativeDeligneKellyProduct_balanced :
    IsRelativeDeligneKellyProduct k (balanced k H) := by
  refine ⟨isLocallyPresentable_moduleCat H, isCocontinuousBilinear_freeTensor k H,
    fun L _ _ _ hL => ?_⟩
  have : HasColimitsOfSize.{u, u} L := by
    obtain ⟨κ, hκ, h⟩ := hL.exists_cardinal
    infer_instance
  let e := balancedUnitIso k H
  have he : ∀ a : H, act (balanced k H) a ≫ e.hom = e.hom ≫ element (M := ModuleCat.of H H) a :=
    fun a => by rw [← balancedUnitIso_act (k := k), Iso.hom_inv_id_assoc]
  exact
    { faithful := ⟨fun {G G'} θ θ' h => by
        have := G.property.2.2
        refine ObjectProperty.hom_ext _ (natTrans_ext_of_app_ring ?_)
        have h₀ : θ.hom.app (value (balanced k H)) = θ'.hom.app (value (balanced k H)) :=
          congrArg (fun t => (t.hom.natTrans.app (ModuleCat.of k k)).app (ModuleCat.of k k)) h
        rw [← cancel_epi (G.obj.map e.hom), θ.hom.naturality, θ'.hom.naturality, h₀]⟩
      full := ⟨fun {G G'} τ => by
        let t : G.obj.obj (value (balanced k H)) ⟶ G'.obj.obj (value (balanced k H)) :=
          (τ.hom.natTrans.app (ModuleCat.of k k)).app (ModuleCat.of k k)
        have ht : ∀ a : H, G.obj.map (act (balanced k H) a) ≫ t =
            t ≫ G'.obj.map (act (balanced k H) a) := fun a => by
          have h := coefficient_naturality τ.hom (c := regular k H) a counitHom
          have h₁ := map_coefficient (balanced k H) G.obj
            (IsCocontinuousLinear.isRightExactLinear k G.property) (c := regular k H) a counitHom
          have h₂ := map_coefficient (balanced k H) G'.obj
            (IsCocontinuousLinear.isRightExactLinear k G'.property) (c := regular k H) a counitHom
          exact (congrArg (· ≫ t) h₁).symm.trans (h.trans (congrArg (t ≫ ·) h₂))
        obtain ⟨α, hα⟩ := exists_natTrans_app_ring G.property G'.property
          (G.obj.map e.inv ≫ t ≫ G'.obj.map e.hom) fun a => by
            have h : element (M := ModuleCat.of H H) a ≫ e.inv = e.inv ≫ act (balanced k H) a := by
              rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
            rw [← G.obj.map_comp_assoc, h, G.obj.map_comp_assoc, reassoc_of% (ht a),
              ← G'.obj.map_comp, he, G'.obj.map_comp, Category.assoc, Category.assoc]
        refine ⟨ObjectProperty.homMk α, ObjectProperty.hom_ext _ (TensorCat.BalancedFunctor.Hom.ext
          (TwoVariables.natTrans_ext
            ((postcompBalanced k L (balanced k H) (isCocontinuousBilinear_freeTensor k H)).obj
              G).property ?_))⟩
        change α.app (value (balanced k H)) = t
        rw [← cancel_mono (G'.obj.map e.hom), ← α.naturality, hα, ← G.obj.map_comp_assoc,
          Iso.hom_inv_id, G.obj.map_id, Category.id_comp]⟩
      essSurj := ⟨fun Γ => by
        obtain ⟨G, g, hG, hg⟩ := exists_functor_of_action (action Γ.obj)
        let P := (postcompBalanced k L (balanced k H) (isCocontinuousBilinear_freeTensor k H)).obj
          ⟨G, hG⟩
        obtain ⟨φ, hφ⟩ := TwoVariables.exists_natIso P.property Γ.property (G.mapIso e ≪≫ g)
        refine ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ (TensorCat.BalancedFunctor.isoMk φ
          (balancing_hom_comp_app P.property φ.hom fun a => ?_))⟩⟩
        have h := map_coefficient (balanced k H) G (IsCocontinuousLinear.isRightExactLinear k hG)
          (c := regular k H) a counitHom
        have h₁ : G.map (act (balanced k H) a) ≫ G.map e.hom ≫ g.hom =
            (G.map e.hom ≫ g.hom) ≫ act Γ.obj a := by
          rw [← G.map_comp_assoc, he, G.map_comp_assoc, hg, Category.assoc]
          rfl
        exact (congrArg₂ (· ≫ ·) h hφ).trans (h₁.trans (congrArg (· ≫ act Γ.obj a) hφ.symm))⟩ }

end ComplementaryLemmas.BalancedAction
