import Canon.AlgebraicTopology.FactorizationHomology.QuantumReduction
import Canon.CategoryTheory.Presentable.DGCategory.TensorProduct
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.RepresentationTheory.QuantumGroup.QuasiRMatrix
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Mod

noncomputable section

open TensorProduct Coalgebra
namespace HopfAlgebra

variable {k H H' A : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring H'] [Algebra k H']
  [Ring A] [Algebra k A]

variable (k H H') in
structure MomentMapSetup where
  comoduleAlgebra : Bialgebra.ComoduleAlgebra k H H'
  moduleAlgebra : Bialgebra.ModuleAlgebra k H H'

def MomentMapSetup.coaction (S : MomentMapSetup k H H') : LeftComodule k H H' :=
  ⟨S.comoduleAlgebra.coact.toLinearMap, S.comoduleAlgebra.coassoc,
    S.comoduleAlgebra.counit_coact⟩

def MomentMapSetup.action (S : MomentMapSetup k H H') : H →ₗ[k] H' →ₗ[k] H' :=
  S.moduleAlgebra.act.toLinearMap

variable {S : MomentMapSetup k H H'} {ρ : H →ₗ[k] A →ₗ[k] A}
def QuantumMomentMap.reductionIdeal (μ : QuantumMomentMap S.coaction S.action ρ)
    (ξ : H' →ₐ[k] k) : Submodule A A :=
  Submodule.span A (μ.toAlgHom '' (RingHom.ker ξ : Set H'))

def QuantumMomentMap.hamiltonianReduction (M : Bialgebra.ModuleAlgebra k H A)
    (μ : QuantumMomentMap S.coaction S.action M.act.toLinearMap) (ξ : H' →ₐ[k] k)
    (_hξ : ∀ h x, ξ (S.action h x) = counit (R := k) h * ξ x) :
    Submodule k (A ⧸ μ.reductionIdeal ξ) :=
  Submodule.map ((μ.reductionIdeal ξ).mkQ.restrictScalars k) (⨅ h : H,
    ((μ.reductionIdeal ξ).restrictScalars k).comap (M.act h - counit (R := k) h • LinearMap.id))

end HopfAlgebra
namespace CategoryTheory.BraidedCategory.CoendAlgebra

open MonoidalCategory Limits _root_.CategoryTheory.MonObj
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] (F : CoendAlgebra C)

abbrev HarishChandra : Type _ := Mod C F.X

/-- The map `τ : V ⊗ F ⟶ F ⊗ V` is the field goal transform at `V`: on every component `X* ⊗ X` of
the coend `F` it moves `V` past `X*` by the braiding and past `X` by the inverse braiding, as
`BraidedCategory.fieldGoal` does. The source prints the mirror image of these crossings, the inverse
braiding first. The ones used here fit the product that `CoendAlgebra` puts on `F`; with the others
the product would not pass `V`.
See more: gjs-finiteness-skein-modules, §1.5, p. 10. -/
def IsTauTransform (V : C) (τ : V ⊗ F.X ⟶ F.X ⊗ V) : Prop :=
  ∀ (X : C) [HasRightDual X], V ◁ F.ι X ≫ τ = (α_ V Xᘁ X).inv ≫ (β_ V Xᘁ).hom ▷ X ≫
    (α_ Xᘁ V X).hom ≫ Xᘁ ◁ (β_ X V).inv ≫ (α_ Xᘁ X V).inv ≫ F.ι X ▷ V

/-- The field goal transform of the coend algebra `F`, which makes `F` an algebra of the Drinfeld
centre: a half-braiding of `F` whose inverse at each `V` is the field goal transform at `V`, and
which the unit and the product of `F` pass. If the category is closed, there is exactly one.
See more: gjs-finiteness-skein-modules, §1.5, p. 10. -/
structure TauTransform where
  /-- The half-braiding `F ⊗ V ≅ V ⊗ F`, natural and monoidal in `V`; its inverse is `τ_V`. -/
  halfBraiding : HalfBraiding F.X
  /-- On the components of the coend, `τ_V` is the field goal. -/
  isTau (V : C) : F.IsTauTransform V (halfBraiding.β V).inv
  /-- The unit of `F` passes every object. -/
  one_central (V : C) : η[F.X] ▷ V ≫ (halfBraiding.β V).hom =
    (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ η[F.X]
  /-- The product of `F` passes an object as its two factors do one after the other. -/
  mul_central (V : C) : μ[F.X] ▷ V ≫ (halfBraiding.β V).hom =
    (α_ F.X F.X V).hom ≫ F.X ◁ (halfBraiding.β V).hom ≫ (α_ F.X V F.X).inv ≫
      (halfBraiding.β V).hom ▷ F.X ≫ (α_ V F.X F.X).hom ≫ V ◁ μ[F.X]

def counit : F.X ⟶ 𝟙_ C :=
  (F.universal (𝟙_ C) (fun V _ => ε_ V Vᘁ) fun _ _ _ _ f =>
    rightAdjointMate_comp_evaluation f).exists.choose

variable [HasCoequalizers C]
def coinvL : Mod C F.X ⥤ C where
  obj M := coequalizer (F.counit ▷ M.X ≫ (λ_ M.X).hom) γ[F.X, M.X]
  map {M N} f := coequalizer.desc (f.hom ≫ coequalizer.π _ _) (by
    have hc := coequalizer.condition (F.counit ▷ N.X ≫ (λ_ N.X).hom) γ[F.X, N.X]
    simp only [Category.assoc] at hc ⊢
    rw [IsModHom.smul_hom_assoc, selfLeftAction_actionHomRight, ← hc, whisker_exchange_assoc,
      leftUnitor_naturality_assoc])

def coinvR (τ : F.TauTransform) : Mod C F.X ⥤ C where
  obj M := coequalizer ((τ.halfBraiding.β M.X).inv ≫ γ[F.X, M.X]) (M.X ◁ F.counit ≫ (ρ_ M.X).hom)
  map {M N} f := coequalizer.desc (f.hom ≫ coequalizer.π _ _) (by
    have hn : (τ.halfBraiding.β M.X).inv ≫ F.X ◁ f.hom = f.hom ▷ F.X ≫
        (τ.halfBraiding.β N.X).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact τ.halfBraiding.naturality _
    have hc := coequalizer.condition ((τ.halfBraiding.β N.X).inv ≫ γ[F.X, N.X])
      (N.X ◁ F.counit ≫ (ρ_ N.X).hom)
    simp only [Category.assoc] at hc ⊢
    rw [IsModHom.smul_hom_assoc, selfLeftAction_actionHomRight, reassoc_of% hn, hc,
      ← whisker_exchange_assoc, rightUnitor_naturality_assoc])

def trivL [IsMonHom F.counit] : C ⥤ Mod C F.X where
  obj V := (Mod.comap F.counit).obj (⟨V⟩ : Mod C (𝟙_ C))
  map f := (Mod.comap F.counit).map (Mod.Hom.mk'' f)

def trivR (τ : F.TauTransform) [IsMonHom F.counit] : C ⥤ Mod C F.X where
  obj V :=
    { X := V
      mod :=
        { smul := (τ.halfBraiding.β V).hom ≫ V ◁ F.counit ≫ (ρ_ V).hom
          one_smul := by
            simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
            rw [reassoc_of% τ.one_central V, ← whiskerLeft_comp_assoc, IsMonHom.one_hom]
            simp only [selfLeftAction_actionObj, one_def, whiskerLeft_id, Category.id_comp,
              Iso.inv_hom_id, Category.comp_id]
          mul_smul := by
            simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
              selfLeftAction_actionAssocIso]
            have hu : (τ.halfBraiding.β (𝟙_ C)).hom = (ρ_ F.X).hom ≫ (λ_ F.X).inv := by
              have h := τ.halfBraiding.naturality (λ_ (𝟙_ C)).hom
              rw [HalfBraiding.monoidal] at h
              simp only [whiskerRight_id, id_whiskerLeft, Category.assoc] at h
              have e1 : (α_ F.X (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ (F.X ⊗ 𝟙_ C)).hom =
                  F.X ◁ (λ_ (𝟙_ C)).hom := by
                monoidal
              have e2 : (ρ_ (𝟙_ C ⊗ F.X)).inv ≫ (α_ (𝟙_ C) F.X (𝟙_ C)).hom ≫
                  (λ_ (F.X ⊗ 𝟙_ C)).hom = (λ_ F.X).hom ≫ (ρ_ F.X).inv := by
                monoidal
              have e3 : (λ_ (𝟙_ C ⊗ F.X)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) F.X).inv ≫
                  (λ_ (𝟙_ C)).hom ▷ F.X = 𝟙 _ := by
                monoidal
              rw [reassoc_of% e1, reassoc_of% e2, e3, Category.comp_id, cancel_epi] at h
              have h3 : (λ_ F.X).hom ≫ (ρ_ F.X).inv ≫ (τ.halfBraiding.β (𝟙_ C)).hom = 𝟙 _ :=
                ((cancel_epi (τ.halfBraiding.β (𝟙_ C)).hom).1
                  (by rw [Category.comp_id]; exact h)).symm
              rw [Iso.eq_comp_inv, ← cancel_epi ((λ_ F.X).hom ≫ (ρ_ F.X).inv), Category.assoc,
                Category.assoc, reassoc_of% h3]
              simp only [Iso.inv_hom_id, Category.comp_id]
            have hk : (τ.halfBraiding.β F.X).hom ≫ F.counit ▷ F.X ≫ (λ_ F.X).hom ≫ F.counit =
                μ[F.X] ≫ F.counit := by
              rw [← τ.halfBraiding.naturality_assoc, hu, IsMonHom.mul_hom]
              simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_def']
              change _ = _ ≫ _ ≫ (λ_ (𝟙_ C)).hom
              rw [unitors_equal, rightUnitor_naturality]
            have hn := τ.halfBraiding.naturality (V ◁ F.counit ≫ (ρ_ V).hom)
            rw [HalfBraiding.monoidal] at hn
            have hc : (α_ V F.X F.X).inv ≫ (V ◁ F.counit ≫ (ρ_ V).hom) ▷ F.X ≫
                V ◁ F.counit ≫ (ρ_ V).hom =
                V ◁ (F.counit ▷ F.X ≫ (λ_ F.X).hom ≫ F.counit) ≫ (ρ_ V).hom := by
              monoidal
            have ht : V ◁ (τ.halfBraiding.β F.X).hom ≫ (α_ V F.X F.X).inv ≫
                (V ◁ F.counit ≫ (ρ_ V).hom) ▷ F.X ≫ V ◁ F.counit ≫ (ρ_ V).hom =
                V ◁ μ[F.X] ≫ V ◁ F.counit ≫ (ρ_ V).hom := by
              rw [hc, ← whiskerLeft_comp_assoc, hk, whiskerLeft_comp_assoc]
            rw [reassoc_of% (τ.mul_central V), whiskerLeft_comp_assoc, reassoc_of% hn]
            rw [ht] } }
  map {V W} f := Mod.Hom.mk' f (by
    change ((τ.halfBraiding.β V).hom ≫ V ◁ F.counit ≫ (ρ_ V).hom) ≫ f =
      F.X ◁ f ≫ (τ.halfBraiding.β W).hom ≫ W ◁ F.counit ≫ (ρ_ W).hom
    simp only [Category.assoc]
    rw [τ.halfBraiding.naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality])

variable {A : C} [MonObj A]
def rightAct (τ : F.TauTransform) (φ : F.X ⟶ A) (V : Mod C A) : V.X ⊗ F.X ⟶ V.X :=
  (τ.halfBraiding.β V.X).inv ≫ φ ▷ V.X ≫ γ[A, V.X]

def stronglyEquivariant (τ : F.TauTransform) (φ : F.X ⟶ A) [IsMonHom φ]
    (_hφ : A ◁ φ ≫ μ[A] = (τ.halfBraiding.β A).inv ≫ φ ▷ A ≫ μ[A]) : ObjectProperty (Mod C A) :=
  fun V => F.rightAct τ φ V = V.X ◁ F.counit ≫ (ρ_ V.X).hom

structure StrongEquivarianceMonad (τ : F.TauTransform) (φ : F.X ⟶ A) [IsMonHom φ]
    (_hφ : A ◁ φ ≫ μ[A] = (τ.halfBraiding.β A).inv ≫ φ ▷ A ≫ μ[A]) where
  toMonad : Monad (Mod C A)
  condition (V : Mod C A) : F.rightAct τ φ V ≫ (toMonad.η.app V).hom =
    (V.X ◁ F.counit ≫ (ρ_ V.X).hom) ≫ (toMonad.η.app V).hom
  isColimit (V : Mod C A) : IsColimit (Cofork.ofπ (toMonad.η.app V).hom (condition V))

variable [MonoidalCategory (Mod C F.X)]
structure RelativeTensor (τ : F.TauTransform) where
  π (M N : Mod C F.X) : M.X ⊗ N.X ⟶ (M ⊗ N).X
  condition (M N : Mod C F.X) : ((α_ M.X F.X N.X).inv ≫
    ((τ.halfBraiding.β M.X).inv ≫ γ[F.X, M.X]) ▷ N.X) ≫ π M N = (M.X ◁ γ[F.X, N.X]) ≫ π M N
  isColimit (M N : Mod C F.X) : IsColimit (Cofork.ofπ (π M N) (condition M N))
  π_smul (M N : Mod C F.X) :
    (α_ F.X M.X N.X).inv ≫ γ[F.X, M.X] ▷ N.X ≫ π M N = F.X ◁ π M N ≫ γ[F.X, (M ⊗ N).X]
  π_tensorHom {M M' N N' : Mod C F.X} (f : M ⟶ M') (g : N ⟶ N') :
    π M N ≫ (f ⊗ₘ g).hom = (f.hom ⊗ₘ g.hom) ≫ π M' N'
  unitIso : 𝟙_ (Mod C F.X) ≅ Mod.regular F.X
  π_leftUnitor (N : Mod C F.X) :
    π (𝟙_ _) N ≫ (λ_ N).hom.hom = unitIso.hom.hom ▷ N.X ≫ γ[F.X, N.X]
  π_rightUnitor (M : Mod C F.X) : π M (𝟙_ _) ≫ (ρ_ M).hom.hom =
    M.X ◁ unitIso.hom.hom ≫ (τ.halfBraiding.β M.X).inv ≫ γ[F.X, M.X]
  π_associator (M N P : Mod C F.X) : π M N ▷ P.X ≫ π (M ⊗ N) P ≫ (α_ M N P).hom.hom =
    (α_ M.X N.X P.X).hom ≫ M.X ◁ π N P ≫ π M (N ⊗ P)

open scoped MonoidalLeftAction MonoidalRightAction in
structure CoinvariantAction [MonoidalLeftAction (Mod C F.X) C]
    [MonoidalRightAction (Mod C F.X) C] (τ : F.TauTransform) (T : F.RelativeTensor τ) where
  left (M : Mod C F.X) (V : C) : M ⊙ₗ V ≅ (F.coinvR τ).obj (M ⊗ (Mod.free F.X).obj V)
  left_naturality_left {M M' : Mod C F.X} (f : M ⟶ M') (V : C) :
    f ⊵ₗ V ≫ (left M' V).hom = (left M V).hom ≫ (F.coinvR τ).map (f ▷ (Mod.free F.X).obj V)
  left_naturality_right (M : Mod C F.X) {V V' : C} (g : V ⟶ V') :
    M ⊴ₗ g ≫ (left M V').hom = (left M V).hom ≫ (F.coinvR τ).map (M ◁ (Mod.free F.X).map g)
  right (V : C) (M : Mod C F.X) : V ⊙ᵣ M ≅ F.coinvL.obj ((Mod.free F.X).obj V ⊗ M)
  right_naturality_left {V V' : C} (g : V ⟶ V') (M : Mod C F.X) :
    g ⊵ᵣ M ≫ (right V' M).hom = (right V M).hom ≫ F.coinvL.map ((Mod.free F.X).map g ▷ M)
  right_naturality_right (V : C) {M M' : Mod C F.X} (f : M ⟶ M') :
    V ⊴ᵣ f ≫ (right V M').hom = (right V M).hom ≫ F.coinvL.map ((Mod.free F.X).obj V ◁ f)
  coinvRLinear : (F.coinvR τ).LeftLinear (Mod C F.X)
  left_hom_eq (M : Mod C F.X) (V : C) : (left M V).hom =
    M ⊴ₗ ((λₗ V).inv ≫ (left (𝟙_ _) V).hom ≫ (F.coinvR τ).map (λ_ ((Mod.free F.X).obj V)).hom) ≫
      Functor.LaxLeftLinear.μₗ (self := coinvRLinear.toLaxLeftLinear) (F.coinvR τ) M
        ((Mod.free F.X).obj V)
  coinvLLinear : F.coinvL.RightLinear (Mod C F.X)
  right_hom_eq (V : C) (M : Mod C F.X) : (right V M).hom =
    ((ρᵣ V).inv ≫ (right V (𝟙_ _)).hom ≫ F.coinvL.map (ρ_ ((Mod.free F.X).obj V)).hom) ⊵ᵣ M ≫
      Functor.LaxRightLinear.μᵣ (self := coinvLLinear.toLaxRightLinear) F.coinvL
        ((Mod.free F.X).obj V) M

end CategoryTheory.BraidedCategory.CoendAlgebra
