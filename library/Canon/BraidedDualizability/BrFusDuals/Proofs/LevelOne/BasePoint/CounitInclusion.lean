/-
The factors of a horizontal composite as modules over the factors of composed central algebras.
-/
import Canon.BraidedDualizability.Base.Proofs.HCompositeLaws
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.PrTensor.HComposite

/-!
# Pairing with an object is linear along the inclusion of a factor

For a composite `E` of central algebras `C` and `D` the functor `c ↦ c ⊠ 𝟙` is monoidal. In a
horizontal composite of centered bimodule categories `M` and `N` the functor `m ↦ m ⊠ n` commutes
with the two actions on `M` through this functor, compatibly.

* `BraidedDualizability.fstInclusion`: the functor `c ↦ c ⊠ 𝟙`.
* `BraidedDualizability.hcompositeLeftLinearOver`, `hcompositeRightLinearOver`: the linearity.
* `BraidedDualizability.isBilinearOver_hcomposite`: the compatibility.
-/

noncomputable section

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

universe u

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k}

/-- The inclusion `c ↦ c ⊠ 𝟙` of the first factor into a composite of central algebras. -/
abbrev fstInclusion {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃} {E : CentralAlg A₁ A₃}
    (c : CentralAlg.Composite C D E) : C.carrier ⥤ E.carrier :=
  Canon.inclLeft C.carrier D.carrier ⋙ Functor.uncurry.obj c.balanced.functor

/-- The inclusion of the first factor is cocontinuous and linear. -/
theorem isCocontinuousLinear_fstInclusion {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : CentralAlg.Composite C D E) :
    IsCocontinuousLinear k (fstInclusion c) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k
    (NatIso.ofComponents (F := c.balanced.functor.flip.obj (𝟙_ D.carrier))
      (G := fstInclusion c) (fun _ => Iso.refl _) fun {x y} f => by
      change (c.balanced.functor.map f).app (𝟙_ D.carrier) ≫ 𝟙 _ =
        𝟙 _ ≫ ((c.balanced.functor.map f).app (𝟙_ D.carrier) ≫
          (c.balanced.functor.obj y).map (𝟙 (𝟙_ D.carrier)))
      simp)
    (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 (𝟙_ D.carrier))

variable {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃} {CC DD : CentralAlg A₁ A₃}
  {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂} {cC : CentralAlg.Composite C₁ C₂ CC}
  {cD : CentralAlg.Composite D₁ D₂ DD} {Q : CenteredBimod CC DD}
  (h : CenteredBimod.HComposite M N cC cD Q) (n : N.carrier)

/-- The isomorphism `(c ⊙ₗ m) ⊠ n ≅ (c ⊠ 𝟙) ⊙ₗ (m ⊠ n)`. -/
def hcompositeFstIso (c : C₁.carrier) (m : M.carrier) :
    (h.functor.functor.obj (c ⊙ₗ m)).obj n ≅
      (fstInclusion cC).obj c ⊙ₗ (h.functor.functor.obj m).obj n :=
  (h.functor.functor.obj (c ⊙ₗ m)).mapIso (λₗ[C₂.carrier] n).symm ≪≫ h.leftIso c (𝟙_ C₂.carrier) m n

/-- The isomorphism `(m ⊙ᵣ d) ⊠ n ≅ (m ⊠ n) ⊙ᵣ (d ⊠ 𝟙)`. -/
def hcompositeFstRightIso (m : M.carrier) (d : D₁.carrier) :
    (h.functor.functor.obj (m ⊙ᵣ d)).obj n ≅
      (h.functor.functor.obj m).obj n ⊙ᵣ (fstInclusion cD).obj d :=
  (h.functor.functor.obj (m ⊙ᵣ d)).mapIso (ρᵣ[D₂.carrier] n).symm ≪≫
    h.rightIso m n d (𝟙_ D₂.carrier)

/-- Pairing with `n` commutes with the left actions along the inclusion of `C₁`. -/
def hcompositeLeftLinearOver :
    LeftLinearOver (fstInclusion cC) (h.functor.functor.flip.obj n) :=
  { iso := fun c m => hcompositeFstIso h n c m
    naturality_left := fun {c c'} f m => by
      have h' := h.leftIso_naturality f (𝟙 (𝟙_ C₂.carrier)) (𝟙 m) (𝟙 n)
      simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, NatTrans.id_app] at h'
      change (h.functor.functor.map (f ⊵ₗ m)).app n ≫
          (h.functor.functor.obj (c' ⊙ₗ m)).map (λₗ[C₂.carrier] n).inv ≫
            (h.leftIso c' (𝟙_ C₂.carrier) m n).hom =
        ((h.functor.functor.obj (c ⊙ₗ m)).map (λₗ[C₂.carrier] n).inv ≫
            (h.leftIso c (𝟙_ C₂.carrier) m n).hom) ≫
          ((cC.balanced.functor.map f).app (𝟙_ C₂.carrier) ≫
            (cC.balanced.functor.obj c').map (𝟙 (𝟙_ C₂.carrier))) ⊵ₗ _
      rw [← NatTrans.naturality_assoc, h', Category.assoc]
      simp
    naturality_right := fun c {m m'} g => by
      have h' := h.leftIso_naturality (𝟙 c) (𝟙 (𝟙_ C₂.carrier)) g (𝟙 n)
      simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHom_id,
        MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id, Category.id_comp,
        NatTrans.id_app, Category.comp_id] at h'
      change (h.functor.functor.map (c ⊴ₗ g)).app n ≫
          (h.functor.functor.obj (c ⊙ₗ m')).map (λₗ[C₂.carrier] n).inv ≫
            (h.leftIso c (𝟙_ C₂.carrier) m' n).hom =
        ((h.functor.functor.obj (c ⊙ₗ m)).map (λₗ[C₂.carrier] n).inv ≫
            (h.leftIso c (𝟙_ C₂.carrier) m n).hom) ≫
          _ ⊴ₗ (h.functor.functor.map g).app n
      rw [← NatTrans.naturality_assoc, h', Category.assoc]
    associativity := fun c c' m => by
      let T := h.functor.functor
      let P := Functor.uncurry.obj cC.balanced.functor
      have hassoc := h.leftIso_associativity c c' (𝟙_ C₂.carrier) (𝟙_ C₂.carrier) m n
      change ((T.obj ((c ⊗ c') ⊙ₗ m)).map (λₗ[C₂.carrier] n).inv ≫
            (h.leftIso (c ⊗ c') (𝟙_ C₂.carrier) m n).hom) ≫
          δ (fstInclusion cC) c c' ⊵ₗ (T.obj m).obj n ≫
            (αₗ (P.obj (c, 𝟙_ C₂.carrier)) (P.obj (c', 𝟙_ C₂.carrier)) _).hom =
        (T.map (αₗ c c' m).hom).app n ≫
          ((T.obj (c ⊙ₗ c' ⊙ₗ m)).map (λₗ[C₂.carrier] n).inv ≫
            (h.leftIso c (𝟙_ C₂.carrier) (c' ⊙ₗ m) n).hom) ≫
            P.obj (c, 𝟙_ C₂.carrier) ⊴ₗ ((T.obj (c' ⊙ₗ m)).map (λₗ[C₂.carrier] n).inv ≫
              (h.leftIso c' (𝟙_ C₂.carrier) m n).hom)
      have hn := h.leftIso_naturality (𝟙 (c ⊗ c')) (λ_ (𝟙_ C₂.carrier)).inv (𝟙 m) (𝟙 n)
      simp at hn
      have hr := h.leftIso_naturality (𝟙 c) (𝟙 (𝟙_ C₂.carrier)) (𝟙 (c' ⊙ₗ m)) (λₗ[C₂.carrier] n).inv
      simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHomLeft_action,
        id_whiskerRight, MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalLeftAction.id_actionHom,
        MonoidalLeftAction.unit_actionHomRight, Iso.hom_inv_id_assoc, Category.comp_id] at hr
      rw [MonoidalLeftAction.actionHomRight_comp]
      simp only [Category.assoc]
      erw [← reassoc_of% hr]
      have hδ : δ (fstInclusion cC) c c' =
          P.map (𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ C₂.carrier)).inv) ≫
            δ P (c, 𝟙_ C₂.carrier) (c', 𝟙_ C₂.carrier) := by
        rw [comp_δ, Componentwise.inclLeft_δ]
        rfl
      erw [hδ, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
      have e : (λₗ[C₂.carrier] n).inv ≫ (λₗ[C₂.carrier] (𝟙_ C₂.carrier ⊙ₗ n)).inv =
          (λₗ[C₂.carrier] n).inv ≫ (λ_ (𝟙_ C₂.carrier)).inv ⊵ₗ n ≫
            (αₗ (𝟙_ C₂.carrier) (𝟙_ C₂.carrier) n).hom := by
        rw [← cancel_mono (λₗ[C₂.carrier] (𝟙_ C₂.carrier ⊙ₗ n)).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← MonoidalLeftAction.leftUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
          Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
      have e' := congrArg (T.obj (c ⊙ₗ c' ⊙ₗ m)).map e
      simp only [Functor.map_comp] at e'
      rw [reassoc_of% e', ← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc]
      have hn' : (T.obj ((c ⊗ c') ⊙ₗ m)).map ((λ_ (𝟙_ C₂.carrier)).inv ⊵ₗ n) ≫
          (h.leftIso (c ⊗ c') (𝟙_ C₂.carrier ⊗ 𝟙_ C₂.carrier) m n).hom =
        (h.leftIso (c ⊗ c') (𝟙_ C₂.carrier) m n).hom ≫
          P.map (𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ C₂.carrier)).inv) ⊵ₗ (T.obj m).obj n := by
        refine hn.trans (congrArg (fun t => _ ≫ t ⊵ₗ _) ?_)
        simp [P]
      erw [← reassoc_of% hn']
      erw [← hassoc]
      rfl
    unitality := fun m => by
      let T := h.functor.functor
      have hu := h.leftIso_unitality m n
      have hη : η (fstInclusion cC) = η (Functor.uncurry.obj cC.balanced.functor) := by
        rw [comp_η, show η (Canon.inclLeft C₁.carrier C₂.carrier) = 𝟙 _ from
          Prod.ext (by simp) (by simp; rfl)]
        erw [CategoryTheory.Functor.map_id, Category.id_comp]
      change ((T.obj _).map (λₗ[C₂.carrier] n).inv ≫
          (h.leftIso (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) m n).hom) ≫
          η (fstInclusion cC) ⊵ₗ _ ≫ (λₗ ((T.obj m).obj n)).hom = (T.map (λₗ m).hom).app n
      erw [hη, Category.assoc, hu]
      rw [NatTrans.naturality_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id] }

/-- Pairing with `n` commutes with the right actions along the inclusion of `D₁`. -/
def hcompositeRightLinearOver :
    RightLinearOver (fstInclusion cD) (h.functor.functor.flip.obj n) :=
  { iso := fun m d => hcompositeFstRightIso h n m d
    naturality_left := fun {m m'} g d => by
      have h' := h.rightIso_naturality g (𝟙 n) (𝟙 d) (𝟙 (𝟙_ D₂.carrier))
      simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.unit_actionHomRight,
        Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id,
        NatTrans.id_app] at h'
      change (h.functor.functor.map (g ⊵ᵣ d)).app n ≫
          (h.functor.functor.obj (m' ⊙ᵣ d)).map (ρᵣ[D₂.carrier] n).inv ≫
            (h.rightIso m' n d (𝟙_ D₂.carrier)).hom =
        ((h.functor.functor.obj (m ⊙ᵣ d)).map (ρᵣ[D₂.carrier] n).inv ≫
            (h.rightIso m n d (𝟙_ D₂.carrier)).hom) ≫
          (h.functor.functor.map g).app n ⊵ᵣ _
      rw [← NatTrans.naturality_assoc, h', Category.assoc]
    naturality_right := fun m {d d'} f => by
      have h' := h.rightIso_naturality (𝟙 m) (𝟙 n) f (𝟙 (𝟙_ D₂.carrier))
      simp only [MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHom_id,
        MonoidalRightAction.unit_actionHomRight, Category.id_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at h'
      change (h.functor.functor.map (m ⊴ᵣ f)).app n ≫
          (h.functor.functor.obj (m ⊙ᵣ d')).map (ρᵣ[D₂.carrier] n).inv ≫
            (h.rightIso m n d' (𝟙_ D₂.carrier)).hom =
        ((h.functor.functor.obj (m ⊙ᵣ d)).map (ρᵣ[D₂.carrier] n).inv ≫
            (h.rightIso m n d (𝟙_ D₂.carrier)).hom) ≫
          _ ⊴ᵣ ((cD.balanced.functor.map f).app (𝟙_ D₂.carrier) ≫
            (cD.balanced.functor.obj d').map (𝟙 (𝟙_ D₂.carrier)))
      rw [← NatTrans.naturality_assoc, h', Category.assoc]
      simp
    associativity := fun m d d' => by
      let T := h.functor.functor
      let P := Functor.uncurry.obj cD.balanced.functor
      have hassoc := h.rightIso_associativity m n d d' (𝟙_ D₂.carrier) (𝟙_ D₂.carrier)
      change ((T.obj (m ⊙ᵣ (d ⊗ d'))).map (ρᵣ[D₂.carrier] n).inv ≫
            (h.rightIso m n (d ⊗ d') (𝟙_ D₂.carrier)).hom) ≫
          (T.obj m).obj n ⊴ᵣ δ (fstInclusion cD) d d' ≫
            (αᵣ _ (P.obj (d, 𝟙_ D₂.carrier)) (P.obj (d', 𝟙_ D₂.carrier))).hom =
        (T.map (αᵣ m d d').hom).app n ≫
          ((T.obj ((m ⊙ᵣ d) ⊙ᵣ d')).map (ρᵣ[D₂.carrier] n).inv ≫
            (h.rightIso (m ⊙ᵣ d) n d' (𝟙_ D₂.carrier)).hom) ≫
            ((T.obj (m ⊙ᵣ d)).map (ρᵣ[D₂.carrier] n).inv ≫
              (h.rightIso m n d (𝟙_ D₂.carrier)).hom) ⊵ᵣ P.obj (d', 𝟙_ D₂.carrier)
      have hn := h.rightIso_naturality (𝟙 m) (𝟙 n) (𝟙 (d ⊗ d')) (λ_ (𝟙_ D₂.carrier)).inv
      simp at hn
      have hr := h.rightIso_naturality (𝟙 (m ⊙ᵣ d)) (ρᵣ[D₂.carrier] n).inv (𝟙 d')
        (𝟙 (𝟙_ D₂.carrier))
      simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
        CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalRightAction.unit_actionHomRight,
        Iso.hom_inv_id_assoc, Category.id_comp, Category.comp_id] at hr
      rw [MonoidalRightAction.comp_actionHomLeft]
      simp only [Category.assoc]
      erw [← reassoc_of% hr]
      have hδ : δ (fstInclusion cD) d d' =
          P.map (𝟙 (d ⊗ d') ×ₘ (λ_ (𝟙_ D₂.carrier)).inv) ≫
            δ P (d, 𝟙_ D₂.carrier) (d', 𝟙_ D₂.carrier) := by
        rw [comp_δ, Componentwise.inclLeft_δ]
        rfl
      erw [hδ, MonoidalRightAction.actionHomRight_comp, Category.assoc]
      have e : (ρᵣ[D₂.carrier] n).inv ≫ (ρᵣ[D₂.carrier] (n ⊙ᵣ 𝟙_ D₂.carrier)).inv =
          (ρᵣ[D₂.carrier] n).inv ≫ n ⊴ᵣ (λ_ (𝟙_ D₂.carrier)).inv ≫
            (αᵣ n (𝟙_ D₂.carrier) (𝟙_ D₂.carrier)).hom := by
        rw [← cancel_mono (ρᵣ[D₂.carrier] (n ⊙ᵣ 𝟙_ D₂.carrier)).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [unitors_inv_equal, ← MonoidalRightAction.actionHom_rightUnitor,
          ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
          MonoidalRightAction.actionHomRight_id, Category.comp_id]
      have e' := congrArg (T.obj ((m ⊙ᵣ d) ⊙ᵣ d')).map e
      simp only [Functor.map_comp] at e'
      rw [reassoc_of% e', ← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc]
      have hn' : (T.obj (m ⊙ᵣ (d ⊗ d'))).map (n ⊴ᵣ (λ_ (𝟙_ D₂.carrier)).inv) ≫
          (h.rightIso m n (d ⊗ d') (𝟙_ D₂.carrier ⊗ 𝟙_ D₂.carrier)).hom =
        (h.rightIso m n (d ⊗ d') (𝟙_ D₂.carrier)).hom ≫
          (T.obj m).obj n ⊴ᵣ P.map (𝟙 (d ⊗ d') ×ₘ (λ_ (𝟙_ D₂.carrier)).inv) := by
        refine hn.trans (congrArg (fun t => _ ≫ _ ⊴ᵣ t) ?_)
        simp [P]
      erw [← reassoc_of% hn']
      erw [← hassoc]
      rfl
    unitality := fun m => by
      let T := h.functor.functor
      have hu := h.rightIso_unitality m n
      have hη : η (fstInclusion cD) = η (Functor.uncurry.obj cD.balanced.functor) := by
        rw [comp_η, show η (Canon.inclLeft D₁.carrier D₂.carrier) = 𝟙 _ from
          Prod.ext (by simp) (by simp; rfl)]
        erw [CategoryTheory.Functor.map_id, Category.id_comp]
      change ((T.obj _).map (ρᵣ[D₂.carrier] n).inv ≫
          (h.rightIso m n (𝟙_ D₁.carrier) (𝟙_ D₂.carrier)).hom) ≫
          _ ⊴ᵣ η (fstInclusion cD) ≫ (ρᵣ ((T.obj m).obj n)).hom = (T.map (ρᵣ m).hom).app n
      erw [hη, Category.assoc, hu]
      rw [NatTrans.naturality_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id] }

/-- The two linearities of pairing with `n` are compatible. -/
theorem isBilinearOver_hcomposite :
    IsBilinearOver (hcompositeLeftLinearOver h n) (hcompositeRightLinearOver h n) := by
  intro c m d
  let T := h.functor.functor
  have hm := h.middle c (𝟙_ C₂.carrier) m n d (𝟙_ D₂.carrier)
  change (T.map (BimoduleCategory.middleAssocIso c m d).hom).app n ≫
      ((T.obj (c ⊙ₗ m ⊙ᵣ d)).map (λₗ[C₂.carrier] n).inv ≫
        (h.leftIso c (𝟙_ C₂.carrier) (m ⊙ᵣ d) n).hom) ≫
        _ ⊴ₗ ((T.obj (m ⊙ᵣ d)).map (ρᵣ[D₂.carrier] n).inv ≫
          (h.rightIso m n d (𝟙_ D₂.carrier)).hom) =
    ((T.obj ((c ⊙ₗ m) ⊙ᵣ d)).map (ρᵣ[D₂.carrier] n).inv ≫
        (h.rightIso (c ⊙ₗ m) n d (𝟙_ D₂.carrier)).hom) ≫
      ((T.obj (c ⊙ₗ m)).map (λₗ[C₂.carrier] n).inv ≫ (h.leftIso c (𝟙_ C₂.carrier) m n).hom) ⊵ᵣ _ ≫
        (BimoduleCategory.middleAssocIso _ _ _).hom
  have hl := h.leftIso_naturality (𝟙 c) (𝟙 (𝟙_ C₂.carrier)) (𝟙 (m ⊙ᵣ d)) (ρᵣ[D₂.carrier] n).inv
  simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
    CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalLeftAction.id_actionHom,
    MonoidalLeftAction.unit_actionHomRight, Functor.map_comp, Category.assoc, Category.id_comp,
    Category.comp_id] at hl
  have hr := h.rightIso_naturality (𝟙 (c ⊙ₗ m)) (λₗ[C₂.carrier] n).inv (𝟙 d) (𝟙 (𝟙_ D₂.carrier))
  simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
    CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalRightAction.unit_actionHomRight,
    Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id] at hr
  rw [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [← reassoc_of% hl, ← reassoc_of% hr]
  erw [← hm]
  have e : (λₗ[C₂.carrier] n).inv ≫ (λₗ[C₂.carrier] n).hom ≫ (ρᵣ[D₂.carrier] n).inv ≫
        (λₗ[C₂.carrier] (n ⊙ᵣ 𝟙_ D₂.carrier)).inv =
      (ρᵣ[D₂.carrier] n).inv ≫ (ρᵣ[D₂.carrier] n).hom ≫ (λₗ[C₂.carrier] n).inv ≫
        (ρᵣ[D₂.carrier] (𝟙_ C₂.carrier ⊙ₗ n)).inv ≫
          (BimoduleCategory.middleAssocIso (𝟙_ C₂.carrier) n (𝟙_ D₂.carrier)).hom := by
    simp only [Iso.inv_hom_id_assoc]
    rw [← cancel_mono (λₗ[C₂.carrier] (n ⊙ᵣ 𝟙_ D₂.carrier)).hom]
    simp only [Category.assoc, BimoduleCategory.triangle_left, Iso.inv_hom_id, Category.comp_id]
    simp
  simp only [NatTrans.naturality_assoc]
  simp only [← Functor.map_comp_assoc]
  erw [← Functor.map_comp_assoc, e]

end BraidedDualizability

end
