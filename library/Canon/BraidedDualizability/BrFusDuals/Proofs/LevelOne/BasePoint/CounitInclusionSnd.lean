/-
The second factor of a horizontal composite as a module over second factors of composites.
-/
import Canon.BraidedDualizability.Base.Proofs.HCompositeLaws
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.PrTensor.HComposite

/-!
# Pairing with an object is linear along the inclusion of the second factor

For a composite `E` of central algebras `C` and `D` the functor `d ↦ 𝟙 ⊠ d` is monoidal. In a
horizontal composite of centered bimodule categories `M` and `N` the functor `n ↦ m ⊠ n` commutes
with the two actions on `N` through this functor, compatibly.

* `BraidedDualizability.sndInclusion`: the functor `d ↦ 𝟙 ⊠ d`.
* `BraidedDualizability.hcompositeSndLeftLinearOver`, `hcompositeSndRightLinearOver`: linearity.
* `BraidedDualizability.isBilinearOver_hcomposite_snd`: the compatibility.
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

/-- The inclusion `d ↦ 𝟙 ⊠ d` of the second factor into a composite of central algebras. -/
abbrev sndInclusion {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃} {E : CentralAlg A₁ A₃}
    (c : CentralAlg.Composite C D E) : D.carrier ⥤ E.carrier :=
  Canon.inclRight C.carrier D.carrier ⋙ Functor.uncurry.obj c.balanced.functor

/-- The inclusion of the second factor is cocontinuous and linear. -/
theorem isCocontinuousLinear_sndInclusion {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : CentralAlg.Composite C D E) :
    IsCocontinuousLinear k (sndInclusion c) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k
    (NatIso.ofComponents (F := c.balanced.functor.obj (𝟙_ C.carrier))
      (G := sndInclusion c) (fun _ => Iso.refl _) fun {x y} f => by
      change (c.balanced.functor.obj (𝟙_ C.carrier)).map f ≫ 𝟙 _ =
        𝟙 _ ≫ ((c.balanced.functor.map (𝟙 (𝟙_ C.carrier))).app x ≫
          (c.balanced.functor.obj (𝟙_ C.carrier)).map f)
      simp)
    (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 (𝟙_ C.carrier))

variable {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃} {CC DD : CentralAlg A₁ A₃}
  {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂} {cC : CentralAlg.Composite C₁ C₂ CC}
  {cD : CentralAlg.Composite D₁ D₂ DD} {Q : CenteredBimod CC DD}
  (h : CenteredBimod.HComposite M N cC cD Q) (m : M.carrier)

/-- The isomorphism `m ⊠ (c ⊙ₗ n) ≅ (𝟙 ⊠ c) ⊙ₗ (m ⊠ n)`. -/
def hcompositeSndIso (c : C₂.carrier) (n : N.carrier) :
    (h.functor.functor.obj m).obj (c ⊙ₗ n) ≅
      (sndInclusion cC).obj c ⊙ₗ (h.functor.functor.obj m).obj n :=
  (h.functor.functor.mapIso (λₗ m).symm).app (c ⊙ₗ n) ≪≫ h.leftIso (𝟙_ C₁.carrier) c m n

/-- The isomorphism `m ⊠ (n ⊙ᵣ d) ≅ (m ⊠ n) ⊙ᵣ (𝟙 ⊠ d)`. -/
def hcompositeSndRightIso (n : N.carrier) (d : D₂.carrier) :
    (h.functor.functor.obj m).obj (n ⊙ᵣ d) ≅
      (h.functor.functor.obj m).obj n ⊙ᵣ (sndInclusion cD).obj d :=
  (h.functor.functor.mapIso (ρᵣ m).symm).app (n ⊙ᵣ d) ≪≫ h.rightIso m n (𝟙_ D₁.carrier) d

/-- Pairing with `m` commutes with the left actions along the inclusion of `C₂`. -/
def hcompositeSndLeftLinearOver :
    LeftLinearOver (sndInclusion cC) (h.functor.functor.obj m) :=
  { iso := fun c n => hcompositeSndIso h m c n
    naturality_left := fun {c c'} f n => by
      have h' := h.leftIso_naturality (𝟙 (𝟙_ C₁.carrier)) f (𝟙 m) (𝟙 n)
      simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id] at h'
      change (h.functor.functor.obj m).map (f ⊵ₗ n) ≫
          (h.functor.functor.map (λₗ[C₁.carrier] m).inv).app (c' ⊙ₗ n) ≫
            (h.leftIso (𝟙_ C₁.carrier) c' m n).hom =
        ((h.functor.functor.map (λₗ[C₁.carrier] m).inv).app (c ⊙ₗ n) ≫
            (h.leftIso (𝟙_ C₁.carrier) c m n).hom) ≫
          ((cC.balanced.functor.map (𝟙 (𝟙_ C₁.carrier))).app c ≫
            (cC.balanced.functor.obj (𝟙_ C₁.carrier)).map f) ⊵ₗ _
      rw [NatTrans.naturality_assoc, h', Category.assoc]
      simp
    naturality_right := fun c {n n'} g => by
      have h' := h.leftIso_naturality (𝟙 (𝟙_ C₁.carrier)) (𝟙 c) (𝟙 m) g
      simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
        CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalLeftAction.id_actionHom,
        Category.id_comp, Category.comp_id] at h'
      change (h.functor.functor.obj m).map (c ⊴ₗ g) ≫
          (h.functor.functor.map (λₗ[C₁.carrier] m).inv).app (c ⊙ₗ n') ≫
            (h.leftIso (𝟙_ C₁.carrier) c m n').hom =
        ((h.functor.functor.map (λₗ[C₁.carrier] m).inv).app (c ⊙ₗ n) ≫
            (h.leftIso (𝟙_ C₁.carrier) c m n).hom) ≫
          _ ⊴ₗ (h.functor.functor.obj m).map g
      rw [NatTrans.naturality_assoc, h', Category.assoc]
    associativity := fun c c' n => by
      let T := h.functor.functor
      let P := Functor.uncurry.obj cC.balanced.functor
      have hassoc := h.leftIso_associativity (𝟙_ C₁.carrier) (𝟙_ C₁.carrier) c c' m n
      change ((T.map (λₗ[C₁.carrier] m).inv).app ((c ⊗ c') ⊙ₗ n) ≫
            (h.leftIso (𝟙_ C₁.carrier) (c ⊗ c') m n).hom) ≫
          δ (sndInclusion cC) c c' ⊵ₗ (T.obj m).obj n ≫
            (αₗ (P.obj (𝟙_ C₁.carrier, c)) (P.obj (𝟙_ C₁.carrier, c')) _).hom =
        (T.obj m).map (αₗ c c' n).hom ≫
          ((T.map (λₗ[C₁.carrier] m).inv).app (c ⊙ₗ c' ⊙ₗ n) ≫
            (h.leftIso (𝟙_ C₁.carrier) c m (c' ⊙ₗ n)).hom) ≫
            P.obj (𝟙_ C₁.carrier, c) ⊴ₗ ((T.map (λₗ[C₁.carrier] m).inv).app (c' ⊙ₗ n) ≫
              (h.leftIso (𝟙_ C₁.carrier) c' m n).hom)
      have hr := h.leftIso_naturality (𝟙 (𝟙_ C₁.carrier)) (𝟙 c) (λₗ[C₁.carrier] m).inv
        (𝟙 (c' ⊙ₗ n))
      simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.unit_actionHomRight,
        Iso.hom_inv_id_assoc, MonoidalLeftAction.actionHom_id,
        MonoidalLeftAction.actionHomLeft_action, id_whiskerRight,
        MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at hr
      rw [MonoidalLeftAction.actionHomRight_comp]
      simp only [Category.assoc]
      erw [← reassoc_of% hr]
      have hδ : δ (sndInclusion cC) c c' =
          P.map ((λ_ (𝟙_ C₁.carrier)).inv ×ₘ 𝟙 (c ⊗ c')) ≫
            δ P (𝟙_ C₁.carrier, c) (𝟙_ C₁.carrier, c') := by
        rw [comp_δ, show δ (Canon.inclRight C₁.carrier C₂.carrier) c c' =
          ((λ_ (𝟙_ C₁.carrier)).inv ×ₘ 𝟙 (c ⊗ c')) from Prod.ext (by simp; rfl) (by simp)]
        rfl
      erw [hδ, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
      have e : (λₗ[C₁.carrier] m).inv ≫ (λₗ[C₁.carrier] (𝟙_ C₁.carrier ⊙ₗ m)).inv =
          (λₗ[C₁.carrier] m).inv ≫ (λ_ (𝟙_ C₁.carrier)).inv ⊵ₗ m ≫
            (αₗ (𝟙_ C₁.carrier) (𝟙_ C₁.carrier) m).hom := by
        rw [← cancel_mono (λₗ[C₁.carrier] (𝟙_ C₁.carrier ⊙ₗ m)).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← MonoidalLeftAction.leftUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
          Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
      have e' := congrArg (fun t => (T.map t).app (c ⊙ₗ c' ⊙ₗ n)) e
      simp only [Functor.map_comp, NatTrans.comp_app] at e'
      rw [reassoc_of% e']
      simp only [NatTrans.naturality_assoc]
      have hn := h.leftIso_naturality (λ_ (𝟙_ C₁.carrier)).inv (𝟙 (c ⊗ c')) (𝟙 m) (𝟙 n)
      simp at hn
      have hn' : (T.map ((λ_ (𝟙_ C₁.carrier)).inv ⊵ₗ m)).app ((c ⊗ c') ⊙ₗ n) ≫
          (h.leftIso (𝟙_ C₁.carrier ⊗ 𝟙_ C₁.carrier) (c ⊗ c') m n).hom =
        (h.leftIso (𝟙_ C₁.carrier) (c ⊗ c') m n).hom ≫
          P.map ((λ_ (𝟙_ C₁.carrier)).inv ×ₘ 𝟙 (c ⊗ c')) ⊵ₗ (T.obj m).obj n := by
        refine hn.trans (congrArg (fun t => _ ≫ t ⊵ₗ _) ?_)
        simp [P]
      erw [← reassoc_of% hn']
      erw [← hassoc]
      simp [T]
      rfl
    unitality := fun n => by
      let T := h.functor.functor
      have hu := h.leftIso_unitality m n
      have hη : η (sndInclusion cC) = η (Functor.uncurry.obj cC.balanced.functor) := by
        rw [comp_η, show η (Canon.inclRight C₁.carrier C₂.carrier) = 𝟙 _ from
          Prod.ext (by simp; rfl) (by simp)]
        erw [CategoryTheory.Functor.map_id, Category.id_comp]
      change ((T.map (λₗ[C₁.carrier] m).inv).app _ ≫
            (h.leftIso (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) m n).hom) ≫
          η (sndInclusion cC) ⊵ₗ _ ≫ (λₗ ((T.obj m).obj n)).hom =
        (T.obj m).map (λₗ[C₂.carrier] n).hom
      erw [hη, Category.assoc, hu]
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] }

/-- Pairing with `m` commutes with the right actions along the inclusion of `D₂`. -/
def hcompositeSndRightLinearOver :
    RightLinearOver (sndInclusion cD) (h.functor.functor.obj m) :=
  { iso := fun n d => hcompositeSndRightIso h m n d
    naturality_left := fun {n n'} g d => by
      have h' := h.rightIso_naturality (𝟙 m) g (𝟙 (𝟙_ D₁.carrier)) (𝟙 d)
      simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.unit_actionHomRight,
        Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.comp_id] at h'
      change (h.functor.functor.obj m).map (g ⊵ᵣ d) ≫
          (h.functor.functor.map (ρᵣ[D₁.carrier] m).inv).app (n' ⊙ᵣ d) ≫
            (h.rightIso m n' (𝟙_ D₁.carrier) d).hom =
        ((h.functor.functor.map (ρᵣ[D₁.carrier] m).inv).app (n ⊙ᵣ d) ≫
            (h.rightIso m n (𝟙_ D₁.carrier) d).hom) ≫
          (h.functor.functor.obj m).map g ⊵ᵣ _
      rw [NatTrans.naturality_assoc, h', Category.assoc]
    naturality_right := fun n {d d'} f => by
      have h' := h.rightIso_naturality (𝟙 m) (𝟙 n) (𝟙 (𝟙_ D₁.carrier)) f
      simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.unit_actionHomRight,
        Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        MonoidalRightAction.id_actionHom, Category.comp_id] at h'
      change (h.functor.functor.obj m).map (n ⊴ᵣ f) ≫
          (h.functor.functor.map (ρᵣ[D₁.carrier] m).inv).app (n ⊙ᵣ d') ≫
            (h.rightIso m n (𝟙_ D₁.carrier) d').hom =
        ((h.functor.functor.map (ρᵣ[D₁.carrier] m).inv).app (n ⊙ᵣ d) ≫
            (h.rightIso m n (𝟙_ D₁.carrier) d).hom) ≫
          _ ⊴ᵣ ((cD.balanced.functor.map (𝟙 (𝟙_ D₁.carrier))).app d ≫
            (cD.balanced.functor.obj (𝟙_ D₁.carrier)).map f)
      rw [NatTrans.naturality_assoc, h', Category.assoc]
      simp
    associativity := fun n d d' => by
      let T := h.functor.functor
      let P := Functor.uncurry.obj cD.balanced.functor
      have hassoc := h.rightIso_associativity m n (𝟙_ D₁.carrier) (𝟙_ D₁.carrier) d d'
      change ((T.map (ρᵣ[D₁.carrier] m).inv).app (n ⊙ᵣ (d ⊗ d')) ≫
            (h.rightIso m n (𝟙_ D₁.carrier) (d ⊗ d')).hom) ≫
          (T.obj m).obj n ⊴ᵣ δ (sndInclusion cD) d d' ≫
            (αᵣ _ (P.obj (𝟙_ D₁.carrier, d)) (P.obj (𝟙_ D₁.carrier, d'))).hom =
        (T.obj m).map (αᵣ n d d').hom ≫
          ((T.map (ρᵣ[D₁.carrier] m).inv).app ((n ⊙ᵣ d) ⊙ᵣ d') ≫
            (h.rightIso m (n ⊙ᵣ d) (𝟙_ D₁.carrier) d').hom) ≫
            ((T.map (ρᵣ[D₁.carrier] m).inv).app (n ⊙ᵣ d) ≫
              (h.rightIso m n (𝟙_ D₁.carrier) d).hom) ⊵ᵣ P.obj (𝟙_ D₁.carrier, d')
      have hr := h.rightIso_naturality (ρᵣ[D₁.carrier] m).inv (𝟙 (n ⊙ᵣ d))
        (𝟙 (𝟙_ D₁.carrier)) (𝟙 d')
      simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.unit_actionHomRight,
        Iso.hom_inv_id_assoc, MonoidalRightAction.id_actionHomLeft, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id, NatTrans.id_app] at hr
      rw [MonoidalRightAction.comp_actionHomLeft]
      simp only [Category.assoc]
      erw [← reassoc_of% hr]
      have hδ : δ (sndInclusion cD) d d' =
          P.map ((λ_ (𝟙_ D₁.carrier)).inv ×ₘ 𝟙 (d ⊗ d')) ≫
            δ P (𝟙_ D₁.carrier, d) (𝟙_ D₁.carrier, d') := by
        rw [comp_δ, show δ (Canon.inclRight D₁.carrier D₂.carrier) d d' =
          ((λ_ (𝟙_ D₁.carrier)).inv ×ₘ 𝟙 (d ⊗ d')) from Prod.ext (by simp; rfl) (by simp)]
        rfl
      erw [hδ, MonoidalRightAction.actionHomRight_comp, Category.assoc]
      have e : (ρᵣ[D₁.carrier] m).inv ≫ (ρᵣ[D₁.carrier] (m ⊙ᵣ 𝟙_ D₁.carrier)).inv =
          (ρᵣ[D₁.carrier] m).inv ≫ m ⊴ᵣ (λ_ (𝟙_ D₁.carrier)).inv ≫
            (αᵣ m (𝟙_ D₁.carrier) (𝟙_ D₁.carrier)).hom := by
        rw [← cancel_mono (ρᵣ[D₁.carrier] (m ⊙ᵣ 𝟙_ D₁.carrier)).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [unitors_inv_equal, ← MonoidalRightAction.actionHom_rightUnitor,
          ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
          MonoidalRightAction.actionHomRight_id, Category.comp_id]
      have e' := congrArg (fun t => (T.map t).app ((n ⊙ᵣ d) ⊙ᵣ d')) e
      simp only [Functor.map_comp, NatTrans.comp_app] at e'
      rw [reassoc_of% e']
      simp only [NatTrans.naturality_assoc]
      have hn := h.rightIso_naturality (𝟙 m) (𝟙 n) (λ_ (𝟙_ D₁.carrier)).inv (𝟙 (d ⊗ d'))
      simp at hn
      have hn' : (T.map (m ⊴ᵣ (λ_ (𝟙_ D₁.carrier)).inv)).app (n ⊙ᵣ (d ⊗ d')) ≫
          (h.rightIso m n (𝟙_ D₁.carrier ⊗ 𝟙_ D₁.carrier) (d ⊗ d')).hom =
        (h.rightIso m n (𝟙_ D₁.carrier) (d ⊗ d')).hom ≫
          (T.obj m).obj n ⊴ᵣ P.map ((λ_ (𝟙_ D₁.carrier)).inv ×ₘ 𝟙 (d ⊗ d')) := by
        refine hn.trans (congrArg (fun t => _ ≫ _ ⊴ᵣ t) ?_)
        simp [P]
      erw [← reassoc_of% hn']
      erw [← hassoc]
      simp [T]
      rfl
    unitality := fun n => by
      let T := h.functor.functor
      have hu := h.rightIso_unitality m n
      have hη : η (sndInclusion cD) = η (Functor.uncurry.obj cD.balanced.functor) := by
        rw [comp_η, show η (Canon.inclRight D₁.carrier D₂.carrier) = 𝟙 _ from
          Prod.ext (by simp; rfl) (by simp)]
        erw [CategoryTheory.Functor.map_id, Category.id_comp]
      change ((T.map (ρᵣ[D₁.carrier] m).inv).app _ ≫
            (h.rightIso m n (𝟙_ D₁.carrier) (𝟙_ D₂.carrier)).hom) ≫
          _ ⊴ᵣ η (sndInclusion cD) ≫ (ρᵣ ((T.obj m).obj n)).hom =
        (T.obj m).map (ρᵣ[D₂.carrier] n).hom
      erw [hη, Category.assoc, hu]
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] }

/-- The two linearities of pairing with `m` are compatible. -/
theorem isBilinearOver_hcomposite_snd :
    IsBilinearOver (hcompositeSndLeftLinearOver h m) (hcompositeSndRightLinearOver h m) := by
  intro c n d
  let T := h.functor.functor
  have hm := h.middle (𝟙_ C₁.carrier) c m n (𝟙_ D₁.carrier) d
  change (T.obj m).map (BimoduleCategory.middleAssocIso c n d).hom ≫
      ((T.map (λₗ[C₁.carrier] m).inv).app (c ⊙ₗ n ⊙ᵣ d) ≫
        (h.leftIso (𝟙_ C₁.carrier) c m (n ⊙ᵣ d)).hom) ≫
        _ ⊴ₗ ((T.map (ρᵣ[D₁.carrier] m).inv).app (n ⊙ᵣ d) ≫
          (h.rightIso m n (𝟙_ D₁.carrier) d).hom) =
    ((T.map (ρᵣ[D₁.carrier] m).inv).app ((c ⊙ₗ n) ⊙ᵣ d) ≫
        (h.rightIso m (c ⊙ₗ n) (𝟙_ D₁.carrier) d).hom) ≫
      ((T.map (λₗ[C₁.carrier] m).inv).app (c ⊙ₗ n) ≫
          (h.leftIso (𝟙_ C₁.carrier) c m n).hom) ⊵ᵣ _ ≫
        (BimoduleCategory.middleAssocIso _ _ _).hom
  have hl := h.leftIso_naturality (𝟙 (𝟙_ C₁.carrier)) (𝟙 c) (ρᵣ[D₁.carrier] m).inv (𝟙 (n ⊙ᵣ d))
  simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.unit_actionHomRight,
    Functor.map_comp, NatTrans.comp_app, MonoidalLeftAction.actionHom_id,
    MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.assoc, NatTrans.id_app, Category.comp_id] at hl
  have hr := h.rightIso_naturality (λₗ[C₁.carrier] m).inv (𝟙 (c ⊙ₗ n)) (𝟙 (𝟙_ D₁.carrier)) (𝟙 d)
  simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.unit_actionHomRight,
    Functor.map_comp, NatTrans.comp_app, MonoidalRightAction.id_actionHomLeft,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, Category.comp_id,
    NatTrans.id_app] at hr
  rw [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [← reassoc_of% hl, ← reassoc_of% hr]
  erw [← hm]
  have e : (λₗ[C₁.carrier] m).inv ≫ (λₗ[C₁.carrier] m).hom ≫ (ρᵣ[D₁.carrier] m).inv ≫
        (λₗ[C₁.carrier] (m ⊙ᵣ 𝟙_ D₁.carrier)).inv =
      (ρᵣ[D₁.carrier] m).inv ≫ (ρᵣ[D₁.carrier] m).hom ≫ (λₗ[C₁.carrier] m).inv ≫
        (ρᵣ[D₁.carrier] (𝟙_ C₁.carrier ⊙ₗ m)).inv ≫
          (BimoduleCategory.middleAssocIso (𝟙_ C₁.carrier) m (𝟙_ D₁.carrier)).hom := by
    simp only [Iso.inv_hom_id_assoc]
    rw [← cancel_mono (λₗ[C₁.carrier] (m ⊙ᵣ 𝟙_ D₁.carrier)).hom]
    simp only [Category.assoc, BimoduleCategory.triangle_left, Iso.inv_hom_id, Category.comp_id]
    simp
  simp only [NatTrans.naturality_assoc]
  simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp]
  erw [← Functor.map_comp, ← Functor.map_comp, e]

end BraidedDualizability

end
