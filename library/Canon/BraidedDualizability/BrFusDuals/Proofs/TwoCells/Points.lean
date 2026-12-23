import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Balance
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.LeftRestriction
import Canon.TensorCat.BimoduleBalancedAction

/-!
# Points of 2-morphisms out of the product of two objects

Let `M` be a centered bimodule category from the product `W` of `X` and `Y.bop` to `D`. Every
object `m` of `M` is the value at the unit of a centered functor to `M` from the regular bimodule
category of `D` with left action restricted to `W`; for `D = W` also from the regular one.

* `BraidedDualizability.TwoCells.selfExtension`: the extension of the central functor of `W`.
* `BraidedDualizability.TwoCells.exists_point`: the centered functor `d ↦ m ⊙ᵣ d`.
* `BraidedDualizability.TwoCells.exists_loopPoint`: its form for `D = W`.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

section Action

variable {J K N : Type (u + 1)} [Category.{u} J] [MonoidalCategory J] [Category.{u} K]
  [MonoidalCategory K] [Category.{u} N] [MonoidalLeftAction J N] [MonoidalRightAction K N]
  [TensorCat.BimoduleCategory J K N] (F : J ⥤ K) (m : N)
  (t : ∀ j, m ⊙ᵣ F.obj j ≅ j ⊙ₗ m)

/-- The left lineator of `d ↦ m ⊙ᵣ d` given by a balancing at `m`. -/
def pointLineator (j : J) (d : K) : m ⊙ᵣ (F.obj j ⊗ d) ≅ j ⊙ₗ (m ⊙ᵣ d) :=
  αᵣ m (F.obj j) d ≪≫
    { hom := (t j).hom ⊵ᵣ d
      inv := (t j).inv ⊵ᵣ d
      hom_inv_id := by simp [← MonoidalRightAction.comp_actionHomLeft]
      inv_hom_id := by simp [← MonoidalRightAction.comp_actionHomLeft] } ≪≫
    TensorCat.BimoduleCategory.middleAssocIso j m d

/-- The lineator commutes with the middle associators. -/
theorem pointLineator_middle (j : J) (d d' : K) :
    m ⊴ᵣ (α_ (F.obj j) d d').hom ≫ (pointLineator F m t j (d ⊗ d')).hom ≫
        j ⊴ₗ (αᵣ m d d').hom =
      (αᵣ m (F.obj j ⊗ d) d').hom ≫ (pointLineator F m t j d).hom ⊵ᵣ d' ≫
        (TensorCat.BimoduleCategory.middleAssocIso j (m ⊙ᵣ d) d').hom := by
  simp only [pointLineator, Iso.trans_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← MonoidalRightAction.actionHom_associator_assoc,
    TensorCat.BimoduleCategory.pentagon_right j m d d']
  simp

/-- The lineator commutes with centerings. -/
theorem pointLineator_centering {j : J} {c d : K} (x : F.obj j ≅ c) (e : j ⊙ₗ m ≅ m ⊙ᵣ c)
    (ht : (t j).hom = m ⊴ᵣ x.hom ≫ e.inv) (b : c ⊗ d ⟶ d ⊗ c) :
    m ⊴ᵣ (x.hom ▷ d ≫ b) ≫ (αᵣ m d c).hom =
      (pointLineator F m t j d).hom ≫
        (TensorCat.BimoduleCategory.middleAssocIso j m d).inv ≫ e.hom ⊵ᵣ d ≫
          (αᵣ m c d).inv ≫ m ⊴ᵣ b ≫ (αᵣ m d c).hom := by
  simp only [pointLineator, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, ht, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.actionHomRight_whiskerRight]
  simp

/-- A balancing compatible with tensor products and units makes `d ↦ m ⊙ᵣ d` linear. -/
@[instance_reducible]
def pointLinear [F.Monoidal]
    (natural : ∀ {j j' : J} (f : j ⟶ j'), m ⊴ᵣ F.map f ≫ (t j').hom = (t j).hom ≫ f ⊵ₗ m)
    (tensor : ∀ j j', (t (j ⊗ j')).hom =
      (m ⊴ᵣ δ F j j' ≫ (αᵣ m (F.obj j) (F.obj j')).hom) ≫ (t j).hom ⊵ᵣ F.obj j' ≫
        (TensorCat.BimoduleCategory.middleAssocIso j m (F.obj j')).hom ≫
          j ⊴ₗ (t j').hom ≫ (αₗ j j' m).inv)
    (unit : (t (𝟙_ J)).hom = (m ⊴ᵣ η F ≫ (ρᵣ m).hom) ≫ (λₗ m).inv) :
    letI := Canon.restrictLeftAction F K
    (MonoidalRightAction.actionLeft K m).LeftLinear J :=
  letI := Canon.restrictLeftAction F K
  TensorCat.leftLinearOfLineator (MonoidalRightAction.actionLeft K m) (pointLineator F m t)
    (fun {j j'} f d => by
      change m ⊴ᵣ (F.map f ▷ d) ≫ (pointLineator F m t j' d).hom =
        (pointLineator F m t j d).hom ≫ f ⊵ₗ (m ⊙ᵣ d)
      have hm := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
      simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
        MonoidalRightAction.id_actionHomLeft] at hm
      simp only [pointLineator, Iso.trans_hom, Category.assoc]
      rw [MonoidalRightAction.actionHomRight_whiskerRight]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, natural f,
        MonoidalRightAction.comp_actionHomLeft_assoc, hm])
    (fun j {d d'} f => by
      change m ⊴ᵣ (F.obj j ◁ f) ≫ (pointLineator F m t j d').hom =
        (pointLineator F m t j d).hom ≫ j ⊴ₗ (m ⊴ᵣ f)
      have hm := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 j) (𝟙 m) f
      simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
        MonoidalRightAction.id_actionHom] at hm
      simp only [pointLineator, Iso.trans_hom, Category.assoc]
      rw [MonoidalRightAction.whiskerRight_actionHomLeft]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [MonoidalRightAction.action_exchange_assoc, hm])
    (fun j j' d => by
      change (pointLineator F m t (j ⊗ j') d).hom ≫ (αₗ j j' (m ⊙ᵣ d)).hom =
        m ⊴ᵣ (δ F j j' ▷ d ≫ (α_ (F.obj j) (F.obj j') d).hom) ≫
          (pointLineator F m t j (F.obj j' ⊗ d)).hom ≫ j ⊴ₗ (pointLineator F m t j' d).hom
      simp only [pointLineator, Iso.trans_hom, Category.assoc, tensor,
        MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
        MonoidalRightAction.actionHomRight_comp]
      have h1 : m ⊴ᵣ (α_ (F.obj j) (F.obj j') d).hom ≫ (αᵣ m (F.obj j) (F.obj j' ⊗ d)).hom =
          (αᵣ m (F.obj j ⊗ F.obj j') d).hom ≫ (αᵣ m (F.obj j) (F.obj j')).hom ⊵ᵣ d ≫
            (αᵣ (m ⊙ᵣ F.obj j) (F.obj j') d).inv := by
        rw [← Category.assoc _ _ (αᵣ (m ⊙ᵣ F.obj j) (F.obj j') d).inv, Iso.eq_comp_inv,
          Category.assoc, MonoidalRightAction.actionHom_associator]
      have hm := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 j) (t j').hom (𝟙 d)
      simp only [MonoidalLeftAction.id_actionHom,
        MonoidalRightAction.actionHom_id] at hm
      rw [reassoc_of% (TensorCat.BimoduleCategory.pentagon_right j m (F.obj j') d), reassoc_of% h1,
        MonoidalRightAction.actionHomRight_whiskerRight]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← TensorCat.BimoduleCategory.pentagon_left, ← MonoidalRightAction.comp_actionHomLeft_assoc
        (αₗ j j' m).inv, Iso.inv_hom_id, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
        reassoc_of% hm]
      simp)
    (fun d => by
      change (pointLineator F m t (𝟙_ J) d).hom ≫ (λₗ (m ⊙ᵣ d)).hom =
        m ⊴ᵣ (η F ▷ d ≫ (λ_ d).hom)
      simp only [pointLineator, Iso.trans_hom, Category.assoc, unit,
        MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp,
        MonoidalRightAction.actionHomRight_whiskerRight]
      rw [TensorCat.BimoduleCategory.triangle_left,
        ← MonoidalRightAction.comp_actionHomLeft (λₗ m).inv, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft, Category.comp_id]
      simp)

end Action

variable {k : Type u} [Field k] {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
  {D : CentralAlg X Y}

/-- Every object `m` gives the centered functor `d ↦ m ⊙ᵣ d`. -/
theorem exists_point (e : PairExtension π D.functor) (M : CenteredBimod (productAlg π) D)
    (m : M.carrier) :
    ∃ f : restrictLeft e (CenteredBimod.regular D) ⟶ M,
      f.toHom.toBimoduleFunctor.toFunctor = MonoidalRightAction.actionLeft D.carrier m := by
  obtain ⟨θ, hθ, htensor, hunit⟩ := exists_balance (restrictRight e M) m
  let t : ∀ w, m ⊙ᵣ (underlying e).obj w ≅ w ⊙ₗ m := fun w => θ.app w
  have hlin := M.toBimodCatB.rightAction_bilinear.2 m
  let : MonoidalLeftAction (productAlg π).carrier D.carrier :=
    Canon.restrictLeftAction (underlying e) D.carrier
  let L : (MonoidalRightAction.actionLeft D.carrier m).LeftLinear (productAlg π).carrier :=
    pointLinear (underlying e) m t (fun f => θ.hom.naturality f) htensor hunit
  let G : TensorCat.BimoduleFunctor k (productAlg π).carrier D.carrier
      (restrictLeft e (CenteredBimod.regular D)).carrier M.carrier :=
    { toFunctor := MonoidalRightAction.actionLeft D.carrier m
      leftLinear := L
      rightLinear := TensorCat.BalancedFunctor.ofRightAction.rightLinear k D.carrier M.carrier
        M.toBimodCatB.rightAction_bilinear.isRightExactBilinear m
      isRightExactLinear := hlin.isRightExactLinear
      middle := fun w d d' => pointLineator_middle (underlying e) m t w d d' }
  refine ⟨⟨⟨G, hlin.2.2⟩, fun p (d : D.carrier) => ?_⟩, rfl⟩
  change m ⊴ᵣ ((e.iso.hom.app p).f ▷ d ≫ ((D.functor.obj p).2.β d).hom) ≫
      (αᵣ m d (D.functor.obj p).1).hom =
    (pointLineator (underlying e) m t (π.functor.obj p) d).hom ≫
      (M.centering p (m ⊙ᵣ d)).hom
  rw [M.centering_right]
  exact pointLineator_centering (underlying e) m t ((Center.forget _).mapIso (e.iso.app p))
    (M.centering p m) (hθ p) _

variable (π)

/-- The central functor of the product is monoidal. -/
noncomputable instance productAlgMonoidal : (productAlg π).functor.Monoidal :=
  (productAlg π).monoidal

/-- The central functor of the product extends to the identity. -/
@[reducible]
noncomputable def selfExtension : PairExtension π (productAlg π).functor where
  functor := Center.ofBraided W.carrier
  monoidal := (inferInstance : (Center.ofBraided W.carrier).Monoidal)
  map_braiding p q := Center.ext _ _ (by
    change 𝟙 (p ⊗ q) ≫ (β_ p q).hom = (β_ p q).hom ≫ 𝟙 (q ⊗ p)
    simp)
  isCocontinuousLinear := isCocontinuousLinear_id k
  iso := Iso.refl _
  isMonoidal_iso :=
    (inferInstance : NatTrans.IsMonoidal (𝟙 (π.functor ⋙ Center.ofBraided W.carrier)))

section Identity

variable {J : Type (u + 1)} [Category.{u} J] [MonoidalCategory J]

/-- The identity functor from the regular action to its restriction along a strict identity. -/
@[instance_reducible]
def idLinear (F : J ⥤ J) [F.Monoidal] (i : 𝟭 J ≅ F)
    (hδ : ∀ a b, i.hom.app (a ⊗ b) ≫ δ F a b = i.hom.app a ⊗ₘ i.hom.app b)
    (hη : i.hom.app (𝟙_ J) ≫ η F = 𝟙 _) :
    @Functor.LeftLinear _ _ _ _ (𝟭 J) J _ _ (MonoidalCategory.selfLeftAction J)
      (Canon.restrictLeftAction F J) :=
  let A := MonoidalCategory.selfLeftAction J
  let B := Canon.restrictLeftAction F J
  @TensorCat.leftLinearOfLineator J _ _ J J _ _ A B (𝟭 J)
    (fun c x => whiskerRightIso (i.app c) x)
    (fun f x => by
      change (f ▷ x) ≫ i.hom.app _ ▷ x = i.hom.app _ ▷ x ≫ F.map f ▷ x
      rw [← comp_whiskerRight, ← comp_whiskerRight]
      exact congrArg (· ▷ x) (i.hom.naturality f))
    (fun c _ _ f => by
      change (c ◁ f) ≫ i.hom.app c ▷ _ = i.hom.app c ▷ _ ≫ F.obj c ◁ f
      exact whisker_exchange _ _)
    (fun c c' x => by
      change i.hom.app (c ⊗ c') ▷ x ≫ δ F c c' ▷ x ≫ (α_ (F.obj c) (F.obj c') x).hom =
        (α_ c c' x).hom ≫ i.hom.app c ▷ (c' ⊗ x) ≫ F.obj c ◁ (i.hom.app c' ▷ x)
      rw [← comp_whiskerRight_assoc, hδ, ← tensorHom_id, associator_naturality]
      simp [tensorHom_def])
    (fun x => by
      change i.hom.app (𝟙_ J) ▷ x ≫ η F ▷ x ≫ (λ_ x).hom = (λ_ x).hom
      rw [← comp_whiskerRight_assoc, hη]
      simp)

end Identity

/-- In the loop case the regular bimodule category maps to its restriction along the identity. -/
theorem exists_regular_to_restrictLeft :
    ∃ f : CenteredBimod.regular (productAlg π) ⟶
        restrictLeft (selfExtension π) (CenteredBimod.regular (productAlg π)),
      f.toHom.toBimoduleFunctor.toFunctor = 𝟭 _ := by
  let G : TensorCat.BimoduleFunctor k (productAlg π).carrier (productAlg π).carrier
      (CenteredBimod.regular (productAlg π)).carrier
      (restrictLeft (selfExtension π) (CenteredBimod.regular (productAlg π))).carrier :=
    { toFunctor := 𝟭 (productAlg π).carrier
      leftLinear := @idLinear _ _ _ (underlying (selfExtension π))
        (underlyingMonoidal (D := productAlg π) (selfExtension π)) (Iso.refl _)
        (fun a b => by
          change 𝟙 (a ⊗ b) ≫ 𝟙 (a ⊗ b) ≫ 𝟙 (a ⊗ b) = 𝟙 a ⊗ₘ 𝟙 b
          simp)
        (by
          change 𝟙 (𝟙_ W.carrier) ≫ 𝟙 (𝟙_ W.carrier) ≫ 𝟙 (𝟙_ W.carrier) = 𝟙 _
          simp)
      rightLinear := TensorCat.rightLinearId
      isRightExactLinear := (isCocontinuousLinear_id k).isRightExactLinear
      middle := fun (w x d : (productAlg π).carrier) => by
        change (α_ w x d).hom ≫ 𝟙 w ▷ (x ⊗ d) ≫ w ◁ 𝟙 (x ⊗ d) =
          𝟙 _ ≫ (𝟙 w ▷ x) ▷ d ≫ (α_ w x d).hom
        simp }
  refine ⟨⟨⟨G, (isCocontinuousLinear_id k).2.2⟩, fun p (x : (productAlg π).carrier) => ?_⟩, rfl⟩
  change (((productAlg π).functor.obj p).2.β x).hom ≫ 𝟙 _ =
    𝟙 (π.functor.obj p) ▷ x ≫
      𝟙 (π.functor.obj p) ▷ x ≫ (((productAlg π).functor.obj p).2.β x).hom
  have h (a : (productAlg π).carrier) {b : (productAlg π).carrier} (f : a ⊗ x ⟶ b) :
      f ≫ 𝟙 b = 𝟙 a ▷ x ≫ 𝟙 a ▷ x ≫ f := by simp
  exact h _ _

/-- Every object `m` of a loop gives a centered functor from the regular bimodule category with
value `m` at the unit. -/
theorem exists_loopPoint (M : CenteredBimod (productAlg π) (productAlg π)) (m : M.carrier) :
    ∃ f : CenteredBimod.regular (productAlg π) ⟶ M,
      f.toHom.toBimoduleFunctor.toFunctor =
        MonoidalRightAction.actionLeft (productAlg π).carrier m := by
  obtain ⟨g, hg⟩ := exists_point (selfExtension π) M m
  obtain ⟨j, hj⟩ := exists_regular_to_restrictLeft π
  exact ⟨j ≫ g, (congrArg₂ (· ⋙ ·) hj hg).trans (Functor.id_comp _)⟩

end BraidedDualizability.TwoCells
