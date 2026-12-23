import Canon.Lemmas.BraidedDualizability.MopDual.Extension
import Canon.TensorCat.Bimodule
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Vector spaces on the other side

Cocontinuous actions of vector spaces commute with every cocontinuous action on the other side:
the middle associator is determined at the vector space `k`, where it is given by the unit
isomorphisms.

* `BraidedDualizability.TensDual.nonempty_bimodule_vectRight`,
  `BraidedDualizability.TensDual.nonempty_bimodule_vectLeft`: the two bimodule categories.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{u} M]

/-- Natural families on vector spaces that agree at `k` are equal, if the source is
cocontinuous. -/
private theorem app_eq_of_unit {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
    [IsLocallyPresentable.{u} N] {F G : ModuleCat.{u} k ⥤ N} (hF : IsCocontinuousLinear k F)
    (f g : ∀ V : ModuleCat.{u} k, F.obj V ⟶ G.obj V)
    (hf : ∀ {V W : ModuleCat.{u} k} (a : V ⟶ W), F.map a ≫ f W = f V ≫ G.map a)
    (hg : ∀ {V W : ModuleCat.{u} k} (a : V ⟶ W), F.map a ≫ g W = g V ≫ G.map a)
    (h : f (𝟙_ (ModuleCat.{u} k)) = g (𝟙_ (ModuleCat.{u} k))) (V : ModuleCat.{u} k) :
    f V = g V := by
  have : PreservesColimitsOfSize.{u, u} F := by
    exact hF.2.2
  let b := Module.Basis.ofVectorSpace k V
  let i : ∀ _ : Module.Basis.ofVectorSpaceIndex k V, ModuleCat.of k k ⟶ V := fun j =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton k V (b j))
  let d : ∀ W : ModuleCat.{u} k,
      (Module.Basis.ofVectorSpaceIndex k V → (ModuleCat.of k k ⟶ W)) → (V ⟶ W) := fun W t =>
    ModuleCat.ofHom (b.constr k fun j => (t j).hom (1 : k))
  have hd : ∀ (W : ModuleCat.{u} k)
      (t : Module.Basis.ofVectorSpaceIndex k V → (ModuleCat.of k k ⟶ W))
      (j : Module.Basis.ofVectorSpaceIndex k V), i j ≫ d W t = t j := fun W t j => by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change b.constr k (fun j => (t j).hom (1 : k)) ((1 : k) • b j) = (t j).hom (1 : k)
    rw [one_smul, Module.Basis.constr_basis]
  have hi : ∀ (W : ModuleCat.{u} k) (m m' : V ⟶ W), (∀ j, i j ≫ m = i j ≫ m') → m = m' :=
    fun W m m' e => by
      refine ModuleCat.hom_ext (b.ext fun j => ?_)
      have e' := congrArg (fun t : ModuleCat.of k k ⟶ W => t.hom (1 : k)) (e j)
      change m.hom ((1 : k) • b j) = m'.hom ((1 : k) • b j) at e'
      rwa [one_smul] at e'
  have hc : IsColimit (Cofan.mk V i) :=
    { desc := fun s => d s.pt fun j => s.ι.app ⟨j⟩
      fac := fun s ⟨j⟩ => hd s.pt (fun j => s.ι.app ⟨j⟩) j
      uniq := fun s m e => hi s.pt _ _ fun j =>
        (e ⟨j⟩).trans (hd s.pt (fun j => s.ι.app ⟨j⟩) j).symm }
  have h' : f (ModuleCat.of k k) = g (ModuleCat.of k k) := h
  refine (isColimitOfPreserves F hc).hom_ext fun ⟨j⟩ => ?_
  change F.map (i j) ≫ f V = F.map (i j) ≫ g V
  rw [hf, hg, h']

/-- A left action commutes with a right action of vector spaces. -/
theorem nonempty_bimodule_vectRight [MonoidalLeftAction P M]
    [MonoidalRightAction (ModuleCat.{u} k) M]
    (hA : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction P M))
    (hR : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction (ModuleCat.{u} k) M)) :
    Nonempty (TensorCat.BimoduleCategory P (ModuleCat.{u} k) M) := by
  let R := MonoidalRightAction.curriedAction (ModuleCat.{u} k) M
  let A := MonoidalLeftAction.curriedAction P M
  have hR' : IsCocontinuousBilinear k R.flip := hR.symm
  have hF := isCocontinuousTrilinear_bifunctorComp₁₂ (P₃ := ModuleCat.{u} k) hA hR'
  have hG := isCocontinuousTrilinear_bifunctorComp₂₃ (k := k) hA hR'
  let θ : ∀ (p : P) (m : M),
      (p ⊙ₗ m) ⊙ᵣ 𝟙_ (ModuleCat.{u} k) ≅ p ⊙ₗ (m ⊙ᵣ 𝟙_ (ModuleCat.{u} k)) := fun p m =>
    ρᵣ (p ⊙ₗ m) ≪≫ asIso (p ⊴ₗ (ρᵣ m).inv)
  obtain ⟨γ, hγ⟩ := (isCocontDense_id (k := k) (P₁ := P)).exists_natIso₃ isCocontDense_id
    (isCocontDense_unit (k := k)) hF hG (fun p m _ => θ p m)
    (fun {p p'} f m _ => by
      change (f ⊵ₗ m) ⊵ᵣ 𝟙_ (ModuleCat.{u} k) ≫ (ρᵣ (p' ⊙ₗ m)).hom ≫ p' ⊴ₗ (ρᵣ m).inv =
        ((ρᵣ (p ⊙ₗ m)).hom ≫ p ⊴ₗ (ρᵣ m).inv) ≫ f ⊵ₗ (m ⊙ᵣ 𝟙_ (ModuleCat.{u} k))
      rw [← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Category.assoc,
        MonoidalLeftAction.action_exchange])
    (fun p {m m'} g _ => by
      change (p ⊴ₗ g) ⊵ᵣ 𝟙_ (ModuleCat.{u} k) ≫ (ρᵣ (p ⊙ₗ m')).hom ≫ p ⊴ₗ (ρᵣ m').inv =
        ((ρᵣ (p ⊙ₗ m)).hom ≫ p ⊴ₗ (ρᵣ m).inv) ≫ p ⊴ₗ (g ⊵ᵣ 𝟙_ (ModuleCat.{u} k))
      rw [← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Category.assoc,
        ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
        MonoidalRightAction.actionUnitIso_inv_naturality])
    (fun p m z z' h => by
      obtain ⟨⟨⟩⟩ := z
      obtain ⟨⟨⟩⟩ := z'
      rw [Subsingleton.elim h (𝟙 _)]
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  let mid : ∀ (p : P) (m : M) (V : ModuleCat.{u} k), (p ⊙ₗ m) ⊙ᵣ V ≅ p ⊙ₗ (m ⊙ᵣ V) :=
    fun p m V => ((γ.app p).app m).app V
  have hmid : ∀ p m, (mid p m (𝟙_ (ModuleCat.{u} k))).hom =
      (ρᵣ (p ⊙ₗ m)).hom ≫ p ⊴ₗ (ρᵣ m).inv := fun p m => hγ p m ⟨PUnit.unit⟩
  have hm₁ : ∀ {p p' : P} (f : p ⟶ p') (m : M) (V : ModuleCat.{u} k),
      (f ⊵ₗ m) ⊵ᵣ V ≫ (mid p' m V).hom = (mid p m V).hom ≫ f ⊵ₗ (m ⊙ᵣ V) := fun f m V =>
    congrArg (fun t => (t.app m).app V) (γ.hom.naturality f)
  have hm₂ : ∀ (p : P) {m m' : M} (g : m ⟶ m') (V : ModuleCat.{u} k),
      (p ⊴ₗ g) ⊵ᵣ V ≫ (mid p m' V).hom = (mid p m V).hom ≫ p ⊴ₗ (g ⊵ᵣ V) := fun p _ _ g V =>
    congrArg (fun t => t.app V) ((γ.hom.app p).naturality g)
  have hm₃ : ∀ (p : P) (m : M) {V W : ModuleCat.{u} k} (h : V ⟶ W),
      (p ⊙ₗ m) ⊴ᵣ h ≫ (mid p m W).hom = (mid p m V).hom ≫ p ⊴ₗ (m ⊴ᵣ h) := fun p m _ _ h =>
    ((γ.hom.app p).app m).naturality h
  refine ⟨{
    middleAssocIso := mid
    middleAssocIso_hom_naturality := fun {p p' m m' V V'} f g h => ?_
    pentagon_left := fun p q m V => ?_
    pentagon_right := fun p m V W => ?_
    triangle_left := fun m V => ?_
    triangle_right := fun p m => ?_ }⟩
  · rw [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc, hm₃,
      reassoc_of% (hm₂ p' g V), reassoc_of% (hm₁ f m V),
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalLeftAction.actionHomRight_comp]
  · refine app_eq_of_unit (F := R.flip.obj ((p ⊗ q) ⊙ₗ m))
      (G := R.flip.obj m ⋙ A.obj q ⋙ A.obj p) (hR'.1 _)
      (fun V => (αₗ p q m).hom ⊵ᵣ V ≫ (mid p (q ⊙ₗ m) V).hom ≫ p ⊴ₗ (mid q m V).hom)
      (fun V => (mid (p ⊗ q) m V).hom ≫ (αₗ p q (m ⊙ᵣ V)).hom)
      (fun {V V'} h => ?_) (fun {V V'} h => ?_) ?_ V
    · have e : ((p ⊗ q) ⊙ₗ m) ⊴ᵣ h ≫ (αₗ p q m).hom ⊵ᵣ V' ≫ (mid p (q ⊙ₗ m) V').hom ≫
          p ⊴ₗ (mid q m V').hom = ((αₗ p q m).hom ⊵ᵣ V ≫ (mid p (q ⊙ₗ m) V).hom ≫
            p ⊴ₗ (mid q m V).hom) ≫ p ⊴ₗ (q ⊴ₗ (m ⊴ᵣ h)) := by
        rw [MonoidalRightAction.action_exchange_assoc, reassoc_of% (hm₃ p (q ⊙ₗ m) h)]
        simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, hm₃]
      exact e
    · have e : ((p ⊗ q) ⊙ₗ m) ⊴ᵣ h ≫ (mid (p ⊗ q) m V').hom ≫ (αₗ p q (m ⊙ᵣ V')).hom =
          ((mid (p ⊗ q) m V).hom ≫ (αₗ p q (m ⊙ᵣ V)).hom) ≫ p ⊴ₗ (q ⊴ₗ (m ⊴ᵣ h)) := by
        rw [reassoc_of% (hm₃ (p ⊗ q) m h)]
        simp
      exact e
    · change (αₗ p q m).hom ⊵ᵣ 𝟙_ (ModuleCat.{u} k) ≫ (mid p (q ⊙ₗ m) (𝟙_ _)).hom ≫
          p ⊴ₗ (mid q m (𝟙_ _)).hom = (mid (p ⊗ q) m (𝟙_ _)).hom ≫ (αₗ p q _).hom
      simp only [hmid, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
      rw [← MonoidalRightAction.actionUnitIso_hom_naturality_assoc,
        MonoidalLeftAction.actionHomRight_inv_hom_assoc]
      simp
  · refine app_eq_of_unit (F := tensorRight W ⋙ R.flip.obj (p ⊙ₗ m))
      (G := R.flip.obj m ⋙ R.obj W ⋙ A.obj p)
      (((BrTensCat.vect k).isPrTensor.isCocontinuousBilinear_curriedTensor.2 W).comp k (hR'.1 _))
      (fun V => (mid p m (V ⊗ W)).hom ≫ p ⊴ₗ (αᵣ m V W).hom)
      (fun V => (αᵣ (p ⊙ₗ m) V W).hom ≫ (mid p m V).hom ⊵ᵣ W ≫ (mid p (m ⊙ᵣ V) W).hom)
      (fun {V V'} h => ?_) (fun {V V'} h => ?_) ?_ V
    · have e : (p ⊙ₗ m) ⊴ᵣ (h ▷ W) ≫ (mid p m (V' ⊗ W)).hom ≫ p ⊴ₗ (αᵣ m V' W).hom =
          ((mid p m (V ⊗ W)).hom ≫ p ⊴ₗ (αᵣ m V W).hom) ≫ p ⊴ₗ ((m ⊴ᵣ h) ⊵ᵣ W) := by
        rw [reassoc_of% (hm₃ p m (h ▷ W)), Category.assoc,
          ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
          MonoidalRightAction.actionHomRight_whiskerRight]
        simp
      exact e
    · have e : (p ⊙ₗ m) ⊴ᵣ (h ▷ W) ≫ (αᵣ (p ⊙ₗ m) V' W).hom ≫ (mid p m V').hom ⊵ᵣ W ≫
          (mid p (m ⊙ᵣ V') W).hom = ((αᵣ (p ⊙ₗ m) V W).hom ≫ (mid p m V).hom ⊵ᵣ W ≫
            (mid p (m ⊙ᵣ V) W).hom) ≫ p ⊴ₗ ((m ⊴ᵣ h) ⊵ᵣ W) := by
        rw [MonoidalRightAction.actionHomRight_whiskerRight]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hm₃,
          MonoidalRightAction.comp_actionHomLeft, Category.assoc, hm₂]
      exact e
    · change (mid p m (𝟙_ (ModuleCat.{u} k) ⊗ W)).hom ≫ p ⊴ₗ (αᵣ m (𝟙_ _) W).hom =
        (αᵣ (p ⊙ₗ m) (𝟙_ _) W).hom ≫ (mid p m (𝟙_ _)).hom ⊵ᵣ W ≫ (mid p (m ⊙ᵣ 𝟙_ _) W).hom
      have h₀ : (αᵣ m (𝟙_ (ModuleCat.{u} k)) W).hom =
          m ⊴ᵣ (λ_ W).hom ≫ (ρᵣ m).inv ⊵ᵣ W := by
        rw [MonoidalRightAction.actionHom_leftUnitor, Category.assoc,
          MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
      rw [hmid, MonoidalRightAction.comp_actionHomLeft, Category.assoc, hm₂,
        ← MonoidalRightAction.actionHom_leftUnitor_assoc, reassoc_of% (hm₃ p m (λ_ W).hom), h₀,
        MonoidalLeftAction.actionHomRight_comp]
  · refine app_eq_of_unit (F := R.flip.obj (𝟙_ P ⊙ₗ m)) (G := R.flip.obj m)
      (hR'.1 _) (fun V => (mid (𝟙_ P) m V).hom ≫ (λₗ (m ⊙ᵣ V)).hom)
      (fun V => (λₗ m).hom ⊵ᵣ V) (fun {V V'} h => ?_) (fun {V V'} h => ?_) ?_ V
    · have e : (𝟙_ P ⊙ₗ m) ⊴ᵣ h ≫ (mid (𝟙_ P) m V').hom ≫ (λₗ (m ⊙ᵣ V')).hom =
          ((mid (𝟙_ P) m V).hom ≫ (λₗ (m ⊙ᵣ V)).hom) ≫ m ⊴ᵣ h := by
        rw [reassoc_of% (hm₃ (𝟙_ P) m h), Category.assoc,
          MonoidalLeftAction.actionUnitIso_hom_naturality]
      exact e
    · change (𝟙_ P ⊙ₗ m) ⊴ᵣ h ≫ _ = _ ≫ m ⊴ᵣ h
      exact MonoidalRightAction.action_exchange _ _
    · change (mid (𝟙_ P) m (𝟙_ _)).hom ≫ (λₗ (m ⊙ᵣ 𝟙_ (ModuleCat.{u} k))).hom =
        (λₗ m).hom ⊵ᵣ 𝟙_ (ModuleCat.{u} k)
      rw [hmid, Category.assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
        MonoidalRightAction.actionUnitIso_hom_naturality_assoc]
      simp
  · rw [hmid, Category.assoc]
    simp

/-- A right action commutes with a left action of vector spaces. -/
theorem nonempty_bimodule_vectLeft [MonoidalLeftAction (ModuleCat.{u} k) M]
    [MonoidalRightAction P M]
    (hL : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) M))
    (hA : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction P M)) :
    Nonempty (TensorCat.BimoduleCategory (ModuleCat.{u} k) P M) := by
  let R := MonoidalRightAction.curriedAction P M
  let L := MonoidalLeftAction.curriedAction (ModuleCat.{u} k) M
  have hR' : IsCocontinuousBilinear k R.flip := hA.symm
  have hF := isCocontinuousTrilinear_bifunctorComp₁₂ (P₃ := P) hL hR'
  have hG := isCocontinuousTrilinear_bifunctorComp₂₃ (k := k) hL hR'
  let θ : ∀ (m : M) (p : P),
      (𝟙_ (ModuleCat.{u} k) ⊙ₗ m) ⊙ᵣ p ≅ 𝟙_ (ModuleCat.{u} k) ⊙ₗ (m ⊙ᵣ p) := fun m p =>
    asIso ((λₗ m).hom ⊵ᵣ p) ≪≫ (λₗ (m ⊙ᵣ p)).symm
  obtain ⟨γ, hγ⟩ := (isCocontDense_unit (k := k)).exists_natIso₃ isCocontDense_id
    (isCocontDense_id (k := k) (P₁ := P)) hF hG (fun _ m p => θ m p)
    (fun {z z'} h m p => by
      obtain ⟨⟨⟩⟩ := z
      obtain ⟨⟨⟩⟩ := z'
      rw [Subsingleton.elim h (𝟙 _)]
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
        Category.comp_id])
    (fun _ {m m'} g p => by
      change (𝟙_ (ModuleCat.{u} k) ⊴ₗ g) ⊵ᵣ p ≫ (λₗ m').hom ⊵ᵣ p ≫ (λₗ (m' ⊙ᵣ p)).inv =
        ((λₗ m).hom ⊵ᵣ p ≫ (λₗ (m ⊙ᵣ p)).inv) ≫ 𝟙_ (ModuleCat.{u} k) ⊴ₗ (g ⊵ᵣ p)
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
        ← MonoidalLeftAction.actionUnitIso_hom_naturality, Category.assoc,
        MonoidalLeftAction.actionUnitIso_inv_naturality,
        MonoidalRightAction.comp_actionHomLeft_assoc])
    (fun _ m {p p'} f => by
      change (𝟙_ (ModuleCat.{u} k) ⊙ₗ m) ⊴ᵣ f ≫ (λₗ m).hom ⊵ᵣ p' ≫ (λₗ (m ⊙ᵣ p')).inv =
        ((λₗ m).hom ⊵ᵣ p ≫ (λₗ (m ⊙ᵣ p)).inv) ≫ 𝟙_ (ModuleCat.{u} k) ⊴ₗ (m ⊴ᵣ f)
      rw [MonoidalRightAction.action_exchange_assoc, Category.assoc,
        MonoidalLeftAction.actionUnitIso_inv_naturality])
  let mid : ∀ (V : ModuleCat.{u} k) (m : M) (p : P), (V ⊙ₗ m) ⊙ᵣ p ≅ V ⊙ₗ (m ⊙ᵣ p) :=
    fun V m p => ((γ.app V).app m).app p
  have hmid : ∀ m p, (mid (𝟙_ (ModuleCat.{u} k)) m p).hom =
      (λₗ m).hom ⊵ᵣ p ≫ (λₗ (m ⊙ᵣ p)).inv := fun m p => hγ ⟨PUnit.unit⟩ m p
  have hm₁ : ∀ {V W : ModuleCat.{u} k} (f : V ⟶ W) (m : M) (p : P),
      (f ⊵ₗ m) ⊵ᵣ p ≫ (mid W m p).hom = (mid V m p).hom ≫ f ⊵ₗ (m ⊙ᵣ p) := fun f m p =>
    congrArg (fun t => (t.app m).app p) (γ.hom.naturality f)
  have hm₂ : ∀ (V : ModuleCat.{u} k) {m m' : M} (g : m ⟶ m') (p : P),
      (V ⊴ₗ g) ⊵ᵣ p ≫ (mid V m' p).hom = (mid V m p).hom ≫ V ⊴ₗ (g ⊵ᵣ p) := fun V _ _ g p =>
    congrArg (fun t => t.app p) ((γ.hom.app V).naturality g)
  have hm₃ : ∀ (V : ModuleCat.{u} k) (m : M) {p q : P} (h : p ⟶ q),
      (V ⊙ₗ m) ⊴ᵣ h ≫ (mid V m q).hom = (mid V m p).hom ≫ V ⊴ₗ (m ⊴ᵣ h) := fun V m _ _ h =>
    ((γ.hom.app V).app m).naturality h
  refine ⟨{
    middleAssocIso := mid
    middleAssocIso_hom_naturality := fun {V V' m m' p p'} f g h => ?_
    pentagon_left := fun V W m p => ?_
    pentagon_right := fun V m p q => ?_
    triangle_left := fun m p => ?_
    triangle_right := fun V m => ?_ }⟩
  · rw [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc, hm₃,
      reassoc_of% (hm₂ V' g p), reassoc_of% (hm₁ f m p),
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalLeftAction.actionHomRight_comp]
  · refine app_eq_of_unit (F := tensorRight W ⋙ L.flip.obj m ⋙ R.obj p)
      (G := L.flip.obj (W ⊙ₗ (m ⊙ᵣ p)))
      (((BrTensCat.vect k).isPrTensor.isCocontinuousBilinear_curriedTensor.2 W).comp k
        ((hL.2 _).comp k (hA.1 _)))
      (fun V => (αₗ V W m).hom ⊵ᵣ p ≫ (mid V (W ⊙ₗ m) p).hom ≫ V ⊴ₗ (mid W m p).hom)
      (fun V => (mid (V ⊗ W) m p).hom ≫ (αₗ V W (m ⊙ᵣ p)).hom)
      (fun {V V'} h => ?_) (fun {V V'} h => ?_) ?_ V
    · have e : ((h ▷ W) ⊵ₗ m) ⊵ᵣ p ≫ (αₗ V' W m).hom ⊵ᵣ p ≫ (mid V' (W ⊙ₗ m) p).hom ≫
          V' ⊴ₗ (mid W m p).hom = ((αₗ V W m).hom ⊵ᵣ p ≫ (mid V (W ⊙ₗ m) p).hom ≫
            V ⊴ₗ (mid W m p).hom) ≫ h ⊵ₗ (W ⊙ₗ (m ⊙ᵣ p)) := by
        rw [MonoidalLeftAction.whiskerRight_actionHomLeft,
          ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, MonoidalRightAction.comp_actionHomLeft_assoc,
          reassoc_of% (hm₁ h (W ⊙ₗ m) p), Category.assoc, Category.assoc,
          MonoidalLeftAction.action_exchange]
      exact e
    · have e : ((h ▷ W) ⊵ₗ m) ⊵ᵣ p ≫ (mid (V' ⊗ W) m p).hom ≫ (αₗ V' W (m ⊙ᵣ p)).hom =
          ((mid (V ⊗ W) m p).hom ≫ (αₗ V W (m ⊙ᵣ p)).hom) ≫ h ⊵ₗ (W ⊙ₗ (m ⊙ᵣ p)) := by
        rw [reassoc_of% (hm₁ (h ▷ W) m p), MonoidalLeftAction.whiskerRight_actionHomLeft]
        simp
      exact e
    · change (αₗ (𝟙_ _) W m).hom ⊵ᵣ p ≫ (mid (𝟙_ (ModuleCat.{u} k)) (W ⊙ₗ m) p).hom ≫
          𝟙_ (ModuleCat.{u} k) ⊴ₗ (mid W m p).hom =
        (mid (𝟙_ (ModuleCat.{u} k) ⊗ W) m p).hom ≫ (αₗ (𝟙_ _) W (m ⊙ᵣ p)).hom
      rw [hmid, Category.assoc, MonoidalLeftAction.actionUnitIso_inv_naturality,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalLeftAction.leftUnitor_actionHom,
        reassoc_of% (hm₁ (λ_ W).hom m p), MonoidalLeftAction.leftUnitor_actionHom, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
  · refine app_eq_of_unit (F := L.flip.obj m ⋙ R.obj (p ⊗ q))
      (G := L.flip.obj ((m ⊙ᵣ p) ⊙ᵣ q)) ((hL.2 _).comp k (hA.1 _))
      (fun V => (mid V m (p ⊗ q)).hom ≫ V ⊴ₗ (αᵣ m p q).hom)
      (fun V => (αᵣ (V ⊙ₗ m) p q).hom ≫ (mid V m p).hom ⊵ᵣ q ≫ (mid V (m ⊙ᵣ p) q).hom)
      (fun {V V'} h => ?_) (fun {V V'} h => ?_) ?_ V
    · have e : (h ⊵ₗ m) ⊵ᵣ (p ⊗ q) ≫ (mid V' m (p ⊗ q)).hom ≫ V' ⊴ₗ (αᵣ m p q).hom =
          ((mid V m (p ⊗ q)).hom ≫ V ⊴ₗ (αᵣ m p q).hom) ≫ h ⊵ₗ ((m ⊙ᵣ p) ⊙ᵣ q) := by
        rw [reassoc_of% (hm₁ h m (p ⊗ q)), Category.assoc, MonoidalLeftAction.action_exchange]
      exact e
    · have e : (h ⊵ₗ m) ⊵ᵣ (p ⊗ q) ≫ (αᵣ (V' ⊙ₗ m) p q).hom ≫ (mid V' m p).hom ⊵ᵣ q ≫
          (mid V' (m ⊙ᵣ p) q).hom = ((αᵣ (V ⊙ₗ m) p q).hom ≫ (mid V m p).hom ⊵ᵣ q ≫
            (mid V (m ⊙ᵣ p) q).hom) ≫ h ⊵ₗ ((m ⊙ᵣ p) ⊙ᵣ q) := by
        rw [MonoidalRightAction.actionHomLeft_tensor]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hm₁,
          MonoidalRightAction.comp_actionHomLeft_assoc, hm₁]
      exact e
    · change (mid (𝟙_ (ModuleCat.{u} k)) m (p ⊗ q)).hom ≫ 𝟙_ _ ⊴ₗ (αᵣ m p q).hom =
        (αᵣ (𝟙_ (ModuleCat.{u} k) ⊙ₗ m) p q).hom ≫ (mid (𝟙_ _) m p).hom ⊵ᵣ q ≫
          (mid (𝟙_ _) (m ⊙ᵣ p) q).hom
      rw [hmid, hmid, hmid, Category.assoc, MonoidalLeftAction.actionUnitIso_inv_naturality,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, MonoidalRightAction.actionHomLeft_tensor]
      simp
  · rw [hmid, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · refine app_eq_of_unit (F := L.flip.obj m ⋙ R.obj (𝟙_ P)) (G := L.flip.obj m)
      ((hL.2 _).comp k (hA.1 _))
      (fun V => (mid V m (𝟙_ P)).hom ≫ V ⊴ₗ (ρᵣ m).hom) (fun V => (ρᵣ (V ⊙ₗ m)).hom)
      (fun {V V'} h => ?_) (fun {V V'} h => ?_) ?_ V
    · have e : (h ⊵ₗ m) ⊵ᵣ 𝟙_ P ≫ (mid V' m (𝟙_ P)).hom ≫ V' ⊴ₗ (ρᵣ m).hom =
          ((mid V m (𝟙_ P)).hom ≫ V ⊴ₗ (ρᵣ m).hom) ≫ h ⊵ₗ m := by
        rw [reassoc_of% (hm₁ h m (𝟙_ P)), Category.assoc, MonoidalLeftAction.action_exchange]
      exact e
    · exact (MonoidalRightAction.actionUnitIso_hom_naturality (h ⊵ₗ m)).symm
    · change (mid (𝟙_ (ModuleCat.{u} k)) m (𝟙_ P)).hom ≫ 𝟙_ _ ⊴ₗ (ρᵣ m).hom = _
      rw [hmid, Category.assoc, MonoidalLeftAction.actionUnitIso_inv_naturality,
        ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Iso.hom_inv_id]
      exact Category.comp_id _

end BraidedDualizability.TensDual
