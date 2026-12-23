import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Transfer
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso

/-!
# Families on pure tensors descend along an invertible bimodule

Let `M` from `C` to `D` and `N` from `D` to `C` compose in both orders to the regular bimodules.
A family of isomorphisms between the pure tensors of `n` with the values of two module endofunctors
of `M`, linear in `n` and respecting the balancing, gives an isomorphism of the two endofunctors
that respects the action of `C`.

* `BraidedDualizability.Objects.exists_iso_of_pureTensors`: the descent.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace BraidedDualizability.Objects

open Canon

universe w v u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}
  (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
  (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)

include hT₁ hT₂

/-- Isomorphisms of pure tensors natural in both objects, linear in the first and compatible with
the balancing, come from an isomorphism of module endofunctors. -/
theorem exists_iso_of_pureTensors {F F' : M.carrier ⥤ M.carrier} [F.LeftLinear C.carrier]
    [F'.LeftLinear C.carrier]
    (τ : ∀ n s, (T₂.toFunctor.obj n).obj (F.obj s) ≅ (T₂.toFunctor.obj n).obj (F'.obj s))
    (hn : ∀ {n n' : N.carrier} (g : n ⟶ n') (s),
      (T₂.toFunctor.map g).app (F.obj s) ≫ (τ n' s).hom =
        (τ n s).hom ≫ (T₂.toFunctor.map g).app (F'.obj s))
    (hs : ∀ (n) {s s' : M.carrier} (g : s ⟶ s'),
      (T₂.toFunctor.obj n).map (F.map g) ≫ (τ n s').hom =
        (τ n s).hom ≫ (T₂.toFunctor.obj n).map (F'.map g))
    (hl : ∀ (y : D.carrier) (n s),
      y ◁ (τ n s).hom ≫ (T₂.leftIso y n (F'.obj s)).hom =
        (T₂.leftIso y n (F.obj s)).hom ≫ (τ (y ⊙ₗ n) s).hom)
    (hb : ∀ (n) (c : C.carrier) (s),
      (T₂.balance n c (F.obj s)).hom ≫ (T₂.toFunctor.obj n).map (μₗ F c s) ≫ (τ n (c ⊙ₗ s)).hom =
        (τ (n ⊙ᵣ c) s).hom ≫ (T₂.balance n c (F'.obj s)).hom ≫
          (T₂.toFunctor.obj n).map (μₗ F' c s)) :
    ∃ θ : F ≅ F', ∀ (c : C.carrier) (s : M.carrier),
      c ⊴ₗ θ.hom.app s ≫ μₗ F' c s = μₗ F c s ≫ θ.hom.app (c ⊙ₗ s) := by
  have := M.isLocallyPresentable
  choose H hH i₀ h₁ h₂ h₃ using fun m : M.carrier =>
    hT₂.exists_extension (valueAction hT₁ m) (isCocontinuousBilinear_valueAction hT₁ m)
  let i : ∀ (m : M.carrier) (n : N.carrier) (s : M.carrier),
      (H m).obj ((T₂.toFunctor.obj n).obj s) ≅ (T₁.toFunctor.obj m).obj n ⊙ₗ s := i₀
  have i₁ : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') (s),
      (H m).map ((T₂.toFunctor.map g).app s) ≫ (i m n' s).hom =
        (i m n s).hom ≫ (T₁.toFunctor.obj m).map g ⊵ₗ s := h₁
  have i₂ : ∀ (m : M.carrier) (n) {s s' : M.carrier} (g : s ⟶ s'),
      (H m).map ((T₂.toFunctor.obj n).map g) ≫ (i m n s').hom =
        (i m n s).hom ≫ (T₁.toFunctor.obj m).obj n ⊴ₗ g := h₂
  have i₃ : ∀ (m : M.carrier) (n) (c : C.carrier) (s),
      (H m).map (T₂.balance n c s).hom ≫ (i m n (c ⊙ₗ s)).hom =
        (i m (n ⊙ᵣ c) s).hom ≫ (T₁.rightIso m n c).inv ⊵ₗ s ≫ (αₗ _ c s).hom := h₃
  clear h₁ h₂ h₃
  let ψ : ∀ (m : M.carrier) (n : N.carrier) (s : M.carrier),
      (T₁.toFunctor.obj m).obj n ⊙ₗ F.obj s ≅ (T₁.toFunctor.obj m).obj n ⊙ₗ F'.obj s :=
    fun m n s => (i m n (F.obj s)).symm ≪≫ (H m).mapIso (τ n s) ≪≫ i m n (F'.obj s)
  have key : ∀ m n s, (H m).map (τ n s).hom ≫ (i m n (F'.obj s)).hom =
      (i m n (F.obj s)).hom ≫ (ψ m n s).hom := fun m n s => by simp [ψ]
  -- naturality in the first object
  have hm : ∀ {m m' : M.carrier} (f : m ⟶ m'), ∃ η : H m ⟶ H m',
      ∀ n s, η.app ((T₂.toFunctor.obj n).obj s) ≫ (i m' n s).hom =
        (i m n s).hom ≫ (T₁.toFunctor.map f).app n ⊵ₗ s := fun {m m'} f => by
    obtain ⟨η, hη⟩ := hT₂.exists_natTrans (hH m) (hH m')
      (fun n s => (i m n s).hom ≫ (T₁.toFunctor.map f).app n ⊵ₗ s ≫ (i m' n s).inv)
      (fun {n n'} g s => by
        rw [← cancel_mono (i m' n' s).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, i₁, reassoc_of% i₁ m g s,
          Iso.inv_hom_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft, NatTrans.naturality])
      (fun n {s s'} g => by
        rw [← cancel_mono (i m' n s').hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, i₂, reassoc_of% i₂ m n g,
          Iso.inv_hom_id_assoc, MonoidalLeftAction.action_exchange])
      (fun n c s => by
        have e : (T₁.rightIso m n c).inv ≫ (T₁.toFunctor.map f).app n ▷ c =
            (T₁.toFunctor.map f).app (n ⊙ᵣ c) ≫ (T₁.rightIso m' n c).inv := by
          rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
          exact T₁.rightIso_naturality_left f n c
        rw [← cancel_mono (i m' n (c ⊙ₗ s)).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, i₃, reassoc_of% i₃ m n c s,
          Iso.inv_hom_id_assoc]
        rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← e,
          MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
        simp)
    exact ⟨η, fun n s => by simp [hη]⟩
  -- the balancing over `D`
  have hy : ∀ (m : M.carrier) (y : D.carrier),
      ∃ η : ∀ x : D.carrier, (H (m ⊙ᵣ y)).obj x ⟶ (H m).obj (y ⊗ x),
      (∀ {x x' : D.carrier} (u : x ⟶ x'),
        (H (m ⊙ᵣ y)).map u ≫ η x' = η x ≫ (H m).map (y ◁ u)) ∧
      ∀ n s, η ((T₂.toFunctor.obj n).obj s) ≫ (H m).map (T₂.leftIso y n s).hom ≫
          (i m (y ⊙ₗ n) s).hom =
        (i (m ⊙ᵣ y) n s).hom ≫ (T₁.balance m y n).hom ⊵ₗ s := fun m y => by
    obtain ⟨η, hη⟩ := hT₂.exists_natTrans (hH (m ⊙ᵣ y))
      ((D.isCocontinuousLinear_tensorLeft y).comp (hH m))
      (fun n s => (i (m ⊙ᵣ y) n s).hom ≫ (T₁.balance m y n).hom ⊵ₗ s ≫
        (i m (y ⊙ₗ n) s).inv ≫ (H m).map (T₂.leftIso y n s).inv)
      (fun {n n'} g s => by
        change _ = _ ≫ (H m).map (y ◁ (T₂.toFunctor.map g).app s)
        rw [← cancel_mono ((H m).map (T₂.leftIso y n' s).hom ≫ (i m (y ⊙ₗ n') s).hom)]
        simp only [Category.assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id, ← Functor.map_comp_assoc,
          reassoc_of% i₁ (m ⊙ᵣ y) g s]
        erw [T₂.leftIso_naturality_middle y g s]
        simp only [Iso.inv_hom_id_assoc, i₁, ← MonoidalLeftAction.comp_actionHomLeft,
          T₁.balance_naturality_right])
      (fun n {s s'} g => by
        change _ = _ ≫ (H m).map (y ◁ (T₂.toFunctor.obj n).map g)
        rw [← cancel_mono ((H m).map (T₂.leftIso y n s').hom ≫ (i m (y ⊙ₗ n) s').hom)]
        simp only [Category.assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id, ← Functor.map_comp_assoc,
          reassoc_of% i₂ (m ⊙ᵣ y) n g]
        erw [T₂.leftIso_naturality_right y n g]
        simp only [Iso.inv_hom_id_assoc, i₂, MonoidalLeftAction.action_exchange])
      (fun n c s => by
        have e : (T₁.balance m y (n ⊙ᵣ c)).hom ≫
            (T₁.toFunctor.obj m).map (BimoduleCategory.middle k y n c).inv ≫
              (T₁.rightIso m (y ⊙ₗ n) c).inv =
            (T₁.rightIso (m ⊙ᵣ y) n c).inv ≫ (T₁.balance m y n).hom ▷ c := by
          rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq,
            Category.assoc]
          exact (T₁.rightIso_balance m y n c).symm
        change _ = _ ≫ (H m).map (y ◁ (T₂.balance n c s).hom)
        rw [← cancel_mono ((H m).map (T₂.leftIso y n (c ⊙ₗ s)).hom ≫
          (i m (y ⊙ₗ n) (c ⊙ₗ s)).hom)]
        simp only [Category.assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id, ← Functor.map_comp_assoc,
          reassoc_of% i₃ (m ⊙ᵣ y) n c s]
        erw [T₂.leftIso_balance y n c s]
        simp only [Iso.inv_hom_id_assoc, Functor.map_comp, Category.assoc, i₃,
          reassoc_of% i₁ m]
        rw [← MonoidalLeftAction.comp_actionHomLeft_assoc,
          ← MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc, e,
          MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
        simp)
    refine ⟨fun x => η.app x, fun u => η.naturality u, fun n s => ?_⟩
    change η.app _ ≫ _ = _
    rw [hη]
    simp
  -- the action of `C`
  have hc : ∀ (c : C.carrier) (m : M.carrier),
      ∃ η : ∀ x : D.carrier, (H (c ⊙ₗ m)).obj x ⟶ c ⊙ₗ (H m).obj x,
      (∀ {x x' : D.carrier} (u : x ⟶ x'),
        (H (c ⊙ₗ m)).map u ≫ η x' = η x ≫ c ⊴ₗ (H m).map u) ∧
      ∀ n s, η ((T₂.toFunctor.obj n).obj s) ≫ c ⊴ₗ (i m n s).hom =
        (i (c ⊙ₗ m) n s).hom ≫ (T₁.leftIso c m n).inv ⊵ₗ s ≫ (αₗ c _ s).hom := fun c m => by
    obtain ⟨η, hη⟩ := hT₂.exists_natTrans (hH (c ⊙ₗ m))
      ((hH m).comp (M.isCocontinuousLinear_left c))
      (fun n s => (i (c ⊙ₗ m) n s).hom ≫ (T₁.leftIso c m n).inv ⊵ₗ s ≫ (αₗ c _ s).hom ≫
        c ⊴ₗ (i m n s).inv)
      (fun {n n'} g s => by
        change (H (c ⊙ₗ m)).map ((T₂.toFunctor.map g).app s) ≫
          ((i (c ⊙ₗ m) n' s).hom ≫ (T₁.leftIso c m n').inv ⊵ₗ s ≫ (αₗ c _ s).hom ≫
          c ⊴ₗ (i m n' s).inv) =
          ((i (c ⊙ₗ m) n s).hom ≫ (T₁.leftIso c m n).inv ⊵ₗ s ≫ (αₗ c _ s).hom ≫
          c ⊴ₗ (i m n s).inv) ≫ c ⊴ₗ (H m).map ((T₂.toFunctor.map g).app s)
        refine (cancel_mono (c ⊴ₗ (i m n' s).hom)).1 ?_
        simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
          MonoidalLeftAction.actionHomRight_id, Category.comp_id, i₁,
          reassoc_of% i₁ (c ⊙ₗ m) g s, Iso.inv_hom_id_assoc]
        have e : (T₁.toFunctor.obj (c ⊙ₗ m)).map g ≫ (T₁.leftIso c m n').inv =
            (T₁.leftIso c m n).inv ≫ c ◁ (T₁.toFunctor.obj m).map g := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          exact (T₁.leftIso_naturality_right c m g).symm
        rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, e,
          MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
        simp [MonoidalLeftAction.whiskerLeft_actionHomLeft])
      (fun n {s s'} g => by
        change (H (c ⊙ₗ m)).map ((T₂.toFunctor.obj n).map g) ≫
          ((i (c ⊙ₗ m) n s').hom ≫ (T₁.leftIso c m n).inv ⊵ₗ s' ≫ (αₗ c _ s').hom ≫
          c ⊴ₗ (i m n s').inv) =
          ((i (c ⊙ₗ m) n s).hom ≫ (T₁.leftIso c m n).inv ⊵ₗ s ≫ (αₗ c _ s).hom ≫
          c ⊴ₗ (i m n s).inv) ≫ c ⊴ₗ (H m).map ((T₂.toFunctor.obj n).map g)
        refine (cancel_mono (c ⊴ₗ (i m n s').hom)).1 ?_
        simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
          MonoidalLeftAction.actionHomRight_id, Category.comp_id, i₂,
          reassoc_of% i₂ (c ⊙ₗ m) n g, Iso.inv_hom_id_assoc]
        rw [MonoidalLeftAction.action_exchange_assoc]
        simp)
      (fun n a s => by
        change (H (c ⊙ₗ m)).map (T₂.balance n a s).hom ≫
          ((i (c ⊙ₗ m) n (a ⊙ₗ s)).hom ≫ (T₁.leftIso c m n).inv ⊵ₗ (a ⊙ₗ s) ≫
            (αₗ c _ (a ⊙ₗ s)).hom ≫
          c ⊴ₗ (i m n (a ⊙ₗ s)).inv) =
          ((i (c ⊙ₗ m) (n ⊙ᵣ a) s).hom ≫ (T₁.leftIso c m (n ⊙ᵣ a)).inv ⊵ₗ s ≫ (αₗ c _ s).hom ≫
          c ⊴ₗ (i m (n ⊙ᵣ a) s).inv) ≫ c ⊴ₗ (H m).map (T₂.balance n a s).hom
        refine (cancel_mono (c ⊴ₗ (i m n (a ⊙ₗ s)).hom)).1 ?_
        simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
          MonoidalLeftAction.actionHomRight_id, Category.comp_id, i₃,
          reassoc_of% i₃ (c ⊙ₗ m) n a s, Iso.inv_hom_id_assoc]
        have e : (T₁.rightIso (c ⊙ₗ m) n a).inv ≫ (T₁.leftIso c m n).inv ▷ a ≫
            (α_ c ((T₁.toFunctor.obj m).obj n) a).hom =
            (T₁.leftIso c m (n ⊙ᵣ a)).inv ≫ c ◁ (T₁.rightIso m n a).inv := by
          rw [Iso.inv_comp_eq, ← cancel_mono (c ◁ (T₁.rightIso m n a).hom ≫
            (T₁.leftIso c m (n ⊙ᵣ a)).hom)]
          simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
          have h := T₁.leftIso_rightIso c m n a
          change _ = (α_ c ((T₁.toFunctor.obj m).obj n) a).hom ≫ _ at h
          erw [← h]
          simp
        have e' := congrArg (fun f => f ⊵ₗ s) e
        simp only [MonoidalLeftAction.comp_actionHomLeft,
          MonoidalLeftAction.whiskerLeft_actionHomLeft] at e'
        congr 1
        simp only [MonoidalLeftAction.actionHomLeft_action, MonoidalLeftAction.actionHomRight_comp,
          Category.assoc, Iso.hom_inv_id_assoc]
        erw [← MonoidalLeftAction.associator_actionHom]
        rw [reassoc_of% e']
        simp)
    refine ⟨fun x => η.app x, fun u => η.naturality u, fun n s => ?_⟩
    change η.app _ ≫ _ = _
    rw [hη]
    erw [Category.assoc, Category.assoc, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  -- the descended transformations
  have hα : ∀ s, ∃ α : MonoidalLeftAction.actionRight C.carrier (F.obj s) ≅
      MonoidalLeftAction.actionRight C.carrier (F'.obj s),
      ∀ m n, α.hom.app ((T₁.toFunctor.obj m).obj n) = (ψ m n s).hom := fun s => by
    refine hT₁.exists_natIso (M.isCocontinuousLinear_left' _) (M.isCocontinuousLinear_left' _)
      (fun m n => (ψ m n s).hom) (fun f n => ?_) (fun m {n n'} g => ?_) (fun m y n => ?_)
      (fun m n => (ψ m n s).isIso_hom)
    · obtain ⟨η, hη⟩ := hm f
      change (T₁.toFunctor.map f).app n ⊵ₗ F.obj s ≫ (ψ _ n s).hom =
        (ψ _ n s).hom ≫ (T₁.toFunctor.map f).app n ⊵ₗ F'.obj s
      rw [← cancel_epi (i _ n (F.obj s)).hom, ← reassoc_of% hη, ← key, ← reassoc_of% key,
        ← hη, NatTrans.naturality_assoc]
    · change (T₁.toFunctor.obj m).map g ⊵ₗ F.obj s ≫ (ψ m n' s).hom =
        (ψ m n s).hom ≫ (T₁.toFunctor.obj m).map g ⊵ₗ F'.obj s
      rw [← cancel_epi (i m n (F.obj s)).hom, ← reassoc_of% i₁ m g, ← key, ← reassoc_of% key,
        ← i₁, ← Functor.map_comp_assoc, hn, Functor.map_comp_assoc]
    · obtain ⟨η, hn', hη⟩ := hy m y
      change (T₁.balance m y n).hom ⊵ₗ F.obj s ≫ (ψ m (y ⊙ₗ n) s).hom =
        (ψ (m ⊙ᵣ y) n s).hom ≫ (T₁.balance m y n).hom ⊵ₗ F'.obj s
      rw [← cancel_epi (i (m ⊙ᵣ y) n (F.obj s)).hom, ← reassoc_of% hη, ← key,
        ← reassoc_of% key, ← hη, ← Functor.map_comp_assoc, ← hl, Functor.map_comp_assoc]
      rw [reassoc_of% hn']
  choose α hα₀ using hα
  let a : ∀ (s : M.carrier) (x : C.carrier), x ⊙ₗ F.obj s ⟶ x ⊙ₗ F'.obj s :=
    fun s x => (α s).hom.app x
  have hα : ∀ s m n, a s ((T₁.toFunctor.obj m).obj n) = (ψ m n s).hom := hα₀
  have hnatα : ∀ s {x x' : C.carrier} (u : x ⟶ x'),
      u ⊵ₗ F.obj s ≫ a s x' = a s x ≫ u ⊵ₗ F'.obj s :=
    fun s _ _ u => (α s).hom.naturality u
  have hlin : ∀ s (c x : C.carrier), a s (c ⊗ x) =
      (αₗ c x _).hom ≫ c ⊴ₗ a s x ≫ (αₗ c x _).inv := fun s c x => by
    refine hT₁.hom_ext ((C.isCocontinuousLinear_tensorLeft c).comp (M.isCocontinuousLinear_left' _))
      ((C.isCocontinuousLinear_tensorLeft c).comp (M.isCocontinuousLinear_left' _))
      (fun x => a s (c ⊗ x))
      (fun x => (αₗ c x _).hom ≫ c ⊴ₗ a s x ≫ (αₗ c x _).inv)
      (fun u => hnatα s (c ◁ u)) (fun {x x'} u => ?_) (fun m n => ?_) x
    · change (c ◁ u) ⊵ₗ F.obj s ≫ (αₗ c x' _).hom ≫ c ⊴ₗ a s x' ≫ (αₗ c x' _).inv =
        ((αₗ c x _).hom ≫ c ⊴ₗ a s x ≫ (αₗ c x _).inv) ≫ (c ◁ u) ⊵ₗ F'.obj s
      simp only [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc,
        ← MonoidalLeftAction.actionHomRight_comp_assoc, hnatα]
    · obtain ⟨η, hn', hη⟩ := hc c m
      have h := hnatα s (T₁.leftIso c m n).inv
      rw [hα] at h
      have e : (T₁.leftIso c m n).inv ⊵ₗ F.obj s ≫ (αₗ c _ (F.obj s)).hom ≫ c ⊴ₗ (ψ m n s).hom =
          (ψ (c ⊙ₗ m) n s).hom ≫ (T₁.leftIso c m n).inv ⊵ₗ F'.obj s ≫
            (αₗ c _ (F'.obj s)).hom := by
        rw [← cancel_epi (i (c ⊙ₗ m) n (F.obj s)).hom, ← reassoc_of% hη, ← reassoc_of% key,
          ← hη, ← MonoidalLeftAction.actionHomRight_comp, ← key,
          MonoidalLeftAction.actionHomRight_comp]
        rw [reassoc_of% hn']
      have := MonoidalLeftAction.isIso_actionHomLeft (T₁.leftIso c m n).inv (F.obj s)
      refine (cancel_epi ((T₁.leftIso c m n).inv ⊵ₗ F.obj s)).1 (h.trans ?_)
      change (ψ (c ⊙ₗ m) n s).hom ≫ (T₁.leftIso c m n).inv ⊵ₗ F'.obj s =
        (T₁.leftIso c m n).inv ⊵ₗ F.obj s ≫ (αₗ c _ (F.obj s)).hom ≫
          c ⊴ₗ a s _ ≫ (αₗ c _ (F'.obj s)).inv
      rw [hα, reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
  have hnat : ∀ {s s' : M.carrier} (g : s ⟶ s') (x : C.carrier),
      x ⊴ₗ F.map g ≫ a s' x = a s x ≫ x ⊴ₗ F'.map g := fun {s s'} g x => by
    refine hT₁.hom_ext (M.isCocontinuousLinear_left' _) (M.isCocontinuousLinear_left' _)
      (fun x => x ⊴ₗ F.map g ≫ a s' x) (fun x => a s x ≫ x ⊴ₗ F'.map g)
      (fun {x x'} u => ?_) (fun {x x'} u => ?_) (fun m n => ?_) x
    · change u ⊵ₗ F.obj s ≫ x' ⊴ₗ F.map g ≫ a s' x' =
        (x ⊴ₗ F.map g ≫ a s' x) ≫ u ⊵ₗ F'.obj s'
      rw [← MonoidalLeftAction.action_exchange_assoc, hnatα, Category.assoc]
    · change u ⊵ₗ F.obj s ≫ a s x' ≫ x' ⊴ₗ F'.map g =
        (a s x ≫ x ⊴ₗ F'.map g) ≫ u ⊵ₗ F'.obj s'
      rw [reassoc_of% hnatα s u, Category.assoc, MonoidalLeftAction.action_exchange]
    · change (T₁.toFunctor.obj m).obj n ⊴ₗ F.map g ≫ a s' _ =
        a s _ ≫ (T₁.toFunctor.obj m).obj n ⊴ₗ F'.map g
      rw [hα, hα, ← cancel_epi (i m n (F.obj s)).hom, ← reassoc_of% i₂ m n (F.map g), ← key,
        ← reassoc_of% key, ← i₂, ← Functor.map_comp_assoc, hs, Functor.map_comp_assoc]
  have hμ : ∀ (c : C.carrier) s (x : C.carrier),
      x ⊴ₗ μₗ F c s ≫ a (c ⊙ₗ s) x =
        (αₗ x c _).inv ≫ a s (x ⊗ c) ≫ (αₗ x c _).hom ≫ x ⊴ₗ μₗ F' c s := fun c s x => by
    refine hT₁.hom_ext (M.isCocontinuousLinear_left' _) (M.isCocontinuousLinear_left' _)
      (fun x => x ⊴ₗ μₗ F c s ≫ a (c ⊙ₗ s) x)
      (fun x => (αₗ x c _).inv ≫ a s (x ⊗ c) ≫ (αₗ x c _).hom ≫ x ⊴ₗ μₗ F' c s)
      (fun {x x'} u => ?_) (fun {x x'} u => ?_) (fun m n => ?_) x
    · change u ⊵ₗ (c ⊙ₗ F.obj s) ≫ x' ⊴ₗ μₗ F c s ≫ a (c ⊙ₗ s) x' =
        (x ⊴ₗ μₗ F c s ≫ a (c ⊙ₗ s) x) ≫ u ⊵ₗ F'.obj (c ⊙ₗ s)
      rw [← MonoidalLeftAction.action_exchange_assoc, hnatα, Category.assoc]
    · change u ⊵ₗ (c ⊙ₗ F.obj s) ≫
          (αₗ x' c _).inv ≫ a s (x' ⊗ c) ≫ (αₗ x' c _).hom ≫ x' ⊴ₗ μₗ F' c s =
        ((αₗ x c _).inv ≫ a s (x ⊗ c) ≫ (αₗ x c _).hom ≫ x ⊴ₗ μₗ F' c s) ≫
          u ⊵ₗ F'.obj (c ⊙ₗ s)
      simp only [Category.assoc, MonoidalLeftAction.action_exchange,
        MonoidalLeftAction.actionHomLeft_action, Iso.hom_inv_id_assoc,
        reassoc_of% hnatα s (u ▷ c)]
    · have h := hnatα s (T₁.rightIso m n c).inv
      rw [hα] at h
      have := MonoidalLeftAction.isIso_actionHomLeft (T₁.rightIso m n c).inv (F.obj s)
      change (T₁.toFunctor.obj m).obj n ⊴ₗ μₗ F c s ≫ a (c ⊙ₗ s) _ =
        (αₗ _ c _).inv ≫ a s ((T₁.toFunctor.obj m).obj n ⊗ c) ≫ (αₗ _ c _).hom ≫
          (T₁.toFunctor.obj m).obj n ⊴ₗ μₗ F' c s
      rw [hα, ← cancel_epi ((T₁.rightIso m n c).inv ⊵ₗ F.obj s ≫ (αₗ _ c (F.obj s)).hom)]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      erw [reassoc_of% h]
      rw [← cancel_epi (i m (n ⊙ᵣ c) (F.obj s)).hom, ← reassoc_of% i₃, ← reassoc_of% key,
        ← reassoc_of% i₃, ← i₂, ← reassoc_of% i₂, ← key, ← Functor.map_comp_assoc,
        ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      exact congrArg (fun f => (H m).map f ≫ _) ((Category.assoc _ _ _).trans
        ((hb n c s).trans (Category.assoc _ _ _).symm))
  let θ : ∀ s, F.obj s ≅ F'.obj s := fun s => (λₗ _).symm ≪≫ (α s).app (𝟙_ C.carrier) ≪≫ λₗ _
  have hθ₁ : ∀ s, (θ s).hom = (λₗ (F.obj s)).inv ≫ a s (𝟙_ C.carrier) ≫ (λₗ (F'.obj s)).hom :=
    fun s => rfl
  have hθ : ∀ s (c : C.carrier), c ⊴ₗ (θ s).hom = a s c := fun s c => by
    refine (cancel_epi ((ρ_ c).hom ⊵ₗ F.obj s)).1 ?_
    rw [hnatα, hlin, MonoidalLeftAction.rightUnitor_actionHom,
      MonoidalLeftAction.rightUnitor_actionHom, hθ₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.hom_inv_id_assoc]
  refine ⟨NatIso.ofComponents θ fun {s s'} g => ?_, fun c s => ?_⟩
  · rw [hθ₁, hθ₁]
    simp only [Category.assoc, ← MonoidalLeftAction.actionUnitIso_inv_naturality_assoc,
      reassoc_of% hnat g, MonoidalLeftAction.actionUnitIso_hom_naturality]
  · change c ⊴ₗ (θ s).hom ≫ μₗ F' c s = μₗ F c s ≫ (θ (c ⊙ₗ s)).hom
    rw [hθ, hθ₁, ← MonoidalLeftAction.actionUnitIso_inv_naturality_assoc, reassoc_of% hμ,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality]
    have h := hnatα s (λ_ c).hom
    rw [MonoidalLeftAction.leftUnitor_actionHom, MonoidalLeftAction.leftUnitor_actionHom] at h
    rw [← cancel_epi ((αₗ (𝟙_ C.carrier) c (F.obj s)).hom ≫ (λₗ (c ⊙ₗ F.obj s)).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at h ⊢
    rw [reassoc_of% h]

end BraidedDualizability.Objects
