import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.CompositeTransfer
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAction

/-!
# Central functors seen along an invertible bimodule

Let bimodules `M` from `C` to `D` and `N` from `D` to `C` compose in both orders to the regular
ones. Morphisms of `M` are detected by their images in the composite `D`, and for a centred
structure on `M` the central functor to `C` is bijective on morphisms wherever the one to `D` is.

* `BraidedDualizability.Objects.eq_of_whisker`: morphisms of `M` are detected in `D`.
* `BraidedDualizability.Objects.bijective_map_of_centred`: full faithfulness passes along `M`.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.Objects

open Canon

universe w v u v₁ u₁

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}

/-- Acting on `M` by the value of a composite at a fixed object `m` and a varying one: a functor
balanced over `C`, cocontinuous in each variable. -/
noncomputable def valueAction
    (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct) (m : M.carrier) :
    BalancedFunctor k C.carrier N.carrier M.carrier M.carrier where
  toFunctor := T₁.toFunctor.obj m ⋙ MonoidalLeftAction.curriedAction C.carrier M.carrier
  rightExactLinear_left n := (M.isCocontinuousLinear_left _).isRightExactLinear
  rightExactLinear_right s :=
    ((hT₁.isCocontinuousBilinear.cocontinuousLinear_left m).comp
      (M.isCocontinuousLinear_left' s)).isRightExactLinear
  balance n c s :=
    ((MonoidalLeftAction.actionRight C.carrier s).mapIso (T₁.rightIso m n c).symm) ≪≫
      αₗ ((T₁.toFunctor.obj m).obj n) c s
  balance_naturality_left {n n'} f c s := by
    have h := T₁.rightIso_naturality_middle m f c
    change (T₁.toFunctor.obj m).map (f ⊵ᵣ c) ⊵ₗ s ≫ (T₁.rightIso m n' c).inv ⊵ₗ s ≫ (αₗ _ c s).hom =
      ((T₁.rightIso m n c).inv ⊵ₗ s ≫ (αₗ _ c s).hom) ≫ (T₁.toFunctor.obj m).map f ⊵ₗ (c ⊙ₗ s)
    have h' : (T₁.toFunctor.obj m).map (f ⊵ᵣ c) ≫ (T₁.rightIso m n' c).inv =
        (T₁.rightIso m n c).inv ≫ (T₁.toFunctor.obj m).map f ▷ c := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact h.symm
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h']
    simp
  balance_naturality_middle n {c c'} g s := by
    have h : (T₁.toFunctor.obj m).map (n ⊴ᵣ g) ≫ (T₁.rightIso m n c').inv =
        (T₁.rightIso m n c).inv ≫ (T₁.toFunctor.obj m).obj n ◁ g := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (T₁.rightIso_naturality_right m n g).symm
    change (T₁.toFunctor.obj m).map (n ⊴ᵣ g) ⊵ₗ s ≫ (T₁.rightIso m n c').inv ⊵ₗ s ≫ (αₗ _ c' s).hom
      = ((T₁.rightIso m n c).inv ⊵ₗ s ≫ (αₗ _ c s).hom) ≫ _ ⊴ₗ (g ⊵ₗ s)
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h]
    simp
  balance_naturality_right n c {s s'} g := by
    change (T₁.toFunctor.obj m).obj (n ⊙ᵣ c) ⊴ₗ g ≫ (T₁.rightIso m n c).inv ⊵ₗ s' ≫
        (αₗ _ c s').hom = ((T₁.rightIso m n c).inv ⊵ₗ s ≫ (αₗ _ c s).hom) ≫ _ ⊴ₗ (c ⊴ₗ g)
    rw [MonoidalLeftAction.action_exchange_assoc]
    simp
  pentagon n c c' s := by
    have h : (T₁.rightIso m n (c ⊗ c')).inv ≫ (α_ _ c c').inv =
        (T₁.toFunctor.obj m).map (αᵣ n c c').hom ≫ (T₁.rightIso m (n ⊙ᵣ c) c').inv ≫
          (T₁.rightIso m n c).inv ▷ c' := by
      rw [← cancel_mono ((T₁.rightIso m n c).hom ▷ c' ≫ (T₁.rightIso m (n ⊙ᵣ c) c').hom)]
      simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
      rw [Iso.inv_comp_eq]
      exact (T₁.rightIso_assoc m n c c').symm
    change ((T₁.rightIso m n (c ⊗ c')).inv ⊵ₗ s ≫ (αₗ _ (c ⊗ c') s).hom) ≫
        _ ⊴ₗ (αₗ c c' s).hom =
      (T₁.toFunctor.obj m).map (αᵣ n c c').hom ⊵ₗ s ≫
        ((T₁.rightIso m (n ⊙ᵣ c) c').inv ⊵ₗ s ≫ (αₗ _ c' s).hom) ≫
          (T₁.rightIso m n c).inv ⊵ₗ (c' ⊙ₗ s) ≫ (αₗ _ c (c' ⊙ₗ s)).hom
    simp only [Category.assoc, MonoidalLeftAction.actionHomLeft_action,
      Iso.hom_inv_id_assoc]
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc, ← h]
    simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
    refine congrArg ((T₁.rightIso m n (c ⊗ c')).inv ⊵ₗ s ≫ ·) ?_
    change _ = _ ≫ (αₗ (((T₁.toFunctor.obj m).obj n) ⊗ c) c' s).hom ≫ _
    rw [← MonoidalLeftAction.associator_actionHom ((T₁.toFunctor.obj m).obj n) c c' s,
      MonoidalLeftAction.inv_hom_actionHomLeft_assoc]
  triangle n s := by
    have h : (T₁.rightIso m n (𝟙_ C.carrier)).inv ≫ (ρ_ _).hom =
        (T₁.toFunctor.obj m).map (ρᵣ n).hom := by
      rw [Iso.inv_comp_eq]
      exact (T₁.rightIso_unit m n).symm
    change ((T₁.rightIso m n (𝟙_ _)).inv ⊵ₗ s ≫ (αₗ _ (𝟙_ C.carrier) s).hom) ≫
      _ ⊴ₗ (λₗ s).hom = (T₁.toFunctor.obj m).map (ρᵣ n).hom ⊵ₗ s
    rw [← h, MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.rightUnitor_actionHom,
      Category.assoc]

/-- Acting by values of a composite is cocontinuous in each variable. -/
theorem isCocontinuousBilinear_valueAction
    (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct) (m : M.carrier) :
    IsCocontinuousBilinear k (valueAction hT₁ m).toFunctor where
  cocontinuousLinear_left n := M.isCocontinuousLinear_left ((T₁.toFunctor.obj m).obj n)
  cocontinuousLinear_right s :=
    (hT₁.isCocontinuousBilinear.cocontinuousLinear_left m).comp (M.isCocontinuousLinear_left' s)

/-- Morphisms of `M` with the same images in the composite `D` are equal. -/
theorem eq_of_whisker (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct) {s s' : M.carrier}
    {φ ψ : s ⟶ s'} (h : ∀ n, (T₂.toFunctor.obj n).map φ = (T₂.toFunctor.obj n).map ψ) :
    φ = ψ := by
  have := M.isLocallyPresentable
  have hmn : ∀ m n, (T₁.toFunctor.obj m).obj n ⊴ₗ φ = (T₁.toFunctor.obj m).obj n ⊴ₗ ψ := by
    intro m n
    obtain ⟨H, -, i, -, hi, -⟩ := hT₂.exists_extension (valueAction hT₁ m)
      (isCocontinuousBilinear_valueAction hT₁ m)
    have e := hi n φ
    rw [h n, hi n ψ] at e
    exact ((cancel_epi (i n s).hom).1 e).symm
  have h1 := hT₁.hom_ext (M.isCocontinuousLinear_left' s) (M.isCocontinuousLinear_left' s')
    (fun c => c ⊴ₗ φ) (fun c => c ⊴ₗ ψ)
    (fun u => (MonoidalLeftAction.action_exchange u φ).symm)
    (fun u => (MonoidalLeftAction.action_exchange u ψ).symm) hmn (𝟙_ C.carrier)
  simp only [MonoidalLeftAction.unit_actionHomRight] at h1
  exact (cancel_mono (λₗ[C.carrier] s').inv).1 ((cancel_epi (λₗ[C.carrier] s).hom).1 h1)

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {F : A ⥤ DrinfeldCenter C.carrier} [F.Monoidal]
  {G : A ⥤ DrinfeldCenter D.carrier} [G.Monoidal]
  (η : CenteredStructure k F G M.carrier)

include η in
/-- A centred structure on a bimodule which is invertible up to composites carries full
faithfulness of the central functor to `D` to the one to `C`. -/
theorem bijective_map_of_centred (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct) {a a' : A}
    (hG : Function.Bijective fun h : a ⟶ a' => G.map h) :
    Function.Bijective fun h : a ⟶ a' => F.map h := by
  refine ⟨fun h h' hh => hG.1 (DrinfeldCenter.hom_ext ?_), fun f => ?_⟩
  · refine (BimoduleBalancedFunctor.Represents.actionHomRight (G.map h).f).unique hT₂ ?_
    have e : (fun m : M.carrier => m ⊴ᵣ (G.map h).f) = fun m => m ⊴ᵣ (G.map h').f := by
      funext m
      rw [← cancel_epi (η.iso a m).hom, ← η.naturality_left h m, ← η.naturality_left h' m]
      exact congrArg (fun t : F.obj a ⟶ F.obj a' => t.f ⊵ₗ m ≫ (η.iso a' m).hom) hh
    rw [e]
    exact .actionHomRight _
  have := C.isLocallyPresentable
  let θ : ∀ m : M.carrier, m ⊙ᵣ (G.obj a).1 ⟶ m ⊙ᵣ (G.obj a').1 := fun m =>
    (η.iso a m).inv ≫ f.f ⊵ₗ m ≫ (η.iso a' m).hom
  have hn : ∀ {m m' : M.carrier} (g : m ⟶ m'),
      g ⊵ᵣ (G.obj a).1 ≫ θ m' = θ m ≫ g ⊵ᵣ (G.obj a').1 := fun {m m'} g => by
    simp only [θ, Category.assoc, ← η.naturality_right]
    rw [← cancel_epi (η.iso a m).hom, ← reassoc_of% η.naturality_right a g]
    simp only [Iso.hom_inv_id_assoc]
    rw [MonoidalLeftAction.action_exchange_assoc]
  have hl : ∀ (c : C.carrier) (m : M.carrier),
      θ (c ⊙ₗ m) ≫ (BimoduleCategory.middle k c m (G.obj a').1).hom =
        (BimoduleCategory.middle k c m (G.obj a).1).hom ≫ c ⊴ₗ θ m := fun c m => by
    simp only [θ, Category.assoc]
    rw [Iso.inv_comp_eq, η.iso_left_action a c m, η.iso_left_action a' c m]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
      MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_hom_inv_assoc,
      MonoidalLeftAction.actionHomLeft_action, Iso.hom_inv_id_assoc]
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, f.comm c]
    simp [MonoidalLeftAction.whiskerLeft_actionHomLeft]
  have hc : ∀ (m : M.carrier) (y : D.carrier),
      θ m ⊵ᵣ y ≫ (αᵣ m (G.obj a').1 y).inv ≫ m ⊴ᵣ ((G.obj a').2.β y).hom ≫
          (αᵣ m y (G.obj a').1).hom =
        (αᵣ m (G.obj a).1 y).inv ≫ m ⊴ᵣ ((G.obj a).2.β y).hom ≫ (αᵣ m y (G.obj a).1).hom ≫
          θ (m ⊙ᵣ y) := fun m y => by
    have e := η.iso_right_action a m y
    have e' := η.iso_right_action a' m y
    have hm := BimoduleCategory.middle_naturality_left (k := k) f.f m y
    rw [← cancel_epi ((BimoduleCategory.middle k (F.obj a).1 m y).inv ≫
      (η.iso a m).hom ⊵ᵣ y)]
    simp only [θ, Category.assoc, MonoidalRightAction.comp_actionHomLeft,
      MonoidalRightAction.hom_inv_actionHomLeft_assoc]
    rw [← reassoc_of% e, Iso.hom_inv_id_assoc, e', Iso.inv_comp_eq, ← reassoc_of% hm,
      Iso.hom_inv_id_assoc]
  obtain ⟨g, hg⟩ := BimoduleBalancedFunctor.exists_represents hT₂ θ hn hl
  obtain ⟨h, hh⟩ := hG.2 ⟨g, fun y => hg.crossing hT₂ _ _ fun m => hc m y⟩
  have hg' : (G.map h).f = g := congrArg (fun t => t.f) hh
  have hθ : ∀ m, θ m = m ⊴ᵣ g := fun m => eq_of_whisker hT₁ hT₂ fun n =>
    (cancel_epi (T₂.rightIso n m (G.obj a).1).hom).1
      ((hg n m).symm.trans (BimoduleBalancedFunctor.Represents.actionHomRight g n m))
  have hf : ∀ m, f.f ⊵ₗ m = (F.map h).f ⊵ₗ m := fun m => by
    rw [← cancel_mono (η.iso a' m).hom, η.naturality_left h m, hg', ← hθ m]
    simp [θ]
  refine ⟨h, DrinfeldCenter.hom_ext (Eq.symm ?_)⟩
  have h2 := hT₁.hom_ext (C.isCocontinuousLinear_tensorLeft (F.obj a).1)
    (C.isCocontinuousLinear_tensorLeft (F.obj a').1)
    (fun c => f.f ▷ c) (fun c => (F.map h).f ▷ c)
    (fun u => whisker_exchange f.f u) (fun u => whisker_exchange (F.map h).f u)
    (fun m n => (cancel_mono (T₁.leftIso (F.obj a').1 m n).hom).1
      ((T₁.leftIso_naturality_left f.f m n).trans
        ((congrArg (fun t => (T₁.leftIso (F.obj a).1 m n).hom ≫ (T₁.toFunctor.map t).app n)
          (hf m)).trans (T₁.leftIso_naturality_left (F.map h).f m n).symm)))
    (𝟙_ C.carrier)
  simpa using h2

end BraidedDualizability.Objects
