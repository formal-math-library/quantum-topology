import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Translation
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BimoduleExtension

/-!
# Bimodule endofunctors of an invertible bimodule are translations

Let `M` from `C` to `D` and `N` from `D` to `C` compose in both orders to the regular bimodules.
Every cocontinuous bimodule endofunctor of `M` is isomorphic, compatibly with the action of `C`,
to the action of one object of `D`.

* `BraidedDualizability.Objects.exists_translation`: the translation.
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

/-- Acting by a fixed object from the right commutes with the left action. -/
@[instance_reducible]
noncomputable def translationLinear (M : TensorCatBimodule C D) (d : D.carrier) :
    (MonoidalRightAction.actionRight M.carrier d).LeftLinear C.carrier :=
  leftLinearOfIso (fun c m => (BimoduleCategory.middle k c m d).symm)
    (fun {c c'} f m => by
      change f ⊵ₗ (m ⊙ᵣ d) ≫ (BimoduleCategory.middle k c' m d).inv =
        (BimoduleCategory.middle k c m d).inv ≫ (f ⊵ₗ m) ⊵ᵣ d
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (BimoduleCategory.middle_naturality_left f m d).symm)
    (fun c {m m'} g => by
      change c ⊴ₗ (g ⊵ᵣ d) ≫ (BimoduleCategory.middle k c m' d).inv =
        (BimoduleCategory.middle k c m d).inv ≫ (c ⊴ₗ g) ⊵ᵣ d
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (BimoduleCategory.middle_naturality c g d).symm)
    (fun c c' m => by
      change (BimoduleCategory.middle k (c ⊗ c') m d).inv ≫ (αₗ c c' m).hom ⊵ᵣ d =
        (αₗ c c' (m ⊙ᵣ d)).hom ≫ c ⊴ₗ (BimoduleCategory.middle k c' m d).inv ≫
          (BimoduleCategory.middle k c (c' ⊙ₗ m) d).inv
      rw [Iso.inv_comp_eq, reassoc_of% (BimoduleCategory.pentagon_left (k := k) c c' m d)]
      simp)
    (fun m => by
      change (λₗ (m ⊙ᵣ d)).hom =
        (BimoduleCategory.middle k (𝟙_ C.carrier) m d).inv ≫ (λₗ m).hom ⊵ᵣ d
      rw [Iso.eq_inv_comp]
      exact BimoduleCategory.triangle_left m d)

/-- A cocontinuous bimodule endofunctor of an invertible bimodule is the action of an object. -/
theorem exists_translation (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier M.carrier)
    (hF : IsCocontinuousLinear k F.toFunctor) :
    ∃ (d : D.carrier) (θ : F.toFunctor ≅ MonoidalRightAction.actionRight M.carrier d),
      ∀ (c : C.carrier) (m : M.carrier),
        c ⊴ₗ θ.hom.app m ≫ (BimoduleCategory.middle k c m d).inv =
          μₗ F.toFunctor c m ≫ θ.hom.app (c ⊙ₗ m) := by
  let R := T₂.pullback (BimoduleFunctor.id k D.carrier C.carrier N.carrier) F
  have := D.isLocallyPresentable
  have hR : IsCocontinuousBilinear k R.toFunctor :=
    ⟨fun n => hF.comp (hT₂.isCocontinuousBilinear.cocontinuousLinear_left n),
      fun m => hT₂.isCocontinuousBilinear.cocontinuousLinear_right _⟩
  obtain ⟨G, hG, i₀, h₁, h₂, h₃⟩ := hT₂.exists_extension R.toBalancedFunctor hR
  have hS : T₂.Determines (fun H : D.carrier ⥤ D.carrier => IsCocontinuousLinear k H) :=
    { hom_ext := fun h h' => hT₂.hom_ext h h'
      exists_natIso := fun h h' => hT₂.exists_natIso h h'
      isRightExactLinear := fun h => IsCocontinuousLinear.isRightExactLinear k h
      comp_actionLeft := fun c _ h => h.comp (D.isCocontinuousLinear_tensorLeft c)
      actionLeft_comp := fun c _ h => (D.isCocontinuousLinear_tensorLeft c).comp h
      comp_actionRight := fun c _ h => h.comp (D.isCocontinuousLinear_tensorRight c)
      actionRight_comp := fun c _ h => (D.isCocontinuousLinear_tensorRight c).comp h }
  obtain ⟨X, -⟩ := exists_bimoduleExtension_of_determines T₂ R
    (S := fun H => IsCocontinuousLinear k H) hG i₀ h₁ h₂ h₃ hS
  let G' := X.G.toFunctor
  let d := G'.obj (𝟙_ D.carrier)
  let e : ∀ x : D.carrier, G'.obj x ≅ x ⊗ d := fun x =>
    (Functor.LeftLinear.μₗIso G' x (𝟙_ D.carrier) ≪≫ G'.mapIso (ρ_ x)).symm
  have he : ∀ {x x' : D.carrier} (u : x ⟶ x'), G'.map u ≫ (e x').hom = (e x).hom ≫ u ▷ d :=
    fun {x x'} u => by
      rw [← cancel_epi (e x).inv, Iso.inv_hom_id_assoc, ← cancel_mono (e x').inv]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      change (μₗ G' x (𝟙_ D.carrier) ≫ G'.map (ρ_ x).hom) ≫ G'.map u =
        u ⊵ₗ G'.obj (𝟙_ D.carrier) ≫ μₗ G' x' (𝟙_ D.carrier) ≫ G'.map (ρ_ x').hom
      rw [μₗ_naturality_left_assoc]
      simp [← Functor.map_comp]
  have hel : ∀ y x : D.carrier,
      μₗ G' y x ≫ (e (y ⊗ x)).hom = y ◁ (e x).hom ≫ (α_ y x d).inv := fun y x => by
    rw [← cancel_mono (e (y ⊗ x)).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc]
    change μₗ G' y x = y ◁ (e x).hom ≫ (α_ y x d).inv ≫
      μₗ G' (y ⊗ x) (𝟙_ D.carrier) ≫ G'.map (ρ_ (y ⊗ x)).hom
    have h : μₗ G' (y ⊗ x) (𝟙_ D.carrier) ≫ G'.map (α_ y x (𝟙_ D.carrier)).hom =
        (α_ y x d).hom ≫ y ◁ μₗ G' x (𝟙_ D.carrier) ≫ μₗ G' y (x ⊗ 𝟙_ D.carrier) :=
      μₗ_associativity G' y x (𝟙_ D.carrier)
    have hρ : (ρ_ (y ⊗ x)).hom = (α_ y x (𝟙_ D.carrier)).hom ≫ y ◁ (ρ_ x).hom :=
      rightUnitor_tensor_hom y x
    have h2 : μₗ G' y (x ⊗ 𝟙_ D.carrier) ≫ G'.map (y ◁ (ρ_ x).hom) =
        y ◁ G'.map (ρ_ x).hom ≫ μₗ G' y x := (μₗ_naturality_right G' y (ρ_ x).hom).symm
    rw [hρ, Functor.map_comp, reassoc_of% h, h2, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    have : (e x).hom ≫ μₗ G' x (𝟙_ D.carrier) ≫ G'.map (ρ_ x).hom = 𝟙 _ := (e x).hom_inv_id
    rw [Category.assoc, this, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  let j : ∀ (n : N.carrier) (s : M.carrier), G'.obj ((T₂.toFunctor.obj n).obj s) ≅
      (T₂.toFunctor.obj n).obj (F.toFunctor.obj s) := X.iso
  let τ : ∀ (n : N.carrier) (s : M.carrier),
      (T₂.toFunctor.obj n).obj (F.toFunctor.obj s) ≅ (T₂.toFunctor.obj n).obj (s ⊙ᵣ d) :=
    fun n s => (j n s).symm ≪≫ e ((T₂.toFunctor.obj n).obj s) ≪≫ T₂.rightIso n s d
  let _ := translationLinear M d
  obtain ⟨θ, hθ⟩ := exists_iso_of_pureTensors hT₁ hT₂
    (F := F.toFunctor) (F' := MonoidalRightAction.actionRight M.carrier d) τ
    (fun {n n'} g s => by
      change (T₂.toFunctor.map g).app (F.toFunctor.obj s) ≫
          (j n' s).inv ≫ (e _).hom ≫ (T₂.rightIso n' s d).hom =
        ((j n s).inv ≫ (e _).hom ≫ (T₂.rightIso n s d).hom) ≫ (T₂.toFunctor.map g).app (s ⊙ᵣ d)
      have h : G'.map ((T₂.toFunctor.map g).app s) ≫ (j n' s).hom =
          (j n s).hom ≫ (T₂.toFunctor.map g).app (F.toFunctor.obj s) :=
        X.iso_naturality_left g s
      rw [← cancel_epi (j n s).hom, ← reassoc_of% h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc,
        reassoc_of% he]
      exact congrArg ((e _).hom ≫ ·) (T₂.rightIso_naturality_left g s d))
    (fun n {s s'} g => by
      change (T₂.toFunctor.obj n).map (F.toFunctor.map g) ≫
          (j n s').inv ≫ (e _).hom ≫ (T₂.rightIso n s' d).hom =
        ((j n s).inv ≫ (e _).hom ≫ (T₂.rightIso n s d).hom) ≫ (T₂.toFunctor.obj n).map (g ⊵ᵣ d)
      have h : G'.map ((T₂.toFunctor.obj n).map g) ≫ (j n s').hom =
          (j n s).hom ≫ (T₂.toFunctor.obj n).map (F.toFunctor.map g) :=
        X.iso_naturality_right n g
      rw [← cancel_epi (j n s).hom, ← reassoc_of% h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc,
        reassoc_of% he]
      exact congrArg ((e _).hom ≫ ·) (T₂.rightIso_naturality_middle n g d))
    (fun y n s => by
      have h := X.iso_leftAction y n s
      change μₗ G' y _ ≫ G'.map (T₂.leftIso y n s).hom ≫ (j (y ⊙ₗ n) s).hom =
        y ◁ (j n s).hom ≫ (T₂.leftIso y n (F.toFunctor.obj s)).hom ≫
          (T₂.toFunctor.map (𝟙 (y ⊙ₗ n))).app _ at h
      erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at h
      change y ◁ ((j n s).inv ≫ (e _).hom ≫ (T₂.rightIso n s d).hom) ≫
          (T₂.leftIso y n (s ⊙ᵣ d)).hom =
        (T₂.leftIso y n (F.toFunctor.obj s)).hom ≫
          (j (y ⊙ₗ n) s).inv ≫ (e _).hom ≫ (T₂.rightIso (y ⊙ₗ n) s d).hom
      rw [← cancel_epi (y ◁ (j n s).hom), ← reassoc_of% h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc,
        MonoidalCategory.whiskerLeft_comp, whiskerLeft_hom_inv_assoc, reassoc_of% he]
      erw [reassoc_of% hel]
      refine congrArg (y ◁ (e _).hom ≫ ·) ?_
      rw [Iso.eq_inv_comp]
      exact (T₂.leftIso_rightIso y n s d).symm)
    (fun n c s => by
      have h := X.iso_balance n c s
      change G'.map (T₂.balance n c s).hom ≫ (j n (c ⊙ₗ s)).hom =
        (j (n ⊙ᵣ c) s).hom ≫ (T₂.toFunctor.map (𝟙 (n ⊙ᵣ c))).app _ ≫
          (T₂.balance n c (F.toFunctor.obj s)).hom ≫
            (T₂.toFunctor.obj n).map (μₗ F.toFunctor c s) at h
      erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      change (T₂.balance n c (F.toFunctor.obj s)).hom ≫
          (T₂.toFunctor.obj n).map (μₗ F.toFunctor c s) ≫
            (j n (c ⊙ₗ s)).inv ≫ (e _).hom ≫ (T₂.rightIso n (c ⊙ₗ s) d).hom =
        ((j (n ⊙ᵣ c) s).inv ≫ (e _).hom ≫ (T₂.rightIso (n ⊙ᵣ c) s d).hom) ≫
          (T₂.balance n c (s ⊙ᵣ d)).hom ≫
            (T₂.toFunctor.obj n).map (BimoduleCategory.middle k c s d).inv
      rw [← cancel_epi (j (n ⊙ᵣ c) s).hom, ← reassoc_of% h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc,
        reassoc_of% he]
      exact congrArg ((e _).hom ≫ ·) (T₂.rightIso_balance n c s d))
  exact ⟨d, θ, hθ⟩

end BraidedDualizability.Objects
