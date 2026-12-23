/-
An induced bimodule category recognised on generators.
-/
import Canon.BraidedDualizability.TensDuality.Proofs.BalancedIso
import Canon.BraidedDualizability.TensDuality.Proofs.Recognition
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionComposite
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse

/-!
# Induction recognised on generators

Let `U : X ⥤ E₁` and `V' : X' ⥤ E₂` be dense monoidal generators and `G : E₁ ⥤ E₂` a monoidal
functor with `U ⋙ G ≅ U₀ ⋙ V'`. A bimodule functor `F : M → Q`, linear over `U₀` on generators,
presents `Q` as the composite of `M` with `G` as soon as the balanced functor
`(m, n) ↦ F m ⊙ᵣ n` on `M × X'` is universal among functors with a balancing over `X`.

* `BraidedDualizability.TensBridge.generatorsLeftLinearOver`: `V'` commutes with the actions of
  `X` by translations.
* `BraidedDualizability.TensBridge.nonempty_composite_of_generators`: the recognition.
-/

open CategoryTheory MonoidalCategory PrTensor TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

open TensDual

universe u

variable {k : Type u} [Field k] {A E₁ E₂ : TensCat k} {X : Type (u + 1)} [Category.{u} X]
  [MonoidalCategory X] {X' : Type (u + 1)} [Category.{u} X'] [MonoidalCategory X']
  {U : X ⥤ E₁.carrier} [U.Monoidal] {U₀ : X ⥤ X'} [U₀.Monoidal] {V' : X' ⥤ E₂.carrier}
  [V'.Monoidal] {G : E₁.carrier ⥤ E₂.carrier} [G.Monoidal] (α : U ⋙ G ≅ U₀ ⋙ V')
  [NatTrans.IsMonoidal α.hom]

/-- `V'` commutes with the translations by `X` on `X'` and on `E₂`. -/
def generatorsLeftLinearOver :
    letI := Canon.restrictLeftAction U₀ X'
    letI := Canon.restrictLeftAction G E₂.carrier
    LeftLinearOver U V' :=
  letI := Canon.restrictLeftAction U₀ X'
  letI := Canon.restrictLeftAction G E₂.carrier
  { iso := fun x n => (Functor.Monoidal.μIso V' (U₀.obj x) n).symm ≪≫
      whiskerRightIso (α.app x).symm (V'.obj n)
    naturality_left := fun {x x'} f n => by
      change V'.map (U₀.map f ▷ n) ≫ δ V' _ n ≫ α.inv.app x' ▷ V'.obj n =
        (δ V' _ n ≫ α.inv.app x ▷ V'.obj n) ≫ G.map (U.map f) ▷ V'.obj n
      rw [← δ_natural_left_assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
      exact congrArg (fun t => δ V' _ n ≫ t ▷ V'.obj n) (α.inv.naturality f)
    naturality_right := fun x {n n'} g => by
      change V'.map (U₀.obj x ◁ g) ≫ δ V' _ n' ≫ α.inv.app x ▷ V'.obj n' =
        (δ V' _ n ≫ α.inv.app x ▷ V'.obj n) ≫ G.obj (U.obj x) ◁ V'.map g
      rw [← δ_natural_right_assoc, whisker_exchange, Category.assoc]
      rfl
    associativity := fun x x' n => by
      change (δ V' (U₀.obj (x ⊗ x')) n ≫ α.inv.app (x ⊗ x') ▷ V'.obj n) ≫
          G.map (δ U x x') ▷ V'.obj n ≫
            δ G (U.obj x) (U.obj x') ▷ V'.obj n ≫ (α_ _ _ (V'.obj n)).hom =
        V'.map (δ U₀ x x' ▷ n ≫ (α_ (U₀.obj x) (U₀.obj x') n).hom) ≫
          (δ V' (U₀.obj x) (U₀.obj x' ⊗ n) ≫ α.inv.app x ▷ V'.obj (U₀.obj x' ⊗ n)) ≫
            G.obj (U.obj x) ◁ (δ V' (U₀.obj x') n ≫ α.inv.app x' ▷ V'.obj n)
      have h : α.inv.app (x ⊗ x') ≫ G.map (δ U x x') ≫ δ G (U.obj x) (U.obj x') =
          V'.map (δ U₀ x x') ≫ δ V' (U₀.obj x) (U₀.obj x') ≫
            (α.inv.app x ⊗ₘ α.inv.app x') := by
        rw [← cancel_epi (V'.map (μ U₀ x x')), ← cancel_epi (μ V' (U₀.obj x) (U₀.obj x')),
          ← V'.map_comp_assoc (μ U₀ x x'), Functor.Monoidal.μ_δ, V'.map_id, Category.id_comp,
          Functor.Monoidal.μ_δ_assoc]
        have := NatTrans.IsMonoidal.tensor (τ := α.inv) x x'
        rw [comp_μ, comp_μ] at this
        simp only [Category.assoc] at this ⊢
        rw [reassoc_of% this, ← G.map_comp_assoc, Functor.Monoidal.μ_δ, G.map_id,
          Category.id_comp, Functor.Monoidal.μ_δ]
        exact Category.comp_id _
      simp only [Category.assoc, V'.map_comp]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, h]
      rw [MonoidalCategory.tensorHom_def]
      dsimp only [Functor.comp_obj]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, δ_natural_left_assoc]
      rw [associator_naturality_middle, ← whisker_exchange_assoc,
        ← Functor.OplaxMonoidal.associativity_assoc, associator_naturality_left_assoc]
    unitality := fun n => by
      change (δ V' (U₀.obj (𝟙_ X)) n ≫ α.inv.app (𝟙_ X) ▷ V'.obj n) ≫
          G.map (η U) ▷ V'.obj n ≫ η G ▷ V'.obj n ≫ (λ_ (V'.obj n)).hom =
        V'.map (η U₀ ▷ n ≫ (λ_ n).hom)
      have h : α.inv.app (𝟙_ X) ≫ G.map (η U) ≫ η G = V'.map (η U₀) ≫ η V' := by
        rw [← cancel_epi (V'.map (ε U₀)), ← cancel_epi (ε V'), ← V'.map_comp_assoc (ε U₀),
          Functor.Monoidal.ε_η, V'.map_id, Category.id_comp, Functor.Monoidal.ε_η]
        have := NatTrans.IsMonoidal.unit (τ := α.inv)
        rw [comp_ε, comp_ε, Category.assoc] at this
        rw [reassoc_of% this, ← G.map_comp_assoc, Functor.Monoidal.ε_η, G.map_id,
          Category.id_comp, Functor.Monoidal.ε_η]
      rw [Category.assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, h,
        comp_whiskerRight_assoc, δ_natural_left_assoc,
        Functor.OplaxMonoidal.left_unitality_hom, ← V'.map_comp] }

variable {M : BimodCatB A E₁} {Q : BimodCatB A E₂} {F : M.carrier ⥤ Q.carrier}
  [MonoidalRightAction X M.carrier] [MonoidalRightAction X' Q.carrier]

/-- A bimodule functor `F : M → Q` presents `Q` as the composite of `M` with a monoidal functor
`G` as soon as, on dense generators, every functor with a balancing is `(m, n) ↦ F m ⊙ᵣ n`
followed by its values at `(y₀, S -)`. -/
theorem nonempty_composite_of_generators (hG : IsCocontinuousLinear k G)
    (hF : IsCocontinuousLinear k F) (hU : IsCocontDense k U) (hV' : IsCocontDense k V')
    (r : RightLinearOver U (𝟭 M.carrier)) (r₀ : RightLinearOver U₀ F)
    (rQ : RightLinearOver V' (𝟭 Q.carrier)) (r' : RightLinearOver G F)
    (hr' : ∀ m x, F.map (r.iso m x).hom ≫ (r'.iso m (U.obj x)).hom =
      (r₀.iso m x).hom ≫ (rQ.iso (F.obj m) (U₀.obj x)).hom ≫ F.obj m ⊴ᵣ α.inv.app x)
    (l : LeftLinearOver (𝟭 A.carrier) F) (hlr : IsBilinearOver l r') (y₀ : M.carrier)
    (S : Q.carrier ⥤ X') (hS : IsCocontinuousLinear k (S ⋙ V'))
    (e₁ : letI := Canon.restrictLeftAction U₀ X'
      S ⋙ (actionData U₀ r₀).functor.obj y₀ ≅ 𝟭 Q.carrier)
    (hΞ : letI := Canon.restrictLeftAction U₀ X'
      ∀ (R : Type (u + 1)) [Category.{u} R] (Γ : BalancedData X M.carrier X' R),
        Nonempty (Γ.Iso ((actionData U₀ r₀).postcomp (S ⋙ Γ.functor.obj y₀)))) :
    Nonempty (BimodCatB.Composite M (restrictLeft G hG (BimodCatB.regular E₂)) Q) := by
  refine nonempty_composite_of_universal G hG hF r' l hlr ?_
  let := Canon.restrictLeftAction U₀ X'
  let := Canon.restrictLeftAction G E₂.carrier
  let lV := generatorsLeftLinearOver α
  let eB : ((inducedBalanced G hF r').restrictData r lV).Iso (actionData U₀ r₀) :=
    { iso := fun m n => (rQ.iso (F.obj m) n).symm
      naturality_left := fun {m m'} g n =>
        comp_inv_eq_inv_comp _ _ (rQ.naturality_left (F.map g) n)
      naturality_right := fun m {n n'} g =>
        comp_inv_eq_inv_comp _ _ (rQ.naturality_right (F.obj m) g)
      comm := fun m x n => by
        change (F.map (r.iso m x).hom ⊵ᵣ V'.obj n ≫
            ((r'.iso m (U.obj x)).hom ⊵ᵣ V'.obj n ≫
              (αᵣ (F.obj m) (G.obj (U.obj x)) (V'.obj n)).inv) ≫
            F.obj m ⊴ᵣ (α.hom.app x ▷ V'.obj n ≫ μ V' (U₀.obj x) n)) ≫
            (rQ.iso (F.obj m) (U₀.obj x ⊗ n)).inv =
          (rQ.iso (F.obj (m ⊙ᵣ x)) n).inv ≫
            (r₀.iso m x).hom ⊵ᵣ n ≫ (αᵣ (F.obj m) (U₀.obj x) n).inv
        have hα : (αᵣ (F.obj m) (G.obj (U.obj x)) (V'.obj n)).inv ≫
            F.obj m ⊴ᵣ (α.hom.app x ▷ V'.obj n) =
              (F.obj m ⊴ᵣ α.hom.app x) ⊵ᵣ V'.obj n ≫
                (αᵣ (F.obj m) (V'.obj (U₀.obj x)) (V'.obj n)).inv := by
          simp
        have hn : (rQ.iso (F.obj (m ⊙ᵣ x)) n).inv ≫ (r₀.iso m x).hom ⊵ᵣ n =
            (r₀.iso m x).hom ⊵ᵣ V'.obj n ≫
              (rQ.iso (F.obj m ⊙ᵣ U₀.obj x) n).inv :=
          (comp_inv_eq_inv_comp _ _ (rQ.naturality_left (r₀.iso m x).hom n)).symm
        have ha : (rQ.iso (F.obj m) (U₀.obj x)).hom ⊵ᵣ V'.obj n ≫
            (αᵣ (F.obj m) (V'.obj (U₀.obj x)) (V'.obj n)).inv ≫
              F.obj m ⊴ᵣ μ V' (U₀.obj x) n ≫ (rQ.iso (F.obj m) (U₀.obj x ⊗ n)).inv =
            (rQ.iso (F.obj m ⊙ᵣ U₀.obj x) n).inv ≫ (αᵣ (F.obj m) (U₀.obj x) n).inv := by
          rw [← cancel_epi (rQ.iso (F.obj m ⊙ᵣ U₀.obj x) n).hom, Iso.hom_inv_id_assoc,
            ← cancel_epi (αᵣ (F.obj m) (U₀.obj x) n).hom, Iso.hom_inv_id]
          have h := rQ.associativity (F.obj m) (U₀.obj x) n
          dsimp only [Functor.id_obj, Functor.id_map] at h ⊢
          rw [← reassoc_of% h, Iso.hom_inv_id_assoc,
            ← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.δ_μ,
            MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id]
        rw [MonoidalRightAction.actionHomRight_comp]
        simp only [Category.assoc]
        rw [reassoc_of% hα, ← MonoidalRightAction.comp_actionHomLeft_assoc, hr', reassoc_of% hn]
        simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
        congr 1
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc ((F.obj m) ⊴ᵣ α.inv.app x),
          ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id_app,
          MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft,
          Category.id_comp]
        exact ha }
  have hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction E₁.carrier E₂.carrier) :=
    (restrictLeft G hG (BimodCatB.regular E₂)).leftAction_bilinear
  exact isRelativeDeligneKellyProduct_of_generators Q.isLocallyPresentable isCocontDense_id hV'
    r lV _ (isCocontinuousBilinear_inducedBalanced G hF r') _ eB y₀ S hS e₁ hΞ
    fun L' _ _ _ _ B₁ B₂ h₁ h₂ e =>
      let ⟨φ, _⟩ := exists_iso_of_restrictData M.rightAction_bilinear hN hU isCocontDense_id hV'
        r lV B₁ B₂ h₁ h₂ e
      ⟨φ⟩

end BraidedDualizability.TensBridge
