/-
The balanced functor `(m, e) ↦ F m ⊙ᵣ e` with its bimodule structure.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionBalancing
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Restrict
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.TensorCat.Lineators

/-!
# The candidate for an induced bimodule category

For a monoidal functor `G : E₁ → E₂` and a cocontinuous functor `F : M → Q` between bimodule
categories, linear over the identity on the left and over `G` on the right, the functor
`(m, e) ↦ F m ⊙ᵣ e` is balanced over `E₁` and is a bimodule functor.

* `BraidedDualizability.TensBridge.inducedBalanced`: the balanced functor.
* `BraidedDualizability.TensBridge.nonempty_composite_of_universal`: the composite, once it is
  universal.
-/

open CategoryTheory MonoidalCategory PrTensor TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

universe u

variable {k : Type u} [Field k] {A E₁ E₂ : TensCat k} {M : BimodCatB A E₁} {Q : BimodCatB A E₂}
  (G : E₁.carrier ⥤ E₂.carrier) [G.Monoidal] (hG : IsCocontinuousLinear k G)
  {F : M.carrier ⥤ Q.carrier} (hF : IsCocontinuousLinear k F) (r : RightLinearOver G F)

/-- `(m, e) ↦ F m ⊙ᵣ e`, balanced over `E₁`. -/
def inducedBalanced :
    letI := Canon.restrictLeftAction G E₂.carrier
    TensorCat.BalancedFunctor k E₁.carrier M.carrier E₂.carrier Q.carrier :=
  letI := Canon.restrictLeftAction G E₂.carrier
  { functor := (actionData G r).functor
    isRightExactBilinear :=
      have h : PrTensor.IsCocontinuousBilinear k
          (F ⋙ (MonoidalRightAction.curriedAction E₂.carrier Q.carrier).flip) :=
        ⟨fun _ => Q.rightAction_bilinear.2 _, fun e => hF.comp k (Q.rightAction_bilinear.1 e)⟩
      h.isRightExactBilinear
    balancing := (actionData G r).balancing
    balancing_naturality := fun f g h => (actionData G r).balancing_naturality f g h
    pentagon := (actionData G r).pentagon
    triangle := (actionData G r).triangle }

/-- The functor of `inducedBalanced` is cocontinuous linear in each variable. -/
theorem isCocontinuousBilinear_inducedBalanced :
    letI := Canon.restrictLeftAction G E₂.carrier
    PrTensor.IsCocontinuousBilinear k (inducedBalanced G hF r).functor :=
  ⟨fun _ => Q.rightAction_bilinear.2 _, fun e => hF.comp k (Q.rightAction_bilinear.1 e)⟩

/-- Compatible linearity of `F` on both sides makes `inducedBalanced` a bimodule functor, so
that it presents `Q` as a composite as soon as it is universal. -/
theorem nonempty_composite_of_universal (l : LeftLinearOver (𝟭 A.carrier) F)
    (hlr : IsBilinearOver l r)
    (hB : letI := Canon.restrictLeftAction G E₂.carrier
      IsRelativeDeligneKellyProduct k (inducedBalanced G hF r)) :
    Nonempty (BimodCatB.Composite M (restrictLeft G hG (BimodCatB.regular E₂)) Q) := by
  obtain ⟨lι, ll, lm, la, lu, hι⟩ : ∃ lι : ∀ (a : A.carrier) (m : M.carrier),
      F.obj (a ⊙ₗ m) ≅ a ⊙ₗ F.obj m,
      (∀ {a a' : A.carrier} (f : a ⟶ a') (m : M.carrier),
        F.map (f ⊵ₗ m) ≫ (lι a' m).hom = (lι a m).hom ≫ f ⊵ₗ F.obj m) ∧
      (∀ (a : A.carrier) {m m' : M.carrier} (g : m ⟶ m'),
        F.map (a ⊴ₗ g) ≫ (lι a m').hom = (lι a m).hom ≫ a ⊴ₗ F.map g) ∧
      (∀ (a a' : A.carrier) (m : M.carrier),
        (lι (a ⊗ a') m).hom ≫ (αₗ a a' (F.obj m)).hom =
          F.map (αₗ a a' m).hom ≫ (lι a (a' ⊙ₗ m)).hom ≫ a ⊴ₗ (lι a' m).hom) ∧
      (∀ m : M.carrier, (lι (𝟙_ A.carrier) m).hom ≫ (λₗ (F.obj m)).hom = F.map (λₗ m).hom) ∧
      ∀ (a : A.carrier) (m : M.carrier) (e : E₁.carrier),
        F.map (BimoduleCategory.middleAssocIso a m e).hom ≫ (lι a (m ⊙ᵣ e)).hom ≫
            a ⊴ₗ (r.iso m e).hom =
          (r.iso (a ⊙ₗ m) e).hom ≫ (lι a m).hom ⊵ᵣ G.obj e ≫
            (BimoduleCategory.middleAssocIso a (F.obj m) (G.obj e)).hom :=
    ⟨l.iso, l.naturality_left, l.naturality_right,
      fun a a' m => by simpa using l.associativity a a' m,
      fun m => by simpa using l.unitality m, hlr⟩
  let : MonoidalLeftAction E₁.carrier E₂.carrier := Canon.restrictLeftAction G E₂.carrier
  let : BimoduleCategory E₁.carrier E₂.carrier E₂.carrier :=
    restrictLeftBimodule G (BimodCatB.regular E₂)
  let B := inducedBalanced G hF r
  let mid := fun (a : A.carrier) (q : Q.carrier) (e : E₂.carrier) =>
    BimoduleCategory.middleAssocIso (C := A.carrier) (D := E₂.carrier) a q e
  let δ : ∀ (a : A.carrier) (m : M.carrier) (e : E₂.carrier),
      F.obj (a ⊙ₗ m) ⊙ᵣ e ≅ a ⊙ₗ (F.obj m ⊙ᵣ e) := fun a m e =>
    ((MonoidalRightAction.curriedAction E₂.carrier Q.carrier).obj e).mapIso (lι a m) ≪≫
      mid a (F.obj m) e
  have nl : ∀ {a a' : A.carrier} (f : a ⟶ a') {m m' : M.carrier} (g : m ⟶ m'),
      F.map (f ⊙ₗₘ g) ≫ (lι a' m').hom = (lι a m).hom ≫ (f ⊙ₗₘ F.map g) := fun f _ _ g => by
    rw [MonoidalLeftAction.actionHom_def, F.map_comp, Category.assoc, lm, reassoc_of% (ll f _),
      ← MonoidalLeftAction.actionHom_def]
  have nm : ∀ {a a' : A.carrier} (f : a ⟶ a') {q q' : Q.carrier} (g : q ⟶ q')
      {e e' : E₂.carrier} (h : e ⟶ e'),
      ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (mid a' q' e').hom = (mid a q e).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)) :=
    fun f _ _ g _ _ h => BimoduleCategory.middleAssocIso_hom_naturality f g h
  refine ⟨{ functor := B
            bimoduleStructure := TensorCat.BalancedFunctor.Lineators.bimoduleStructure
              { leftLineator := δ
                leftLineator_naturality := fun {a a' m m' n n'} f g h => ?_
                leftLineator_assoc := fun a a' m e => ?_
                leftLineator_unit := fun m e => ?_
                rightLineator := fun m e c => (αᵣ (F.obj m) e c)
                rightLineator_naturality := fun {m m' n n' c c'} g h f => ?_
                rightLineator_assoc := fun m e c c' => ?_
                rightLineator_unit := fun m e => ?_
                middle := fun a m e c => ?_
                leftLineator_balancing := fun a m x e => ?_
                rightLineator_balancing := fun m x e c => ?_ }
            isRelativeDeligneKellyProduct := hB }⟩
  · change F.map (f ⊙ₗₘ g) ⊵ᵣ n ≫ F.obj (a' ⊙ₗ m') ⊴ᵣ h ≫
        (lι a' m').hom ⊵ᵣ n' ≫ (mid a' (F.obj m') n').hom =
      ((lι a m).hom ⊵ᵣ n ≫ (mid a (F.obj m) n).hom) ≫
        (f ⊙ₗₘ (F.map g ⊵ᵣ n ≫ F.obj m' ⊴ᵣ h))
    rw [← MonoidalRightAction.actionHom_def (F.map g) h, Category.assoc, ← nm f (F.map g) h,
      ← MonoidalRightAction.action_exchange_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      nl, MonoidalRightAction.comp_actionHomLeft_assoc, MonoidalRightAction.action_exchange_assoc,
      ← MonoidalRightAction.actionHom_def'_assoc]
  · change ((lι (a ⊗ a') m).hom ⊵ᵣ e ≫ (mid (a ⊗ a') (F.obj m) e).hom) ≫
        (αₗ a a' (F.obj m ⊙ᵣ e)).hom =
      F.map (αₗ a a' m).hom ⊵ᵣ e ≫ ((lι a (a' ⊙ₗ m)).hom ⊵ᵣ e ≫
        (mid a (F.obj (a' ⊙ₗ m)) e).hom) ≫
          a ⊴ₗ ((lι a' m).hom ⊵ᵣ e ≫ (mid a' (F.obj m) e).hom)
    have h := congrArg (· ⊵ᵣ e) (la a a' m)
    simp only [MonoidalRightAction.comp_actionHomLeft] at h
    have n := nm (𝟙 a) (lι a' m).hom (𝟙 e)
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at n
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc, ← reassoc_of% n,
      ← reassoc_of% h, BimoduleCategory.pentagon_left]
  · change ((lι (𝟙_ A.carrier) m).hom ⊵ᵣ e ≫ (mid _ (F.obj m) e).hom) ≫
        (λₗ (F.obj m ⊙ᵣ e)).hom = F.map (λₗ m).hom ⊵ᵣ e
    rw [← lu, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      BimoduleCategory.triangle_left]
  · change F.map g ⊵ᵣ (n ⊗ c) ≫ F.obj m' ⊴ᵣ (h ⊗ₘ f) ≫ (αᵣ (F.obj m') n' c').hom =
      (αᵣ (F.obj m) n c).hom ≫ ((F.map g ⊵ᵣ n ≫ F.obj m' ⊴ᵣ h) ⊙ᵣₘ f)
    rw [← MonoidalRightAction.actionHom_def (F.map g) h,
      ← MonoidalRightAction.actionHom_def_assoc]
    exact MonoidalRightAction.actionAssocIso_hom_naturality _ _ _
  · change (αᵣ (F.obj m) e (c ⊗ c')).hom ≫ (αᵣ (F.obj m ⊙ᵣ e) c c').hom =
      F.obj m ⊴ᵣ (α_ e c c').inv ≫ (αᵣ (F.obj m) (e ⊗ c) c').hom ≫
        (αᵣ (F.obj m) e c).hom ⊵ᵣ c'
    rw [← MonoidalRightAction.actionHom_associator, ← MonoidalRightAction.actionHomRight_comp_assoc]
    simp
  · change (αᵣ (F.obj m) e (𝟙_ E₂.carrier)).hom ≫ (ρᵣ (F.obj m ⊙ᵣ e)).hom =
      F.obj m ⊴ᵣ (ρ_ e).hom
    simp
  · change ((lι a m).hom ⊵ᵣ (e ⊗ c) ≫ (mid a (F.obj m) (e ⊗ c)).hom) ≫
        a ⊴ₗ (αᵣ (F.obj m) e c).hom =
      (αᵣ (F.obj (a ⊙ₗ m)) e c).hom ≫
        ((lι a m).hom ⊵ᵣ e ≫ (mid a (F.obj m) e).hom) ⊵ᵣ c ≫ (mid a (F.obj m ⊙ᵣ e) c).hom
    rw [Category.assoc, BimoduleCategory.pentagon_right]
    simp [mid]
  · change ((r.iso (a ⊙ₗ m) x).hom ⊵ᵣ e ≫ (αᵣ (F.obj (a ⊙ₗ m)) (G.obj x) e).inv) ≫
        (lι a m).hom ⊵ᵣ (G.obj x ⊗ e) ≫ (mid a (F.obj m) (G.obj x ⊗ e)).hom =
      F.map (BimoduleCategory.middleAssocIso a m x).hom ⊵ᵣ e ≫
        ((lι a (m ⊙ᵣ x)).hom ⊵ᵣ e ≫ (mid a (F.obj (m ⊙ᵣ x)) e).hom) ≫
          a ⊴ₗ ((r.iso m x).hom ⊵ᵣ e ≫ (αᵣ (F.obj m) (G.obj x) e).inv)
    have h := congrArg (· ⊵ᵣ e) (hι a m x)
    simp only [MonoidalRightAction.comp_actionHomLeft] at h
    have n := nm (𝟙 a) (r.iso m x).hom (𝟙 e)
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at n
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc,
      ← reassoc_of% n, reassoc_of% h]
    rw [← cancel_mono (a ⊴ₗ (αᵣ (F.obj m) (G.obj x) e).hom)]
    simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id, mid]
    rw [BimoduleCategory.pentagon_right]
    simp
  · change ((r.iso m x).hom ⊵ᵣ (e ⊗ c) ≫ (αᵣ (F.obj m) (G.obj x) (e ⊗ c)).inv) ≫
        F.obj m ⊴ᵣ (α_ (G.obj x) e c).inv ≫ (αᵣ (F.obj m) (G.obj x ⊗ e) c).hom =
      (αᵣ (F.obj (m ⊙ᵣ x)) e c).hom ≫
        ((r.iso m x).hom ⊵ᵣ e ≫ (αᵣ (F.obj m) (G.obj x) e).inv) ⊵ᵣ c
    rw [← cancel_mono ((αᵣ (F.obj m) (G.obj x) e).hom ⊵ᵣ c)]
    simp only [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
      Category.comp_id]
    rw [← MonoidalRightAction.actionHom_associator, ← MonoidalRightAction.actionHomRight_comp_assoc]
    simp

end BraidedDualizability.TensBridge
