/-
Bimodule structures on a cocontinuous functor from its values on generators.
-/
import Canon.Lemmas.BraidedDualizability.Dense.LeftLinear
import Canon.Lemmas.BraidedDualizability.MopDual.ActionExtensionRight
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DenseRightLinear
import Canon.Lemmas.TensorCat.ExternalProductTransport
import Canon.PrTensor.Bimodule

/-!
# Bimodule structures on cocontinuous functors, determined on generators

* `BraidedDualizability.TensDual.IsCocontDense.exists_rightLinear`: the mirror image of
  `exists_leftLinear`, obtained from it for the monoidal opposites.
* `BraidedDualizability.TensDual.exists_bimodule_structure`: a cocontinuous linear functor that
  commutes with both actions on generators, compatibly, is a bimodule functor.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open FurtherTheorems.CentreMonoidality (leftLinearOverMop rightLinearOfMop)

namespace BraidedDualizability.TensDual

section Right

attribute [local instance] mopPreadditiveStructure mopLinearStructure
  MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type u} [Field k] {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalRightAction X Y]
  {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [MonoidalRightAction B P]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q] [MonoidalRightAction B Q]
  [IsLocallyPresentable.{u} Q] {U : X ⥤ B} [U.Monoidal] {V : Y ⥤ P} {Φ : P ⥤ Q}

/-- Let the linear monoidal category `B` act from the right on `P` and on the locally presentable
category `Q`, cocontinuously and linearly in each variable. Let `U : X ⥤ B` be a monoidal functor
and `V : Y ⥤ P` a functor that commutes with the actions through `U`, both dense for cocontinuous
functors, and let `Φ : P ⥤ Q` be a cocontinuous linear functor such that `V ⋙ Φ` commutes with the
actions through `U`. Then `Φ` commutes with the actions of `B`, by lineators that compose with those
of `V` to those of `V ⋙ Φ`. -/
theorem IsCocontDense.exists_rightLinear (hU : IsCocontDense k U) (hV : IsCocontDense k V)
    (hB : IsCocontinuousBilinear k (curriedTensor B))
    (hP : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction B P))
    (hQ : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction B Q))
    (hΦ : IsCocontinuousLinear k Φ) (r : RightLinearOver U V) (g : RightLinearOver U (V ⋙ Φ)) :
    ∃ _ : Φ.RightLinear B, ∀ (y : Y) (x : X),
      Φ.map (r.iso y x).hom ≫ δᵣ Φ (V.obj y) (U.obj x) = (g.iso y x).hom := by
  have h {R : Type (u + 1)} [Category.{u} R] [Preadditive R] [Linear k R] [MonoidalRightAction B R]
      (hR : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction B R)) :
      IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction Bᴹᵒᵖ R) :=
    ⟨fun b => hR.1 b.unmop, fun p => (isCocontinuousLinear_unmopFunctor B).comp k (hR.2 p)⟩
  obtain ⟨_, hδ⟩ := hU.mopLift.exists_leftLinear hV (isCocontinuousBilinear_curriedTensor_mop hB)
    (h hP) (h hQ) hΦ (leftLinearOverMop r) (leftLinearOverMop g)
  exact ⟨rightLinearOfMop Φ, fun y x => hδ (MonoidalOpposite.mop x) y⟩

end Right

section Middle

variable {A B P Q : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} P] [MonoidalLeftAction A P] [MonoidalRightAction B P]
  [Category.{u} Q] [MonoidalLeftAction A Q] [MonoidalRightAction B Q] (Φ : P ⥤ Q) [Φ.LeftLinear A]
  [Φ.RightLinear B]

/-- The composite `Φ ((a ⊙ₗ p) ⊙ᵣ b) ⟶ a ⊙ₗ (Φ p ⊙ᵣ b)` of the middle associator of the source with
the lineators of `Φ` is natural in the three variables. -/
theorem lineators_naturality [BimoduleCategory A B P] {a a' : A} {p p' : P} {b b' : B}
    (f : a ⟶ a') (g : p ⟶ p') (h : b ⟶ b') :
    Φ.map ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ Φ.map (BimoduleCategory.middleAssocIso a' p' b').hom ≫
        δₗ Φ a' (p' ⊙ᵣ b') ≫ a' ⊴ₗ δᵣ Φ p' b' =
      (Φ.map (BimoduleCategory.middleAssocIso a p b).hom ≫ δₗ Φ a (p ⊙ᵣ b) ≫ a ⊴ₗ δᵣ Φ p b) ≫
        (f ⊙ₗₘ (Φ.map g ⊙ᵣₘ h)) := by
  have h₁ : (f ⊙ₗₘ Φ.map (g ⊙ᵣₘ h)) ≫ a' ⊴ₗ δᵣ Φ p' b' =
      a ⊴ₗ δᵣ Φ p b ≫ (f ⊙ₗₘ (Φ.map g ⊙ᵣₘ h)) := by
    rw [← MonoidalLeftAction.id_actionHom, ← MonoidalLeftAction.id_actionHom,
      ← MonoidalLeftAction.actionHom_comp, ← MonoidalLeftAction.actionHom_comp, Category.id_comp,
      Category.comp_id, δᵣ_naturality]
  rw [← Φ.map_comp_assoc, BimoduleCategory.middleAssocIso_hom_naturality, Φ.map_comp_assoc,
    δₗ_naturality_assoc, h₁]
  simp only [Category.assoc]

/-- The composite `Φ ((a ⊙ₗ p) ⊙ᵣ b) ⟶ a ⊙ₗ (Φ p ⊙ᵣ b)` of the lineators of `Φ` with the middle
associator of the target is natural in the three variables. -/
theorem lineators_naturality' [BimoduleCategory A B Q] {a a' : A} {p p' : P} {b b' : B}
    (f : a ⟶ a') (g : p ⟶ p') (h : b ⟶ b') :
    Φ.map ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ δᵣ Φ (a' ⊙ₗ p') b' ≫ δₗ Φ a' p' ⊵ᵣ b' ≫
        (BimoduleCategory.middleAssocIso a' (Φ.obj p') b').hom =
      (δᵣ Φ (a ⊙ₗ p) b ≫ δₗ Φ a p ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso a (Φ.obj p) b).hom) ≫
        (f ⊙ₗₘ (Φ.map g ⊙ᵣₘ h)) := by
  have h₂ : (Φ.map (f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ δₗ Φ a' p' ⊵ᵣ b' =
      δₗ Φ a p ⊵ᵣ b ≫ ((f ⊙ₗₘ Φ.map g) ⊙ᵣₘ h) := by
    rw [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_id,
      ← MonoidalRightAction.actionHom_comp, ← MonoidalRightAction.actionHom_comp, Category.id_comp,
      Category.comp_id, δₗ_naturality]
  rw [δᵣ_naturality_assoc, reassoc_of% h₂, BimoduleCategory.middleAssocIso_hom_naturality]
  simp only [Category.assoc]

end Middle

variable {k : Type u} [Field k] {A B : TensCat k} {P Q : BimodCatB A B}
  {X Z Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X] [Category.{u} Z] [MonoidalCategory Z]
  [Category.{u} Y] [MonoidalLeftAction X Y] [MonoidalRightAction Z Y] [BimoduleCategory X Z Y]
  {U : X ⥤ A.carrier} [U.Monoidal] {W : Z ⥤ B.carrier} [W.Monoidal] {V : Y ⥤ P.carrier}
  {Φ : P.carrier ⥤ Q.carrier}

/-- Let `U : X ⥤ A` and `W : Z ⥤ B` be monoidal functors and `V : Y ⥤ P` a functor that commutes
with the left and the right actions through them, compatibly, all three dense for cocontinuous
functors. Let `Φ : P ⥤ Q` be a cocontinuous linear functor such that `V ⋙ Φ` also commutes with both
actions, compatibly. Then `Φ` is a bimodule functor, by lineators that compose with those of `V` to
those of `V ⋙ Φ`. -/
theorem exists_bimodule_structure (hU : IsCocontDense k U) (hW : IsCocontDense k W)
    (hV : IsCocontDense k V) (hΦ : IsCocontinuousLinear k Φ) {l : LeftLinearOver U V}
    {r : RightLinearOver W V} (hlr : IsBilinearOver l r) {l' : LeftLinearOver U (V ⋙ Φ)}
    {r' : RightLinearOver W (V ⋙ Φ)} (hlr' : IsBilinearOver l' r') :
    ∃ (_ : Φ.LeftLinear A.carrier) (_ : Φ.RightLinear B.carrier),
      (∀ (a : A.carrier) (p : P.carrier) (b : B.carrier),
        Φ.map (BimoduleCategory.middleAssocIso a p b).hom ≫ δₗ Φ a (p ⊙ᵣ b) ≫ a ⊴ₗ δᵣ Φ p b =
          δᵣ Φ (a ⊙ₗ p) b ≫ δₗ Φ a p ⊵ᵣ b ≫
            (BimoduleCategory.middleAssocIso a (Φ.obj p) b).hom) ∧
      (∀ (x : X) (y : Y),
        Φ.map (l.iso x y).hom ≫ δₗ Φ (U.obj x) (V.obj y) = (l'.iso x y).hom) ∧
      ∀ (y : Y) (z : Z),
        Φ.map (r.iso y z).hom ≫ δᵣ Φ (V.obj y) (W.obj z) = (r'.iso y z).hom := by
  have := Q.isLocallyPresentable
  obtain ⟨instL, hL⟩ := hU.exists_leftLinear hV A.isPrTensor.isCocontinuousBilinear_curriedTensor
    P.leftAction_bilinear Q.leftAction_bilinear hΦ l l'
  obtain ⟨instR, hR⟩ := hW.exists_rightLinear hV B.isPrTensor.isCocontinuousBilinear_curriedTensor
    P.rightAction_bilinear Q.rightAction_bilinear hΦ r r'
  have key {ν : ∀ (a : A.carrier) (p : P.carrier) (b : B.carrier),
      Φ.obj ((a ⊙ₗ p) ⊙ᵣ b) ⟶ a ⊙ₗ (Φ.obj p ⊙ᵣ b)}
      (hν : ∀ {a a' p p' b b'} (f : a ⟶ a') (g : p ⟶ p') (h : b ⟶ b'),
        Φ.map ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ ν a' p' b' = ν a p b ≫ (f ⊙ₗₘ (Φ.map g ⊙ᵣₘ h))) :
      (∀ {a a'} (f : a ⟶ a') p b,
        Φ.map ((f ⊵ₗ p) ⊵ᵣ b) ≫ ν a' p b = ν a p b ≫ f ⊵ₗ (Φ.obj p ⊙ᵣ b)) ∧
      (∀ a {p p'} (g : p ⟶ p') b,
        Φ.map ((a ⊴ₗ g) ⊵ᵣ b) ≫ ν a p' b = ν a p b ≫ a ⊴ₗ (Φ.map g ⊵ᵣ b)) ∧
      ∀ a p {b b'} (h : b ⟶ b'),
        Φ.map ((a ⊙ₗ p) ⊴ᵣ h) ≫ ν a p b' = ν a p b ≫ a ⊴ₗ (Φ.obj p ⊴ᵣ h) :=
    ⟨fun f p b => by simpa using hν f (𝟙 p) (𝟙 b), fun a _ _ g b => by
      simpa using hν (𝟙 a) g (𝟙 b), fun a p _ _ h => by simpa using hν (𝟙 a) (𝟙 p) h⟩
  obtain ⟨h₁, h₂, h₃⟩ := key (lineators_naturality Φ)
  obtain ⟨h₁', h₂', h₃'⟩ := key (lineators_naturality' Φ)
  have hg (x : X) (y : Y) (z : Z) :
      Φ.map (BimoduleCategory.middleAssocIso (U.obj x) (V.obj y) (W.obj z)).hom ≫
          δₗ Φ (U.obj x) (V.obj y ⊙ᵣ W.obj z) ≫ U.obj x ⊴ₗ δᵣ Φ (V.obj y) (W.obj z) =
        δᵣ Φ (U.obj x ⊙ₗ V.obj y) (W.obj z) ≫ δₗ Φ (U.obj x) (V.obj y) ⊵ᵣ W.obj z ≫
          (BimoduleCategory.middleAssocIso (U.obj x) (Φ.obj (V.obj y)) (W.obj z)).hom := by
    have h := hlr' x y z
    rw [← hL, ← hL, ← hR, ← hR] at h
    simp only [Functor.comp_map, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft] at h
    rw [← cancel_epi (Φ.map ((r.iso (x ⊙ₗ y) z).hom ≫ (l.iso x y).hom ⊵ᵣ W.obj z)),
      ← Φ.map_comp_assoc, Category.assoc, ← hlr x y z]
    simp only [Functor.map_comp, Category.assoc, δₗ_naturality_right_assoc,
      δᵣ_naturality_left_assoc]
    exact h
  exact ⟨instL, instR, hU.eq_of_eq_app₃ hV hW
    (isCocontinuousTrilinear_bifunctorComp₁₂ P.leftAction_bilinear
      (isCocontinuousBilinear_comp ⟨P.rightAction_bilinear.2, P.rightAction_bilinear.1⟩ hΦ))
    (isCocontinuousTrilinear_bifunctorComp₂₃ Q.leftAction_bilinear
      (G := Φ ⋙ (MonoidalRightAction.curriedAction B.carrier Q.carrier).flip)
      ⟨fun p => Q.rightAction_bilinear.2 _, fun b => hΦ.comp k (Q.rightAction_bilinear.1 b)⟩)
    h₁ h₂ h₃ h₁' h₂' h₃' hg, hL, hR⟩

end BraidedDualizability.TensDual
