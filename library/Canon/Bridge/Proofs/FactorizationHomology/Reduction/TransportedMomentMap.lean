/-
The moment map of the monodromy of an object, transported from a looped action.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LoopMomentMap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LoopRealisation
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MomentMap

/-!
# The moment map of a monodromy from a looped action

An equivalence to a right module category which carries a looped action to the action at an
object `O`, compatibly with the loops there, and with the unit and the associativity up to an
automorphism of the unit and twists of the two acting objects, makes the internal endomorphisms of
`O` the algebra of the looped action and, where some automorphism of the action contracts as its
loops do, the moment map of the monodromy that of the loops: the
unit laws of the algebra correct the twists, which leave the contracted monodromy as it is.

* `FactorizationHomology.Bridge.exists_loopMomentMap_of_equivalence`
-/

universe v u u' uE

open CategoryTheory MonoidalCategory MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon Canon.RightActionEnd

noncomputable section

namespace FactorizationHomology.Bridge

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [∀ X : A, (tensorLeft X).IsLeftAdjoint] {E : Type uE} [Category.{v} E]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

attribute [local instance] endofunctorMonoidalCategory

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O' : E} {G : E ⥤ A} (adj : act.flip.obj O' ⊣ G)
  (L : LoopedAction act) {O : M} (Ll : ∀ a b : A, (O ⊙ᵣ a) ⊙ᵣ b ≅ (O ⊙ᵣ a) ⊙ᵣ b)
  (F : BraidedCategory.CoendAlgebra A) (Φ : E ⥤ M) [Φ.IsEquivalence] (ω : Φ.obj O' ≅ O)
  (ψ : ∀ (a : A) (P : E), Φ.obj ((act.obj a).obj P) ≅ Φ.obj P ⊙ᵣ a)
  (hψ : ∀ (a : A) {P P' : E} (g : P ⟶ P'),
    Φ.map ((act.obj a).map g) ≫ (ψ a P').hom = (ψ a P).hom ≫ Φ.map g ⊵ᵣ a)
  (hnat : ∀ {a b : A} (f : a ⟶ b), Φ.map ((act.map f).app O') ≫ (ψ b O').hom ≫ ω.hom ⊵ᵣ b =
    ((ψ a O').hom ≫ ω.hom ⊵ᵣ a) ≫ O ⊴ᵣ f)
  (u : O ⊙ᵣ 𝟙_ A ≅ O) (P : ∀ a : A, O ⊙ᵣ a ⟶ O ⊙ᵣ a) (R : 𝟭 A ≅ 𝟭 A)
  (hunit : Φ.map ((η act).app O') ≫ ω.hom =
    (ψ (𝟙_ A) O').hom ≫ ω.hom ⊵ᵣ 𝟙_ A ≫ u.hom)
  (hassoc : ∀ a b : A, Φ.map ((μ act a b).app O') ≫ (ψ (a ⊗ b) O').hom ≫ ω.hom ⊵ᵣ (a ⊗ b) ≫
      (αᵣ O a b).hom ≫ P a ⊵ᵣ b ≫ (O ⊙ᵣ a) ⊴ᵣ R.hom.app b =
    (ψ b ((act.obj a).obj O')).hom ≫ ((ψ a O').hom ≫ ω.hom ⊵ᵣ a) ⊵ᵣ b)
  (hloop : ∀ a b : A, Φ.map ((L.loop b).hom.app ((act.obj a).obj O')) ≫
      Φ.map ((μ act a b).app O') ≫ (ψ (a ⊗ b) O').hom ≫ ω.hom ⊵ᵣ (a ⊗ b) ≫ (αᵣ O a b).hom =
    Φ.map ((μ act a b).app O') ≫ (ψ (a ⊗ b) O').hom ≫ ω.hom ⊵ᵣ (a ⊗ b) ≫ (αᵣ O a b).hom ≫
      (Ll a b).hom)

include adj hψ hnat hunit hassoc hloop in
/-- The internal endomorphisms of `O` are the algebra of the looped action, and the moment map of
the monodromy is that of the loops. -/
theorem exists_loopMomentMap_of_equivalence
    (hψ' : ∀ {a b : A} (f : a ⟶ b) (Q : E),
      Φ.map ((act.map f).app Q) ≫ (ψ b Q).hom = (ψ a Q).hom ≫ Φ.obj Q ⊴ᵣ f)
    (hG : ∃ G : act ≅ act, ∀ (Q : E) (V : A) [HasRightDual V],
      (δ act (Vᘁ : A) V).app Q ≫ (act.obj V).map ((G.hom.app (Vᘁ : A)).app Q) ≫
        (μ act (Vᘁ : A) V).app Q ≫ (act.map (ε_ V (Vᘁ : A))).app Q ≫ (η act).app Q =
        L.contraction Q V) :
    ∃ (_ : (MonoidalRightAction.actionLeft A O).IsLeftAdjoint)
      (φ : algebra adj ≅ internalEnd O), ∀ momentMap : F.toMon ⟶ internalEnd O,
        (∃ Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a,
          (∀ (V : A) [HasRightDual V],
            (Γ O (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv ≫
                O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom =
              (Ll (Vᘁ : A) V).hom ≫ (αᵣ O (Vᘁ : A) V).inv ≫
                O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom) ∧
            IsMomentMap F O Γ momentMap.hom) ↔
          momentMap = L.momentMap adj (coendToOther F) ≫ φ.hom := by
  let χ : ∀ a : A, Φ.obj ((act.obj a).obj O') ≅ O ⊙ᵣ a := fun a =>
    ψ a O' ≪≫ (MonoidalRightAction.actionRight M a).mapIso ω
  have hχ : ∀ {a b : A} (f : a ⟶ b),
      Φ.map ((act.map f).app O') ≫ (χ b).hom = (χ a).hom ≫ O ⊴ᵣ f := fun f => hnat f
  let i : act.flip.obj O' ⋙ Φ ≅ MonoidalRightAction.actionLeft A O :=
    NatIso.ofComponents χ fun f => hχ f
  have : (act.flip.obj O').IsLeftAdjoint := adj.isLeftAdjoint
  have : (MonoidalRightAction.actionLeft A O).IsLeftAdjoint := Functor.isLeftAdjoint_of_iso i
  let e : O ⊙ᵣ G.obj O' ⟶ O :=
    (χ (G.obj O')).inv ≫ Φ.map (RightActionEnd.ev adj O') ≫ ω.hom
  -- a map into the algebra is evaluated as in `E`
  have hev : ∀ {c : A} (g : c ⟶ G.obj O'), O ⊴ᵣ g ≫ e =
      (χ c).inv ≫ Φ.map ((act.map g).app O' ≫ RightActionEnd.ev adj O') ≫ ω.hom := fun {c} g => by
    rw [← cancel_epi (χ c).hom, Iso.hom_inv_id_assoc, Functor.map_comp, Category.assoc]
    change (χ c).hom ≫ O ⊴ᵣ g ≫ (χ _).inv ≫ _ = _
    rw [← reassoc_of% (hχ g), Iso.hom_inv_id_assoc]
  have hbij : ∀ c : A, Function.Bijective fun g : c ⟶ (algebra adj).X => O ⊴ᵣ g ≫ e := fun c => by
    have h := ((χ c).homCongr ω).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful Φ).homEquiv.bijective.comp
        (adj.homEquiv c O').symm.bijective)
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp h
    refine Eq.trans ?_ (hev g).symm
    exact congrArg (fun t => (χ c).inv ≫ Φ.map t ≫ ω.hom) (adj.homEquiv_counit c O' g)
  have hχh : ∀ a : A, (χ a).hom = (ψ a O').hom ≫ ω.hom ⊵ᵣ a := fun _ => rfl
  have hδ : ∀ a b : A, Φ.map ((δ act a b).app O') ≫ (ψ b ((act.obj a).obj O')).hom ≫
      (χ a).hom ⊵ᵣ b = (χ (a ⊗ b)).hom ≫ (αᵣ O a b).hom ≫ P a ⊵ᵣ b ≫
        (O ⊙ᵣ a) ⊴ᵣ R.hom.app b := fun a b => by
    rw [hχh, hχh, ← hassoc a b, ← Functor.map_comp_assoc, δ_μ_app, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc]
  have hone : O ⊴ᵣ (MonObj.one (X := (algebra adj).X)) ≫ e = u.hom := by
    change O ⊴ᵣ RightActionEnd.one adj ≫ e = u.hom
    rw [hev, RightActionEnd.one, RightActionEnd.transpose_ev, hunit, Iso.inv_comp_eq, hχh,
      Category.assoc]
  have hmul : O ⊴ᵣ (MonObj.mul (X := (algebra adj).X)) ≫ e =
      (αᵣ O (algebra adj).X (algebra adj).X).hom ≫ (P (algebra adj).X ≫ e) ⊵ᵣ (algebra adj).X ≫
        O ⊴ᵣ R.hom.app (algebra adj).X ≫ e := by
    change O ⊴ᵣ actOn adj O' ≫ e = (αᵣ O (G.obj O') (G.obj O')).hom ≫
      (P (G.obj O') ≫ e) ⊵ᵣ (G.obj O') ≫ O ⊴ᵣ R.hom.app (G.obj O') ≫ e
    rw [hev, actOn_ev, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      Iso.inv_comp_eq, comp_actionHomLeft_assoc, ← action_exchange_assoc,
      ← reassoc_of% (hδ (G.obj O') (G.obj O'))]
    refine congrArg (Φ.map _ ≫ ·) ?_
    simp only [e, comp_actionHomLeft, Category.assoc, Functor.id_obj]
    rw [← comp_actionHomLeft_assoc, Iso.hom_inv_id, id_actionHomLeft, Category.id_comp,
      ← reassoc_of% (hψ (G.obj O') (RightActionEnd.ev adj O'))]
    refine congrArg (Φ.map _ ≫ ·) ?_
    rw [← Category.assoc ((ψ (G.obj O') O').hom), ← hχh, Iso.hom_inv_id_assoc]
  obtain ⟨hbij', hone', hmul'⟩ := evaluation_of_twisted O (algebra adj) e hbij u hone
    (P (algebra adj).X) (R.hom.app (algebra adj).X) (R.app (𝟙_ A))
    (R.hom.naturality (MonObj.one (X := (algebra adj).X))) hmul
  refine ⟨inferInstance, exists_loopMomentMap Ll F (algebra adj) (e ≫ u.inv ≫ (ρᵣ O).hom) hbij'
    hone' hmul' (L.momentMap adj (coendToOther F)) ?_
    (exists_realisation_of_equivalence L Ll Φ ω ψ hψ hψ' P R hassoc hloop hG)⟩
  intro V _
  change O ⊴ᵣ ((coendToOther F).ι V ≫ L.momentHom adj (coendToOther F)) ≫
      e ≫ u.inv ≫ (ρᵣ O).hom =
    (αᵣ O (Vᘁ : A) V).hom ≫ (Ll (Vᘁ : A) V).hom ≫ (αᵣ O (Vᘁ : A) V).inv ≫
      O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom
  have hμi : Φ.map ((δ act (Vᘁ : A) V).app O') ≫ Φ.map ((μ act (Vᘁ : A) V).app O') =
      𝟙 _ := by
    rw [← Functor.map_comp, δ_μ_app, CategoryTheory.Functor.map_id]
  rw [reassoc_of% (hev ((coendToOther F).ι V ≫ L.momentHom adj (coendToOther F))), L.ι_momentHom,
    RightActionEnd.transpose_ev, LoopedAction.contraction, Iso.inv_comp_eq]
  have hη : Φ.map ((act.map (ExactPairing.evaluation V (Vᘁ : A))).app O') ≫
      Φ.map ((η act).app O') ≫ ω.hom = (χ ((Vᘁ : A) ⊗ V)).hom ≫
        O ⊴ᵣ ε_ V (Vᘁ : A) ≫ u.hom := by
    rw [hunit, reassoc_of% (hnat (ExactPairing.evaluation V (Vᘁ : A))), hχh, Category.assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hη, Iso.hom_inv_id_assoc, hχh, Category.assoc,
    ← Iso.hom_inv_id_assoc (αᵣ O (Vᘁ : A) V) (O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom),
    reassoc_of% (hloop (Vᘁ : A) V), reassoc_of% hμi, Category.assoc, Iso.inv_hom_id_assoc]

end FactorizationHomology.Bridge

end
