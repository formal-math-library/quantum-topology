/-
The algebra of internal endomorphisms of the distinguished object, read from a comparison.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Evaluation
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# The algebra of internal endomorphisms of the distinguished object

Let a category with a right action carry a factorization homology of a surface with a marked
interval, the action putting the marked disc next to a family pushed away, and let another
factorization homology of the surface have a moduli algebra `B`.  Then the algebra of internal
endomorphisms of the distinguished object is `B`, and the two categories of values are equivalent.

* `FactorizationHomology.Bridge.exists_iso_internalEnd`,
  `FactorizationHomology.Bridge.nonempty_iso_internalEnd`: an evaluation identifies an algebra
  with the algebra of internal endomorphisms.
* `FactorizationHomology.Bridge.evaluation_of_twisted`,
  `FactorizationHomology.Bridge.exists_evaluation_of_twisted`: a product law up to automorphisms of
  the two factors is corrected by the unit laws of the algebra.
* `FactorizationHomology.Bridge.nonempty_modEquiv`: isomorphic algebras have equivalent modules.
* `FactorizationHomology.Bridge.exists_internalEnd_iso_of_isFactorizationHomology`: the endgame.
-/

universe w v u uM uD uS

open CategoryTheory Limits MonoidalCategory MonObj MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge

section Action

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type uM} [Category.{v} M]
  [MonoidalRightAction C M]

/-- Two maps into a represented object, acting one after the other. -/
theorem tensor_evaluation (m : M) {X Y : C} (p : X ⟶ Y) (ev₀ : m ⊙ᵣ Y ⟶ m) :
    m ⊴ᵣ (p ⊗ₘ p) ≫ (αᵣ m Y Y).hom ≫ ev₀ ⊵ᵣ Y ≫ ev₀ =
      (αᵣ m X X).hom ≫ (m ⊴ᵣ p ≫ ev₀) ⊵ᵣ X ≫ m ⊴ᵣ p ≫ ev₀ := by
  rw [← id_actionHom, actionAssocIso_hom_naturality_assoc, id_actionHom, actionHom_def,
    Category.assoc, comp_actionHomLeft, Category.assoc, action_exchange_assoc]

/-- An evaluation which represents the maps out of the acting object, with the unit and product
laws, identifies an algebra with the algebra of internal endomorphisms, evaluations included. -/
theorem exists_iso_internalEnd (m : M) [(actionLeft C m).IsLeftAdjoint] (B : Mon C)
    (ev : m ⊙ᵣ B.X ⟶ m) (hbij : ∀ c : C, Function.Bijective fun g : c ⟶ B.X => m ⊴ᵣ g ≫ ev)
    (hone : m ⊴ᵣ η[B.X] ≫ ev = (ρᵣ m).hom)
    (hmul : m ⊴ᵣ μ[B.X] ≫ ev = (αᵣ m B.X B.X).hom ≫ ev ⊵ᵣ B.X ≫ ev) :
    ∃ φ : MonoidalRightAction.internalEnd (A := C) m ≅ B,
      m ⊴ᵣ φ.hom.hom ≫ ev = internalHomEv m m := by
  let adj := Adjunction.ofIsLeftAdjoint (actionLeft C m)
  let E := (MonoidalRightAction.internalEnd (A := C) m).X
  let ev₀ : m ⊙ᵣ E ⟶ m := internalHomEv m m
  have tr : ∀ {X : C} (f : m ⊙ᵣ X ⟶ m), m ⊴ᵣ (adj.homEquiv X m f) ≫ ev₀ = f := fun f => by
    exact (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ m).symm_apply_apply f)
  have key : ∀ {X : C} (f g : X ⟶ E), m ⊴ᵣ f ≫ ev₀ = m ⊴ᵣ g ≫ ev₀ → f = g := fun f g h => by
    apply (adj.homEquiv _ m).symm.injective
    exact (adj.homEquiv_counit _ _ _).trans (h.trans (adj.homEquiv_counit _ _ _).symm)
  let p : B.X ⟶ E := adj.homEquiv B.X m ev
  have hp : m ⊴ᵣ p ≫ ev₀ = ev := tr ev
  obtain ⟨q, hq⟩ := (hbij E).2 ev₀
  simp only at hq
  have hpq : p ≫ q = 𝟙 _ := (hbij B.X).1 (by simp [hq, hp])
  have hqp : q ≫ p = 𝟙 _ := key _ _ (by simp [hq, hp])
  have hη : η[B.X] ≫ p = η[E] := key _ _ (by
    rw [actionHomRight_comp_assoc, hp, hone]
    exact (tr _).symm)
  have hμ : μ[B.X] ≫ p = (p ⊗ₘ p) ≫ μ[E] := key _ _ (by
    rw [actionHomRight_comp_assoc, hp, hmul, actionHomRight_comp_assoc]
    refine Eq.trans ?_ (congrArg (m ⊴ᵣ (p ⊗ₘ p) ≫ ·) (tr _).symm)
    refine Eq.trans ?_ (tensor_evaluation m p ev₀).symm
    rw [hp])
  have : IsMonHom p := ⟨hη, hμ⟩
  exact ⟨(Mon.mkIso' (⟨p, q, hpq, hqp⟩ : B.X ≅ E)).symm, hq⟩

/-- An evaluation which represents the maps out of the acting object, with the unit and product
laws, identifies an algebra with the algebra of internal endomorphisms. -/
theorem nonempty_iso_internalEnd (m : M) [(actionLeft C m).IsLeftAdjoint] (B : Mon C)
    (ev : m ⊙ᵣ B.X ⟶ m) (hbij : ∀ c : C, Function.Bijective fun g : c ⟶ B.X => m ⊴ᵣ g ≫ ev)
    (hone : m ⊴ᵣ η[B.X] ≫ ev = (ρᵣ m).hom)
    (hmul : m ⊴ᵣ μ[B.X] ≫ ev = (αᵣ m B.X B.X).hom ≫ ev ⊵ᵣ B.X ≫ ev) :
    Nonempty (MonoidalRightAction.internalEnd (A := C) m ≅ B) :=
  let ⟨φ, _⟩ := exists_iso_internalEnd m B ev hbij hone hmul
  ⟨φ⟩

/-- An evaluation with the product law up to an automorphism of each of the two factors has the
unit and product laws once followed by the correction of the unit. -/
theorem evaluation_of_twisted (m : M) (B : Mon C) (ev : m ⊙ᵣ B.X ⟶ m)
    (hbij : ∀ c : C, Function.Bijective fun g : c ⟶ B.X => m ⊴ᵣ g ≫ ev)
    (unit : m ⊙ᵣ 𝟙_ C ≅ m) (hone : m ⊴ᵣ η[B.X] ≫ ev = unit.hom) (P : m ⊙ᵣ B.X ⟶ m ⊙ᵣ B.X)
    (Q : B.X ⟶ B.X) (Q₀ : 𝟙_ C ≅ 𝟙_ C) (hQ : η[B.X] ≫ Q = Q₀.hom ≫ η[B.X])
    (hmul : m ⊴ᵣ μ[B.X] ≫ ev =
      (αᵣ m B.X B.X).hom ≫ (P ≫ ev) ⊵ᵣ B.X ≫ m ⊴ᵣ Q ≫ ev) :
    let ev' := ev ≫ unit.inv ≫ (ρᵣ m).hom
    (∀ c : C, Function.Bijective fun g : c ⟶ B.X => m ⊴ᵣ g ≫ ev') ∧
      m ⊴ᵣ η[B.X] ≫ ev' = (ρᵣ m).hom ∧
      m ⊴ᵣ μ[B.X] ≫ ev' = (αᵣ m B.X B.X).hom ≫ ev' ⊵ᵣ B.X ≫ ev' := by
  intro ev'
  let κ : m ≅ m := (ρᵣ m).symm ≪≫
    ⟨m ⊴ᵣ Q₀.hom, m ⊴ᵣ Q₀.inv, by simp [← actionHomRight_comp],
      by simp [← actionHomRight_comp]⟩ ≪≫ unit
  let q : m ≅ m := (ρᵣ m).symm ≪≫
    ⟨m ⊴ᵣ Q₀.hom, m ⊴ᵣ Q₀.inv, by simp [← actionHomRight_comp],
      by simp [← actionHomRight_comp]⟩ ≪≫ ρᵣ m
  have hr : ∀ (f : m ⊙ᵣ B.X ⟶ m), f ⊵ᵣ 𝟙_ C ≫ (ρᵣ m).hom = (ρᵣ (m ⊙ᵣ B.X)).hom ≫ f :=
    fun f => (actionUnitIso_hom_naturality f).symm
  have hP : P ≫ ev ≫ κ.hom = ev := by
    have h := congrArg (m ⊴ᵣ (B.X ◁ η[B.X]) ≫ ·) hmul
    simp only [← actionHomRight_comp_assoc, MonObj.mul_one] at h
    rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      action_exchange_assoc, ← actionHomRight_comp_assoc, hQ, actionHomRight_comp_assoc,
      hone] at h
    rw [← cancel_epi (m ⊴ᵣ (ρ_ B.X).hom), h, actionHom_rightUnitor, Category.assoc]
    simp only [κ, Iso.trans_hom, Iso.symm_hom]
    rw [← reassoc_of% (hr (P ≫ ev)), Iso.hom_inv_id_assoc]
  have hP' : P ≫ ev = ev ≫ κ.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, hP]
  have hκ : unit.hom ≫ κ.inv = (ρᵣ m).hom ≫ q.inv := by
    simp [κ, q]
  have hQ' : q.hom ⊵ᵣ B.X ≫ ev = m ⊴ᵣ Q ≫ ev := by
    have h := congrArg (m ⊴ᵣ (η[B.X] ▷ B.X) ≫ ·) hmul
    simp only [← actionHomRight_comp_assoc, MonObj.one_mul] at h
    rw [hP', actionHomRight_whiskerRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← comp_actionHomLeft_assoc, reassoc_of% hone, hκ,
      comp_actionHomLeft_assoc, actionHom_leftUnitor, Category.assoc,
      cancel_epi (αᵣ m (𝟙_ C) B.X).hom, cancel_epi ((ρᵣ m).hom ⊵ᵣ B.X)] at h
    conv_lhs => rw [h]
    rw [← comp_actionHomLeft_assoc, Iso.hom_inv_id, id_actionHomLeft, Category.id_comp]
  let v : m ≅ m := (ρᵣ m).symm ≪≫ unit
  have hv : κ.inv ≫ q.hom = v.inv := by
    simp [κ, q, v]
  have hv' : unit.hom ≫ v.inv = (ρᵣ m).hom := by
    simp [v]
  rw [show ev' = ev ≫ v.inv from rfl]
  refine ⟨fun c => ?_, ?_, ?_⟩
  · have h := (((Iso.refl (m ⊙ᵣ c)).homCongr v.symm).bijective).comp (hbij c)
    convert h using 1
    funext g
    simp
  · rw [reassoc_of% hone, hv']
  · rw [reassoc_of% hmul, hP', ← hv, comp_actionHomLeft_assoc, comp_actionHomLeft_assoc,
      comp_actionHomLeft_assoc, ← reassoc_of% hQ']

/-- An evaluation with the product law up to an automorphism of each of the two factors gives one
with the unit and product laws, by the unit laws of the algebra. -/
theorem exists_evaluation_of_twisted (m : M) (B : Mon C) (ev : m ⊙ᵣ B.X ⟶ m)
    (hbij : ∀ c : C, Function.Bijective fun g : c ⟶ B.X => m ⊴ᵣ g ≫ ev)
    (unit : m ⊙ᵣ 𝟙_ C ≅ m) (hone : m ⊴ᵣ η[B.X] ≫ ev = unit.hom) (P : m ⊙ᵣ B.X ⟶ m ⊙ᵣ B.X)
    (Q : B.X ⟶ B.X) (Q₀ : 𝟙_ C ≅ 𝟙_ C) (hQ : η[B.X] ≫ Q = Q₀.hom ≫ η[B.X])
    (hmul : m ⊴ᵣ μ[B.X] ≫ ev =
      (αᵣ m B.X B.X).hom ≫ (P ≫ ev) ⊵ᵣ B.X ≫ m ⊴ᵣ Q ≫ ev) :
    ∃ ev' : m ⊙ᵣ B.X ⟶ m, (∀ c : C, Function.Bijective fun g : c ⟶ B.X => m ⊴ᵣ g ≫ ev') ∧
      m ⊴ᵣ η[B.X] ≫ ev' = (ρᵣ m).hom ∧
      m ⊴ᵣ μ[B.X] ≫ ev' = (αᵣ m B.X B.X).hom ≫ ev' ⊵ᵣ B.X ≫ ev' :=
  ⟨_, evaluation_of_twisted m B ev hbij unit hone P Q Q₀ hQ hmul⟩

/-- Automorphisms of the two factors pass to the evaluations. -/
theorem twisted_evaluation (m : M) {X : C} (P : m ⊙ᵣ X ⟶ m ⊙ᵣ X) (Q : X ⟶ X)
    (ev : m ⊙ᵣ X ⟶ m) :
    ((αᵣ m X X).hom ≫ P ⊵ᵣ X ≫ (m ⊙ᵣ X) ⊴ᵣ Q) ≫ ev ⊵ᵣ X ≫ ev =
      (αᵣ m X X).hom ≫ (P ≫ ev) ⊵ᵣ X ≫ m ⊴ᵣ Q ≫ ev := by
  rw [Category.assoc, Category.assoc, action_exchange_assoc, comp_actionHomLeft_assoc]

/-- The same, with the evaluation given at an isomorphic object. -/
theorem nonempty_iso_internalEnd_of_iso {m m' : M} (ω : m' ≅ m) [(actionLeft C m).IsLeftAdjoint]
    (B : Mon C) (ev : m' ⊙ᵣ B.X ⟶ m')
    (hbij : ∀ c : C, Function.Bijective fun g : c ⟶ B.X => m' ⊴ᵣ g ≫ ev)
    (hone : m' ⊴ᵣ η[B.X] ≫ ev = (ρᵣ m').hom)
    (hmul : m' ⊴ᵣ μ[B.X] ≫ ev = (αᵣ m' B.X B.X).hom ≫ ev ⊵ᵣ B.X ≫ ev) :
    Nonempty (MonoidalRightAction.internalEnd (A := C) m ≅ B) := by
  refine nonempty_iso_internalEnd m B (ω.inv ⊵ᵣ B.X ≫ ev ≫ ω.hom) (fun c => ?_) ?_ ?_
  · have E : Function.Bijective fun h : m' ⊙ᵣ c ⟶ m' => ω.inv ⊵ᵣ c ≫ h ≫ ω.hom :=
      ((⟨ω.hom ⊵ᵣ c, ω.inv ⊵ᵣ c, by simp [← comp_actionHomLeft],
        by simp [← comp_actionHomLeft]⟩ : m' ⊙ᵣ c ≅ m ⊙ᵣ c).homCongr ω).bijective
    convert E.comp (hbij c) using 1
    funext g
    simp only [Function.comp_apply, action_exchange_assoc, Category.assoc]
  · rw [action_exchange_assoc, reassoc_of% hone, actionUnitIso_hom_naturality,
      ← comp_actionHomLeft_assoc]
    simp
  · rw [action_exchange_assoc, reassoc_of% hmul]
    have h := actionAssocIso_hom_naturality (D := M) ω.inv (𝟙 B.X) (𝟙 B.X)
    simp only [id_tensorHom_id, actionHom_id] at h
    rw [reassoc_of% h]
    refine congrArg (_ ≫ ·) ?_
    simp only [← comp_actionHomLeft_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Action

section Modules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {a b : C} [MonObj a] [MonObj b]

/-- Restriction along inverse isomorphisms of algebras is the identity. -/
def comapInverseIso (f : a ⟶ b) (g : b ⟶ a) [IsMonHom f] [IsMonHom g] (h : f ≫ g = 𝟙 a) :
    Mod.comap (D := C) g ⋙ Mod.comap (D := C) f ≅ 𝟭 (Mod C a) :=
  NatIso.ofComponents
    (fun N =>
      { hom := Mod.Hom.mk' (𝟙 N.X) (by
          change (f ▷ N.X ≫ g ▷ N.X ≫ ModObj.smul (M := a) (X := N.X)) ≫ 𝟙 N.X =
            a ◁ 𝟙 N.X ≫ ModObj.smul (M := a) (X := N.X)
          rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
            ← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp])
        inv := Mod.Hom.mk' (𝟙 N.X) (by
          change ModObj.smul (M := a) (X := N.X) ≫ 𝟙 N.X =
            a ◁ 𝟙 N.X ≫ f ▷ N.X ≫ g ▷ N.X ≫ ModObj.smul (M := a) (X := N.X)
          rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
            ← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp])
        hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
        inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Isomorphic algebras have equivalent categories of modules. -/
theorem nonempty_modEquiv {a b : Mon C} (e : a ≅ b) : Nonempty (Mod C a.X ≌ Mod C b.X) :=
  ⟨CategoryTheory.Equivalence.mk (Mod.comap (D := C) e.inv.hom) (Mod.comap (D := C) e.hom.hom)
    (comapInverseIso e.hom.hom e.inv.hom (congrArg Mon.Hom.hom e.hom_inv_id)).symm
    (comapInverseIso e.inv.hom e.hom.hom (congrArg Mon.Hom.hom e.inv_hom_id))⟩

end Modules

section Endgame

open Canon (BalancedBraided SurfaceOrientation MarkedInterval PresentableLinearCategory
  IsCocontinuousBilinear)

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S} {I : MarkedInterval o}
  {D D' : PresentableLinearCategory.{w, v, uD} k}

/-- The endgame: the moduli algebra of one factorization homology is the algebra of internal
endomorphisms of the distinguished object of any other whose action is that of the marked
interval. -/
theorem exists_internalEnd_iso_of_isFactorizationHomology {σ : Canon.DiscCocone k A D.carrier o}
    (hσ : σ.IsFactorizationHomology) (T : I.BoundaryAction σ) {B : Mon A}
    (hB : T.IsModuliAlgebra B) [MonoidalRightAction A D'.carrier]
    {τ : Canon.DiscCocone k A D'.carrier o} (hτ : τ.IsFactorizationHomology)
    (hc : IsCocontinuousBilinear k (curriedAction A D'.carrier))
    (T' : MarkedInterval.JoinCoconeIso I τ (curriedAction A D'.carrier)) {O : D'.carrier}
    (ω : τ.distinguished ≅ O) [(actionLeft A O).IsLeftAdjoint]
    (htensor : ∃ (P : ∀ a, τ.distinguished ⊙ᵣ a ⟶ τ.distinguished ⊙ᵣ a) (Q : 𝟭 A ≅ 𝟭 A),
      ∀ a b : A, (T'.tensorIso a b).inv = (αᵣ τ.distinguished a b).hom ≫
        P a ⊵ᵣ b ≫ (τ.distinguished ⊙ᵣ a) ⊴ᵣ Q.hom.app b) :
    Nonempty (MonoidalRightAction.internalEnd (A := A) O ≅ B) ∧
      Nonempty (D'.carrier ≌ D.carrier) := by
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_isEquivalence_of_isFactorizationHomology hσ hτ
  refine ⟨?_, ⟨Φ.functor.asEquivalence⟩⟩
  obtain ⟨ev, hev⟩ := hB
  obtain ⟨ev', hbij, hone, hmul⟩ := exists_evaluates T.insertion T' Φ i.hom hτ T.colinear hc B ev
    (evaluates_of_isEvaluation hev)
  obtain ⟨P, Q, hPQ⟩ := htensor
  obtain ⟨ev'', hbij', hone', hmul'⟩ := exists_evaluation_of_twisted τ.distinguished B ev' hbij
    T'.unitIso hone (P B.X) (Q.hom.app B.X) (Q.app (𝟙_ A)) (Q.hom.naturality η[B.X]) (by
      refine hmul.trans ?_
      show (T'.tensorIso B.X B.X).inv ≫ ev' ⊵ᵣ B.X ≫ ev' = _
      rw [hPQ]
      exact twisted_evaluation _ _ _ _)
  exact nonempty_iso_internalEnd_of_iso ω B ev'' hbij' hone' hmul'

end Endgame

end FactorizationHomology.Bridge
