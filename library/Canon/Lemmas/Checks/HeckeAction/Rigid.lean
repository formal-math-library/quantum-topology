import Canon.Lemmas.Checks.HeckeAction.Idle
import Canon.Lemmas.FurtherTheory.ConicalExcision.ContractibleTarget
import Canon.Lemmas.InfinityCat.ElementsModule
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Colours that cannot be replaced by isomorphic ones

A module with one object over a symmetric monoidal infinity-category with two isomorphic colours of
each kind: the object has one of them, so the other one does not come from an object.

## Main results

* `LanglandsStatement.ConstantAction.not_isIsofibration_lift_rigid`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat FurtherTheory.CodiscreteTarget

noncomputable section

namespace LanglandsStatement.ConstantAction

/-- The one object has the first of two isomorphic colours at each place. -/
def rigid : NMarked.{u} Unit ⟶ target (ULift.{u} Bool) :=
  lift NMarked.collapse (SSet.const (choice false))

theorem rigid_comp : rigid.{u} ≫ proj (ULift.{u} Bool) = 𝟙 _ ≫ NMarked.collapse :=
  (lift_fst _ _).trans (Category.id_comp _).symm

/-- An isomorphic colour does not come from an object. -/
theorem not_isIsofibration_lift_rigid : ¬ InfinityCat.IsIsofibration
    (pullback.lift rigid (𝟙 _) rigid_comp : NMarked.{u} Unit ⟶
      pullback (proj (ULift.{u} Bool)) NMarked.collapse) := by
  intro h
  have hc : (lift (SSet.const (NFin.pt.{u} 0)) (𝟙 _) : nerve (Codiscrete (ULift.{u} Bool)) ⟶
      target (ULift.{u} Bool)) ≫ proj _ =
        SSet.const (NMarked.pt.{u} (ι := Unit) 0) ≫ NMarked.collapse := by
    rw [lift_fst, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  let j : nerve (Codiscrete (ULift.{u} Bool)) ⟶
      pullback (proj (ULift.{u} Bool)) (NMarked.collapse.{u} (ι := Unit)) :=
    pullback.lift (lift (SSet.const (NFin.pt 0)) (𝟙 _)) (SSet.const (NMarked.pt 0)) hc
  let i := Codiscrete.iso (Codiscrete.mk (ULift.up.{u} false)) (Codiscrete.mk (ULift.up.{u} true))
  let κ : Edge (choice.{u} false) (choice true) := nerve.edgeMk i.hom
  have hF := fun {Δ} (w : (NMarked.{u} Unit).obj Δ) =>
    ElementsModule.pullback_lift_app rigid (𝟙 _) rigid_comp w
  have hj := fun {Δ} (w : (nerve (Codiscrete (ULift.{u} Bool))).obj Δ) =>
    ElementsModule.pullback_lift_app (lift (SSet.const (NFin.pt.{u} 0)) (𝟙 _))
      (SSet.const (NMarked.pt.{u} (ι := Unit) 0)) hc w
  have h₀ : rigid.app _ (NMarked.pt.{u} 0) =
      (lift (SSet.const (NFin.pt.{u} 0)) (𝟙 _) : nerve (Codiscrete (ULift.{u} Bool)) ⟶
        target (ULift.{u} Bool)).app _ (choice false) := by
    refine Prod.ext ?_ ?_
    · change NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) 0) =
        (SSet.const (NFin.pt.{u} 0) : nerve (Codiscrete (ULift.{u} Bool)) ⟶ _).app _ (choice false)
      exact (ComposableArrows.ext₀ rfl : _ = NFin.pt.{u} 0).trans
        (InfinityCat.const_app_vertex _ _).symm
    · exact InfinityCat.const_app_vertex (choice.{u} false) (NMarked.pt.{u} (ι := Unit) 0)
  have hx : (pullback.lift rigid (𝟙 _) rigid_comp : NMarked.{u} Unit ⟶
      pullback (proj (ULift.{u} Bool)) NMarked.collapse).app _ (NMarked.pt 0) =
        j.app _ (choice false) :=
    app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
      ((hF _).1.trans (h₀.trans (hj _).1.symm))
      ((hF _).2.trans ((InfinityCat.const_app_vertex _ _).symm.trans (hj _).2.symm))
  obtain ⟨I⟩ := nerve.nonempty_invStruct_edgeMk i.hom
  obtain ⟨x', e, -, he⟩ := h.2.2.2 (NMarked.pt 0) (j.app _ (choice true))
    (Edge.mk (κ.map j).edge ((κ.map j).src_eq.trans hx.symm) (κ.map j).tgt_eq) ⟨(I.map j).ofEq rfl⟩
  have h₁ :=
    congrArg (fun z => ((pullback.fst (proj (ULift.{u} Bool)) NMarked.collapse).app _ z).2) he
  have h₂ := (congrArg Prod.snd (hF e.edge).1).symm.trans
    (h₁.trans (congrArg Prod.snd (hj κ.edge).1))
  exact Bool.noConfusion (congrArg (fun z : (nerve (Codiscrete (ULift.{u} Bool))) _⦋1⦌ =>
    (z.obj 1).as.down) h₂)

/-- Maps between contractible infinity-categories are equivalences. -/
theorem isEquivalence_of_forall_areNaturallyEquivalent {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] (f : X ⟶ Y) (x : X _⦋0⦌) (hX : ∀ a b : X ⟶ X, AreNaturallyEquivalent a b)
    (hY : ∀ a b : Y ⟶ Y, AreNaturallyEquivalent a b) : IsEquivalence f :=
  ⟨inferInstance, inferInstance, SSet.const x, hX _ _, hY _ _⟩

/-- The Segal condition holds. -/
theorem segal_rigid (n : ℕ) : ∃ F : (fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt n) : SSet.{u}) ⟶
      fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt 0),
    IsAssociatedFunctor (𝟙 _) (NMarked.forgetEdge Unit n) F ∧
      IsEquivalence (lift (fibreMapOver NMarked.collapse rigid rigid_comp (NMarked.pt n)) F) := by
  have hM := isCoCartesianFibration_id (NMarked.{u} Unit)
  have := hM.1
  have := (inferInstance : IsSymmetricMonoidal (proj (ULift.{u} Bool))).isCoCartesianFibration.1
  have := quasicategory_fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt n)
  have := quasicategory_fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt 0)
  have := quasicategory_fibre (proj (ULift.{u} Bool))
    (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n))
  have := quasicategory_tensorObj (fibre (proj (ULift.{u} Bool)) (NMarked.collapse.app _
    (NMarked.pt.{u} (ι := Unit) n)) : SSet.{u}) (fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt 0))
  obtain ⟨F, hF⟩ :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hM (NMarked.forgetEdge Unit n)
  refine ⟨F, hF, isEquivalence_of_forall_areNaturallyEquivalent _
    ⟨NMarked.pt n, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
    (fun a b => hom_fibre_ext_of_mono _ a b ▸ areNaturallyEquivalent_refl _) fun a b => ?_⟩
  have hs : a ≫ snd _ _ = b ≫ snd _ _ := hom_fibre_ext_of_mono _ _ _
  have h := (areNaturallyEquivalent_of_iso (fibreFstIso _ _ _)
    (a ≫ fst _ _) (b ≫ fst _ _)).prod_lift (areNaturallyEquivalent_refl (a ≫ snd _ _))
  have ha : lift (a ≫ fst _ _) (a ≫ snd _ _) = a := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have hb : lift (b ≫ fst _ _) (a ≫ snd _ _) = b := by
    rw [hs, ← comp_lift, lift_fst_snd, Category.comp_id]
  rwa [ha, hb] at h

end LanglandsStatement.ConstantAction

end
