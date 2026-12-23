import Canon.DGGPR.StateSpace.Proofs.Bichrome.Word
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Values

/-!
# The value of a capped word

A word with strands whose cycles are turned blue has the value of a form beside the cap of the
strands. The trace of a filling against it is the trace of its reading against the form and the
vector of the cap.

## Main results

* `FieldTheoryResults.DGGPR.whiskerRight_cap_comp`: the form of a word.
* `FieldTheoryResults.DGGPR.trace_bend_comp_capVector`: the trace of a filling.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning DGGPR.StateSpace TensorCat
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable {Q Q' : C} [ExactPairing Q Q']

/-- The vector of a cap evaluates to the cap. -/
theorem capVector_comp_evaluation (c : Q ⟶ 𝟙_ C) :
    capVector (Q' := Q') c ▷ Q ≫ ε_ Q Q' = (λ_ Q).hom ≫ c := by
  have e := capVector_comp_symm (Q' := Q') c (ρ_ Q).inv
  have h : (tensorLeftHomEquiv Q Q Q' (𝟙_ C)).symm (ρ_ Q).inv = ε_ Q Q' := by
    simp [tensorLeftHomEquiv, unitors_equal]
  rw [h] at e
  rw [← cancel_epi (λ_ Q).inv, e]
  simp [unitors_equal]

end

variable [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The vector of a cap evaluates on the other side to the cap, too. -/
theorem whiskerLeft_capVector_comp_twistedEvaluation (hθ : IsRibbon θ) {Q : C} (c : Q ⟶ 𝟙_ C) :
    Q ◁ capVector (Q' := (Qᘁ : C)) c ≫ ModifiedTrace.twistedEvaluation θ Q = (ρ_ Q).hom ≫ c := by
  have key : ∀ t : Q ⟶ Q, t ≫ c = c → Q ◁ capVector (Q' := (Qᘁ : C)) c ≫ t ▷ (Qᘁ : C) ≫
      (β_ Q (Qᘁ : C)).hom ≫ ε_ Q (Qᘁ : C) = (ρ_ Q).hom ≫ c := fun t ht => by
    rw [whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc,
      capVector_comp_evaluation]
    simp [ht]
  refine key (θ.hom.app Q) ((θ.hom.naturality c).symm.trans ?_)
  rw [hθ.1.app_tensorUnit]
  exact Category.comp_id _

section Trace

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

omit [BraidedCategory C] in
/-- The vectors of the caps of isomorphic objects. -/
theorem capVector_comp_of_bend {Q Q' : C} {a : Q ⟶ Q'} {u : (Q'ᘁ : C) ⟶ (Qᘁ : C)}
    (hu : ∀ (X : C) (f : 𝟙_ C ⟶ Q ⊗ X),
      bend (k := k) Q' X (f ≫ a ▷ X) = u ≫ bend (k := k) Q X f) (c : Q' ⟶ 𝟙_ C) :
    capVector c ≫ u = capVector (Q' := (Qᘁ : C)) (a ≫ c) := by
  have hη : bend (k := k) Q (Qᘁ : C) (η_ Q (Qᘁ : C)) = 𝟙 _ := by
    rw [bend_apply]
    simp [tensorLeftHomEquiv]
  have e := congrArg (capVector c ≫ ·) (hu _ (η_ Q (Qᘁ : C)))
  simp only [hη, Category.comp_id, capVector_comp_bend] at e
  rw [← e, capVector]
  simp

/-- A coupon into the loops, bent and closed by a form and the vector of a cap, has the value of its
reading. -/
theorem trace_bend_comp_capVector (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (g : ℕ)
    (R : FreeMonoidalCategory (C × Bool))
    (hP : isProjective C ((rowObj (RibbonDiagramB.ends R))ᘁ : C))
    (hP' : isProjective C ((RibbonDiagramB.obj R)ᘁ : C))
    (c : rowObj (RibbonDiagramB.ends R) ⟶ 𝟙_ C) (x : BraidRep.tensorPow F (g + 1) ⟶ 𝟙_ C)
    (X : ℕ → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j)) :
    t ⟨_, hP'⟩ (bend (k := k) (RibbonDiagramB.obj R) _
        (φ ≫ (rowSplit g (RibbonDiagramB.ends R) fun j => X j).hom ≫
          (rowObjIso R rfl).hom ▷ _) ≫ loopLegs i (g + 1) (fun j => X j) ≫
            x ≫ capVector ((rowObjIso R rfl).inv ≫ c)) =
      t ⟨_, hP⟩ (couponReading k i g (RibbonDiagramB.ends R) (fun j => X j) φ ≫
        x ≫ capVector c) := by
  set a := rowObjIso R rfl
  obtain ⟨u, hu⟩ := exists_iso_bend (k := k) a.symm
  have hc : capVector (a.inv ≫ c) = capVector c ≫ u.hom :=
    (capVector_comp_of_bend hu c).symm
  have e := hu _ (φ ≫ (rowSplit g (RibbonDiagramB.ends R) fun j => X j).hom ≫ a.hom ▷ _)
  simp only [Category.assoc, Iso.symm_hom, hom_inv_whiskerRight, Category.comp_id] at e
  rw [couponReading_eq_bend_comp, e, hc]
  exact (congrArg (t ⟨_, hP'⟩) (by simp only [Category.assoc])).trans
    (trace_comp_iso ht hP' hP u _ _ (x ≫ capVector c))

end Trace

/-- The row of a word with strands. -/
abbrev strandRow (A : C) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.unit.tensor .unit).tensor (guideRow (.of (A, true)) (.of (A, false)))

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] in
/-- The places of the row of a word with strands. -/
theorem rowPlace_strandRow (A : C) (j : Fin (RibbonDiagramB.ends (strandRow A)).length) :
      16 / 5 * RibbonDiagramB.rowY (strandRow A) j - 5 / 2 =
        Handlebody.rowPlace (RibbonDiagramB.ends (strandRow A)).length j := by
  have key : ∀ j : Fin 2, 16 / 5 * RibbonDiagramB.rowY (strandRow A) j - 5 / 2 =
        Handlebody.rowPlace 2 j := fun j => by
    fin_cases j <;> norm_num [RibbonDiagramB.rowY, RibbonDiagramB.places, Handlebody.rowPlace,
      legPlace, Block.app_comp, Block.rHalf, Block.lHalf, Block.app_rect]
  exact key j
omit [BraidedCategory C] in
/-- The object of the row of a word with strands. -/
theorem rowObjIso_strandRow_comp (A : C) {X : C} (c : A ⊗ (Aᘁ : C) ⟶ X) :
    (rowObjIso (strandRow A) rfl).hom ≫ (λ_ (𝟙_ C)).hom ▷ ((𝟙_ C ⊗ A) ⊗ (Aᘁ : C)) ≫
      (λ_ _).hom ≫ (λ_ A).hom ▷ (Aᘁ : C) ≫ c = c := by
  have key : ∀ {D : C}, (𝟙 (A ⊗ D) ≫ (λ_ (A ⊗ D)).inv ≫ (((λ_ (𝟙_ C)).inv ≫
        (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C))) ⊗ₘ (𝟙 (A ⊗ D) ≫ (((λ_ A).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 A)) ⊗ₘ 𝟙 D)))) ≫
      (λ_ (𝟙_ C)).hom ▷ ((𝟙_ C ⊗ A) ⊗ D) ≫ (λ_ _).hom ≫ (λ_ A).hom ▷ D = 𝟙 _ := by
    intro D
    simp [MonoidalCategory.tensorHom_def]
  have comp : ∀ {W Q T S : C} (h : W ⟶ Q) (a : Q ⟶ T) (b : T ⟶ S) (d : S ⟶ W) (c : W ⟶ X),
      h ≫ a ≫ b ≫ d = 𝟙 W → h ≫ a ≫ b ≫ d ≫ c = c := fun h a b d c e => by
    rw [← Category.assoc b, ← Category.assoc a, ← Category.assoc h, e, Category.id_comp]
  exact comp _ _ _ _ _ key

/-- The form of a word with strands whose cycles are turned blue. -/
theorem whiskerRight_cap_comp (hθ : IsRibbon θ) {A : C} {F : C} {n : ℕ}
    {c : (𝟙_ C ⊗ A) ⊗ (Aᘁ : C) ⟶ 𝟙_ C}
    (hc : c = (λ_ A).hom ▷ (Aᘁ : C) ≫ ModifiedTrace.twistedEvaluation θ A)
    (x : BraidRep.tensorPow F n ⟶ 𝟙_ C) :
    ((λ_ (𝟙_ C)).hom ▷ ((𝟙_ C ⊗ A) ⊗ (Aᘁ : C)) ≫ (λ_ _).hom ≫ c) ▷ GluingPattern.tensorPow F n ≫
        (λ_ _).hom ≫ (powIso F n).hom ≫ x =
      RibbonDiagramB.obj (strandRow A) ◁ ((powIso F n).hom ≫ x ≫
          capVector ((rowObjIso (strandRow A) rfl).inv ≫ fingerCap θ A)) ≫
        ModifiedTrace.twistedEvaluation θ (RibbonDiagramB.obj (strandRow A)) := by
  subst hc
  have key : ∀ {Q Q' M N : C} {d : Q ⟶ 𝟙_ C} {v : 𝟙_ C ⟶ Q'} {e : Q ⊗ Q' ⟶ 𝟙_ C}
      (y : M ⟶ N) (z : N ⟶ 𝟙_ C), Q ◁ v ≫ e = (ρ_ Q).hom ≫ d →
      d ▷ M ≫ (λ_ M).hom ≫ y ≫ z = Q ◁ (y ≫ z ≫ v) ≫ e := fun {Q Q' M N d v e} y z h => by
    rw [← Category.assoc y z v, MonoidalCategory.whiskerLeft_comp, Category.assoc, h,
      ← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_equal]
    simp
  refine key _ _ ((whiskerLeft_capVector_comp_twistedEvaluation hθ _).trans (congrArg (_ ≫ ·) ?_))
  exact (Iso.inv_comp_eq _).2
    (rowObjIso_strandRow_comp A (ModifiedTrace.twistedEvaluation θ A)).symm

end FieldTheoryResults.DGGPR

end
