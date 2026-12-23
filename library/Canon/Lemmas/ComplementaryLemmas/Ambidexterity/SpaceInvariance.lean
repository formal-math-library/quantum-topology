import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Semiadditive
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Choices

/-!
# Ambidextrous Kan complexes and sums do not depend on choices

Let `q` be a Beck–Chevalley fibration over the ∞-category of Kan complexes, with two choices `D` and
`D'` of adjunctions and kernel pairs.  A Kan complex that is ambidextrous for `D` is so for `D'`, and
the integrals over a finite `n`-type agree.  In particular the `n`-fold sum maps are equal.

## Main results

* `ComplementaryLemmas.isAmbidextrousSpace_of_choice`, `ComplementaryLemmas.isNSemiadditive_of_choice`.
* `ComplementaryLemmas.choice_spaceIntegral`, `ComplementaryLemmas.choice_nFoldSum`: integrals and sums.
-/

universe u

open CategoryTheory Bicategory Limits Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatSpaceInvariance (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {LS : SSet.{u + 1}} {q : LS ⟶ kanComplexNerve.{u}} [InnerFibration q]

section

variable (D D' : BaseChange q) {X : SSet.{u}}

/-- Weak ambidexterity of a Kan complex does not depend on choices. -/
theorem isWeaklyAmbidextrousSpace_iff :
    IsWeaklyAmbidextrousSpace D X ↔ IsWeaklyAmbidextrousSpace D' X := by
  have := D.quasicategory
  exact and_congr_right fun _ => forall₂_congr fun _ _ => forall₂_congr fun _ _ =>
    forall_congr' fun f => isWeaklyAmbidextrous_iff D.toBaseChangeData D'.toBaseChangeData f

/-- Ambidexterity of a Kan complex does not depend on choices. -/
theorem isAmbidextrousSpace_of_choice (hX : IsAmbidextrousSpace D X) :
    IsAmbidextrousSpace D' X := by
  have := D.quasicategory
  obtain ⟨h, hA⟩ := hX
  refine ⟨(isWeaklyAmbidextrousSpace_iff D D').1 h, fun s t hs ht f => ?_⟩
  obtain ⟨A, hA⟩ := hA hs ht f
  obtain ⟨A', -, hA'⟩ := choice_adjunction D.toBaseChangeData D'.toBaseChangeData _ _ A hA
  exact ⟨A', hA'⟩

/-- `n`-semiadditivity does not depend on choices. -/
theorem isNSemiadditive_of_choice {n : ℤ} (hC : IsNSemiadditive D n) : IsNSemiadditive D' n :=
  ⟨hC.1, fun X hX => isAmbidextrousSpace_of_choice D D' (hC.2 X hX)⟩

end

variable {D D' : BaseChange q} {n : ℤ} (hC : IsNSemiadditive D n) (hC' : IsNSemiadditive D' n)
  {s t : kanComplexNerve.{u} _⦋0⦌} (ht : Nonempty (IsTerminal (kanComplexNerveObj t)))
  (f : SSet.Edge s t)

/-- The canonical isomorphisms carry the unit `μ_X` of one choice to that of the other. -/
theorem choice_spaceUnit {X : SSet.{u}} (hX : IsFiniteNType n X)
    (hs : Nonempty (kanComplexNerveObj s ≅ X)) : have := D.quasicategory
    hC.unit hX hs ht f ≫ (choicePull D.toBaseChangeData D'.toBaseChangeData f).hom ▷
      (D.adj f).push ≫ (D'.adj f).pull ◁
        (choicePush D.toBaseChangeData D'.toBaseChangeData f).hom = hC'.unit hX hs ht f := by
  have := D.quasicategory
  obtain ⟨A, hA, hA'⟩ := choice_adjunction D.toBaseChangeData D'.toBaseChangeData _
    ((hC'.2 X hX).choose.2 hs ht f) _ ((hC.2 X hX).choose_spec hs ht f).choose_spec
  exact hA.symm.trans (unit_eq_of_counit_eq
    (hA'.trans ((hC'.2 X hX).choose_spec hs ht f).choose_spec.symm))

/-- **Integrals over a finite `n`-type do not depend on choices.** -/
theorem choice_spaceIntegral {X : SSet.{u}} (hX : IsFiniteNType n X)
    (hs : Nonempty (kanComplexNerveObj s ≅ X)) {T : QCat.{u + 1}} {c d : T ⟶ fiberQCat q t}
    {u : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull} {u' : c ≫ (D'.adj f).pull ⟶ d ≫ (D'.adj f).pull}
    (hu : have := D.quasicategory
      u ≫ d ◁ (choicePull D.toBaseChangeData D'.toBaseChangeData f).hom =
        c ◁ (choicePull D.toBaseChangeData D'.toBaseChangeData f).hom ≫ u') :
    hC.integral hX hs ht f u = hC'.integral hX hs ht f u' :=
  have := D.quasicategory
  integral_congr _ _ (choice_spaceUnit hC hC' ht f hX hs) (choice_counit _ _ f) hu

/-- **The `n`-fold sum map does not depend on choices.** -/
theorem choice_nFoldSum (hC : IsNSemiadditive D 0) (hC' : IsNSemiadditive D' 0) (n : ℕ)
    (hS : IsFiniteNType 0 ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n))))
    (hs : Nonempty (kanComplexNerveObj s ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n)))) {T : QCat.{u + 1}}
    (c : T ⟶ fiberQCat q t) : hC.nFoldSum n hS hs ht f c = hC'.nFoldSum n hS hs ht f c :=
  choice_spaceIntegral hC hC' ht f hS hs ((Category.id_comp _).trans (Category.comp_id _).symm)

end ComplementaryLemmas
