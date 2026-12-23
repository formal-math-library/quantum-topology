import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.PairMapping
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.PairNerve
import Canon.Lemmas.InfinityCat.CoherentCartesian
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CoherentQuasicategory

/-!
# Lifts of the map from the pairs to the one-member families

The correspondence of the pairs with a fixed member has Cartesian lifts of the edge of the
interval at every presentable quasicategory whose quasicategory of colimit preserving functors
from the fixed member is presentable: evaluation is one.

## Main results

* `FieldTheoryResults.SurfaceTFT.PairCategory.innerFibration_toInterval`
* `FieldTheoryResults.SurfaceTFT.PairCategory.isCartesianEdge_evalHom`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite InfinityCat InfinityCat.PresentableFamily HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet hiding fullSubcomplex core

noncomputable section

namespace FieldTheoryResults.SurfaceTFT.PairCategory

variable (V : PresentableObj.{w, u})

/-- The simplicial functor to the sides, with discrete mapping objects. -/
def sideFunctor :
    EnrichedFunctor SSet.{u} (subcategory V).Obj (CoherentNerve.DiscreteHoms Side.{u}) where
  obj X := ⟨sideOf X⟩
  map X Y :=
    { app := fun _ => ↾fun s =>
        InducedCategory.homMk (homOfLE (ULift.up_le.2 (sideOf_le V s)))
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ =>
        side_hom_subsingleton.elim _ _ }
  map_id _ := by ext _ _; exact side_hom_subsingleton.elim _ _
  map_comp _ _ _ := by ext _ _; exact side_hom_subsingleton.elim _ _

/-- The map to the interval is that of the simplicial functor to the sides. -/
theorem toInterval_eq :
    toInterval V = (CoherentNerve.mapOfEnriched (sideFunctor V) ≫
      CoherentNerve.DiscreteHoms.toNerve Side.{u}) ≫
          nerveMap CoherentNerve.DiscreteHoms.forget := by
  ext d S
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => side_hom_subsingleton.elim _ _

/-- The map to the interval is an inner fibration. -/
theorem innerFibration_toInterval : InnerFibration (toInterval V) :=
  innerFibration_of_quasicategory_nerve (toInterval V)

/-- The simplicial functor to the sides is a Kan fibration on mapping objects. -/
theorem fibration_sideFunctor (x y : (subcategory V).Obj) :
    Fibration ((sideFunctor V).map x y) := by
  have : ∀ (A B : Side.{u}) (d : SimplexCategoryᵒᵖ), Subsingleton
      ((CoherentNerve.DiscreteHoms.homSet (D := Side.{u}) ⟨A⟩ ⟨B⟩).obj d) :=
    fun _ _ _ => side_hom_subsingleton
  rw [fibration_iff]
  intro A B ι hι
  simp only [J, MorphismProperty.iSup_iff] at hι
  obtain ⟨m, hm⟩ := hι
  obtain ⟨i⟩ := hm
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  have := kanComplex_sHom V x y
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling σ₀
  exact ⟨⟨{ l := σ, fac_left := hσ.symm, fac_right := by ext d s; exact Subsingleton.elim _ _ }⟩⟩

variable {V} {D : PresentableObj.{w, u}}
  (hH : InfinityCat.IsPresentable.{w} (fullSubcomplex ((ihom V.carrier).obj D.carrier)
    (cocontinuousMaps.{w} V.carrier D.carrier) : SSet.{u}))

/-- Composition with evaluation has the relative lifting property. -/
theorem isLiftingCoCartesianRel_evalHom :
    CoherentNerve.IsLiftingCoCartesianRel (CoherentNerve.oppositeFunctor (sideFunctor V))
      (evalHom hH).op := by
  rintro ⟨Z⟩ K S y₀ x g - hy hx
  have hsub : ∀ (A B : Side.{u}) (d : SimplexCategoryᵒᵖ), Subsingleton
      ((CoherentNerve.DiscreteHoms.homSet (D := Side.{u}) ⟨A⟩ ⟨B⟩).obj d) :=
    fun _ _ _ => side_hom_subsingleton
  rcases Z with A | A
  · have := isIso_postcompEval hH A
    refine ⟨x ≫ inv (postcompEval hH A), ?_, ?_, fun d k => ?_⟩
    · rw [← cancel_mono (postcompEval hH A), Category.assoc, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
      ext d s
      exact (hy d s).symm
    · ext d s
      exact Subsingleton.elim _ _
    · exact congrArg (fun m => m.app d (x.app d k)) (IsIso.inv_hom_id (postcompEval hH A))
  · have hempty : ∀ d, IsEmpty (K.obj d) := fun d =>
      ⟨fun k => absurd (show (1 : Fin 2) ≤ 0 from ULift.up_le.1 (leOfHom (g.app d k).hom))
        (by decide)⟩
    refine ⟨{ app := fun d => ↾fun k => (hempty d).elim k
              naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun k => (hempty d).elim k },
      ?_, ?_, fun d k => (hempty d).elim k⟩
    · ext d s
      exact (hempty d).elim s.1
    · ext d k
      exact (hempty d).elim k

/-- The map to the interval is an isomorphism after that of the simplicial functor to the
sides. -/
theorem exists_isIso_toInterval_eq :
    ∃ r : SimplicialNerve (CoherentNerve.DiscreteHoms Side.{u}) ⟶ nerve Side.{u},
      IsIso r ∧ toInterval V = CoherentNerve.mapOfEnriched (sideFunctor V) ≫ r := by
  have := CoherentNerve.DiscreteHoms.isIso_toNerve Side.{u}
  have : IsIso (nerveMap (CoherentNerve.DiscreteHoms.forget (D := Side.{u}))) :=
    ⟨nerveMap CoherentNerve.DiscreteHoms.equivalence.inverse, rfl, rfl⟩
  exact ⟨_, inferInstance, (toInterval_eq V).trans (Category.assoc _ _ _)⟩

/-- **Evaluation is Cartesian over the edge of the interval.** -/
theorem isCartesianEdge_evalHom :
    SSet.IsCartesianEdge (toInterval V)
      ((CoherentNerve.ofNerve (subcategory V).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (evalHom hH))) := by
  obtain ⟨r, hr, e⟩ := exists_isIso_toInterval_eq (V := V)
  intro n σ τ hσ sq
  have h := CoherentNerve.isCartesianEdge_mapOfEnriched (sideFunctor V) (fibration_sideFunctor V)
    (evalHom hH) (isLiftingCoCartesianRel_evalHom hH)
  have sq' : CommSq σ (horn (n + 2) (Fin.last (n + 2))).ι
      (CoherentNerve.mapOfEnriched (sideFunctor V)) (τ ≫ inv r) := ⟨by
    rw [← cancel_mono r]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (congrArg (σ ≫ ·) e).symm.trans sq.w⟩
  have := h n σ (τ ≫ inv r) hσ sq'
  exact ⟨⟨{
    l := sq'.lift
    fac_left := sq'.fac_left
    fac_right := (congrArg (sq'.lift ≫ ·) e).trans ((reassoc_of% sq'.fac_right) r |>.trans (by
      rw [IsIso.inv_hom_id, Category.comp_id])) }⟩⟩

end FieldTheoryResults.SurfaceTFT.PairCategory
