/-
The right vertical identity expansions as a natural isomorphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ChoicesExist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Expansions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.FunctorSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.IsDefect
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightFunctor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationsExist

/-!
# The right vertical identity expansion as a natural isomorphism

The right vertical identity expansions of chosen cells form a natural isomorphism from the right
whiskers of vacuum sectors to the vacuum sectors of composite defects, by unitaries that are the
chosen presentations on products of vectors.

## Main definitions

* `FieldTheoryResults.ConformalNets.vacuumPairs`: the vacuum sector of the first of two defects.
* `FieldTheoryResults.ConformalNets.Choices.expansionIso`: the expansions.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.exists_unitary_expandRight`: they are unitaries.
* `FieldTheoryResults.ConformalNets.nonempty_choices`: there are choices.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The pair of the vacuum sector of the first defect and the second defect. -/
def vacuumPairs (O : Operations) : DefectPairs ⥤ RightWhiskerPairs where
  obj x := ⟨O.vacuumFunctor.obj x.fst, x.snd, x.eq⟩
  map {x y} f := ⟨O.vacuumFunctor.map f.fst, f.snd, by
    have h := congrArg DefectHom.tgt (O.vacuumFunctor_map_boundary f.fst).2
    exact (congrArg (· ≫ eqToHom y.eq) h).trans f.w⟩
  map_id x := StrictPullback.hom_ext (O.vacuumFunctor.map_id _) rfl
  map_comp f g := StrictPullback.hom_ext (O.vacuumFunctor.map_comp _ _) rfl

/-- There are choices. -/
theorem nonempty_choices : Nonempty Choices := by
  obtain ⟨O⟩ : Nonempty Operations := nonempty_operations_of_isDefect fun {A B C} D E F hF => by
    obtain ⟨φ⟩ := hF
    have := D.separable BiInterval.standard
    have := E.separable BiInterval.standard
    exact isDefect_fusion A.isConformal B.isConformal C.isConformal B.isFinite φ D.isDefect
      E.isDefect
  exact ⟨(exists_choices O).choose⟩

namespace Choices

variable (K : Choices)

/-- The right vertical identity expansions as a natural isomorphism. -/
def expansionIso :
    vacuumPairs K.op ⋙ K.op.whiskerRightFunctor ≅ K.op.compFunctor ⋙ K.op.vacuumFunctor :=
  NatIso.ofComponents (fun x => K.expandRight x.eq) fun {x y} f =>
    K.expandRight_natural x.eq y.eq f.fst f.snd f.w _

/-- The right vertical identity expansion is a unitary, and on products of vectors it is the chosen
presentation. -/
theorem exists_unitary_expandRight {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) :
    ∃ W : (K.op.rightFusion (K.op.vacuum D) E).product.toBimodule.space ≃ₗᵢ[ℂ]
        (K.op.vacuum (K.op.comp D E)).sector.space,
      (∀ v, (K.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom.toCLM
        ((K.op.rightFusion (K.op.vacuum D) E).iso v) = W v) ∧
      ∀ ξ η, W ((K.op.rightFusion (K.op.vacuum D) E).product.tmul ξ η) =
        (K.presentation D E).iso ((K.presentation D E).product.tmul ξ η) := by
  let r := K.op.rightFusion (K.op.vacuum D) E
  let c := K.presentation D E
  obtain ⟨-, -, W₀, hT⟩ := (exists_fusionComparison r c).choose_spec
  obtain rfl := hT.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  obtain ⟨w, hw⟩ := RelativeTensorProduct.exists_unitary_of_equivariant r.product c.product
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) (LinearIsometryEquiv.refl ℂ _) fun _ _ => rfl
  let V := (K.op.vacuum (K.op.comp D E)).sector
  let T : (K.op.whiskerRight (K.op.vacuum D) E).sector.space →L[ℂ] V.space :=
    (K.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom.toCLM
  have h : T ∘L (r.iso.toContinuousLinearEquiv : r.product.toBimodule.space →L[ℂ] _) =
      ((w.trans c.iso).toContinuousLinearEquiv : r.product.toBimodule.space →L[ℂ] V.space) :=
    r.product.ext_tmul fun ξ η => (c.iso.symm_apply_eq.1 (hT.map_tmul ξ ξ η fun _ => rfl)).trans
      (congrArg c.iso (hw ξ η)).symm
  exact ⟨w.trans c.iso, DFunLike.congr_fun h, fun ξ η => congrArg c.iso (hw ξ η)⟩

end Choices

end FieldTheoryResults.ConformalNets
