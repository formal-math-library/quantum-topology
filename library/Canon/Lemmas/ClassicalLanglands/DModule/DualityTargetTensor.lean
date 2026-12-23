/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.SideChangeUnique
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjectionTargetForms

/-!
# Operators from forms to functions as a tensor product

A section of `ω_X⁻¹` takes top forms to functions and is an operator of order zero. Its composites
with differential operators identify `D_X ⊗_{O_X} ω_X⁻¹` with the sheaf of operators from forms to
functions. Composition with transposes becomes the second left action on the tensor product, which
comes from multiplication from the right on `D_X`.

## Main definitions

* `ClassicalLanglands.operatorsTensorDualIso`: the isomorphism of sheaves of left `D_X`-modules.
* `ClassicalLanglands.IsSideChange.bimodule`: the tensor product with its two left actions.

## Main results

* `ClassicalLanglands.existsUnique_isSideChange`: the second action exists and is unique.
* `ClassicalLanglands.IsSideChange.exists_iso_dualityTarget`: the bimodules are isomorphic.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry Opposite TensorProduct

namespace ClassicalLanglands

namespace CommutingAction

variable {Y : TopCat.{u}} {S P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {N M : SheafOfModules.{u} S} (b : CommutingAction P M) (e : N ≅ M)

/-- The sections of isomorphic modules. -/
def isoSections (V : Opens Y) : N.val.obj (op V) ≃ₗ[S.obj.obj (op V)] M.val.obj (op V) :=
  ((SheafOfModules.evaluation S (op V)).mapIso e).toLinearEquiv

/-- An action carried over along an isomorphism. -/
def ofIso : CommutingAction P N where
  act V := (isoSections e V).symm.conjRingEquiv.toRingHom.comp (b.act V)
  map_act {_ W} h p x :=
    (PresheafOfModules.naturality_apply e.inv.val (homOfLE h).op _).symm.trans
      (congrArg (e.inv.val.app (op W)).hom ((b.map_act h p _).trans (congrArg (b.act W _)
        (PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op x).symm)))

theorem isHom_ofIso : (b.ofIso e).IsHom b e.hom := fun V p x =>
  (isoSections e V).apply_symm_apply (b.act V p (e.hom.val.app (op V) x))

end CommutingAction

attribute [local instance] sectionsAlgebra

/-- A section of `ω⁻¹` as an operator from top forms to functions on a smaller open. -/
def FormDual.toFormHom {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    {U W : X.left.Opens} (h : U ≤ W) : FormDual X W →+ formHomsOn X U where
  toFun l := ⟨fun V => (l.eval (V.2.trans h)).restrictScalars k,
    fun V _ hV η => l.restrict_eval (V.2.trans h) hV η, fun V η => by
      have e : formHomEval (fun V : {V : X.left.Opens // V ≤ U} =>
          (l.eval (V.2.trans h)).restrictScalars k) V η =
          (mulOn X V.1 (l.eval (V.2.trans h) η)).1 :=
        funext fun T => LinearMap.ext fun a =>
          ((l.eval ((T.2.trans V.2).trans h)).map_smul a _).trans ((mul_comm _ _).trans
            (congrArg (· * a) (l.restrict_eval (V.2.trans h) T.2 η).symm))
      rw [e]; exact SetLike.coe_mem _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- `P ⊗ 1` acts by composition after. -/
theorem firstFactor_smul_dualityTargetSection {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (Ψ : formHomsOn X U) : (firstFactor X).hom.app (op U) P • dualityTargetSection X U Ψ =
      dualityTargetSection X U (formHomPostcomp P Ψ) :=
  (dualityTargetSection_action X (P ⊗ₜ[k] (1 : differentialOperatorsOn X U)) Ψ).symm.trans
    (congrArg (dualityTargetSection X U) (congrArg (fun T : Module.End k (formHomsOn X U) => T Ψ)
      ((congrArg (formHomPostcomp P * ·) (map_one (formHomPrecomp X))).trans (mul_one _))))

/-- `1 ⊗ Q` acts by composition before with the transpose. -/
theorem secondFactor_smul_dualityTargetSection {U : X.left.Opens} (Q : differentialOperatorsOn X U)
    (Ψ : formHomsOn X U) : (secondFactor X).hom.app (op U) Q • dualityTargetSection X U Ψ =
      dualityTargetSection X U (formHomPrecomp X Q Ψ) :=
  (dualityTargetSection_action X ((1 : differentialOperatorsOn X U) ⊗ₜ[k] Q) Ψ).symm.trans
    (congrArg (dualityTargetSection X U) (congrArg (fun T : Module.End k (formHomsOn X U) => T Ψ)
      ((congrArg (· * formHomPrecomp X Q) (map_one formHomPostcomp)).trans (one_mul _))))

variable (X)

/-- The composites of differential operators and sections of `ω⁻¹`. -/
def operatorsTensorDualFamily (U : Opens X.left)
    (W : RelativeBimodule.Nhds (𝟙 X.left.toTopCat) U) :
    (operatorsOverFunctions X).carrier.obj (op U) →+
      (Scheme.Modules.dual (topFormSheaf X)).val.obj (op W.1) →+
        (firstDualityTarget X).val.obj (op U) where
  toFun P := (dualityTargetSection X U).comp
    ((formHomPostcomp (X := X) (U := U) P).toAddMonoidHom.comp (FormDual.toFormHom W.2))
  map_zero' := AddMonoidHom.ext fun _ => (congrArg (dualityTargetSection X U)
    (formHomsOn_ext fun _ _ => rfl)).trans (map_zero _)
  map_add' P Q := AddMonoidHom.ext fun l => map_add (dualityTargetSection X U)
    (formHomPostcomp (X := X) (U := U) P (FormDual.toFormHom W.2 l))
    (formHomPostcomp (X := X) (U := U) Q (FormDual.toFormHom W.2 l))

/-- The map from `D_X ⊗_O ω⁻¹` to the sheaf of operators from forms to functions. -/
def operatorsTensorDualHom : operatorsTensorDual X ⟶ firstDualityTarget X :=
  (operatorsOverFunctions X).sheafTensorDesc (Scheme.Modules.dual (topFormSheaf X))
    (operatorsTensorDualFamily X)
    (fun U W P Q l => (firstFactor_smul_dualityTargetSection (X := X) (U := U) P
      (formHomPostcomp (X := X) (U := U) Q (FormDual.toFormHom W.2 l))).symm)
    (fun U W r P l => congrArg (dualityTargetSection X U) (formHomsOn_ext fun V η =>
      congrArg (fun b : Γ(X.left, V.1) => (show differentialOperatorsOn X U from P).1 V
        (b * (show FormDual X W.1 from l).eval (V.2.trans W.2) η))
        (restrictSections_restrictSections X W.2 V.2 r)))
    (fun _ _ _ _ _ _ => rfl)
    (fun _ _ i _ _ _ => restrictSection_dualityTargetSection X i.le _)

variable {X}

/-- The value on `P ⊗ l` is the operator `η ↦ P (l η)`. -/
theorem operatorsTensorDualHom_tmul {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (l : FormDual X U) : (operatorsTensorDualHom X).val.app (op U) (operatorTmul P l) =
      dualityTargetSection X U (formHomPostcomp P (l.toFormHom le_rfl)) :=
  (operatorsOverFunctions X).sheafTensorDesc_tmul (Scheme.Modules.dual (topFormSheaf X))
    (operatorsTensorDualFamily X) _ _ _ _ ⟨U, le_rfl⟩ P l

section Chart

variable {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W)
  (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hn : W ≤ dimensionLocus X n)

/-- The value on the coordinate derivations as a section of `ω⁻¹`. -/
def coordinateFormDual : FormDual X W :=
  ⟨fun T => (formCoordEquiv hW c hn T.2).toLinearMap, fun _ _ hT h η =>
    (formCoordEquiv_restrict hW c hn hT h η).symm⟩

/-- In a chart every section of `ω⁻¹` is a multiple of the value on the coordinate derivations. -/
theorem surjective_smul_coordinateFormDual {V : X.left.Opens} (hV : V ≤ W) :
    Function.Surjective fun a : Γ(X.left, V) => a • (show FormDual X V from
      resHom (Scheme.Modules.dual (topFormSheaf X)) hV (coordinateFormDual hW c hn)) := by
  intro s
  let η₀ := (formCoordEquiv hW c hn hV).symm 1
  refine ⟨s.eval le_rfl η₀, FormDual.ext fun T hT η => ?_⟩
  have h : formCoordEquiv hW c hn (hT.trans hV) η • TopForm.restrict hT η₀ = η := by
    rw [formCoordEquiv_symm_restrict, map_one, ← LinearEquiv.map_smul, smul_eq_mul, mul_one,
      LinearEquiv.symm_apply_apply]
  exact Eq.symm ((congrArg (s.eval hT) h.symm).trans (((s.eval hT).map_smul _ _).trans
    ((mul_comm _ _).trans (congrArg (· * _) (s.restrict_eval le_rfl hT η₀).symm))))

end Chart

instance : IsIso (operatorsTensorDualHom X) := by
  refine (operatorsOverFunctions X).isIso_sheafTensorDesc _ _ _ _ _ fun x => ?_
  obtain ⟨m, V, hVU, hxV, hV, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  refine ⟨V, hxV, fun U hU => ⟨⟨V, hU⟩, coordinateFormDual hV c (hVU.trans inf_le_right),
    fun T hT => surjective_smul_coordinateFormDual hV c (hVU.trans inf_le_right) hT, ?_⟩⟩
  refine (congrArg Function.Bijective (funext fun P => ?_)).mp
    (bijective_smul_dualityGenerator hV c (hVU.trans inf_le_right) hU)
  exact firstFactor_smul_dualityGenerator hV c (hVU.trans inf_le_right) hU P

variable (X)

/-- **`D_X ⊗_O ω⁻¹` consists of the differential operators from top forms to functions**, as a
sheaf of left `D_X`-modules. -/
def operatorsTensorDualIso : operatorsTensorDual X ≅ firstDualityTarget X :=
  asIso (operatorsTensorDualHom X)

/-- The second left action on `D_X ⊗_O ω⁻¹`. -/
def operatorsTensorDualAction :
    CommutingAction (differentialOperatorSheaf X) (operatorsTensorDual X) :=
  (firstDualityAction X).ofIso (operatorsTensorDualIso X)

variable {X}

theorem operatorsTensorDualHom_act {U : X.left.Opens} (Q P : differentialOperatorsOn X U)
    (l : FormDual X U) : (operatorsTensorDualHom X).val.app (op U)
      ((operatorsTensorDualAction X).act U Q (operatorTmul P l)) =
        dualityTargetSection X U (formHomPrecomp X Q (formHomPostcomp P (l.toFormHom le_rfl))) :=
  ((firstDualityAction X).isHom_ofIso (operatorsTensorDualIso X) U Q (operatorTmul P l)).trans
    ((congrArg (fun m : (dualityTarget X).val.obj (op U) =>
      (secondFactor X).hom.app (op U) Q • m) (operatorsTensorDualHom_tmul P l)).trans
        (secondFactor_smul_dualityTargetSection Q _))

/-- Functions and vector fields act by the rules for a side change. -/
theorem isSideChange_operatorsTensorDualAction : IsSideChange (operatorsTensorDualAction X) where
  function {U} b P l := (CommutingAction.isoSections (operatorsTensorDualIso X) U).injective <| by
    refine (operatorsTensorDualHom_act (mulOn X U b) P l).trans
      (Eq.trans ?_ (operatorsTensorDualHom_tmul P (b • l)).symm)
    refine congrArg (dualityTargetSection X U) (formHomsOn_ext fun V η => congrArg (P.1 V) ?_)
    have h : transposeApply X (mulOn X U b) V.1 V.2 η = restrictSections X V.2 b • η :=
      congrArg (fun ψ => (MulOpposite.unop ψ).1 V η) (transpose_mulOn b)
    exact (congrArg (l.eval V.2) h).trans ((l.eval V.2).map_smul _ _)
  vectorField {U} θ P l :=
    (CommutingAction.isoSections (operatorsTensorDualIso X) U).injective <| by
    refine (operatorsTensorDualHom_act θ.1 P l).trans (Eq.trans ?_ (map_sub _ _ _).symm)
    refine Eq.trans ?_ (congrArg₂ (· - ·) (operatorsTensorDualHom_tmul P (l.lieDerivative θ))
      (operatorsTensorDualHom_tmul (P * θ.1) l)).symm
    refine (congrArg (dualityTargetSection X U) (formHomsOn_ext fun V η => ?_)).trans
      (map_sub (dualityTargetSection X U) _ _)
    have h : transposeApply X θ.1 V.1 V.2 η =
        -TopForm.lieDerivative (restrictVectorField V.2 θ) η :=
      congrArg (fun ψ => (MulOpposite.unop ψ).1 V η) (transpose_vectorField θ)
    change P.1 V (l.eval V.2 (transposeApply X θ.1 V.1 V.2 η)) =
      P.1 V (vectorFieldApply (restrictVectorField V.2 θ) (l.eval V.2 η) -
        l.eval V.2 (TopForm.lieDerivative (restrictVectorField V.2 θ) η)) -
          P.1 V (vectorFieldApply (restrictVectorField V.2 θ) (l.eval V.2 η))
    rw [h, map_neg, map_neg, map_sub, sub_sub_cancel_left]

variable (X) in
/-- **Multiplication from the right on `D_X` gives exactly one second left action** on
`D_X ⊗_O ω⁻¹`. -/
theorem existsUnique_isSideChange :
    ∃! a : CommutingAction (differentialOperatorSheaf X) (operatorsTensorDual X), IsSideChange a :=
  ⟨_, isSideChange_operatorsTensorDualAction, fun _ h =>
    h.unique isSideChange_operatorsTensorDualAction⟩

namespace IsSideChange

variable {a : CommutingAction (differentialOperatorSheaf X) (operatorsTensorDual X)}
  (h : IsSideChange a)

include h

theorem isHom_operatorsTensorDualHom : a.IsHom (firstDualityAction X) (operatorsTensorDualHom X) :=
  h.unique isSideChange_operatorsTensorDualAction ▸
    (firstDualityAction X).isHom_ofIso (operatorsTensorDualIso X)

theorem hasConstants :
    a.HasConstants (operatorConstants X).toRingHom (operatorConstants X).toRingHom := fun V c x =>
  (CommutingAction.isoSections (operatorsTensorDualIso X) V).injective <|
    (h.isHom_operatorsTensorDualHom V _ x).trans
      (((isTensorPair_biOperators X).hasConstants_moduleAction (φ := firstFactor X)
        (π := secondFactor X) (toE := toBiOperatorSheaf X) rfl rfl (dualityTarget X) V c _).trans
          ((CommutingAction.isoSections (operatorsTensorDualIso X) V).map_smul _ x).symm)

/-- The tensor product `D_X ⊗_O ω⁻¹` with its two left actions, as a sheaf of modules over
`D_X ⊗_k D_X`. -/
def bimodule : SheafOfModules.{u} (biOperatorSheaf X) :=
  (isTensorPair_biOperators X).liftModule a h.hasConstants (toBiOperatorSheaf X)

/-- The map from `D_X ⊗_O ω⁻¹` to the sheaf of operators from forms to functions, as a map of
bimodules. -/
def bimoduleHom : h.bimodule ⟶ dualityTarget X :=
  (isTensorPair_biOperators X).homMk (φ := firstFactor X) (π := secondFactor X) rfl rfl
    (fun U => ((operatorsTensorDualHom X).val.app (op U)).hom.toAddMonoidHom)
    (fun i x => PresheafOfModules.naturality_apply (operatorsTensorDualHom X).val (homOfLE i).op x)
    (fun U s x => (congrArg ((operatorsTensorDualHom X).val.app (op U)).hom
      ((isTensorPair_biOperators X).liftModule_smul_left a h.hasConstants rfl U s x)).trans
        (((operatorsTensorDualHom X).val.app (op U)).hom.map_smul s x))
    (fun U p x => (congrArg ((operatorsTensorDualHom X).val.app (op U)).hom
      ((isTensorPair_biOperators X).liftModule_smul_right a h.hasConstants rfl U p x)).trans
        (h.isHom_operatorsTensorDualHom U p x))

theorem bimoduleHom_apply {U : X.left.Opens} (x : (operatorsTensorDual X).val.obj (op U)) :
    h.bimoduleHom.val.app (op U) x = (operatorsTensorDualHom X).val.app (op U) x :=
  rfl

/-- **The bimodule `D_X ⊗_O ω⁻¹` is the sheaf of differential operators from top forms to
functions**: `P ⊗ l` is the operator `η ↦ P (l η)`. -/
theorem exists_iso_dualityTarget : ∃ e : h.bimodule ≅ dualityTarget X,
    ∀ (U : X.left.Opens) (P : differentialOperatorsOn X U) (l : FormDual X U),
      e.hom.val.app (op U) (operatorTmul P l) =
        dualityTargetSection X U (formHomPostcomp P (l.toFormHom le_rfl)) := by
  have : IsIso ((SheafOfModules.toSheaf _).map h.bimoduleHom) :=
    inferInstanceAs (IsIso ((SheafOfModules.toSheaf.{u} (differentialOperatorSheaf X)).map
      (operatorsTensorDualHom X)))
  have := isIso_of_reflects_iso h.bimoduleHom (SheafOfModules.toSheaf _)
  exact ⟨asIso h.bimoduleHom, fun U P l =>
    (h.bimoduleHom_apply (operatorTmul P l)).trans (operatorsTensorDualHom_tmul P l)⟩

end IsSideChange

end ClassicalLanglands
