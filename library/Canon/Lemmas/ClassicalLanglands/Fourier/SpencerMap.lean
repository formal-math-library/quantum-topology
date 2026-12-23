import Canon.ClassicalLanglands.VectorFieldAlgebra
import Canon.Lemmas.ClassicalLanglands.Fourier.InductionExact
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Spencer endomorphisms of induced D-modules

For a global vector field `P` and a left D-module `M`, the map `m ↦ P ⊗ m - 1 ⊗ P m` is linear over
the functions, so it extends to a D-linear endomorphism `Q ⊗ m ↦ Q P ⊗ m - Q ⊗ P m` of the module
induced from `M`. These endomorphisms are natural in `M`, are killed by the action map, and commute
when the vector fields do.

## Main results

* `ClassicalLanglands.spencerEndAction`: the endomorphism.
* `ClassicalLanglands.spencerEndAction_tmul`: its value on pairs.
* `ClassicalLanglands.spencerEndAction_comm`: commutation.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra SatakeTheory.RankOne.nonAssocSemiringSectionwiseEnd
  SatakeTheory.RankOne.nonAssocRingSectionwiseEnd
attribute [local instance 10] Pi.nonAssocSemiring Pi.nonAssocRing

/-- Operators act additively. -/
theorem operatorSMul_add (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U : X.left.Opens}
    (Q : differentialOperatorsOn X U) (m m' : M.val.obj (op U)) :
    operatorSMul M Q (m + m') = operatorSMul M Q m + operatorSMul M Q m' :=
  smul_add _ m m'

/-- The action is additive in the operator. -/
theorem operatorSMul_add_left (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {U : X.left.Opens} (Q Q' : differentialOperatorsOn X U) (m : M.val.obj (op U)) :
    operatorSMul M (Q + Q') m = operatorSMul M Q m + operatorSMul M Q' m :=
  add_smul (R := (differentialOperatorSheaf X).obj.obj (op U)) Q Q' m

/-- A product of operators acts as the composite. -/
theorem operatorSMul_mul (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {U : X.left.Opens} (Q Q' : differentialOperatorsOn X U) (m : M.val.obj (op U)) :
    operatorSMul M (Q * Q') m = operatorSMul M Q (operatorSMul M Q' m) :=
  mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) Q Q' m

/-- The operator one acts as the identity. -/
theorem operatorSMul_one (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {U : X.left.Opens} (m : M.val.obj (op U)) :
    operatorSMul M (1 : differentialOperatorsOn X U) m = m :=
  one_smul ((differentialOperatorSheaf X).obj.obj (op U)) m

/-- The unit of induction on sections. -/
theorem induceUnit_app (M : X.left.Modules) (U : X.left.Opens) (m : Γ(M, U)) :
    ((induceActionAdjunction X).unit.app M).app U m =
      inductionSection M U (inductionTmul M 1 m) :=
  rfl

/-- The map to the sections of the induced module is linear over the operators. -/
theorem inductionSection_tmul (M : X.left.Modules) {U : X.left.Opens}
    (Q : differentialOperatorsOn X U) (m : Γ(M, U)) :
    inductionSection M U (inductionTmul M Q m) =
      operatorSMul ((induceAction X).obj M) Q (inductionSection M U (inductionTmul M 1 m)) :=
  SatakeTheory.RankOne.pairsSection_tmul (structureToDifferentialOperatorSheaf X) Q m

/-- A D-linear map out of an induced module on sections. -/
theorem induced_hom_app {M : X.left.Modules} {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : (induceAction X).obj M ⟶ N) {U : X.left.Opens} (Q : differentialOperatorsOn X U)
    (m : Γ(M, U)) :
    g.val.app (op U) (inductionSection M U (inductionTmul M Q m)) =
      operatorSMul N Q (g.val.app (op U) (inductionSection M U (inductionTmul M 1 m))) :=
  SatakeTheory.RankOne.scalarExtension_hom_app (structureToDifferentialOperatorSheaf X) g Q m

/-- A D-linear map adjoint to a map of modules over the functions, on pairs. -/
theorem homEquiv_symm_app {M : X.left.Modules}
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : M ⟶ (forgetAction X).obj N)
    {U : X.left.Opens} (Q : differentialOperatorsOn X U) (m : Γ(M, U)) :
    (((induceActionAdjunction X).homEquiv M N).symm φ).val.app (op U)
        (inductionSection M U (inductionTmul M Q m)) = operatorSMul N Q (φ.app U m) := by
  refine (induced_hom_app _ Q m).trans (congrArg (operatorSMul N Q) ?_)
  have h := ((induceActionAdjunction X).homEquiv M N).apply_symm_apply φ
  rw [Adjunction.homEquiv_unit] at h
  exact congr(($h).app U m)

/-- D-linear maps out of an induced module agree if they agree on the generators. -/
theorem induced_hom_ext {M : X.left.Modules} {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {g g' : (induceAction X).obj M ⟶ N}
    (h : ∀ (U : X.left.Opens) (m : Γ(M, U)),
      g.val.app (op U) (inductionSection M U (inductionTmul M 1 m)) =
        g'.val.app (op U) (inductionSection M U (inductionTmul M 1 m))) : g = g' := by
  refine ((induceActionAdjunction X).homEquiv M N).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun m => h U m

variable (θ : vectorFields X ⊤) (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The action of a global vector field on sections. -/
def vectorFieldAct (U : X.left.Opens) :
    Γ((forgetAction X).obj M, U) →+ Γ((forgetAction X).obj M, U) :=
  AddMonoidHom.mk' (fun m => vectorFieldSMul M (restrictVectorField (le_top : U ≤ ⊤) θ) m)
    fun m m' => operatorSMul_add M _ m m'

/-- The action of a vector field commutes with restriction. -/
theorem res_vectorFieldAct {U V : X.left.Opens} (h : V ≤ U) (m : Γ((forgetAction X).obj M, U)) :
    ((forgetAction X).obj M).res h (vectorFieldAct θ M U m) =
      vectorFieldAct θ M V (((forgetAction X).obj M).res h m) :=
  M.val.map_smul (homOfLE h).op _ (m : M.val.obj (op U))

/-- The Leibniz rule of the action of a vector field. -/
theorem vectorFieldAct_smul {U : X.left.Opens} (r : Γ(X.left, U))
    (m : Γ((forgetAction X).obj M, U)) :
    vectorFieldAct θ M U (r • m) =
      r • vectorFieldAct θ M U m +
        (restrictVectorField (le_top : U ≤ ⊤) θ).1.1 ⟨U, le_rfl⟩ r • m := by
  let P := restrictVectorField (le_top : U ≤ ⊤) θ
  exact (vectorFieldSMul_functionSMul M P r m).trans (add_comm _ _)

/-- The section `P ⊗ m - 1 ⊗ P m` of the induced module. -/
def spencerGenerator (U : X.left.Opens) :
    Γ((forgetAction X).obj M, U) →+
      Γ((forgetAction X).obj ((induceAction X).obj ((forgetAction X).obj M)), U) :=
  (inductionSection ((forgetAction X).obj M) U).comp
    (inductionTmul _ (restrictVectorField (le_top : U ≤ ⊤) θ).1 -
      (inductionTmul _ 1).comp (vectorFieldAct θ M U))

/-- The generators are linear over the functions. -/
theorem spencerGenerator_smul {U : X.left.Opens} (r : Γ(X.left, U))
    (m : Γ((forgetAction X).obj M, U)) :
    spencerGenerator θ M U (r • m) = r • spencerGenerator θ M U m := by
  let := inductionSectionsModule ((forgetAction X).obj M) U
  let N := (forgetAction X).obj M
  let P := restrictVectorField (le_top : U ≤ ⊤) θ
  refine Eq.trans (congrArg (inductionSection N U) ?_) (inductionSection_smul N r
    (inductionTmul N P.1 m - inductionTmul N 1 (vectorFieldAct θ M U m)))
  change inductionTmul N P.1 (r • m) - inductionTmul N 1 (vectorFieldAct θ M U (r • m)) = _
  have h₁ : inductionTmul N P.1 (r • m) =
      inductionTmul N (mulOn X U (P.1.1 ⟨U, le_rfl⟩ r)) m +
        inductionTmul N (mulOn X U r * P.1) m :=
    (inductionTmul_mul N r P.1 m).symm.trans
      ((congrArg (fun Q => inductionTmul N Q m) (vectorField_mul_mulOn P r)).trans
        (inductionTmul_add N _ _ m))
  have h₂ : inductionTmul N 1 (vectorFieldAct θ M U (r • m)) =
      inductionTmul N (mulOn X U r) (vectorFieldAct θ M U m) +
        inductionTmul N (mulOn X U (P.1.1 ⟨U, le_rfl⟩ r)) m :=
    ((congrArg (inductionTmul N 1) (vectorFieldAct_smul θ M r m)).trans
      (map_add (inductionTmul N 1) _ _)).trans (congrArg₂ (· + ·)
        ((inductionTmul_mul N r 1 _).symm.trans
          (congrArg (fun Q => inductionTmul N Q _) (one_mul _)))
        ((inductionTmul_mul N _ 1 m).symm.trans
          (congrArg (fun Q => inductionTmul N Q m) (one_mul _))))
  refine (congrArg₂ (· - ·) h₁ h₂).trans (Eq.trans ?_
    ((smul_sub r (inductionTmul N P.1 m) _).trans (congrArg₂ (· - ·)
      (smul_inductionTmul N r P.1 m) ((smul_inductionTmul N r 1 _).trans
        (congrArg (fun Q => inductionTmul N Q _) (mul_one _))))).symm)
  abel

/-- The generators commute with restriction. -/
theorem res_spencerGenerator {U V : X.left.Opens} (h : V ≤ U)
    (m : Γ((forgetAction X).obj M, U)) :
    ((forgetAction X).obj ((induceAction X).obj ((forgetAction X).obj M))).res h
        (spencerGenerator θ M U m) =
      spencerGenerator θ M V (((forgetAction X).obj M).res h m) := by
  refine (res_inductionSection _ h _).trans (congrArg (inductionSection _ V) ?_)
  refine (map_sub (resInduction ((forgetAction X).obj M) h) _ _).trans (congrArg₂ (· - ·) ?_ ?_)
  · exact resInduction_tmul _ h _ m
  · exact (resInduction_tmul _ h _ _).trans (congrArg₂ (fun Q s => inductionTmul _ Q s)
      (map_one (restrictOperators X h)) (res_vectorFieldAct θ M h m))

/-- The generators as a map of modules over the functions. -/
def spencerHom :
    (forgetAction X).obj M ⟶
      (forgetAction X).obj ((induceAction X).obj ((forgetAction X).obj M)) :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (spencerGenerator θ M U.unop)
      naturality := fun _ _ i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
        (res_spencerGenerator θ M i.unop.le m).symm) }
    fun _ r m => spencerGenerator_smul θ M r m⟩

omit θ M in
/-- Induction of a map on a pair. -/
theorem induceAction_map_tmul {A B : X.left.Modules} (f : A ⟶ B) {U : X.left.Opens}
    (Q : differentialOperatorsOn X U) (m : Γ(A, U)) :
    ((induceAction X).map f).val.app (op U) (inductionSection A U (inductionTmul A Q m)) =
      inductionSection B U (inductionTmul B Q (f.app U m)) :=
  (inductionSection_naturality f U _).trans
    (congrArg (inductionSection B U) (inductionMap_tmul f Q m))

/-- The generators are natural. -/
theorem spencerGenerator_naturality {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) {U : X.left.Opens} (m : Γ((forgetAction X).obj M, U)) :
    ((induceAction X).map ((forgetAction X).map f)).val.app (op U) (spencerGenerator θ M U m) =
      spencerGenerator θ N U (((forgetAction X).map f).app U m) := by
  let f₀ := (forgetAction X).map f
  have hθ : f₀.app U (vectorFieldAct θ M U m) = vectorFieldAct θ N U (f₀.app U m) :=
    (f.val.app (op U)).hom.map_smul _ m
  refine (inductionSection_naturality f₀ U _).trans (congrArg (inductionSection _ U) ?_)
  refine (map_sub (inductionMap f₀ U) _ _).trans (congrArg₂ (· - ·)
    (inductionMap_tmul f₀ _ m) ?_)
  exact (inductionMap_tmul f₀ _ _).trans (congrArg (inductionTmul _ 1) hθ)

/-- The Spencer endomorphism of an induced module. -/
def spencerMapAction :
    (induceAction X).obj ((forgetAction X).obj M) ⟶
      (induceAction X).obj ((forgetAction X).obj M) :=
  ((induceActionAdjunction X).homEquiv _ _).symm (spencerHom θ M)

/-- The Spencer endomorphism on a generator. -/
theorem spencerMapAction_one {U : X.left.Opens} (m : Γ((forgetAction X).obj M, U)) :
    (spencerMapAction θ M).val.app (op U)
        (inductionSection ((forgetAction X).obj M) U (inductionTmul _ 1 m)) =
      spencerGenerator θ M U m :=
  (homEquiv_symm_app (spencerHom θ M) 1 m).trans
    (operatorSMul_one ((induceAction X).obj ((forgetAction X).obj M)) _)

/-- The Spencer endomorphism as a natural transformation. -/
def spencerEndAction : forgetAction X ⋙ induceAction X ⟶ forgetAction X ⋙ induceAction X where
  app M := spencerMapAction θ M
  naturality M N f := induced_hom_ext fun U m => by
    change (spencerMapAction θ N).val.app (op U)
        (((induceAction X).map ((forgetAction X).map f)).val.app (op U)
          (inductionSection _ U (inductionTmul _ 1 m))) =
      ((induceAction X).map ((forgetAction X).map f)).val.app (op U)
        ((spencerMapAction θ M).val.app (op U) (inductionSection _ U (inductionTmul _ 1 m)))
    rw [induceAction_map_tmul, spencerMapAction_one, spencerMapAction_one,
      spencerGenerator_naturality]

/-- The Spencer endomorphism on a pair. -/
theorem spencerEndAction_tmul {U : X.left.Opens} (Q : differentialOperatorsOn X U)
    (m : Γ((forgetAction X).obj M, U)) :
    ((spencerEndAction θ).app M).val.app (op U)
        (inductionSection ((forgetAction X).obj M) U (inductionTmul _ Q m)) =
      inductionSection ((forgetAction X).obj M) U
        (inductionTmul _ (Q * (restrictVectorField (le_top : U ≤ ⊤) θ).1) m -
          inductionTmul _ Q (vectorFieldAct θ M U m)) := by
  let N := (forgetAction X).obj M
  let D := (induceAction X).obj N
  let P := (restrictVectorField (le_top : U ≤ ⊤) θ).1
  have h : spencerGenerator θ M U m = inductionSection N U (inductionTmul N P m) -
      inductionSection N U (inductionTmul N 1 (vectorFieldAct θ M U m)) :=
    map_sub (inductionSection N U) _ _
  refine (homEquiv_symm_app (spencerHom θ M) Q m).trans ((congrArg (operatorSMul D Q) h).trans ?_)
  refine (smul_sub Q _ _).trans (Eq.trans ?_ (map_sub (inductionSection N U) _ _).symm)
  refine congrArg₂ (· - ·) ?_ (inductionSection_tmul N Q _).symm
  exact (congrArg (operatorSMul D Q) (inductionSection_tmul N P m)).trans
    ((operatorSMul_mul D Q P _).symm.trans (inductionSection_tmul N (Q * P) m).symm)

/-- Commuting vector fields act by commuting maps. -/
theorem vectorFieldAct_comm (θ' : vectorFields X ⊤) (h : vectorFieldBracket θ θ' = 0)
    (U : X.left.Opens) (m : Γ((forgetAction X).obj M, U)) :
    vectorFieldAct θ' M U (vectorFieldAct θ M U m) =
      vectorFieldAct θ M U (vectorFieldAct θ' M U m) := by
  let P := (restrictVectorField (le_top : U ≤ ⊤) θ).1
  let P' := (restrictVectorField (le_top : U ≤ ⊤) θ').1
  have hc : P * P' = P' * P :=
    ((map_mul (restrictOperators X le_top) θ.1 θ'.1).symm.trans
      (congrArg (restrictOperators X le_top) (sub_eq_zero.1 (congrArg Subtype.val h)))).trans
        (map_mul (restrictOperators X le_top) θ'.1 θ.1)
  exact (operatorSMul_mul M P' P m).symm.trans
    ((congrArg (fun Q : differentialOperatorsOn X U => operatorSMul M Q m) hc.symm).trans
      (operatorSMul_mul M P P' m))

omit θ in
/-- The action map on a pair. -/
theorem induceCounit_app_tmul {U : X.left.Opens} (Q : differentialOperatorsOn X U)
    (s : Γ((forgetAction X).obj M, U)) :
    ((induceActionAdjunction X).counit.app M).val.app (op U)
        (inductionSection ((forgetAction X).obj M) U (inductionTmul _ Q s)) =
      operatorSMul M Q s :=
  SatakeTheory.RankOne.scalarAdjunction_counit_app (structureToDifferentialOperatorSheaf X) Q s

/-- Spencer endomorphisms of commuting vector fields commute. -/
theorem spencerEndAction_comm (θ' : vectorFields X ⊤) (h : vectorFieldBracket θ θ' = 0) :
    (spencerEndAction θ).app M ≫ (spencerEndAction θ').app M =
      (spencerEndAction θ').app M ≫ (spencerEndAction θ).app M := by
  refine induced_hom_ext fun U m => ?_
  let P := (restrictVectorField (le_top : U ≤ ⊤) θ).1
  let P' := (restrictVectorField (le_top : U ≤ ⊤) θ').1
  have hc : P * P' = P' * P :=
    ((map_mul (restrictOperators X le_top) θ.1 θ'.1).symm.trans
      (congrArg (restrictOperators X le_top) (sub_eq_zero.1 (congrArg Subtype.val h)))).trans
        (map_mul (restrictOperators X le_top) θ'.1 θ.1)
  have hact := vectorFieldAct_comm θ M θ' h U m
  refine (congrArg (((spencerEndAction θ').app M).val.app (op U))
    (spencerEndAction_tmul θ M 1 m)).trans
    (Eq.trans ?_ (congrArg (((spencerEndAction θ).app M).val.app (op U))
      (spencerEndAction_tmul θ' M 1 m)).symm)
  simp only [map_sub]
  refine Eq.trans (congrArg₂ (· - ·) (spencerEndAction_tmul θ' M _ _)
    (spencerEndAction_tmul θ' M _ _)) (Eq.trans ?_ (congrArg₂ (· - ·)
    (spencerEndAction_tmul θ M _ _) (spencerEndAction_tmul θ M _ _)).symm)
  simp only [map_sub, one_mul, hact]
  rw [show (restrictVectorField (le_top : U ≤ ⊤) θ).1 *
      (restrictVectorField (le_top : U ≤ ⊤) θ').1 =
      (restrictVectorField (le_top : U ≤ ⊤) θ').1 * (restrictVectorField (le_top : U ≤ ⊤) θ).1
    from hc]
  abel

/-- The action map kills the Spencer endomorphism. -/
theorem spencerEndAction_counit :
    (spencerEndAction θ).app M ≫ (induceActionAdjunction X).counit.app M = 0 := by
  refine induced_hom_ext fun U m => ?_
  refine (congrArg (((induceActionAdjunction X).counit.app M).val.app (op U))
    (spencerEndAction_tmul θ M 1 m)).trans ?_
  simp only [map_sub]
  refine (congrArg₂ (· - ·) (induceCounit_app_tmul M _ _)
    (induceCounit_app_tmul M _ _)).trans (sub_eq_zero.2 ?_)
  exact (congrArg (fun Q : differentialOperatorsOn X U => operatorSMul M Q m)
    (one_mul _)).trans (operatorSMul_one M _).symm

end ClassicalLanglands

end
