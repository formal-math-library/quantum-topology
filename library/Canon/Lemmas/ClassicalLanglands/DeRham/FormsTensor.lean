import Canon.Lemmas.ClassicalLanglands.DeRham.FormsChart
import Canon.Lemmas.ClassicalLanglands.DeRham.FormsPairing
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Line
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.TensorSections
import Canon.Lemmas.ClassicalLanglands.TopForm.KaehlerFrame

/-!
# Differential forms with values in a module

For an `O_X`-module `M` a section `ω ⊗ m` of `Ωʲ_{X/k} ⊗ M` is the form `v ↦ ω(v) m` on vector
fields with values in `M`. For `X` smooth over a field of characteristic zero this identifies
`Ωʲ_{X/k} ⊗ M` with the forms on vector fields with values in `M`.

## Main definitions

* `ClassicalLanglands.FormsPairing.formsTensor`: the map from `Ωʲ_{X/k} ⊗ M` to the forms.

## Main results

* `ClassicalLanglands.FormsPairing.isIso_formsTensor`: it is an isomorphism.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands.FormsPairing

open Scheme.Modules (tensorObj tmul)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {j : ℕ} {U : X.left.Opens}
  {M : X.left.Modules}

attribute [local instance] sectionsAlgebra

/-- The multiples of a section. -/
def multiples (m : Γ(M, U)) (D : FormDomain (𝟙 X) U) :
    PullSections (𝟙 X) (functions X) D.le_preimage →ₗ[Γ(X.left, D.base)]
      PullSections (𝟙 X) M D.le_preimage where
  toFun a := (show Γ(X.left, D.dom) from a) • restrictModuleSection M D.le m
  map_add' a b := add_smul (R := Γ(X.left, D.dom)) a b (restrictModuleSection M D.le m)
  map_smul' r a := mul_smul (pullSection (𝟙 X) D.le_preimage r) (show Γ(X.left, D.dom) from a)
    (restrictModuleSection M D.le m)

/-- The product of a form and a section. -/
def formSMul (θ : RelativeForm (𝟙 X) (functions X) j U) (m : Γ(M, U)) : RelativeForm (𝟙 X) M j U :=
  ⟨fun D => (multiples m D).compAlternatingMap (θ.eval D), fun D D' hb hd v => by
    refine (RelativeForm.res_smul D'.le_preimage hd _ _).trans ?_
    refine congrArg₂ (fun (a : Γ(X.left, D'.dom)) (s : Γ(M, D'.dom)) => a • s)
      (θ.res_eval D D' hb hd v) ?_
    exact Scheme.Modules.res_res (M := M) D.le hd m⟩

/-- The value of the product. -/
theorem eval_formSMul (θ : RelativeForm (𝟙 X) (functions X) j U) (m : Γ(M, U))
    (D : FormDomain (𝟙 X) U) (v : Fin j → vectorFields X D.base) :
    (formSMul θ m).eval D v =
      (show Γ(X.left, D.dom) from θ.eval D v) • restrictModuleSection M D.le m :=
  rfl

/-- The product of a form and a section, as a bilinear map. -/
def formSMulHom (M : X.left.Modules) (j : ℕ) (U : X.left.Opens) :
    RelativeForm (𝟙 X) (functions X) j U →ₗ[Γ(X.left, U)] Γ(M, U) →ₗ[Γ(X.left, U)]
      RelativeForm (𝟙 X) M j U :=
  LinearMap.mk₂ _ formSMul
    (fun _ _ _ => RelativeForm.ext fun D _ => add_smul (R := Γ(X.left, D.dom)) _ _ _)
    (fun _ _ _ => RelativeForm.ext fun D _ => mul_smul (α := Γ(X.left, D.dom)) _ _ _)
    (fun _ m m' => RelativeForm.ext fun D _ =>
      (congrArg _ (map_add (restrictModuleSection M D.le) m m')).trans
        (smul_add (M := Γ(X.left, D.dom)) _ _ _))
    (fun c _ m => RelativeForm.ext fun D _ =>
      (congrArg _ (Scheme.Modules.map_smul M (homOfLE D.le) c m)).trans
        (smul_comm (M := Γ(X.left, D.dom)) (N := Γ(X.left, D.dom)) _ _ _))

/-- Products commute with restriction. -/
theorem restrict_formSMul {V : X.left.Opens} (h : V ≤ U)
    (θ : RelativeForm (𝟙 X) (functions X) j U) (m : Γ(M, U)) :
    RelativeForm.restrict h (formSMul θ m) =
      formSMul (RelativeForm.restrict h θ) (restrictModuleSection M h m) :=
  RelativeForm.ext fun D v => congrArg ((show Γ(X.left, D.dom) from θ.eval (D.map h) v) • ·)
    (Scheme.Modules.res_res (M := M) h D.le m).symm

/-- The forms of sections commute with restriction. -/
theorem formPairingOn_restrict {V : X.left.Opens} (h : V ≤ U)
    (ω : Γ(X.hom.relativeDifferentialForms j, U)) :
    formPairingOn j V (restrictModuleSection (X.hom.relativeDifferentialForms j) h ω) =
      RelativeForm.restrict h (formPairingOn j U ω) :=
  PresheafOfModules.naturality_apply (formPairing X j).val (homOfLE h).op ω

theorem restrict_formSMul_formPairingOn {V : X.left.Opens} (h : V ≤ U)
    (ω : Γ(X.hom.relativeDifferentialForms j, U)) (m : Γ(M, U)) :
    RelativeForm.restrict h (formSMul (formPairingOn j U ω) m) =
      formSMul (formPairingOn j V
        (restrictModuleSection (X.hom.relativeDifferentialForms j) h ω))
        (restrictModuleSection M h m) := by
  rw [restrict_formSMul, formPairingOn_restrict]

/-- The map `Ωʲ_{X/k} ⊗ M → Hom(⋀ʲ T_X, M)`. -/
def formsTensor (M : X.left.Modules) (j : ℕ) :
    tensorObj (X.hom.relativeDifferentialForms j) M ⟶ (relativeForms (𝟙 X) j).obj M :=
  Scheme.Modules.tensorDesc (fun U => (formSMulHom M j U).comp (formPairingOn j U))
    fun _ _ h ω m => restrict_formSMul_formPairingOn h ω m

theorem formsTensor_app_tmul (ω : Γ(X.hom.relativeDifferentialForms j, U)) (m : Γ(M, U)) :
    (formsTensor M j).app U (tmul ω m) = formSMul (formPairingOn j U ω) m :=
  CurveBridge.tensorDesc_app_tmul _ _ ω m

/-- The form on vector fields given by a section of `Ωʲ_{X/k} ⊗ M`, linearly. -/
def formsTensorOn (M : X.left.Modules) (j : ℕ) (U : X.left.Opens) :
    Γ(tensorObj (X.hom.relativeDifferentialForms j) M, U) →ₗ[Γ(X.left, U)]
      RelativeForm (𝟙 X) M j U :=
  ((formsTensor M j).val.app (op U)).hom

/-- **A section `ω ⊗ m` has the value `ω(v) m` on `v`.** -/
theorem formsTensorOn_tmul (ω : Γ(X.hom.relativeDifferentialForms j, U)) (m : Γ(M, U)) :
    formsTensorOn M j U (tmul ω m) = formSMul (formPairingOn j U ω) m :=
  formsTensor_app_tmul ω m

/-- The value of a product under a map of the values. -/
theorem mapValues_formSMul {M' : X.left.Modules} (φ : M ⟶ M')
    (θ : RelativeForm (𝟙 X) (functions X) j U) (m : Γ(M, U)) :
    RelativeForm.mapValues φ (formSMul θ m) = formSMul θ (φ.app U m) :=
  RelativeForm.ext fun D v => by
    refine ((φ.val.app (op D.dom)).hom.map_smul (show Γ(X.left, D.dom) from θ.eval D v)
      (restrictModuleSection M D.le m)).trans ?_
    exact congrArg (fun s : Γ(M', D.dom) => (show Γ(X.left, D.dom) from θ.eval D v) • s)
      (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE D.le).op) m)

/-- The map `Ωʲ_{X/k} ⊗ M → Hom(⋀ʲ T_X, M)`, naturally in `M`. -/
def formsTensorHom (X : Over (Spec (CommRingCat.of k))) (j : ℕ) :
    (Scheme.Modules.tensorFunctor X.left).obj (X.hom.relativeDifferentialForms j) ⟶
      relativeForms (𝟙 X) j where
  app M := formsTensor M j
  naturality M M' φ := Scheme.Modules.tensorObj_hom_ext fun U ω m => by
    have h₁ := CurveBridge.tensorMap_app_tmul (𝟙 (X.hom.relativeDifferentialForms j)) φ ω m
    refine (congrArg ((formsTensor M' j).app U) h₁).trans ?_
    refine (formsTensor_app_tmul ω (φ.app U m)).trans ((mapValues_formSMul φ _ m).symm.trans ?_)
    exact congrArg (RelativeForm.mapValues φ) (formsTensor_app_tmul ω m).symm

section Chart

/-- A bilinear map out of a free module is bijective on the tensor product if it sends the basis to
the coordinate maps of a product. -/
theorem bijective_lift_of_basis {R P N Q ι : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q] [Finite ι] [DecidableEq ι]
    (B : Module.Basis ι R P) (L : P →ₗ[R] N →ₗ[R] Q) (E : Q ≃+ (ι → N))
    (h : ∀ s n, E (L (B s) n) = Pi.single s n) : Function.Bijective (TensorProduct.lift L) := by
  let F := TensorProduct.equivFinsuppOfBasisLeft (N := N) B
  have key : ∀ x, E (TensorProduct.lift L x) = F x := fun x => by
    obtain ⟨f, rfl⟩ := F.symm.surjective x
    rw [F.apply_symm_apply]
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single s n => simp [F, h, Finsupp.single_eq_pi_single]
  refine (E.toEquiv.comp_bijective _).1 ?_
  exact (congrArg Function.Bijective (funext key)).mpr
    (Finsupp.equivFunOnFinite.bijective.comp F.bijective)

/-- The determinant of the matrix that says which members of two increasing tuples agree. -/
theorem det_match (R : Type*) [CommRing R] {n : ℕ} (s t : Set.powersetCard (Fin n) j) :
    (Matrix.of fun b l => if Set.powersetCard.ofFinEmbEquiv.symm t b =
      Set.powersetCard.ofFinEmbEquiv.symm s l then (1 : R) else 0).det =
        if s = t then 1 else 0 := by
  let b := Pi.basisFun R (Fin n)
  have h : (Matrix.of fun b l => if Set.powersetCard.ofFinEmbEquiv.symm t b =
      Set.powersetCard.ofFinEmbEquiv.symm s l then (1 : R) else 0).det =
        exteriorPower.ιMultiDual R j b s (exteriorPower.ιMulti_family R j b t) := by
    rw [exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
    refine congrArg Matrix.det (Matrix.ext fun i l => ?_)
    simp [b, Pi.single_apply, eq_comm]
  rw [h]
  split_ifs with hst
  · subst hst
    exact exteriorPower.ιMultiDual_apply_diag R j b s
  · exact exteriorPower.ιMultiDual_apply_nondiag R j b s t hst

variable [CharZero k] {W : X.left.Opens} (hW : IsAffineOpen W) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hU : U ≤ W)

/-- The value of `dx_s` on the coordinate derivations of `t`. -/
theorem eval_formPairingOn_chart (s t : Set.powersetCard (Fin n) j) :
    (formPairingOn j U (((isFrame_relativeDifferentialForms hW c j).basis hU) s)).eval
      (selfDomain U) (RelativeForm.chartTuple hW c hU t) =
        (if s = t then 1 else 0 : Γ(X.left, U)) := by
  have h₁ : ((isFrame_relativeDifferentialForms hW c j).basis hU) s =
      restrictModuleSection (X.hom.relativeDifferentialForms j) hU
        (wedgeD fun l => c.coord (Set.powersetCard.ofFinEmbEquiv.symm s l)) :=
    CurveBridge.IsFrame.basis_apply _ hU s
  rw [h₁, formPairingOn_restrict]
  have h₂ (b l : Fin j) : vectorFieldApply (RelativeForm.chartTuple hW c hU t b)
      (coordinateOn c hU (Set.powersetCard.ofFinEmbEquiv.symm s l)) =
        if Set.powersetCard.ofFinEmbEquiv.symm t b = Set.powersetCard.ofFinEmbEquiv.symm s l
          then 1 else 0 := by
    rw [RelativeForm.chartTuple, coe_coordinateFieldBasis]
    exact vectorFieldApply_coordinateField_coordinateOn hW c hU _ _
  exact (eval_formPairingOn (fun l => c.coord (Set.powersetCard.ofFinEmbEquiv.symm s l))
    ((selfDomain U).map hU) (RelativeForm.chartTuple hW c hU t)).trans
      (Eq.trans (congrArg (Matrix.det (R := Γ(X.left, U))) (Matrix.ext h₂))
        (det_match Γ(X.left, U) s t))

include hW c hU in
/-- On an open inside a chart `Ωʲ ⊗ M` and the forms with values in `M` have the same sections. -/
theorem bijective_lift_formSMulHom :
    Function.Bijective (TensorProduct.lift ((formSMulHom M j U).comp (formPairingOn j U))) := by
  refine bijective_lift_of_basis ((isFrame_relativeDifferentialForms hW c j).basis hU) _
    (RelativeForm.chartEquiv hW c hU) fun s m => funext fun t => ?_
  refine (RelativeForm.chartEquiv_apply hW c hU _ t).trans ?_
  refine (congrArg₂ (fun (a : Γ(X.left, U)) (x : Γ(M, U)) => a • x)
    (eval_formPairingOn_chart hW c hU s t) (Scheme.Modules.res_self (M := M) m)).trans ?_
  rw [ite_smul, one_smul, zero_smul, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

end Chart

/-- A map out of a tensor product is an isomorphism if the bilinear maps that give it are universal
on small open subsets. -/
theorem isIso_tensorDesc {Y : Scheme.{u}} {P N Q : Y.Modules}
    (b : ∀ V : Y.Opens, Γ(P, V) →ₗ[Γ(Y, V)] Γ(N, V) →ₗ[Γ(Y, V)] Γ(Q, V))
    (hb : ∀ (V V' : Y.Opens) (h : V' ≤ V) m n, Scheme.Modules.sectionRes Q h (b V m n) =
      b V' (Scheme.Modules.sectionRes P h m) (Scheme.Modules.sectionRes N h n))
    (h : ∀ y : Y, ∃ W : Y.Opens, y ∈ W ∧ ∀ V ≤ W, Function.Bijective (TensorProduct.lift (b V))) :
    IsIso (Scheme.Modules.tensorDesc b hb) :=
  Scheme.Modules.isIso_sheafifyLift _ fun y => by
    obtain ⟨W, hy, hW⟩ := h y
    exact ⟨W, hy, fun V hV => hW V hV⟩

/-- **For `X` smooth over a field of characteristic zero `Ωʲ_{X/k} ⊗ M` is the sheaf of forms on
vector fields with values in `M`.** -/
instance isIso_formsTensor [CharZero k] [Smooth X.hom] (M : X.left.Modules) (j : ℕ) :
    IsIso (formsTensor M j) :=
  isIso_tensorDesc _ _ fun x => by
    obtain ⟨n, W, -, hxW, hW, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
    exact ⟨W, hxW, fun V hV => bijective_lift_formSMulHom hW c hV⟩

instance isIso_formsTensorHom [CharZero k] [Smooth X.hom] (j : ℕ) : IsIso (formsTensorHom X j) :=
  have : ∀ M, IsIso ((formsTensorHom X j).app M) := fun M => isIso_formsTensor M j
  NatIso.isIso_of_isIso_app _

end ClassicalLanglands.FormsPairing

end
