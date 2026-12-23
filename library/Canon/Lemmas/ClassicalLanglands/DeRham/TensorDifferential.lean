import Canon.Lemmas.ClassicalLanglands.DeRham.ClosedForms
import Canon.Lemmas.ClassicalLanglands.DeRham.FormsTensor
import Canon.Lemmas.ClassicalLanglands.DeRham.WedgeRule

/-!
# The differential of the product of a form and a section

The de Rham differential sends `da₁ ∧ … ∧ daⱼ ⊗ m`, for a section `m` of a left `D_X`-module, to
`∑ᵢ dyᵢ ∧ da₁ ∧ … ∧ daⱼ ⊗ nᵢ`, where `∇m = ∑ᵢ dyᵢ ⊗ nᵢ` is the covariant derivative of `m`. In
coordinates `∇m = ∑ᵢ dxᵢ ⊗ ∂ᵢ m`.

## Main results

* `ClassicalLanglands.FormsPairing.isCovariantDerivative_coordinateField`: the covariant derivative.
* `ClassicalLanglands.FormsPairing.dForm_formsTensorOn`: the differential.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands.FormsPairing

open Scheme.Modules (tensorObj tmul)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {j : ℕ} {U : X.left.Opens}
  {M : X.left.Modules}

attribute [local instance] sectionsAlgebra

/-- A section as a value of forms on a domain. -/
def sectionValue (m : Γ(M, U)) (D : FormDomain (𝟙 X) U) : PullSections (𝟙 X) M D.le_preimage :=
  restrictModuleSection M D.le m

/-- On a domain over the open the form of `da₁ ∧ … ∧ daⱼ ⊗ m` is a product of differentials. -/
theorem eval_formsTensorOn_eq_wedgeProd (a : Fin j → Γ(X.left, U)) (m : Γ(M, U))
    (D : FormDomain (𝟙 X) U) (hD : D.base ≤ U) :
    (formsTensorOn M j U (tmul (wedgeD a) m)).eval D =
      DeRhamForm.wedgeProd (fun l => restrictSections X hD (a l)) (sectionValue m D) := by
  refine AlternatingMap.ext fun v => ?_
  rw [DeRhamForm.wedgeProd_apply, formsTensorOn_tmul, eval_formSMul]
  refine congrArg (fun r : Γ(X.left, D.dom) => r • restrictModuleSection M D.le m) ?_
  refine (eval_formPairingOn a D v).trans ?_
  refine Eq.trans (congrArg (Matrix.det (R := Γ(X.left, D.dom))) (Matrix.ext fun b l => ?_))
    ((pullSection (𝟙 X) D.le_preimage).map_det _).symm
  refine Eq.trans ?_ (pullSection_id D.le_preimage _).symm
  refine Eq.trans ?_ ((v b).1.2.1 ⟨D.base, le_rfl⟩ ⟨D.dom, D.le_preimage⟩ D.le_preimage
    (restrictSections X hD (a l))).symm
  exact congrArg ((v b).1.1 ⟨D.dom, D.le_preimage⟩)
    (restrictSections_restrictSections X hD D.le_preimage (a l)).symm

section Rule

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {ι : Type*} [Fintype ι]
  {m : Γ((forgetAction X).obj M, U)} {y : ι → Γ(X.left, U)}
  {n : ι → Γ((forgetAction X).obj M, U)}

/-- The covariant derivative of `m` is `∑ᵢ dyᵢ ⊗ nᵢ`. -/
def IsCovariantDerivative (m : Γ((forgetAction X).obj M, U)) (y : ι → Γ(X.left, U))
    (n : ι → Γ((forgetAction X).obj M, U)) : Prop :=
  ∀ (V : X.left.Opens) (hV : V ≤ U) (θ : vectorFields X V),
    tautologicalAct M le_rfl θ (restrictModuleSection ((forgetAction X).obj M) hV m) =
      ∑ i, vectorFieldApply θ (restrictSections X hV (y i)) •
        restrictModuleSection ((forgetAction X).obj M) hV (n i)

/-- The Leibniz rule `∇(b m) = db ⊗ m + b ∇m`. -/
theorem IsCovariantDerivative.smul (h : IsCovariantDerivative m y n) (b : Γ(X.left, U)) :
    IsCovariantDerivative (b • m) (fun i : Option ι => i.elim b y)
      (fun i => i.elim m fun i => b • n i) := fun V hV θ => by
  have hs (s : Γ((forgetAction X).obj M, U)) :
      restrictModuleSection ((forgetAction X).obj M) hV (b • s) =
        restrictSections X hV b • restrictModuleSection ((forgetAction X).obj M) hV s :=
    Scheme.Modules.map_smul ((forgetAction X).obj M) (homOfLE hV) b s
  rw [Fintype.sum_option, hs, tautologicalAct_leibniz, h V hV θ, Finset.smul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  exact (smul_comm _ _ _).trans (congrArg (vectorFieldApply θ (restrictSections X hV (y i)) • ·)
    (hs (n i)).symm)

section Coordinates

variable [CharZero k] {W : X.left.Opens} (hW : IsAffineOpen W) {r : ℕ}
  (c : CoordinateSystem k Γ(X.left, W) (Fin r))

/-- A vector field acts through its coordinates. -/
theorem tautologicalAct_eq_sum {V : X.left.Opens} (hV : V ≤ W) (θ : vectorFields X V)
    (s : Γ((forgetAction X).obj M, V)) :
    tautologicalAct M le_rfl θ s = ∑ i, vectorFieldApply θ (coordinateOn c hV i) •
      tautologicalAct M le_rfl (coordinateField hW c hV i) s := by
  have h := congrArg (fun P => tautologicalAct M le_rfl P s) (eq_sum_coordinateField hW c hV θ)
  let ev : vectorFields X V →+ Γ((forgetAction X).obj M, V) :=
    (AddMonoidHom.eval s).comp (tautologicalAct M le_rfl)
  refine h.trans ((map_sum ev _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
  exact (tautologicalAct_smul M le_rfl _ _ s).trans (congrArg (fun a : Γ(X.left, V) =>
    a • tautologicalAct M le_rfl (coordinateField hW c hV i) s) (restrictSections_self X V _))

/-- The action of the coordinate derivations commutes with restriction. -/
theorem restrict_tautologicalAct_coordinateField {V : X.left.Opens} (hU : U ≤ W) (hV : V ≤ U)
    (i : Fin r) (s : Γ((forgetAction X).obj M, U)) :
    restrictModuleSection ((forgetAction X).obj M) hV
        (tautologicalAct M le_rfl (coordinateField hW c hU i) s) =
      tautologicalAct M le_rfl (coordinateField hW c (hV.trans hU) i)
        (restrictModuleSection ((forgetAction X).obj M) hV s) := by
  refine ((tautologicalConnection M).act_map (show U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from le_rfl) hV
    _ s).trans ?_
  refine congrArg (fun P : vectorFields X V => vectorFieldSMul M P
    (restrictModuleSection ((forgetAction X).obj M) hV s : DSections M V)) ?_
  exact (restrictVectorField_coordinateField hW c hU hV i).trans
    (restrictVectorField_coordinateField hW c (hV.trans hU) le_rfl i).symm

/-- In coordinates the covariant derivative is `∇m = ∑ᵢ dxᵢ ⊗ ∂ᵢ m`. -/
theorem isCovariantDerivative_coordinateField (hU : U ≤ W) (m : Γ((forgetAction X).obj M, U)) :
    IsCovariantDerivative m (coordinateOn c hU) fun i =>
      tautologicalAct M le_rfl (coordinateField hW c hU i) m := fun V hV θ => by
  refine (tautologicalAct_eq_sum hW c (hV.trans hU) θ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [restrict_tautologicalAct_coordinateField]
  refine congrArg (fun a : Γ(X.left, V) => vectorFieldApply θ a • _) ?_
  exact (restrictSections_restrictSections X hU hV (c.coord i)).symm

end Coordinates

/-- The rule on a domain over the open. -/
theorem eval_dForm_formsTensorOn (h : IsCovariantDerivative m y n) (a : Fin j → Γ(X.left, U))
    (D : FormDomain (𝟙 X) U) (hD : D.base ≤ U) :
    (dForm M j U (formsTensorOn ((forgetAction X).obj M) j U (tmul (wedgeD a) m))).eval D =
      ∑ i, (formsTensorOn ((forgetAction X).obj M) (j + 1) U
        (tmul (wedgeD (Fin.cons (y i) a : Fin (j + 1) → Γ(X.left, U))) (n i))).eval D := by
  let C := tautologicalConnection M
  let : LieRingModule (vectorFields X D.base)
      (PullSections (𝟙 X) ((forgetAction X).obj M) D.le_preimage) := C.lieRingModule D.le_preimage
  have : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
      (PullSections (𝟙 X) ((forgetAction X).obj M) D.le_preimage) :=
    C.isFlatConnection D.le_preimage
  have hle : D.dom ≤ D.base := D.le_preimage
  have hy (θ : vectorFields X D.base) (i : ι) :
      vectorFieldApply (restrictVectorField hle θ) (restrictSections X D.le (y i)) =
        pullSection (𝟙 X) D.le_preimage (vectorFieldApply θ (restrictSections X hD (y i))) := by
    rw [pullSection_id, restrictSections_vectorFieldApply hle, restrictSections_restrictSections]
  have e := DeRhamForm.diff_wedgeProd (L := vectorFields X D.base) (m := sectionValue m D)
    (y := fun i => restrictSections X hD (y i)) (n := fun i => sectionValue (n i) D)
    (fun θ => (h D.dom D.le (restrictVectorField hle θ)).trans
      (Finset.sum_congr rfl fun i _ => congrArg (fun r : Γ(X.left, D.dom) =>
        r • restrictModuleSection ((forgetAction X).obj M) D.le (n i)) (hy θ i)))
    fun l => restrictSections X hD (a l)
  refine (congrArg (C.formDiffAt j D) (eval_formsTensorOn_eq_wedgeProd a m D hD)).trans
    (e.trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [eval_formsTensorOn_eq_wedgeProd _ _ D hD]
  refine congrArg (fun b => DeRhamForm.wedgeProd b (sectionValue (n i) D)) (funext fun l => ?_)
  exact l.cases rfl fun _ => rfl

/-- **The differential of `da₁ ∧ … ∧ daⱼ ⊗ m`** is `∑ᵢ dyᵢ ∧ da₁ ∧ … ∧ daⱼ ⊗ nᵢ`, where
`∇m = ∑ᵢ dyᵢ ⊗ nᵢ`. -/
theorem dForm_formsTensorOn (h : IsCovariantDerivative m y n) (a : Fin j → Γ(X.left, U)) :
    dForm M j U (formsTensorOn ((forgetAction X).obj M) j U (tmul (wedgeD a) m)) =
      ∑ i, formsTensorOn ((forgetAction X).obj M) (j + 1) U
        (tmul (wedgeD (Fin.cons (y i) a : Fin (j + 1) → Γ(X.left, U))) (n i)) := by
  refine RelativeForm.ext fun D v => (RelativeForm.eval_innerDomain _ D v).trans
    (Eq.trans ?_ (RelativeForm.eval_innerDomain _ D v).symm)
  let ev : RelativeForm (𝟙 X) ((forgetAction X).obj M) (j + 1) U →+ _ :=
    AddMonoidHom.mk' (fun η => η.eval (innerDomain D)) fun _ _ => rfl
  exact DFunLike.congr_fun ((eval_dForm_formsTensorOn h a (innerDomain D) inf_le_right).trans
    (map_sum ev _ _).symm) _

end Rule

end ClassicalLanglands.FormsPairing

end
