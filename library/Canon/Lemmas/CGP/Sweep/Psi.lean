/-
The vectors of the labellings of a row of typical colours at `r = 2`.
-/
import Canon.Lemmas.CGP.Sweep.Framing
import Canon.Lemmas.CGP.Sweep.Label
import Canon.Lemmas.CGP.Sweep.Mode

/-!
# The vectors of the labellings of a row

For a row of signed colours `(V, ±)` with `V = V_(A V)` typical at `r = 2`, every labelling `u`
of the row has two vectors `psiVec A r u false` and `psiVec A r u true` in the module of the
row, defined by recursion on the row from the modes of its strands.  The Reshetikhin–Turaev
evaluation of an event of a sweep acts on these vectors as the transfer of the label model.

## Main definitions

* `RibbonDiagramB.modeWeight`, `RibbonDiagramB.modeFactor`, `RibbonDiagramB.vacVec`,
  `RibbonDiagramB.epsVec`: the mode of a signed colour.
* `RibbonDiagramB.psiStep`: the recursion step, for one strand.
* `RibbonDiagramB.psiVec`, `RibbonDiagramB.psi`: the vectors of a labelling and their linear
  extension to combinations of labellings.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace RibbonDiagramB

open QuantumGroup UnrolledSl2 WeightModuleB

variable (A : WeightModuleB 2 → ℂ)

/-- A colour `V` is typical for `A`: it is the module `V_(A V)`, and `A V` is not an odd
integer, in the form `(q ^ (A V) + q ^ (-A V)) / 2 ≠ 0`. -/
def IsTypicalColour (V : WeightModuleB 2) : Prop :=
  V = typicalModule 2 (A V) ∧ modeCoeff (A V) ≠ 0

/-- The weight of the mode of a signed colour: `α + 1` for `(V_α, +)` and `1 - α` for
`(V_α, -)`. -/
noncomputable def modeWeight (x : WeightModuleB 2 × Bool) : ℂ :=
  if x.2 then A x.1 + 1 else 1 - A x.1

/-- The factor `k = q ^ μ` of a signed colour with mode of weight `μ`. -/
noncomputable def modeFactor (x : WeightModuleB 2 × Bool) : ℂ :=
  CGP.qPow 2 (modeWeight A x)

open scoped Classical in
/-- The highest weight vector of the mode of a signed colour: `v_0` for `(V_α, +)` and `v_1^*`
for `(V_α, -)`; zero when the colour is not the module `V_(A V)`. -/
noncomputable def vacVec : (x : WeightModuleB 2 × Bool) → (signedObj x).obj.V
  | (V, true) =>
    if h : V = typicalModule 2 (A V) then
      (eqToHom h.symm : typicalModule 2 (A V) ⟶ V).hom.1 (Pi.single 0 1 : Fin 2 → ℂ)
    else 0
  | (V, false) =>
    if h : V = typicalModule 2 (A V) then
      (eqToHom (congrArg (fun W : WeightModuleB 2 => (Wᘁ : WeightModuleB 2)) h.symm) :
          ((typicalModule 2 (A V))ᘁ : WeightModuleB 2) ⟶ (Vᘁ : WeightModuleB 2)).hom.1
        (LinearMap.proj 1 : Module.Dual ℂ (Fin 2 → ℂ))
    else 0

open scoped Classical in
/-- The second vector of the mode of a signed colour, normalised by `E eps = vac`:
`v_1 / c_α` for `(V_α, +)` and `v_0^* / (-c_α q ^ (1 - α))` for `(V_α, -)`; zero when the colour
is not the module `V_(A V)`. -/
noncomputable def epsVec : (x : WeightModuleB 2 × Bool) → (signedObj x).obj.V
  | (V, true) =>
    if h : V = typicalModule 2 (A V) then
      (eqToHom h.symm : typicalModule 2 (A V) ⟶ V).hom.1
        ((modeCoeff (A V))⁻¹ • (Pi.single 1 1 : Fin 2 → ℂ))
    else 0
  | (V, false) =>
    if h : V = typicalModule 2 (A V) then
      (eqToHom (congrArg (fun W : WeightModuleB 2 => (Wᘁ : WeightModuleB 2)) h.symm) :
          ((typicalModule 2 (A V))ᘁ : WeightModuleB 2) ⟶ (Vᘁ : WeightModuleB 2)).hom.1
        ((-(modeCoeff (A V) * CGP.qPow 2 (1 - A V)))⁻¹ •
          (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)))
    else 0

/-- The highest weight vector of `(V, +)` when `V` is the module `V_(A V)`. -/
theorem vacVec_true (V : WeightModuleB 2) (h : V = typicalModule 2 (A V)) :
    vacVec A (V, true) =
      (eqToHom h.symm : typicalModule 2 (A V) ⟶ V).hom.1 (Pi.single 0 1 : Fin 2 → ℂ) :=
  dif_pos h

/-- The highest weight vector of `(V, -)` when `V` is the module `V_(A V)`. -/
theorem vacVec_false (V : WeightModuleB 2) (h : V = typicalModule 2 (A V)) :
    vacVec A (V, false) =
      (eqToHom (congrArg (fun W : WeightModuleB 2 => (Wᘁ : WeightModuleB 2)) h.symm) :
          ((typicalModule 2 (A V))ᘁ : WeightModuleB 2) ⟶ (Vᘁ : WeightModuleB 2)).hom.1
        (LinearMap.proj 1 : Module.Dual ℂ (Fin 2 → ℂ)) :=
  dif_pos h

/-- The second vector of the mode of `(V, +)` when `V` is the module `V_(A V)`. -/
theorem epsVec_true (V : WeightModuleB 2) (h : V = typicalModule 2 (A V)) :
    epsVec A (V, true) =
      (eqToHom h.symm : typicalModule 2 (A V) ⟶ V).hom.1
        ((modeCoeff (A V))⁻¹ • (Pi.single 1 1 : Fin 2 → ℂ)) :=
  dif_pos h

/-- The second vector of the mode of `(V, -)` when `V` is the module `V_(A V)`. -/
theorem epsVec_false (V : WeightModuleB 2) (h : V = typicalModule 2 (A V)) :
    epsVec A (V, false) =
      (eqToHom (congrArg (fun W : WeightModuleB 2 => (Wᘁ : WeightModuleB 2)) h.symm) :
          ((typicalModule 2 (A V))ᘁ : WeightModuleB 2) ⟶ (Vᘁ : WeightModuleB 2)).hom.1
        ((-(modeCoeff (A V) * CGP.qPow 2 (1 - A V)))⁻¹ •
          (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ))) :=
  dif_pos h

/-- A mode carried along an equality of weight modules. -/
theorem isMode_eqToHom {X Y : WeightModuleB 2} (h : X = Y) {va ea : X.obj.V} {μ : ℂ}
    (ha : IsMode X va ea μ) :
    IsMode Y ((eqToHom h : X ⟶ Y).hom.1 va) ((eqToHom h : X ⟶ Y).hom.1 ea) μ := by
  subst h
  exact ha

/-- The vectors `vacVec` and `epsVec` of a typical colour form a mode. -/
theorem isMode_vacVec_epsVec (x : WeightModuleB 2 × Bool) (hx : IsTypicalColour A x.1) :
    IsMode (signedObj x) (vacVec A x) (epsVec A x) (modeWeight A x) := by
  obtain ⟨V, s⟩ := x
  obtain ⟨hV, hc⟩ := hx
  cases s
  · rw [vacVec_false A V hV, epsVec_false A V hV]
    exact isMode_eqToHom _ (isMode_rightDual_typicalModule (A V) hc)
  · rw [vacVec_true A V hV, epsVec_true A V hV]
    exact isMode_eqToHom _ (isMode_typicalModule (A V) hc)

/-- The factor of `(V, +)` is `-t⁻¹` for the variable `t = i ^ (1 - A V)` of `V`. -/
theorem modeFactor_true (V : WeightModuleB 2) :
    modeFactor A (V, true) = -(((potentialVariable A V)⁻¹ : ℂˣ) : ℂ) := by
  have h : A V + 1 = -(1 - A V) + 2 := by ring
  change CGP.qPow 2 (A V + 1) = -(CGP.qPow 2 (1 - A V))⁻¹
  rw [h, CGP.QPow.add, CGP.QPow.neg, CGP.qPow_two_two_eq_neg_one]
  ring

/-- The factor of `(V, -)` is the variable `t = i ^ (1 - A V)` of `V`. -/
theorem modeFactor_false (V : WeightModuleB 2) :
    modeFactor A (V, false) = (potentialVariable A V : ℂ) := rfl

/-- The factors of the two strands of a cup or of a cap have product `-1`. -/
theorem modeFactor_true_mul_false (V : WeightModuleB 2) :
    modeFactor A (V, true) * modeFactor A (V, false) = -1 := by
  have h : A V + 1 + (1 - A V) = 2 := by ring
  change CGP.qPow 2 (A V + 1) * CGP.qPow 2 (1 - A V) = -1
  rw [← CGP.QPow.add, h, CGP.qPow_two_two_eq_neg_one]

/-- The coevaluation of a module equal to `V_α`, in the modes of `V_α` and of its dual carried
along the equality. -/
theorem coevaluation_eqToHom (α : ℂ) (hα : modeCoeff α ≠ 0) (V : WeightModuleB 2)
    (h : typicalModule 2 α = V) :
    (η_ V (Vᘁ : WeightModuleB 2)).hom.1 (1 : ℂ) =
      modeCoeff α •
        ((eqToHom h : typicalModule 2 α ⟶ V).hom.1
              ((modeCoeff α)⁻¹ • (Pi.single 1 1 : Fin 2 → ℂ)) ⊗ₜ[ℂ]
            (eqToHom (congrArg (fun W : WeightModuleB 2 => (Wᘁ : WeightModuleB 2)) h) :
                ((typicalModule 2 α)ᘁ : WeightModuleB 2) ⟶ (Vᘁ : WeightModuleB 2)).hom.1
              (LinearMap.proj 1 : Module.Dual ℂ (Fin 2 → ℂ)) -
          CGP.qPow 2 (1 - α) •
            ((eqToHom h : typicalModule 2 α ⟶ V).hom.1 (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
              (eqToHom (congrArg (fun W : WeightModuleB 2 => (Wᘁ : WeightModuleB 2)) h) :
                  ((typicalModule 2 α)ᘁ : WeightModuleB 2) ⟶ (Vᘁ : WeightModuleB 2)).hom.1
                ((-(modeCoeff α * CGP.qPow 2 (1 - α)))⁻¹ •
                  (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ))))) := by
  subst h
  exact coevaluation_typicalModule_two_eq_smul α hα

/-- The evaluation of a module equal to `V_α` on vectors of the dual of `V_α` and of `V_α`
carried along the equality. -/
theorem evaluation_eqToHom (α : ℂ) (V : WeightModuleB 2) (h : typicalModule 2 α = V)
    (φ : Module.Dual ℂ (Fin 2 → ℂ)) (w : Fin 2 → ℂ) :
    (ε_ V (Vᘁ : WeightModuleB 2)).hom.1
        ((eqToHom (congrArg (fun W : WeightModuleB 2 => (Wᘁ : WeightModuleB 2)) h) :
              ((typicalModule 2 α)ᘁ : WeightModuleB 2) ⟶ (Vᘁ : WeightModuleB 2)).hom.1 φ ⊗ₜ[ℂ]
          (eqToHom h : typicalModule 2 α ⟶ V).hom.1 w) = (φ w : ℂ) := by
  subst h
  exact contractLeft_apply φ w

/-- The coevaluation of a typical colour in the modes of its two strands. -/
theorem coevaluation_apply_one (V : WeightModuleB 2) (hV : IsTypicalColour A V) :
    (η_ V (Vᘁ : WeightModuleB 2)).hom.1 (1 : ℂ) =
      modeCoeff (A V) •
        ((epsVec A (V, true) : V.obj.V) ⊗ₜ[ℂ]
            (vacVec A (V, false) : (Vᘁ : WeightModuleB 2).obj.V) -
          modeFactor A (V, false) •
            ((vacVec A (V, true) : V.obj.V) ⊗ₜ[ℂ]
              (epsVec A (V, false) : (Vᘁ : WeightModuleB 2).obj.V))) := by
  rw [vacVec_true A V hV.1, vacVec_false A V hV.1, epsVec_true A V hV.1, epsVec_false A V hV.1]
  exact coevaluation_eqToHom (A V) hV.2 V hV.1.symm

/-- The evaluation of a typical colour on `vac ⊗ vac`. -/
theorem evaluation_vacVec_vacVec (V : WeightModuleB 2) (hV : IsTypicalColour A V) :
    (ε_ V (Vᘁ : WeightModuleB 2)).hom.1
        ((vacVec A (V, false) : (Vᘁ : WeightModuleB 2).obj.V) ⊗ₜ[ℂ]
          (vacVec A (V, true) : V.obj.V)) = (0 : ℂ) := by
  rw [vacVec_true A V hV.1, vacVec_false A V hV.1]
  refine (evaluation_eqToHom (A V) V hV.1.symm _ _).trans ?_
  simp

/-- The evaluation of a typical colour on `vac ⊗ eps`. -/
theorem evaluation_vacVec_epsVec (V : WeightModuleB 2) (hV : IsTypicalColour A V) :
    (ε_ V (Vᘁ : WeightModuleB 2)).hom.1
        ((vacVec A (V, false) : (Vᘁ : WeightModuleB 2).obj.V) ⊗ₜ[ℂ]
          (epsVec A (V, true) : V.obj.V)) = ((modeCoeff (A V))⁻¹ : ℂ) := by
  rw [epsVec_true A V hV.1, vacVec_false A V hV.1]
  refine (evaluation_eqToHom (A V) V hV.1.symm _ _).trans ?_
  simp

/-- The evaluation of a typical colour on `eps ⊗ vac`. -/
theorem evaluation_epsVec_vacVec (V : WeightModuleB 2) (hV : IsTypicalColour A V) :
    (ε_ V (Vᘁ : WeightModuleB 2)).hom.1
        ((epsVec A (V, false) : (Vᘁ : WeightModuleB 2).obj.V) ⊗ₜ[ℂ]
          (vacVec A (V, true) : V.obj.V)) =
      (-(modeCoeff (A V) * modeFactor A (V, false))⁻¹ : ℂ) := by
  rw [vacVec_true A V hV.1, epsVec_false A V hV.1]
  refine (evaluation_eqToHom (A V) V hV.1.symm _ _).trans ?_
  change ((-(modeCoeff (A V) * CGP.qPow 2 (1 - A V)))⁻¹ •
    (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ))) (Pi.single 0 1 : Fin 2 → ℂ) =
      -(modeCoeff (A V) * CGP.qPow 2 (1 - A V))⁻¹
  rw [LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    inv_neg]

/-- The evaluation of a typical colour on `eps ⊗ eps`. -/
theorem evaluation_epsVec_epsVec (V : WeightModuleB 2) (hV : IsTypicalColour A V) :
    (ε_ V (Vᘁ : WeightModuleB 2)).hom.1
        ((epsVec A (V, false) : (Vᘁ : WeightModuleB 2).obj.V) ⊗ₜ[ℂ]
          (epsVec A (V, true) : V.obj.V)) = (0 : ℂ) := by
  rw [epsVec_true A V hV.1, epsVec_false A V hV.1]
  refine (evaluation_eqToHom (A V) V hV.1.symm _ _).trans ?_
  simp

/-- The twist and its inverse on a module equal to `V_α` and on its dual. -/
theorem twist_app_of_eq (α : ℂ) (V : WeightModuleB 2) (h : V = typicalModule 2 α) :
    ((WeightModuleB.twist 2).hom.app V = CGP.qPow 2 ((α * α - 1) / 2) • 𝟙 V ∧
        (WeightModuleB.twist 2).inv.app V = CGP.qPow 2 (-((α * α - 1) / 2)) • 𝟙 V) ∧
      (WeightModuleB.twist 2).hom.app (Vᘁ : WeightModuleB 2) =
          CGP.qPow 2 ((α * α - 1) / 2) • 𝟙 (Vᘁ : WeightModuleB 2) ∧
        (WeightModuleB.twist 2).inv.app (Vᘁ : WeightModuleB 2) =
          CGP.qPow 2 (-((α * α - 1) / 2)) • 𝟙 (Vᘁ : WeightModuleB 2) := by
  subst h
  rw [← sq]
  exact ⟨⟨twist_hom_app_typicalModule_two α, twist_inv_app_typicalModule_two α⟩,
    twist_hom_app_rightDual_typicalModule_two α, twist_inv_app_rightDual_typicalModule_two α⟩

/-- The twist of a typical signed colour is the scalar `q ^ ((α² - 1) / 2)`. -/
theorem twist_hom_app_signedObj (x : WeightModuleB 2 × Bool) (hx : IsTypicalColour A x.1) :
    (WeightModuleB.twist 2).hom.app (signedObj x) =
      CGP.qPow 2 ((A x.1 * A x.1 - 1) / 2) • 𝟙 (signedObj x) := by
  obtain ⟨V, s⟩ := x
  cases s
  · exact (twist_app_of_eq (A V) V hx.1).2.1
  · exact (twist_app_of_eq (A V) V hx.1).1.1

/-- The inverse of the twist of a typical signed colour is the scalar
`q ^ (-((α² - 1) / 2))`. -/
theorem twist_inv_app_signedObj (x : WeightModuleB 2 × Bool) (hx : IsTypicalColour A x.1) :
    (WeightModuleB.twist 2).inv.app (signedObj x) =
      CGP.qPow 2 (-((A x.1 * A x.1 - 1) / 2)) • 𝟙 (signedObj x) := by
  obtain ⟨V, s⟩ := x
  cases s
  · exact (twist_app_of_eq (A V) V hx.1).2.2
  · exact (twist_app_of_eq (A V) V hx.1).1.2

/-- The step of the recursion defining the vectors of a labelling: from the two vectors
`p false`, `p true` of the rest of the row to the vector number `i` of the row with one more
strand on the left, with mode `vac`, `eps`, `k` and with the mark `x` on its left. -/
def psiStep {X R : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
    (vac eps : X) (k : ℂ) (x i : Bool) (p : Bool → R) : X ⊗[ℂ] R :=
  match i, x with
  | false, true => eps ⊗ₜ[ℂ] p false + vac ⊗ₜ[ℂ] p true
  | false, false => 0
  | true, true => (-k • eps) ⊗ₜ[ℂ] p true
  | true, false => eps ⊗ₜ[ℂ] p false + vac ⊗ₜ[ℂ] p true

/-- The vector number `i` of a labelling `u` of a row `r`, in the module of the row.  For the
empty row the labelling `true` has the vectors `1`, `0` and the labelling `false` the vectors
`0`, `1`; a strand on the left of a row acts by `psiStep`.  Lists of marks that are not
labellings of the row have the vectors `0`. -/
noncomputable def psiVec : (r : List (WeightModuleB 2 × Bool)) → List Bool → Bool →
    (obj (flatRow r)).obj.V
  | [], [y], i => if y = i then (0 : ℂ) else (1 : ℂ)
  | [], _, _ => (0 : ℂ)
  | a :: r, x :: u, i =>
    (psiStep (vacVec A a) (epsVec A a) (modeFactor A a) x i fun j => psiVec r u j :
      (signedObj a).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V)
  | _ :: _, [], _ => 0

/-- The vector number `i` of a combination of labellings of a row. -/
noncomputable def psi (r : List (WeightModuleB 2 × Bool)) (i : Bool) :
    (List Bool →₀ ℂ) →ₗ[ℂ] (obj (flatRow r)).obj.V :=
  Finsupp.linearCombination ℂ fun u => psiVec A r u i

/-- On a single labelling with a coefficient, the vector number `i` is the coefficient times the
vector of the labelling. -/
theorem psi_single (r : List (WeightModuleB 2 × Bool)) (i : Bool) (u : List Bool) (c : ℂ) :
    psi A r i (Finsupp.single u c) = c • psiVec A r u i := by
  rw [psi, Finsupp.linearCombination_single]

/-- The first vector of a labelling with the mark `false` on the left of the row vanishes. -/
theorem psiVec_false_cons_false (r : List (WeightModuleB 2 × Bool)) (l : List Bool) :
    psiVec A r (false :: l) false = 0 := by
  cases r with
  | nil =>
    cases l with
    | nil => exact if_pos rfl
    | cons y l => rfl
  | cons a r => rfl

/-- The second vector of a labelling with the mark `false` on the left of the row is the first
vector of the labelling with the mark `true` there. -/
theorem psiVec_false_cons_true (r : List (WeightModuleB 2 × Bool)) (l : List Bool) :
    psiVec A r (false :: l) true = psiVec A r (true :: l) false := by
  cases r with
  | nil =>
    cases l with
    | nil => rfl
    | cons y l => rfl
  | cons a r => rfl

/-- The vectors of a labelling of a row with one more strand on the left. -/
theorem psiVec_cons (a : WeightModuleB 2 × Bool) (r : List (WeightModuleB 2 × Bool)) (x : Bool)
    (u : List Bool) (i : Bool) :
    psiVec A (a :: r) (x :: u) i =
      (psiStep (vacVec A a) (epsVec A a) (modeFactor A a) x i fun j => psiVec A r u j :
        (signedObj a).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V) := rfl

end RibbonDiagramB
