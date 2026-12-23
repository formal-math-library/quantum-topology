/-
Tests for the boundary operator and the operator of the modified quantum master equation.
-/
import Canon.FieldTheoryResults.BVBFV.QuantumTheory
import Canon.FieldTheory.BVBFV.GaugeEquivalence.Sanity
import Canon.FieldTheory.BVBFV.ResidualPushforward.Sanity
import Canon.FieldTheory.BVBFV.Collapse.Sanity
import Canon.Manifold.Integral.Sanity
import Canon.Lemmas.Manifold.Integral.BoundaryParts
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField
import Canon.Lemmas.FieldTheory.BVBFV.DiscModel
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalBases
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalSource
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterSquare
import Canon.Lemmas.QuantisationTheory.BVBFV.OmegaFirstOrder
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Sanity
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalVertex

/-!
# Tests for the operators of gauge-fixing data

Without interaction `Ω` takes `∫ λ ∧ 𝔸` to `iħ ∫ dλ ∧ 𝔸`, which on the circle is `πiħ` for the sine
and the field `𝔸` of the cosine; a source adds the derivative by a field, and a vertex of three
fields a composite field, with the same sign at both ends of the interval.  On one field `ħ² Δ + Ω`
is `-iħ` times the value on the differential, and it takes a conjugate pair to `-ħ²`; the operator
`Ω` in it is `Ω ⊗ 1`.  For abelian BF theory `Ω` obeys the Leibniz rule, `Ω` and `ħ² Δ + Ω` square
to zero, and the sum over the Feynman graphs solves the modified quantum master equation.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.QuantumTheorySanity

open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

/-! ### The operator of the master equation -/

section Interval

open IntervalModel IntervalEdge IntervalWitness FreeModel

/-- The series with value one on two variables. -/
def twoVariables {W : GradedSpace.{0}} (l : List W.Point) : StateRing :=
  if l.length = 2 then 1 else 0

/-- On a function of a conjugate pair `ħ² Δ + Ω` is `-ħ²`: the Laplacian is there, with `ħ²`. -/
theorem master_pair :
    (space 1).master (freeFamily 0 Unit _) twoVariables [] = constantCoefficient (-1) 2 := by
  show masterOperator _ _ _ _ [] = _
  simp only [masterOperator, boundaryOperator, Pi.add_apply,
    BoundaryOperatorSanity.perturbative_of_isEmpty, boundaryDeRhamOperator, boundaryDeRhamAux,
    residualLaplacian, Fintype.sum_unique]
  erw [sum_const_res]
  simp [twoVariables, koszulSign, constantCoefficient, hbarMonomial]
where
  sum_const_res {f : (space 1).Res → StateRing} : ∑ r, f r = f (point 1) :=
    Fintype.sum_subsingleton f _

/-- The series with value one on one variable. -/
def oneVariable {W : GradedSpace.{0}} (l : List W.Point) : StateRing :=
  if l.length = 1 then 1 else 0

/-- The composite field beside the coordinates of the interval. -/
def endVariable :
    (compositeSpace 0 (interval ∅).N Unit (space 1).Res (interval ∅).aPart (space 1).deg).Point :=
  ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0),
    (0 : sideForms 0 (interval ∅).N (interval ∅).aPartᶜ 0)⟩

/-- On a function of one field `ħ² Δ + Ω` is `Ω`: the boundary operator is there. -/
theorem master_field :
    (space 1).master (freeFamily 0 Unit _) oneVariable [endVariable] =
      constantCoefficient (-Complex.I) 1 := by
  have hΔ : residualLaplacian (space 1).gaugeData (ι := Unit) oneVariable [endVariable] = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => mul_zero _
  have hΩ : boundaryOperator (freeFamily 0 Unit _) (space 1).gaugeData
      (interval ∅).boundaryOrientation oneVariable [endVariable] =
      constantCoefficient (-Complex.I) 1 := by
    refine (congrArg (_ + ·) (BoundaryOperatorSanity.perturbative_of_isEmpty ..)).trans
      ((add_zero _).trans ?_)
    show constantCoefficient ((-1) ^ (0 + 1) * Complex.I) 1 *
      (koszulSign StateRing (-1) 0 * (oneVariable [_] + 0) + 0) = _
    simp [oneVariable, koszulSign]
  rw [ResidualSpace.master, masterOperator, Pi.add_apply]
  erw [hΔ, hΩ]
  simp

/-- **A source gives `ħ² Δ + Ω` the first order `-iħ`** on the function of one variable. -/
theorem master_source :
    PowerSeries.coeff 1 ((space 1).master source oneVariable []) =
      hbarMonomial (-Complex.I) 1 := by
  have hΔ : residualLaplacian (space 1).gaugeData (ι := Unit) oneVariable [] = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => mul_zero _
  have hΩ := IntervalWitness.coeff_one_source (G := (space 1).gaugeData) (F := oneVariable) rfl
    (interval ∅).boundaryOrientation fun _ => if_pos rfl
  rw [ResidualSpace.master, masterOperator, Pi.add_apply, boundaryOperator, Pi.add_apply]
  erw [hΔ, mul_zero, zero_add, map_add, hΩ]
  simp [boundaryDeRhamOperator, boundaryDeRhamAux]

end Interval

/-! ### The boundary operator -/

section BoundaryIntegral

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- The space of boundary fields. -/
abbrev fields (P : PolarisedManifold n) (ι : Type) : GradedSpace :=
  compositeSpace n P.N ι Empty P.aPart Empty.elim

/-- The kinds of composite fields: the part of the boundary, the word, the degree of the form. -/
abbrev Kind (ι : Type) : Type := Bool × {I : List ι // I ≠ []} × ℕ

open scoped Classical in
/-- The functional `∫ λ ∧ 𝔸ⁱ` (or `∫ λ ∧ 𝔹ᵢ`) of one boundary field, for a form `λ`. -/
def integralAgainst (inA : Bool) (i : ι) {p : ℕ}
    (lam : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) :
    List (fields P ι).Point → StateRing
  | [⟨Sum.inr c, α⟩] => if (c.1, c.2.1.1) = (inA, [i]) then
      constantCoefficient ((Manifold.integral (𝓡 n) P.boundaryOrientation
        (Manifold.wedgeForms lam
          (show sideForms n P.N (bif c.1 then P.aPart else P.aPartᶜ) c.2.2 from α).1) : ℝ) : ℂ) 0
    else 0
  | _ => 0

variable (inA : Bool) (i : ι) {p : ℕ} (lam : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)

/-- It vanishes on lists of another length than one. -/
theorem integralAgainst_of_length {l : List (fields P ι).Point} (h : l.length ≠ 1) :
    integralAgainst inA i lam l = 0 := by
  rcases l with _ | ⟨⟨_ | _, _⟩, _ | ⟨_, _⟩⟩
  all_goals first | rfl | exact absurd rfl h

/-- It vanishes on a field of another kind. -/
theorem integralAgainst_of_ne {c : Kind ι} (h : (c.1, c.2.1.1) ≠ (inA, [i]))
    (α : (fields P ι).space (Sum.inr c)) : integralAgainst inA i lam [⟨Sum.inr c, α⟩] = 0 :=
  if_neg h

/-- It vanishes where the degrees do not add up to that of the boundary. -/
theorem integralAgainst_of_degree {c : Kind ι} (h : p + c.2.2 ≠ n)
    (α : (fields P ι).space (Sum.inr c)) : integralAgainst inA i lam [⟨Sum.inr c, α⟩] = 0 := by
  have h0 : Manifold.integral (𝓡 n) P.boundaryOrientation (Manifold.wedgeForms lam
      (show sideForms n P.N (bif c.1 then P.aPart else P.aPartᶜ) c.2.2 from α).1) = 0 :=
    dif_neg (by rwa [finrank_euclideanSpace_fin])
  rw [integralAgainst, h0]
  simp [constantCoefficient, hbarMonomial]

/-- `Ω₀` on one boundary field. -/
theorem boundaryDeRhamOperator_singleton (G : GaugeData n P.M P.N)
    (F : List (G.variables ι).Point → StateRing) (c : Kind ι)
    (α : (G.variables ι).space (Sum.inr c)) :
    boundaryDeRhamOperator G F [⟨Sum.inr c, α⟩] =
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        F (boundaryDifferential G ⟨Sum.inr c, α⟩) := by
  show _ * (koszulSign StateRing (-1) 0 * (F (boundaryDifferential G ⟨Sum.inr c, α⟩) + 0) + 0) = _
  simp [koszulSign]

/-- The parts of the boundary are closed. -/
theorem isClosed_side : IsClosed (bif inA then P.aPart else P.aPartᶜ) := by
  cases inA
  exacts [P.isClopen_aPart.compl.1, P.isClopen_aPart.1]

variable {lam} (hl : Manifold.IsSmoothForm (𝓡 n) lam) (W : ResidualSpace P)

/-- Its value on one field. -/
theorem integralAgainst_singleton (hw : [i] ≠ []) {q : ℕ}
    (α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q) :
    integralAgainst inA i lam [⟨Sum.inr (inA, ⟨[i], hw⟩, q), α⟩] =
      constantCoefficient ((Manifold.integral (𝓡 n) P.boundaryOrientation
        (Manifold.wedgeForms lam α.1) : ℝ) : ℂ) 0 :=
  if_pos rfl

/-- A derivation keeps the number of variables. -/
theorem boundaryDeRhamAux_of_length (G : GaugeData n P.M P.N)
    {F : List (G.variables ι).Point → StateRing} {k : ℕ} (hF : ∀ l, l.length ≠ k → F l = 0)
    (l : List (G.variables ι).Point) : ∀ pre : List (G.variables ι).Point,
      (pre ++ l).length ≠ k → boundaryDeRhamAux G F pre l = 0 := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    intro pre h
    rw [boundaryDeRhamAux, ih _ (by simpa using h), add_zero]
    refine mul_eq_zero_of_right _ (List.sum_eq_zero fun z hz => ?_)
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    exact hF _ (by simpa using h)

include hl in
/-- **`Ω₀ ∫ λ ∧ 𝔸ⁱ = iħ ∫ dλ ∧ 𝔸ⁱ`**, with the sign `(-1)ⁿ` for `𝔹ᵢ`. -/
theorem boundaryDeRhamOperator_integralAgainst :
    boundaryDeRhamOperator (W.gaugeData.boundaryData W.propagator) (integralAgainst inA i lam) =
      constantCoefficient ((if inA then 1 else (-1) ^ n) * Complex.I) 1 •
        integralAgainst inA i (Manifold.extDeriv (𝓡 n) lam) := by
  have hz {a b c d : StateRing} (hb : b = 0) (hd : d = 0) : a * b = c * d := by
    rw [hb, hd, mul_zero, mul_zero]
  funext l
  by_cases h1 : l.length = 1
  swap
  · exact hz (boundaryDeRhamAux_of_length _ (fun _ => integralAgainst_of_length inA i lam) l [] h1)
      (integralAgainst_of_length inA i _ h1)
  obtain ⟨⟨r | ⟨b, ⟨w, hw⟩, q⟩, α⟩, rfl⟩ := List.length_eq_one_iff.1 h1
  · exact r.2.2.elim
  refine (boundaryDeRhamOperator_singleton _ _ _ α).trans ?_
  by_cases hc : (b, w) = (inA, [i])
  swap
  · exact hz (integralAgainst_of_ne inA i lam (c := (b, ⟨w, hw⟩, q + 1)) hc _)
      (integralAgainst_of_ne inA i _ hc α)
  by_cases h : p + q + 1 = n
  swap
  · exact hz (integralAgainst_of_degree inA i lam (c := (b, ⟨w, hw⟩, q + 1)) h _)
      (integralAgainst_of_degree inA i _ (show p + 1 + q ≠ n by omega) α)
  obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hc
  have hk : p + q + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    h.trans finrank_euclideanSpace_fin.symm
  change sideForms n P.N (bif b then P.aPart else P.aPartᶜ) q at α
  obtain ⟨s, hsign⟩ : ∃ s : ℝ, s = ((((compositeDegree n b 1 - q).negOnePow : ℤˣ) : ℤ) : ℝ) :=
    ⟨_, rfl⟩
  have e : (signedDerivative (bif b then P.aPart else P.aPartᶜ) (compositeDegree n b 1 - q) q α).1 =
      s • Manifold.extDeriv (𝓡 n) α.1 :=
    funext fun y => hsign ▸ signedDerivative_apply (isClosed_side b) _ α y
  have hs := Manifold.integral_extDeriv_wedgeForms P.boundaryOrientation hk hl α.2.1
  rw [Manifold.integral_extDeriv_eq_zero _ hk
    (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hl α.2.1)] at hs
  refine (congrArg (_ * ·) (integralAgainst_singleton b i hw (signedDerivative _
    (compositeDegree n b 1 - q) q α))).trans (Eq.trans ?_
      (congrArg (_ * ·) (integralAgainst_singleton b i hw α).symm))
  rw [e, Manifold.LocalCohomology.wedgeForms_smul_right,
    Manifold.LocalCohomology.integral_smul_form _ _ _ hk, eq_neg_of_add_eq_zero_left hs.symm,
    ResidualPushforwardSanity.constantCoefficient_mul,
    ResidualPushforwardSanity.constantCoefficient_mul]
  generalize Manifold.integral (𝓡 n) P.boundaryOrientation
    (Manifold.wedgeForms lam (Manifold.extDeriv (𝓡 n) α.1)) = x
  congr 1
  have hq : ((-1 : ℂ) ^ q) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hn : (-1 : ℂ) ^ n = (-1) ^ p * (-1) ^ q * -1 := by rw [← h]; ring
  cases b
  · have hd : compositeDegree n false 1 - q = p := by simp [compositeDegree]; omega
    simp only [hsign, hd, Int.coe_negOnePow_natCast]
    push_cast
    ring
  · have hd : (compositeDegree n true 1 - q).negOnePow = ((q + 1 : ℕ) : ℤ).negOnePow := by
      rw [Int.negOnePow_eq_iff]
      exact ⟨-q, by simp [compositeDegree]; ring⟩
    simp only [hsign, hd, Int.coe_negOnePow_natCast]
    push_cast
    rw [pow_succ _ n, hn]
    linear_combination (-(-1 : ℂ) ^ p * Complex.I * x) * hq

/-- A functional of one variable that is linear in it is formal. -/
theorem mem_formalFunctionals_of_length {G : GradedSpace.{0}} {f : List G.Point → StateRing}
    (h : ∀ l, l.length ≠ 1 → f l = 0)
    (ha : ∀ j v v', f [⟨j, v + v'⟩] = f [⟨j, v⟩] + f [⟨j, v'⟩])
    (hc : ∀ (j) (c : ℝ) (v), f [⟨j, c • v⟩] = c • f [⟨j, v⟩]) :
    f ∈ formalFunctionals G StateRing := by
  have hlen (pre post : List G.Point) (x) (hp : ¬(pre = [] ∧ post = [])) :
      f (pre ++ x :: post) = 0 := h _ fun h1 => hp (by
    rw [List.length_append, List.length_cons] at h1
    exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩)
  refine ⟨fun pre post j v v' => ?_, fun pre post j c v => ?_, fun pre post x y => ?_⟩
  · by_cases hp : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := hp
      exact ha j v v'
    · rw [hlen _ _ _ hp, hlen _ _ _ hp, hlen _ _ _ hp, add_zero]
  · by_cases hp : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := hp
      exact hc j c v
    · rw [hlen _ _ _ hp, hlen _ _ _ hp, smul_zero]
  · rw [h _ (by simp; omega), h _ (by simp; omega), mul_zero]

include hl in
/-- **It is a formal functional.** -/
theorem integralAgainst_mem :
    integralAgainst inA i lam ∈ formalFunctionals (fields P ι) StateRing := by
  classical
  refine mem_formalFunctionals_of_length (fun _ => integralAgainst_of_length inA i lam)
    (fun j v v' => ?_) fun j c v => ?_
  · obtain j | j := j
    · exact j.2.2.elim
    show (if _ then _ else _) = (if _ then _ else _) + (if _ then _ else _)
    split_ifs
    · refine (congrArg (fun x : ℝ => constantCoefficient (x : ℂ) 0) ((congrArg
        (Manifold.integral (𝓡 n) P.boundaryOrientation) (funext fun x =>
          Manifold.WedgeAlgebra.wedgeAt_add_right _ _ _)).trans
            (Manifold.integral_add_of_isSmoothForm (𝓡 n) P.boundaryOrientation
              (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hl v.2.1)
              (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hl v'.2.1)))).trans ?_
      simp [constantCoefficient, hbarMonomial]
    · simp
  · obtain j | j := j
    · exact j.2.2.elim
    show (if _ then _ else _) = c • (if _ then _ else _)
    split_ifs
    · rw [ResidualPushforwardSanity.smul_constantCoefficient, ← Complex.ofReal_mul]
      exact congrArg (fun x : ℝ => constantCoefficient (x : ℂ) 0) ((congrArg
        (Manifold.integral (𝓡 n) P.boundaryOrientation) (funext fun x =>
          Manifold.WedgeAlgebra.wedgeAt_smul_right _ _ _)).trans
            (Manifold.integral_smul (𝓡 n) P.boundaryOrientation c _))
    · simp

variable (V : Interaction n P.M ι) [IsEmpty V.Monomial]

include hl in
/-- **Without interaction `Ω ∫ λ ∧ 𝔸ⁱ = iħ ∫ dλ ∧ 𝔸ⁱ`**, with the sign `(-1)ⁿ` for `𝔹ᵢ`. -/
theorem omega_integralAgainst :
    W.omega V (integralAgainst inA i lam) =
      constantCoefficient ((if inA then 1 else (-1) ^ n) * Complex.I) 1 •
        integralAgainst inA i (Manifold.extDeriv (𝓡 n) lam) :=
  (GaugeEquivalenceSanity.boundaryOperator_boundaryData ..).trans
    (boundaryDeRhamOperator_integralAgainst inA i hl W)

end BoundaryIntegral

section Circle

open DiscModel

/-- The derivative of `sin θ` along the rotation is `cos θ`. -/
theorem mfderiv_height (x : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) height x (Surface.circleTangent x) = (x : ℂ).re := by
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => x * Circle.exp t) 0 :=
    ((contMDiff_mul_left (I := 𝓡 1) (a := x)).comp contMDiff_circleExp).mdifferentiable
      (n := ∞) (by simp) 0
  have hh : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) height (x * Circle.exp 0) :=
    contMDiff_height.mdifferentiable (by simp) _
  have h := mfderiv_comp_apply (x := (0 : ℝ)) hh hg (1 : ℝ)
  rw [Circle.exp_zero, mul_one] at h
  refine h.symm.trans ?_
  rw [mfderiv_eq_fderiv]
  have hd : HasDerivAt (height ∘ fun t : ℝ => x * Circle.exp t) (x : ℂ).re 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) * Complex.exp (t * Complex.I))
        ((x : ℂ) * (Complex.exp ((0 : ℝ) * Complex.I) * (1 * Complex.I))) 0 :=
      (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp).const_mul _
    have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
    refine (h2.congr_deriv ?_)
    simp
  exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hd.hasFDerivAt.fderiv).trans (one_mul _)

/-- The function `cos θ` on the boundary of the disc, as a field. -/
def cosField : sideForms 1 disc.N (Set.univ : Set disc.N) 0 :=
  ⟨Manifold.functionForm (𝓡 1) fun x : Circle => (x : ℂ).re, Manifold.isSmoothForm_functionForm
    (Complex.reCLM.contMDiff.comp contMDiff_coe_circle), fun _ h => absurd (Set.mem_univ _) h⟩

/-- `∫ cos θ d(sin θ) = π`. -/
theorem integral_height_re :
    Manifold.integral (𝓡 1) disc.boundaryOrientation
      (Manifold.wedgeForms (Manifold.extDeriv (𝓡 1) (Manifold.functionForm (𝓡 1) height))
        cosField.1) = Real.pi := by
  have hc : Continuous fun x : Circle => (x : ℂ).re ^ 2 :=
    (Complex.continuous_re.comp continuous_subtype_val).pow 2
  refine (Manifold.integral_circle (fun x => (x : ℂ).re ^ 2) hc _ fun x => ?_).trans ?_
  · have hv : ∀ e : Fin 1 → Fin 1, (fun _ : Fin 1 => Surface.circleTangent x) ∘ e =
        ![Surface.circleTangent x] := fun e => funext fun i => by rw [Subsingleton.elim i 0]; rfl
    refine (Manifold.WedgeAlgebra.wedgeAt_comm (p := 1) (q := 0) _ _ _).trans ?_
    refine (one_smul ℝ _).trans ((Manifold.LocalCohomology.wedgeAt_degree_zero _ _ _).trans ?_)
    refine (congrArg₂ (· * ·) rfl ((congrArg _ (hv _)).trans ((Manifold.differential_apply
      (contMDiff_height.mdifferentiable (by simp) x) _).trans (mfderiv_height x)))).trans ?_
    exact (sq _).symm
  · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, integral_cos_sq]
    simp

/-- **On the circle `Ω ∫ sin θ ∧ 𝔸 = πiħ` for the field `𝔸 = cos θ`.** -/
theorem omega_circle (V : Interaction 1 disc.M Unit) [IsEmpty V.Monomial]
    (W : ResidualSpace disc) (hw : [()] ≠ []) :
    W.omega V (integralAgainst true () (Manifold.functionForm (𝓡 1) height))
        [⟨Sum.inr (true, ⟨[()], hw⟩, 0), cosField⟩] =
      constantCoefficient (Real.pi * Complex.I) 1 := by
  refine (congrFun (omega_integralAgainst true () (Manifold.isSmoothForm_functionForm
    contMDiff_height) W V) _).trans ((congrArg (_ * ·) ((integralAgainst_singleton true () hw
      cosField).trans (congrArg (fun x : ℝ => constantCoefficient (x : ℂ) 0)
        integral_height_re))).trans ?_)
  rw [ResidualPushforwardSanity.constantCoefficient_mul, if_pos rfl, one_mul, add_zero, mul_comm]

end Circle

section Source

open IntervalModel IntervalEdge IntervalWitness FreeModel

/-- The gauge-fixing data of the interval on boundary fields alone. -/
abbrev endData : GaugeData 0 (interval ∅).M (interval ∅).N :=
  (space 1).gaugeData.boundaryData (space 1).propagator

/-- One vertex. -/
abbrev vertex : Fin (0 + 1) → source.Monomial := fun _ => ()

/-- The composite field `𝔹` with the value one at both ends. -/
def oneAtEnds : (fields (interval ∅) Unit).Point :=
  ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), (⟨fun y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0) 1,
      (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_const, fun _ hy =>
        absurd (Set.notMem_empty _) hy⟩ : sideForms 0 (interval ∅).N (interval ∅).aPartᶜ 0)⟩

variable (oN : Manifold.Orientation (𝓡 0) (interval ∅).N)

open CollapseSanity MeasureTheory in
/-- On the `B`-ends the collapse of the source alone has the form one. -/
theorem boundaryFaceForm_source (y : (interval ∅).N) (v) :
    boundaryFaceForm source endData [] vertex (fun _ => .none) oN false y v = 1 := by
  unfold boundaryFaceForm
  erw [if_pos ⟨Set.notMem_empty y, Nat.zero_le _⟩]
  erw [formOfValues_zero_apply]
  have hI : ∀ u t, boundaryFaceIntegrand source endData [] vertex (fun _ => .none) y
      (v : Fin 0 → EuclideanSpace ℝ (Fin 0)) t u = 1 := fun u t => by
    unfold boundaryFaceIntegrand
    erw [wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, CollapseSanity.wedgeValue_nil]
    exact mul_one _
  erw [show (∫ u in relativeDomain _, Filter.limUnder _ fun t => boundaryFaceIntegrand source
      endData [] vertex (fun _ => .none) y (v : Fin 0 → EuclideanSpace ℝ (Fin 0)) t u) = 1 from by
    simp only [hI, tendsto_const_nhds.limUnder_eq, setIntegral_const]
    erw [volume_relativeDomain_zero 0 zero_le_one]
    exact one_smul _ _]
  rw [show sortingSign (actionOrder source endData vertex [] (collapsedRank source endData
      vertex [] (fun _ => .none) HalfEdge.position)) = 1 from rfl,
    show internalParity source endData [] vertex (fun _ => .none) y = 1 from rfl]
  simp [relativeSign, show boundaryCount endData [] = 0 from rfl]

/-- The collapsed value of the source is that on the field one. -/
theorem collapsedValue_source (F : List (endData.variables Unit).Point → StateRing)
    {J : List Unit} (hJ : J = [()]) {q : ℕ} (hq : q = 0)
    (σ : (y : (interval ∅).N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) (hσ : ∀ y v, σ y v = 1) :
    collapsedValue endData oN false J q σ F [] = F [oneAtEnds] := by
  subst hJ hq
  have he : σ = fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0) 1 :=
    funext fun y => ContinuousAlternatingMap.ext fun v => hσ y v
  subst he
  rw [collapsedValue, dif_pos (List.cons_ne_nil _ _)]
  erw [dif_pos (show sideForms 0 (interval ∅).N (interval ∅).aPartᶜ 0 from oneAtEnds.2).2]
  rfl

set_option maxHeartbeats 1000000 in
-- the sums over the subgraphs are evaluated
/-- The source collapses to the derivative by the field one. -/
theorem collapseTerm_source (F : List (endData.variables Unit).Point → StateRing) :
    collapseTerm source endData oN 0 F [] = constantCoefficient (-Complex.I) 1 * F [oneAtEnds] := by
  classical
  rw [collapseTerm, Fintype.sum_bool]
  have hA : ∀ (inA : Bool) (g : Finset (Fin ([] : List (endData.variables Unit).Point).length) →
      StateRing), (∑ A ∈ (Finset.univ : Finset (Fin
        ([] : List (endData.variables Unit).Point).length)).powerset.filter (fun A =>
          ∀ a ∈ A, ∃ J, CompositeIndex.block?
            (([] : List (endData.variables Unit).Point).get a).1 = some (inA, J)), g A) = g ∅ := by
    intro inA g
    refine (Finset.sum_eq_single ∅ (fun A _ hA => absurd
      (Finset.eq_empty_of_forall_notMem fun a _ => a.elim0) hA) fun h => absurd ?_ h)
    simp
  rw [hA true, hA false]
  dsimp only
  refine (congrArg₂ (· + ·)
    (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun J hJ => absurd
      (((isCollapsedGraph_source_iff true J).1 (Finset.mem_filter.1 hJ).2).1) Bool.noConfusion)
    ((Fintype.sum_unique _).trans (Finset.sum_eq_single_of_mem (fun _ => .none) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (isCollapsedGraph_source_iff false _).2 ⟨rfl, rfl⟩⟩) fun J hJ hne =>
      absurd ((isCollapsedGraph_source_iff false J).1 (Finset.mem_filter.1 hJ).2).2 hne))).trans ?_
  rw [zero_add]
  refine congrArg₂ (· * ·) (congrArg₂ constantCoefficient ?_ ?_)
    (collapsedValue_source oN F ?_ ?_ _ fun y v => boundaryFaceForm_source oN y v)
  rotate_left 2
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  rotate_left
  · with_unfolding_all rfl
  refine Eq.trans (b := (((0 + 1).factorial : ℂ))⁻¹ * ((-1 : ℤ) : ℂ) * Complex.I *
    Complex.I ^ (0 + 1) * 1 * ((-1) ^ (0 + 1) * Complex.I) ^ (0 : ℕ) *
    (blockConstant 0 false 1)⁻¹) ?_ ?_
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· * _ * _)
      (congrArg (fun z : ℤ => _ * (z : ℂ)) ?_)) ?_) (congrArg (_ ^ ·) ?_)) (congrArg
        (fun m => (blockConstant 0 false m)⁻¹) ?_)
    · with_unfolding_all rfl
    · exact Finset.prod_eq_one fun b _ => Fin.elim0 (show Fin 0 from b)
    · with_unfolding_all rfl
    · with_unfolding_all rfl
  · simp [blockConstant]

/-- The first order of the perturbation. -/
theorem coeff_one_source (F : List (endData.variables Unit).Point → StateRing) :
    PowerSeries.coeff 1 (perturbativeBoundaryOperator source endData oN F []) =
      hbarMonomial (-Complex.I) 1 * PowerSeries.coeff 0 (F [oneAtEnds]) := by
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.sum_range_one,
    collapseTerm_source, constantCoefficient, PowerSeries.coeff_C_mul]

/-- **A source gives `Ω` the first order `-iħ δ/δ𝔹` in the direction one.** -/
theorem omega_source (F) :
    PowerSeries.coeff 1 ((space 1).omega source F []) =
      hbarMonomial (-Complex.I) 1 * PowerSeries.coeff 0 (F [oneAtEnds]) := by
  refine Eq.trans ((map_add _ (boundaryDeRhamOperator endData F []) _).trans ?_)
    (coeff_one_source (interval ∅).boundaryOrientation F)
  refine (congrArg (· + _) ?_).trans (zero_add _)
  simp [boundaryDeRhamOperator, boundaryDeRhamAux]

end Source

section Vertex

open IntervalModel IntervalWitness IntervalVertex

/-- **The vertex `A⁰ A¹ B₀` takes the boundary field `𝔹₀` to `ħ² [𝔹₀₁]`**, in the first order of
`Ω`. -/
theorem omega_cubic (f : (interval ∅).N → ℝ)
    {F : List (fields (interval ∅) (Fin 2)).Point → StateRing}
    (hF : ∀ l, PowerSeries.coeff 1 (F l) = 0) :
    PowerSeries.coeff 1 ((space 1).omega cubic F [field₀ Empty.elim f]) =
      hbarMonomial 1 2 * PowerSeries.coeff 0 (F [field₀₁ Empty.elim f]) := by
  refine (coeff_one_boundaryOperator Empty.elim _ _ f (interval ∅).boundaryOrientation hF).trans ?_
  rw [faceValue_boundaryOrientation]

/-- The residual and the composite boundary fields of the interval. -/
abbrev allFields : GradedSpace :=
  compositeSpace 0 (interval ∅).N (Fin 2) (space 1).Res (interval ∅).aPart (space 1).deg

/-- **The vertex does the same in `ħ² Δ + Ω`.** -/
theorem master_cubic (f : (interval ∅).N → ℝ) {F : List allFields.Point → StateRing}
    (hF : ∀ l, PowerSeries.coeff 1 (F l) = 0) :
    PowerSeries.coeff 1 ((space 1).master cubic F [field₀ (space 1).deg f]) =
      hbarMonomial 1 2 * PowerSeries.coeff 0 (F [field₀₁ (space 1).deg f]) := by
  refine (coeff_one_masterOperator (space 1).deg _ _ f (interval ∅).boundaryOrientation hF).trans ?_
  rw [faceValue_boundaryOrientation]

end Vertex

/-! ### Laws -/

/-- **`ħ² Δ + Ω` is `ħ² 1 ⊗ Δ + Ω ⊗ 1`**: the boundary operator does not see the residual
fields. -/
theorem master_eq {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PolarisedManifold n}
    (hn : n ≠ 0) (V : Interaction n P.M ι) (W : ResidualSpace P)
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) :
    W.master V F = (fun l => constantCoefficient 1 2 * residualLaplacian W.gaugeData F l) +
      extendToResidual W.gaugeData W.propagator (W.omega V) F :=
  congrArg (_ + ·) (funext (QuantisationTheory.BVBFV.boundaryOperator_eq_extend W.gaugeData
    P.isClopen_aPart V P.boundaryOrientation hn hF))

section Laws

open QuantisationTheory.BVBFV

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n}
  (V : Interaction n P.M ι) [IsEmpty V.Monomial] (W : ResidualSpace P)

/-- **For abelian BF theory `Ω` is of first order:** it obeys the Leibniz rule of an odd
derivation and kills the constant. -/
theorem omega_mul
    (f g : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) :
    W.omega V (mul f g) = mul (W.omega V f) g + mul (twist (-1) f) (W.omega V g) ∧
      W.omega V one = 0 :=
  ⟨OmegaFirstOrder.omega_mul V W f g, OmegaFirstOrder.omega_one V W⟩

/-- **For abelian BF theory `Ω² = 0`.** -/
theorem omega_omega {F : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) : W.omega V (W.omega V F) = 0 :=
  OmegaFirstOrder.omega_omega V W hF

/-- **For abelian BF theory `(ħ² Δ + Ω)² = 0`.** -/
theorem master_master
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) : W.master V (W.master V F) = 0 :=
  MasterSquare.master_master V W hF

/-- **The sum over the Feynman graphs of abelian BF theory solves `(ħ² Δ + Ω) ψ = 0`** on residual
fields without differential. -/
theorem master_state [DecidableEq ι] (hd : ∀ r r', W.differential r r' = 0) :
    W.master V (W.state V) = 0 :=
  MasterEquationFree.master_state_eq_zero V W hd

end Laws

end FieldTheoryResults.BVBFV.QuantumTheorySanity

end
