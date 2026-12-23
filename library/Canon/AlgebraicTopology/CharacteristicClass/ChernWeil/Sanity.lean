import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana.Chain
import Canon.Lemmas.Manifold.VectorBundle.RealChernWeil
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Bundle
open scoped Manifold ContDiff IsMulCommutative

noncomputable section

namespace ChernWeilSanity

/-- The determinant is an invariant polynomial. -/
theorem isInvariantPolynomial_det {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] :
    Matrix.IsInvariantPolynomial (Matrix.mvPolynomialX ι ι K).det := by
  have key (Z : Matrix ι ι K) :
      MvPolynomial.eval (fun ij => Z ij.1 ij.2) (Matrix.mvPolynomialX ι ι K).det = Z.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.mvPolynomialX]
  intro X Y
  rw [key, key, Matrix.det_mul, Matrix.det_mul, mul_comm]

/-- The trace `Σ_i X_ii` is an invariant polynomial. -/
theorem isInvariantPolynomial_trace {ι K : Type*} [Fintype ι] [CommRing K] :
    Matrix.IsInvariantPolynomial (∑ i : ι, MvPolynomial.X (i, i) : MvPolynomial (ι × ι) K) := by
  intro X Y
  simp only [map_sum, MvPolynomial.eval_X]
  exact Matrix.trace_mul_comm X Y

/-- The single entry `X_01` is not an invariant polynomial on `M_2(ℤ)` (non-instance). -/
theorem not_isInvariantPolynomial_entry :
    ¬ Matrix.IsInvariantPolynomial
      (MvPolynomial.X ((0, 1) : Fin 2 × Fin 2) : MvPolynomial _ ℤ) := by
  intro h
  have := h !![1, 0; 0, 0] !![0, 1; 0, 0]
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- For `n = 0` every polynomial is invariant (degenerate case: `XY = YX` for `0 × 0` matrices). -/
theorem isInvariantPolynomial_of_isEmpty {ι K : Type*} [Fintype ι] [IsEmpty ι] [CommRing K]
    (P : MvPolynomial (ι × ι) K) : Matrix.IsInvariantPolynomial P := by
  intro X Y
  rw [Subsingleton.elim (X * Y) (Y * X)]

/-- The power series `X_01` on `M_2(ℤ)` is not invariant: its degree-one part is `X_01`. -/
theorem not_isInvariantPowerSeries_entry :
    ¬ Matrix.IsInvariantPowerSeries
      (MvPowerSeries.X ((0, 1) : Fin 2 × Fin 2) : MvPowerSeries _ ℤ) := by
  intro h
  have hc : MvPolynomial.homogeneousComponent 1 (MvPowerSeries.truncTotal 2
      (MvPowerSeries.X ((0, 1) : Fin 2 × Fin 2) : MvPowerSeries _ ℤ)) = MvPolynomial.X (0, 1) := by
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPowerSeries.coeff_truncTotal_eq_ite,
      MvPowerSeries.coeff_X, MvPolynomial.coeff_X]
    by_cases hd : Finsupp.single ((0, 1) : Fin 2 × Fin 2) 1 = d
    · subst hd
      simp
    · simp [hd, Ne.symm hd]
  exact not_isInvariantPolynomial_entry (hc ▸ h 1)

/-- The trace `Σ_i X_ii`, as a power series, is an invariant power series (positive instance):
its degree-one part is the trace and every other homogeneous part is `0`. -/
theorem isInvariantPowerSeries_trace {ι K : Type*} [Fintype ι] [CommRing K] :
    Matrix.IsInvariantPowerSeries
      ((∑ i : ι, MvPolynomial.X (i, i) : MvPolynomial (ι × ι) K) : MvPowerSeries (ι × ι) K) := by
  classical
  intro r
  have key : MvPolynomial.homogeneousComponent r (MvPowerSeries.truncTotal (r + 1)
      ((∑ i : ι, MvPolynomial.X (i, i) : MvPolynomial (ι × ι) K) : MvPowerSeries (ι × ι) K)) =
        MvPolynomial.homogeneousComponent r (∑ i : ι, MvPolynomial.X (i, i)) := by
    ext d
    simp only [MvPolynomial.coeff_homogeneousComponent, MvPowerSeries.coeff_truncTotal_eq_ite,
      MvPolynomial.coeff_coe]
    split_ifs <;> first | rfl | omega
  have hmem : (∑ i : ι, MvPolynomial.X (i, i) : MvPolynomial (ι × ι) K) ∈
      MvPolynomial.homogeneousSubmodule (ι × ι) K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_X K (i, i))
  rw [key, MvPolynomial.homogeneousComponent_of_mem hmem]
  split_ifs
  · exact isInvariantPolynomial_trace
  · intro X Y
    rfl

/-- `Pf [[0, a], [-a, 0]] = a` (Milnor–Stasheff's example). -/
theorem pfaffian_two {R : Type*} [CommRing R] (a : R) :
    Matrix.pfaffianTwoMul 1 (!![0, a; -a, 0] : Matrix (Fin 2) (Fin 2) R) = a := by
  simp [Matrix.pfaffianTwoMul]

/-- `Pf(A) = a₁₂a₃₄ - a₁₃a₂₄ + a₁₄a₂₃` for a `4 × 4` matrix. -/
theorem pfaffian_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    Matrix.pfaffianTwoMul 2 A = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  simp [Matrix.pfaffianTwoMul, Fin.sum_univ_succ]
  ring

/-- `Pf(A)² = det A` for `A = [[0, a], [-a, 0]]` (characterisation, easiest instance). -/
theorem pfaffian_two_sq {R : Type*} [CommRing R] (a : R) :
    Matrix.pfaffianTwoMul 1 (!![0, a; -a, 0] : Matrix (Fin 2) (Fin 2) R) ^ 2 =
      (!![0, a; -a, 0] : Matrix (Fin 2) (Fin 2) R).det := by
  rw [pfaffian_two, Matrix.det_fin_two_of]
  ring

/-- The local first-row-expansion Pfaffian is the library's `Matrix.pfaffian` (qt-def-pfaffian)
on even sizes (agreement). -/
theorem pfaffianTwoMul_eq_pfaffian {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R), Matrix.pfaffianTwoMul n A = A.pfaffian
  | 0, _ => rfl
  | n + 1, A => by
    rw [Matrix.pfaffianTwoMul]
    change _ = Matrix.pfaffian (n := 2 * n + 2) A
    rw [Matrix.pfaffian]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pfaffianTwoMul_eq_pfaffian n]
    rfl

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  [IsManifold I 1 M] [FiniteDimensional ℝ E] (cov : CovariantDerivative I F V)
  {ι K : Type*} [Field K] [Algebra ℝ K] [∀ x, Module K (V x)] [∀ x, IsScalarTower ℝ K (V x)]

/-- The curvature `2`-form `Ω_ij` evaluated on `(e_p, e_q)`, `p < q`, is the curvature matrix
entry on the coordinate fields `∂_p, ∂_q` (agreement of `curvatureForm` with the coordinates of `∇(∇ s_i)`). -/
theorem formComponent_curvatureForm [Fintype ι] (b : ∀ x, Module.Basis ι ℝ (V x)) (x : M)
    (i j : ι) (p q : Fin (Module.finrank ℝ E)) (hpq : p < q) :
    ExteriorAlgebra.formComponent 2 (cov.curvatureForm b x i j)
        ![Module.finBasis ℝ E p, Module.finBasis ℝ E q] =
      (b x).repr (cov.extDerivOneForm (cov (FiberBundle.extend F (b x i)))
        (FiberBundle.extend E (x := x) (Module.finBasis ℝ E p : TangentSpace I x))
        (FiberBundle.extend E (x := x) (Module.finBasis ℝ E q : TangentSpace I x)) x) j := by
  rw [CovariantDerivative.curvatureForm, Matrix.of_apply, map_sum]
  change (AlternatingMap.toMultilinearMap (∑ _ ∈ _, _)) _ = _
  rw [← AlternatingMap.toMultilinearMapLM_apply (S := ℝ), map_sum, sum_apply,
    Finset.sum_eq_single_of_mem (p, q) (by simpa using hpq)]
  all_goals simp only [AlternatingMap.toMultilinearMapLM_apply, AlternatingMap.coe_multilinearMap]
  · rw [map_smul, AlternatingMap.smul_apply, ExteriorAlgebra.formComponent_two_ι_mul_ι]
    simp [hpq.ne, hpq.ne']
  · rintro ⟨a, c⟩ hac hne
    rw [map_smul, AlternatingMap.smul_apply, ExteriorAlgebra.formComponent_two_ι_mul_ι]
    simp only [Finset.mem_filter] at hac
    simp only [smul_eq_mul, mul_eq_zero]
    right
    simp only [Algebra.linearMap_self, LinearMap.id_comp, Matrix.cons_val_zero,
      Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_ite, mul_one,
      mul_zero]
    split_ifs <;> subst_vars <;> simp_all [lt_asymm hpq]

end Form

/-- `ℂ` is a real plane. -/
local instance factFinrankComplex : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

/-- On `ℂ` with its standard orientation `J` is multiplication by `i`: `J 1 = i`,
counter-clockwise. -/
theorem rightAngleRotation_complex_one :
    Bundle.rightAngleRotation (V := fun _ : Unit => ℂ) (fun _ => Complex.orientation) () 1 =
      Complex.I := by
  simp [Bundle.rightAngleRotation]

/-- On `ℂ` with its standard orientation the complex structure is the usual multiplication. -/
theorem complexStructure_smul_eq_mul (z v : ℂ) :
    @HSMul.hSMul ℂ ℂ ℂ (@instHSMul ℂ ℂ (Bundle.complexStructure (V := fun _ : Unit => ℂ)
      (fun _ => Complex.orientation) ()).toSMul) z v = z * v := by
  change z.re • v + z.im • Complex.orientation.rightAngleRotation v = z * v
  rw [Complex.rightAngleRotation, Complex.real_smul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im z]
  ring

/-- A sound instance: the trivial connection `d` on the trivial complex line over the plane is a
connection on a complex bundle (complex Leibniz rule), hence `ℂ`-linear through the bridge
`ComplexCovariantDerivative.isLinearOver`: the predicate is not empty.
Catalogue: ht-def-connection-koszul-connection-on-a-complex-vector-bundle. -/
theorem exists_complexCov_isLinearOver :
    ∃ cov : ComplexCovariantDerivative 𝓘(ℝ, ℝ × ℝ) ℂ (Bundle.Trivial (ℝ × ℝ) ℂ),
      (∀ (σ : Π x : ℝ × ℝ, Bundle.Trivial (ℝ × ℝ) ℂ x) (x v : ℝ × ℝ),
        cov.toCovariantDerivative σ x v = fderiv ℝ (σ : ℝ × ℝ → ℂ) x v) ∧
      cov.toCovariantDerivative.IsLinearOver ℂ := by
  have hd : ∀ {σ : Π x : ℝ × ℝ, Bundle.Trivial (ℝ × ℝ) ℂ x} {x : ℝ × ℝ},
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ))
        (fun y => TotalSpace.mk' ℂ y (σ y)) x → DifferentiableAt ℝ (σ : ℝ × ℝ → ℂ) x :=
    fun h => mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_section _ _).1 h)
  have hm : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : ℝ × ℝ → G) (x : ℝ × ℝ),
      mvfderiv 𝓘(ℝ, ℝ × ℝ) g x = fderiv ℝ g x := by
    intro G _ _ g x
    ext v
    show NormedSpace.fromTangentSpace (g x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, G) g x v) = _
    rw [mfderiv_eq_fderiv]
    rfl
  let cov : ComplexCovariantDerivative 𝓘(ℝ, ℝ × ℝ) ℂ (Bundle.Trivial (ℝ × ℝ) ℂ) :=
    { toFun := fun σ x => (fderiv ℝ (σ : ℝ × ℝ → ℂ) x : ℝ × ℝ →L[ℝ] ℂ)
      isCovariantDerivativeOnUniv :=
        { add := fun hσ hσ' _ => fderiv_add (hd hσ) (hd hσ')
          leibniz := fun hσ hg _ => by
            rw [hm]
            exact fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hg) (hd hσ) }
      leibniz_complex := fun hσ hf => by
        rw [hm]
        exact fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hf) (hd hσ) }
  exact ⟨cov, fun _ _ _ => rfl, cov.isLinearOver⟩

end ChernWeilSanity

namespace ChernWeilSanity

/-- A section of the trivial bundle `ℂ` over the plane, read as a map. -/
def toC (σ : Π x : EuclideanSpace ℝ (Fin 2), Trivial (EuclideanSpace ℝ (Fin 2)) ℂ x) :
    EuclideanSpace ℝ (Fin 2) → ℂ := σ

/-- A differentiable section of the trivial bundle is a differentiable map. -/
theorem differentiableAt_toC
    {σ : Π x : EuclideanSpace ℝ (Fin 2), Trivial (EuclideanSpace ℝ (Fin 2)) ℂ x}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℂ))
      (fun y => TotalSpace.mk' ℂ y (σ y)) x) : DifferentiableAt ℝ (toC σ) x := by
  rw [mdifferentiableAt_section] at h
  simp at h
  exact mdifferentiableAt_iff_differentiableAt.1 h

/-- The trivial connection `∇ σ = dσ` on the trivial bundle `ℂ` over the plane. -/
def trivialCov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℂ
    (Trivial (EuclideanSpace ℝ (Fin 2)) ℂ) where
  toFun σ x := (fderiv ℝ (toC σ) x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ ↦ by
        change fderiv ℝ (toC σ + toC σ') x = fderiv ℝ (toC σ) x + fderiv ℝ (toC σ') x
        exact fderiv_add (differentiableAt_toC hσ) (differentiableAt_toC hσ')
      leibniz := fun {σ g x} hσ hg _ ↦ by
        have key : (fderiv ℝ (fun y ↦ g y • toC σ y) x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) =
            g x • fderiv ℝ (toC σ) x + (fderiv ℝ g x).smulRight (toC σ x) :=
          fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hg) (differentiableAt_toC hσ)
        have hm : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) g x = fderiv ℝ g x :=
          mfderiv_eq_fderiv
        refine key.trans ?_
        rw [← hm]
        rfl }

/-- The real one-form `A(v) z = v₀ z̄ + v₁ i z` with values in the real endomorphisms of `ℂ`. -/
def connForm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z =>
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          ((starRingEnd ℂ) z) +
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (Complex.I * z)
      map_add' := fun z w => by
        ext v
        simp only [map_add, mul_add, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smulRight_apply, smul_add]
        abel
      map_smul' := fun c z => by
        ext v
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
          RingHom.id_apply, ContinuousLinearMap.smul_apply, smul_add, Complex.real_smul,
          map_mul, Complex.conj_ofReal]
        ring }

/-- `A(v) z = v₀ z̄ + v₁ i z`. -/
theorem connForm_apply (z : ℂ) (v : EuclideanSpace ℝ (Fin 2)) :
    connForm z v = (v 0 : ℂ) * (starRingEnd ℂ) z + (v 1 : ℂ) * (Complex.I * z) := by
  simp [connForm, Complex.real_smul]

/-- The real connection `∇₀ = d + A`, `A(v) z = v₀ z̄ + v₁ i z`, on the trivial bundle `ℂ` over
the plane: a real covariant derivative whose curvature is not `ℂ`-linear. -/
def cov₀ : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℂ
    (Trivial (EuclideanSpace ℝ (Fin 2)) ℂ) :=
  trivialCov.addOneForm fun _ => connForm

/-- On a constant section `∇₀` is `A`. -/
theorem cov₀_const (z : ℂ) (x v : EuclideanSpace ℝ (Fin 2)) :
    cov₀ (fun _ => z) x v = connForm z v := by
  change (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) => z) x) v + connForm z v = connForm z v
  rw [fderiv_const_apply]
  exact zero_add _

/-- The Lie bracket of two constant vector fields on the plane vanishes. -/
theorem mlieBracket_const_plane (v w x : EuclideanSpace ℝ (Fin 2)) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun _ ↦ v) (fun _ ↦ w) x = 0 := by
  have h := congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ)
    (V := fun _ : EuclideanSpace ℝ (Fin 2) ↦ v) (W := fun _ : EuclideanSpace ℝ (Fin 2) ↦ w)
    (s := Set.univ)) x
  exact h.trans (by simp [VectorField.lieBracketWithin]; rfl)

/-- The curvature of `∇₀` on constant fields and a constant section: `[A(v), A(w)] z`. -/
theorem curvature_cov₀_const (v w : EuclideanSpace ℝ (Fin 2)) (z : ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    cov₀.extDerivOneForm (cov₀ fun _ => z) (fun _ => v) (fun _ => w) x =
      -2 * Complex.I * ((v 0 : ℂ) * (w 1 : ℂ) - (v 1 : ℂ) * (w 0 : ℂ)) * (starRingEnd ℂ) z := by
  simp only [CovariantDerivative.extDerivOneForm, cov₀_const, mlieBracket_const_plane, map_zero,
    sub_zero]
  simp [connForm_apply]
  ring

/-- On the trivial bundle the extension of a vector is the constant section. -/
theorem extend_trivial_eq (x : EuclideanSpace ℝ (Fin 2)) (z : ℂ) :
    (FiberBundle.extend ℂ (x := x) (z : Trivial (EuclideanSpace ℝ (Fin 2)) ℂ x) :
      Π y : EuclideanSpace ℝ (Fin 2), Trivial (EuclideanSpace ℝ (Fin 2)) ℂ y) = fun _ => z := by
  funext y
  simp [FiberBundle.extend]

/-- On the tangent bundle of the plane the extension of a vector is the constant field. -/
theorem extend_tangent_eq (x v : EuclideanSpace ℝ (Fin 2)) :
    (FiberBundle.extend (EuclideanSpace ℝ (Fin 2)) (x := x)
        (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
      Π y : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) =
      fun _ => v := by
  funext y
  have h2 : (trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x ⟨x, v⟩).2 = v := by
    rw [trivializationAt_model_space_apply]
  have h := (trivializationAt (EuclideanSpace ℝ (Fin 2))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x).apply_mk_symm (b := y)
    (y := (v : EuclideanSpace ℝ (Fin 2))) (by simp [chartAt_self_eq])
  rw [trivializationAt_model_space_apply] at h
  unfold FiberBundle.extend
  rw [h2]
  exact congrArg Prod.snd h

/-- In a one-element frame of `ℂ` the coordinate of `w` is `w / B ()`. -/
theorem repr_unit_basis (B : Module.Basis Unit ℂ ℂ) (w : ℂ) : B.repr w () = w / B () := by
  have h := B.sum_repr w
  rw [Fintype.sum_unique] at h
  rw [eq_div_iff (B.ne_zero ())]
  simpa [smul_eq_mul] using h

/-- The curvature form of `∇₀` in a constant one-element frame `B`: on the coordinate pair
`(e_p, e_q)` the coefficient is `-2i (e_p⁰ e_q¹ - e_p¹ e_q⁰) B̄ / B`. -/
theorem curvatureForm_cov₀ (B : Module.Basis Unit ℂ ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    cov₀.curvatureForm (fun _ => B) x () () =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
          Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) => p.1 < p.2),
        (-2 * Complex.I * (((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)) p.1) 0 : ℂ) *
          ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)) p.2) 1 : ℂ) -
          ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)) p.1) 1 : ℂ) *
          ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)) p.2) 0 : ℂ)) *
          (starRingEnd ℂ) (B ()) / B ()) •
        (ExteriorAlgebra.ι ℂ ((Algebra.linearMap ℝ ℂ).comp
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).coord p.1)) *
          ExteriorAlgebra.ι ℂ ((Algebra.linearMap ℝ ℂ).comp
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).coord p.2))) := by
  simp only [CovariantDerivative.curvatureForm, Matrix.of_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [repr_unit_basis, extend_tangent_eq, extend_tangent_eq,
    extend_trivial_eq, curvature_cov₀_const]

/-- The frame `1` of the complex line `ℂ`. -/
def frameOne : Module.Basis Unit ℂ ℂ := Module.Basis.singleton Unit ℂ

/-- The frame `i` of the complex line `ℂ`. -/
def frameI : Module.Basis Unit ℂ ℂ :=
  (Module.Basis.singleton Unit ℂ).unitsSMul fun _ => Units.mk0 Complex.I Complex.I_ne_zero

/-- The frame `1` is `1`. -/
theorem frameOne_apply : frameOne () = 1 := by
  simp [frameOne]

/-- The frame `i` is `i`. -/
theorem frameI_apply : frameI () = Complex.I := by
  simp [frameI, Module.Basis.unitsSMul_apply]

/-- Changing the frame from `1` to `i` negates the curvature form of `∇₀`. -/
theorem curvatureForm_cov₀_frameI (x : EuclideanSpace ℝ (Fin 2)) :
    cov₀.curvatureForm (fun _ => frameI) x () () =
      -cov₀.curvatureForm (fun _ => frameOne) x () () := by
  rw [curvatureForm_cov₀, curvatureForm_cov₀, frameOne_apply, frameI_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← neg_smul, map_one, Complex.conj_I, div_one, mul_one, mul_neg, neg_div, mul_div_assoc,
    div_self Complex.I_ne_zero, mul_one]

/-- Two linearly independent vectors of the plane have a nonzero determinant. -/
theorem det_ne_zero_of_linearIndependent {u w : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![u, w]) : u 0 * w 1 - u 1 * w 0 ≠ 0 := by
  intro hD
  have h1 := h.eq_zero_of_pair (s := w 1) (t := -(u 1)) (by
    ext i
    fin_cases i
    · simp
      linear_combination hD
    · simp
      ring)
  have h0 := h.eq_zero_of_pair (s := w 0) (t := -(u 0)) (by
    ext i
    fin_cases i
    · simp
      ring
    · simp
      linear_combination -hD)
  apply h.ne_zero 0
  ext i
  fin_cases i
  · simpa using h0.2
  · simpa using h1.2

/-- The curvature form of `∇₀` in the frame `1` is not zero: paired with the two basis vectors
of the plane it gives `-2i` times a nonzero determinant. -/
theorem curvatureForm_cov₀_frameOne_ne_zero (x : EuclideanSpace ℝ (Fin 2)) :
    cov₀.curvatureForm (fun _ => frameOne) x () () ≠ 0 := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let p0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨0, by omega⟩
  let q0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨1, by omega⟩
  let e := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))
  have hpq : p0 ≠ q0 := by simp [p0, q0, Fin.ext_iff]
  have hfilt : (Finset.univ.filter fun p : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) => p.1 < p.2) = {(p0, q0)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq, Fin.lt_def, Fin.ext_iff, p0, q0]
    have := a.isLt
    have := b.isLt
    omega
  have hli : LinearIndependent ℝ ![e p0, e q0] := by
    have hinj : Function.Injective ![p0, q0] := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab (by simpa using hpq)
      · exact absurd hab (by simpa using hpq.symm)
      · rfl
    have := e.linearIndependent.comp _ hinj
    convert this using 1
    funext i
    fin_cases i <;> rfl
  have hD := det_ne_zero_of_linearIndependent hli
  let g : (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun φ => ![φ (e p0), φ (e q0)]
      map_add' := fun φ ψ => by
        funext i
        fin_cases i <;> rfl
      map_smul' := fun c φ => by
        funext i
        fin_cases i <;> rfl }
  let f : (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ :=
    (Matrix.detRowAlternating (n := Fin 2) (R := ℂ)).compLinearMap g
  let L := ExteriorAlgebra.liftAlternating (R := ℂ) (M := EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)
    (N := ℂ) (Pi.single (M := fun i : ℕ => (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) [⋀^Fin i]→ₗ[ℂ] ℂ)
      2 f)
  have hL (a b : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) :
      L (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) =
        a (e p0) * b (e q0) - a (e q0) * b (e p0) := by
    have hm : ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b =
        ExteriorAlgebra.ιMulti ℂ 2 ![a, b] := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [hm]
    simp only [L, ExteriorAlgebra.liftAlternating_apply_ιMulti, Pi.single_eq_same, f,
      AlternatingMap.compLinearMap_apply]
    change Matrix.det (Matrix.of fun i => g (![a, b] i)) = _
    rw [Matrix.det_fin_two]
    simp [g]
  intro h0
  have h1 := congrArg L h0
  rw [curvatureForm_cov₀, hfilt, Finset.sum_singleton, map_smul, hL, LinearMap.map_zero] at h1
  simp only [frameOne_apply, map_one, mul_one, div_one] at h1
  simp [e, hpq, hpq.symm, Module.Basis.coord_apply] at h1
  refine hD (Complex.ofReal_injective ?_)
  push_cast
  exact h1

/-- The single entry `X₁₁` of a `1 × 1` matrix is an invariant polynomial (it is the trace). -/
theorem isInvariantPolynomial_X_unit :
    Matrix.IsInvariantPolynomial (MvPolynomial.X ((), ()) : MvPolynomial (Unit × Unit) ℂ) := by
  intro X Y
  simp [Matrix.mul_apply, mul_comm]

/-- The real connection `∇₀ = d + A`, `A(v) z = v₀ z̄ + v₁ i z`, is not `ℂ`-linear on
differentiable sections: `∇₀(i · 1) ≠ i · ∇₀ 1` on the first coordinate vector. -/
theorem not_complexLinear_cov₀ :
    ¬ ∀ (c : ℂ) (σ : Π x : EuclideanSpace ℝ (Fin 2), Trivial (EuclideanSpace ℝ (Fin 2)) ℂ x)
      (x : EuclideanSpace ℝ (Fin 2)),
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℂ)) (fun y => TotalSpace.mk' ℂ y (σ y)) x →
      ∀ v, cov₀ (fun y => c • σ y) x v = c • cov₀ σ x v := by
  intro h
  have hσ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℂ))
      (fun y => TotalSpace.mk' ℂ y (1 : ℂ)) (0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [mdifferentiableAt_section]
    simp
    exact mdifferentiableAt_const
  have := h Complex.I (fun _ => (1 : ℂ)) (0 : EuclideanSpace ℝ (Fin 2)) hσ
    (EuclideanSpace.single 0 1)
  simp only [smul_eq_mul, mul_one] at this
  rw [cov₀_const, cov₀_const] at this
  simp [connForm_apply, Complex.ext_iff] at this
  norm_num at this

end ChernWeilSanity

namespace ChernWeilSanity

/-- The coordinate of `c • b k` at the index `k` in the basis `b` is `c`. -/
theorem repr_eq_of_eq_smul {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    (bm : Module.Basis ι ℝ W) (w : W) (k : ι) (c : ℝ) (h : w = c • bm k) :
    bm.repr w k = c := by
  classical
  subst h
  simp

/-- The curvature form `Ω₀₁` of a connection on the trivial bundle `ℂ` over the plane in a real
frame `b`: the curvature `R` on constant fields and sections sends the first frame vector to
`c_{pq}` times the second on the coordinate pair `(e_p, e_q)`. -/
theorem curvatureForm_zero_one_trivial
    (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℂ
      (Trivial (EuclideanSpace ℝ (Fin 2)) ℂ))
    (b : ∀ x : EuclideanSpace ℝ (Fin 2),
      Module.Basis (Fin (2 * 1)) ℝ (Trivial (EuclideanSpace ℝ (Fin 2)) ℂ x))
    (x : EuclideanSpace ℝ (Fin 2))
    (R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ → ℂ)
    (hR : ∀ v w z, cov.extDerivOneForm (cov fun _ => z) (fun _ => v) (fun _ => w) x = R v w z)
    (c : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)
    (hc : ∀ p : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
      R (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)) p.1)
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)) p.2) (b x 0) = c p • b x 1) :
    cov.curvatureForm (K := ℝ) b x 0 1 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
          Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) => p.1 < p.2),
        c p • (ExteriorAlgebra.ι ℝ ((Algebra.linearMap ℝ ℝ).comp
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).coord p.1)) *
          ExteriorAlgebra.ι ℝ ((Algebra.linearMap ℝ ℝ).comp
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).coord p.2))) := by
  simp only [CovariantDerivative.curvatureForm, Matrix.of_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [extend_tangent_eq, extend_tangent_eq,
    extend_trivial_eq, hR]
  refine repr_eq_of_eq_smul _ _ _ _ ?_
  exact hc p

/-- The first coordinate index of the plane. -/
def idx0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩

/-- The second coordinate index of the plane. -/
def idx1 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨1, by rw [finrank_euclideanSpace_fin]; omega⟩

/-- The two chosen basis vectors of the plane have a nonzero determinant. -/
theorem det_idx_ne_zero :
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)) idx0) 0 *
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)) idx1) 1 -
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)) idx0) 1 *
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)) idx1) 0 ≠ 0 := by
  set e := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))
  have hpq : idx0 ≠ idx1 := by simp [idx0, idx1, Fin.ext_iff]
  have hli : LinearIndependent ℝ ![e idx0, e idx1] := by
    have hinj : Function.Injective ![idx0, idx1] := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab (by simpa using hpq)
      · exact absurd hab (by simpa using hpq.symm)
      · rfl
    have := e.linearIndependent.comp _ hinj
    convert this using 1
    funext i
    fin_cases i <;> rfl
  exact det_ne_zero_of_linearIndependent hli

/-- A combination `Σ_{p<q} c_{pq} e^p ∧ e^q` of the coordinate `2`-forms of the plane determines
its coefficient at the pair of indices `(0, 1)`. -/
theorem coeff_eq_of_sum_eq
    (c c' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)
    (h : ∑ p ∈ Finset.univ.filter (fun p : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
          Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) => p.1 < p.2),
        c p • (ExteriorAlgebra.ι ℝ ((Algebra.linearMap ℝ ℝ).comp
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).coord p.1)) *
          ExteriorAlgebra.ι ℝ ((Algebra.linearMap ℝ ℝ).comp
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).coord p.2))) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
          Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) => p.1 < p.2),
        c' p • (ExteriorAlgebra.ι ℝ ((Algebra.linearMap ℝ ℝ).comp
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).coord p.1)) *
          ExteriorAlgebra.ι ℝ ((Algebra.linearMap ℝ ℝ).comp
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).coord p.2)))) :
    c (idx0, idx1) = c' (idx0, idx1) := by
  set e := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))
  have hpq : idx0 ≠ idx1 := by simp [idx0, idx1, Fin.ext_iff]
  have hfilt : (Finset.univ.filter fun p : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) => p.1 < p.2) = {(idx0, idx1)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq, Fin.lt_def, Fin.ext_iff, idx0, idx1]
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    have := a.isLt
    have := b.isLt
    omega
  let g : (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun φ => ![φ (e idx0), φ (e idx1)]
      map_add' := fun φ ψ => by
        funext i
        fin_cases i <;> rfl
      map_smul' := fun c φ => by
        funext i
        fin_cases i <;> rfl }
  let f : (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    (Matrix.detRowAlternating (n := Fin 2) (R := ℝ)).compLinearMap g
  let L := ExteriorAlgebra.liftAlternating (R := ℝ) (M := EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (N := ℝ) (Pi.single (M := fun i : ℕ => (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) [⋀^Fin i]→ₗ[ℝ] ℝ)
      2 f)
  have hL (a b : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :
      L (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b) =
        a (e idx0) * b (e idx1) - a (e idx1) * b (e idx0) := by
    have hm : ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b =
        ExteriorAlgebra.ιMulti ℝ 2 ![a, b] := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [hm]
    simp only [L, ExteriorAlgebra.liftAlternating_apply_ιMulti, Pi.single_eq_same, f,
      AlternatingMap.compLinearMap_apply]
    change Matrix.det (Matrix.of fun i => g (![a, b] i)) = _
    rw [Matrix.det_fin_two]
    simp [g]
  have h1 := congrArg L h
  rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, map_smul, map_smul, hL] at h1
  simpa [e, hpq, hpq.symm, Module.Basis.coord_apply] using h1

/-- The real one-form `A₁(y)(v) z = y₀ v₁ i z`: at each point `y` a skew endomorphism of `ℂ`
(multiplication by `i y₀ v₁`) that varies with `y`. -/
def connForm₁ (y : EuclideanSpace ℝ (Fin 2)) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z =>
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          ((y 0 : ℂ) * (Complex.I * z))
      map_add' := fun z w => by
        ext v
        simp only [mul_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
          smul_add]
      map_smul' := fun c z => by
        ext v
        simp only [ContinuousLinearMap.smulRight_apply, RingHom.id_apply,
          ContinuousLinearMap.smul_apply, Complex.real_smul]
        ring }

/-- `A₁(y)(v) z = v₁ y₀ i z`. -/
theorem connForm₁_apply (y : EuclideanSpace ℝ (Fin 2)) (z : ℂ) (v : EuclideanSpace ℝ (Fin 2)) :
    connForm₁ y z v = (v 1 : ℂ) * ((y 0 : ℂ) * (Complex.I * z)) := by
  simp [connForm₁, Complex.real_smul]

/-- The connection `∇₁ = d + A₁`, `A₁(y)(v) z = y₀ v₁ i z`, on the trivial bundle `ℂ` over the
plane: compatible with the metric of `ℂ`, and not flat. -/
def cov₁ : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℂ
    (Trivial (EuclideanSpace ℝ (Fin 2)) ℂ) :=
  trivialCov.addOneForm connForm₁

/-- `∇₁ σ = dσ + A₁ σ`. -/
theorem cov₁_apply (σ : Π x : EuclideanSpace ℝ (Fin 2), Trivial (EuclideanSpace ℝ (Fin 2)) ℂ x)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    cov₁ σ x v = fderiv ℝ (toC σ) x v + connForm₁ x (σ x) v :=
  rfl

/-- On a constant section `∇₁` is `A₁`. -/
theorem cov₁_const (z : ℂ) (x v : EuclideanSpace ℝ (Fin 2)) :
    cov₁ (fun _ => z) x v = connForm₁ x z v := by
  change (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) => z) x) v + connForm₁ x z v =
    connForm₁ x z v
  rw [fderiv_const_apply]
  exact zero_add _

/-- The curvature of `∇₁` on constant fields and a constant section: `(v₀w₁ - v₁w₀) i z`. -/
theorem curvature_cov₁_const (v w : EuclideanSpace ℝ (Fin 2)) (z : ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    cov₁.extDerivOneForm (cov₁ fun _ => z) (fun _ => v) (fun _ => w) x =
      ((v 0 : ℂ) * (w 1 : ℂ) - (v 1 : ℂ) * (w 0 : ℂ)) * (Complex.I * z) := by
  have hsec (u : EuclideanSpace ℝ (Fin 2)) :
      toC (fun y => connForm₁ y z u) =
        ⇑((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          ((u 1 : ℂ) * (Complex.I * z))) := by
    funext y
    change connForm₁ y z u = _
    rw [connForm₁_apply, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
    simp only [EuclideanSpace.coe_proj]
    ring
  simp only [CovariantDerivative.extDerivOneForm, cov₁_const, mlieBracket_const_plane, map_zero,
    sub_zero]
  rw [cov₁_apply, cov₁_apply, hsec, hsec, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.fderiv, connForm₁_apply, connForm₁_apply, connForm₁_apply,
    connForm₁_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    Complex.real_smul, Complex.real_smul]
  simp only [EuclideanSpace.coe_proj]
  ring

/-- The standard orientation of every fibre `ℂ`. -/
def orientationStd : ∀ x : EuclideanSpace ℝ (Fin 2),
    Orientation ℝ (Trivial (EuclideanSpace ℝ (Fin 2)) ℂ x) (Fin (2 * 1)) :=
  fun _ => Complex.orientation

/-- The oriented orthonormal frame `(1, i)` of every fibre. -/
def frameOneI : ∀ x : EuclideanSpace ℝ (Fin 2),
    {b : OrthonormalBasis (Fin (2 * 1)) ℝ (Trivial (EuclideanSpace ℝ (Fin 2)) ℂ x) //
      b.toBasis.orientation = orientationStd x} :=
  fun _ => ⟨Complex.orthonormalBasisOneI, by rw [Complex.toBasis_orthonormalBasisOneI]; rfl⟩

/-- The frame `(1, i)`: its vectors. -/
theorem frameOneI_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (frameOneI x).1.toBasis 0 = 1 ∧ (frameOneI x).1.toBasis 1 = Complex.I := by
  simp [frameOneI]

section PfaffianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [IsManifold I 1 M] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I 1 F V]
  [ContMDiffVectorBundle 1 F V I] (cov : CovariantDerivative I F V)

/-- For a `2`-plane bundle with a metric connection the Pfaffian form is the curvature form
`Ω_12`. -/
theorem pfaffianForm_one_of_isMetricCompatible (hcov : cov.IsMetricCompatible)
    (o : ∀ x, Orientation ℝ (V x) (Fin (2 * 1)))
    (b : ∀ x, {b : OrthonormalBasis (Fin (2 * 1)) ℝ (V x) // b.toBasis.orientation = o x})
    (x : M) :
    cov.pfaffianForm hcov o b x = cov.curvatureForm (fun y => (b y).1.toBasis) x 0 1 := by
  simp [CovariantDerivative.pfaffianForm, Matrix.pfaffianTwoMul]

/-- For a `0`-plane bundle with a metric connection the Pfaffian form is `1` (degenerate case
`n = 0`). -/
theorem pfaffianForm_zero_of_isMetricCompatible (hcov : cov.IsMetricCompatible)
    (o : ∀ x, Orientation ℝ (V x) (Fin (2 * 0)))
    (b : ∀ x, {b : OrthonormalBasis (Fin (2 * 0)) ℝ (V x) // b.toBasis.orientation = o x})
    (x : M) : cov.pfaffianForm hcov o b x = 1 := by
  simp [CovariantDerivative.pfaffianForm, Matrix.pfaffianTwoMul]

end PfaffianMetric

/-- The real connection `∇₀ = d + A`, `A(v) z = v₀ z̄ + v₁ i z`, is not compatible with the
metric of `ℂ` (non-instance): on the constant section `1` and the first coordinate vector,
`d⟨1, 1⟩ = 0` while `⟨∇₀ 1, 1⟩ + ⟨1, ∇₀ 1⟩ = 2`. Its Pfaffian form depends on the oriented orthonormal frame; the definition excludes it. -/
theorem not_isMetricCompatible_cov₀ : ¬ cov₀.IsMetricCompatible := by
  intro h
  unfold CovariantDerivative.IsMetricCompatible at h
  have h2 := cov₀.derivMetricTensor_apply_eq_extend (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (EuclideanSpace.single 0 1) (1 : ℂ) (1 : ℂ)
  rw [congrFun h 0] at h2
  simp only [extend_trivial_eq] at h2
  erw [mvfderiv_const, cov₀_const] at h2
  rw [connForm_apply] at h2
  norm_num [Complex.inner, EuclideanSpace.single_apply] at h2
  linarith

/-- The connection `∇₁ = d + A₁`, `A₁(y)(v) z = y₀ v₁ i z`, is compatible with the metric of `ℂ`
(positive instance): each `A₁(y)(v)` is skew, and `d⟨σ₀, τ₀⟩ = 0` for constant sections. -/
theorem isMetricCompatible_cov₁ : cov₁.IsMetricCompatible := by
  unfold CovariantDerivative.IsMetricCompatible
  funext x
  ext σ₀ τ₀ X₀
  rw [CovariantDerivative.derivMetricTensor_apply_eq_extend]
  simp only [extend_trivial_eq]
  erw [mvfderiv_const, cov₁_const, cov₁_const, connForm₁_apply, connForm₁_apply]
  simp only [Complex.inner, ContinuousLinearMap.zero_apply, Pi.zero_apply, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im]
  ring

/-- The Pfaffian form of the metric connection `∇₁ = d + A₁` on the trivial bundle `ℂ` over the
plane, in the oriented orthonormal frame `(1, i)`, is not zero: it is `Ω₁₂`, a nonzero multiple
of the area form of the plane. So the definition takes a non-flat metric
connection and returns a non-degenerate value. -/
theorem pfaffianForm_cov₁_ne_zero (x : EuclideanSpace ℝ (Fin 2)) :
    cov₁.pfaffianForm isMetricCompatible_cov₁ orientationStd frameOneI x ≠ 0 := by
  set e := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))
  let D : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ :=
    fun p => e p.1 0 * e p.2 1 - e p.1 1 * e p.2 0
  intro h
  rw [pfaffianForm_one_of_isMetricCompatible,
    curvatureForm_zero_one_trivial cov₁ _ x
      (fun v w z => ((v 0 : ℂ) * (w 1 : ℂ) - (v 1 : ℂ) * (w 0 : ℂ)) * (Complex.I * z))
      (fun v w z => curvature_cov₁_const v w z x) D (fun p => by
        rw [(frameOneI_apply x).1, (frameOneI_apply x).2, Complex.real_smul]
        simp only [D]
        push_cast
        ring)] at h
  have h0 : (0 : ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ×
          Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) => p.1 < p.2),
        (fun _ => (0 : ℝ)) p • (ExteriorAlgebra.ι ℝ ((Algebra.linearMap ℝ ℝ).comp
            (e.coord p.1)) * ExteriorAlgebra.ι ℝ ((Algebra.linearMap ℝ ℝ).comp
            (e.coord p.2))) := by
    simp
  rw [h0] at h
  exact det_idx_ne_zero (coeff_eq_of_sum_eq D _ h)

end ChernWeilSanity

namespace ChernWeilSanity

section Conjugation

variable {ι K : Type*} [Fintype ι]

/-- An invariant polynomial takes the same value at `X` and at `T X T⁻¹`, over every commutative
ring: `T X T⁻¹ = (T X) T⁻¹` and `T⁻¹ (T X) = X`. -/
theorem eval_conj_of_isInvariantPolynomial [DecidableEq ι] [CommRing K]
    {P : MvPolynomial (ι × ι) K} (hP : Matrix.IsInvariantPolynomial P) (X T : Matrix ι ι K)
    (hT : IsUnit T.det) :
    MvPolynomial.eval (fun ij => (T * X * T⁻¹) ij.1 ij.2) P =
      MvPolynomial.eval (fun ij => X ij.1 ij.2) P := by
  rw [hP (T * X) T⁻¹, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hT, Matrix.one_mul]

omit [Fintype ι] in
/-- Evaluating a polynomial in the entries at a matrix of polynomials in `t`, and then `t` at
`a`, is evaluating at the matrix of values at `a`. -/
theorem eval_aeval_polynomial [CommRing K] (P : MvPolynomial (ι × ι) K) (g : ι × ι → Polynomial K)
    (a : K) : (MvPolynomial.aeval g P).eval a = MvPolynomial.eval (fun ij => (g ij).eval a) P := by
  have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom a) (algebraMap K (Polynomial K)) g P
  simp only [Polynomial.coe_evalRingHom] at h
  rw [MvPolynomial.aeval_def, h]
  congr 1
  ext c
  simp

/-- Over an infinite field, a polynomial in the entries that is unchanged by conjugation with
every invertible matrix is an invariant polynomial. For matrices `X`, `Y` the difference
`P((X + t) Y) - P(Y (X + t))` is a polynomial in `t` that vanishes wherever `X + t` is invertible,
hence at all but finitely many `t`, hence at `t = 0`. -/
theorem isInvariantPolynomial_of_eval_conj [DecidableEq ι] [Field K] [Infinite K]
    {P : MvPolynomial (ι × ι) K}
    (hP : ∀ X T : Matrix ι ι K, IsUnit T.det →
      MvPolynomial.eval (fun ij => (T * X * T⁻¹) ij.1 ij.2) P =
        MvPolynomial.eval (fun ij => X ij.1 ij.2) P) :
    Matrix.IsInvariantPolynomial P := by
  intro X Y
  -- the matrix `X + t` over `K[t]`
  let A : Matrix ι ι (Polynomial K) := X.map Polynomial.C + Matrix.scalar ι Polynomial.X
  let B : Matrix ι ι (Polynomial K) := Y.map Polynomial.C
  let F : Polynomial K := MvPolynomial.aeval (fun ij : ι × ι => (A * B) ij.1 ij.2) P -
    MvPolynomial.aeval (fun ij : ι × ι => (B * A) ij.1 ij.2) P
  have hA (a : K) : (Polynomial.evalRingHom a).mapMatrix A = X + Matrix.scalar ι a := by
    ext i j
    by_cases hij : i = j <;> simp [A, Matrix.scalar_apply, hij]
  have hB (a : K) : (Polynomial.evalRingHom a).mapMatrix B = Y := by
    ext i j
    simp [B]
  have hF (a : K) : F.eval a =
      MvPolynomial.eval (fun ij => ((X + Matrix.scalar ι a) * Y) ij.1 ij.2) P -
        MvPolynomial.eval (fun ij => (Y * (X + Matrix.scalar ι a)) ij.1 ij.2) P := by
    have h1 : ∀ i j, ((A * B) i j).eval a = ((X + Matrix.scalar ι a) * Y) i j := by
      intro i j
      rw [← hA a, ← hB a, ← map_mul]
      rfl
    have h2 : ∀ i j, ((B * A) i j).eval a = (Y * (X + Matrix.scalar ι a)) i j := by
      intro i j
      rw [← hA a, ← hB a, ← map_mul]
      rfl
    simp only [F, Polynomial.eval_sub, eval_aeval_polynomial, h1, h2]
  -- `F` vanishes wherever `X + a` is invertible
  have hroot (a : K) (ha : (X + Matrix.scalar ι a).det ≠ 0) : F.eval a = 0 := by
    rw [hF a, sub_eq_zero]
    have hu : IsUnit (X + Matrix.scalar ι a).det := isUnit_iff_ne_zero.mpr ha
    have h := hP (Y * (X + Matrix.scalar ι a)) (X + Matrix.scalar ι a) hu
    rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  -- `X + a` is invertible unless `a` is a root of the characteristic polynomial of `-X`
  have hdet (a : K) : (X + Matrix.scalar ι a).det = (-X).charpoly.eval a := by
    rw [Matrix.eval_charpoly, sub_neg_eq_add, add_comm]
  have hF0 : F = 0 := by
    by_contra hne
    have hfin : {a : K | F.eval a = 0 ∨ (-X).charpoly.eval a = 0}.Finite := by
      have h1 : {a : K | F.eval a = 0}.Finite := by
        simpa [Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hne
      have h2 : {a : K | (-X).charpoly.eval a = 0}.Finite := by
        simpa [Polynomial.IsRoot] using
          Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-X)).ne_zero
      exact h1.union h2
    refine hfin.not_infinite ?_
    have : {a : K | F.eval a = 0 ∨ (-X).charpoly.eval a = 0} = Set.univ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases h : (-X).charpoly.eval a = 0
      · exact Or.inr h
      · exact Or.inl (hroot a (by rwa [hdet a]))
    rw [this]
    exact Set.infinite_univ
  have h0 := hF 0
  rw [hF0, Polynomial.eval_zero, map_zero, add_zero] at h0
  exact (sub_eq_zero.mp h0.symm)

/-- Over an infinite field the two forms of invariance agree: `P(XY) = P(YX)` for all `X`, `Y`
if and only if `P(T X T⁻¹) = P(X)` for all `X` and all invertible `T`. -/
theorem isInvariantPolynomial_iff_eval_conj [DecidableEq ι] [Field K] [Infinite K]
    (P : MvPolynomial (ι × ι) K) :
    Matrix.IsInvariantPolynomial P ↔ ∀ X T : Matrix ι ι K, IsUnit T.det →
      MvPolynomial.eval (fun ij => (T * X * T⁻¹) ij.1 ij.2) P =
        MvPolynomial.eval (fun ij => X ij.1 ij.2) P :=
  ⟨fun hP X T hT => eval_conj_of_isInvariantPolynomial hP X T hT,
    isInvariantPolynomial_of_eval_conj⟩

/-- The source's case: on `M_n(ℂ)` a polynomial in the entries satisfies `P(XY) = P(YX)` for all
`X`, `Y` exactly when `P(T X T⁻¹) = P(X)` for all `X` and all invertible `T`. -/
theorem isInvariantPolynomial_complex_iff (n : ℕ) (P : MvPolynomial (Fin n × Fin n) ℂ) :
    Matrix.IsInvariantPolynomial P ↔ ∀ X T : Matrix (Fin n) (Fin n) ℂ, IsUnit T →
      MvPolynomial.eval (fun ij => (T * X * T⁻¹) ij.1 ij.2) P =
        MvPolynomial.eval (fun ij => X ij.1 ij.2) P := by
  rw [isInvariantPolynomial_iff_eval_conj]
  simp only [Matrix.isUnit_iff_isUnit_det]

end Conjugation

section Subalgebra

variable {ι K : Type*} [Fintype ι] [CommRing K]

/-- Constant polynomials are invariant. -/
theorem isInvariantPolynomial_C (c : K) :
    Matrix.IsInvariantPolynomial (MvPolynomial.C c : MvPolynomial (ι × ι) K) := by
  intro X Y
  simp

/-- The sum of two invariant polynomials is invariant. -/
theorem isInvariantPolynomial_add {P Q : MvPolynomial (ι × ι) K}
    (hP : Matrix.IsInvariantPolynomial P) (hQ : Matrix.IsInvariantPolynomial Q) :
    Matrix.IsInvariantPolynomial (P + Q) := by
  intro X Y
  rw [map_add, map_add, hP X Y, hQ X Y]

/-- The product of two invariant polynomials is invariant. -/
theorem isInvariantPolynomial_mul {P Q : MvPolynomial (ι × ι) K}
    (hP : Matrix.IsInvariantPolynomial P) (hQ : Matrix.IsInvariantPolynomial Q) :
    Matrix.IsInvariantPolynomial (P * Q) := by
  intro X Y
  rw [map_mul, map_mul, hP X Y, hQ X Y]

/-- The polynomial `∑ i j, X_ij X_ji`, whose value at a matrix `Z` is the trace of `Z²`, is
invariant: `tr (XYXY) = tr (YXYX)`. -/
theorem isInvariantPolynomial_trace_sq :
    Matrix.IsInvariantPolynomial
      (∑ i : ι, ∑ j : ι, MvPolynomial.X (i, j) * MvPolynomial.X (j, i) :
        MvPolynomial (ι × ι) K) := by
  have key (Z : Matrix ι ι K) :
      MvPolynomial.eval (fun ij => Z ij.1 ij.2)
        (∑ i : ι, ∑ j : ι, MvPolynomial.X (i, j) * MvPolynomial.X (j, i)) = (Z * Z).trace := by
    simp [Matrix.trace, Matrix.mul_apply]
  intro X Y
  rw [key, key, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

end Subalgebra

section Transpose

/-- The polynomial `X₀₁ + X₁₀` on `2 × 2` matrices takes the same value at a matrix and at its
transpose. -/
theorem eval_transpose_X_add_X (X : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.eval (fun ij => X.transpose ij.1 ij.2)
        (MvPolynomial.X ((0, 1) : Fin 2 × Fin 2) + MvPolynomial.X ((1, 0) : Fin 2 × Fin 2)) =
      MvPolynomial.eval (fun ij => X ij.1 ij.2)
        (MvPolynomial.X ((0, 1) : Fin 2 × Fin 2) + MvPolynomial.X ((1, 0) : Fin 2 × Fin 2)) := by
  simp [add_comm]

/-- Invariance under transposition is not enough: `X₀₁ + X₁₀` is not an invariant polynomial on
`M_2(ℂ)`. At `X = [[1, 0], [0, 0]]` and `Y = [[0, 1], [0, 0]]` one has `XY = Y` and `YX = 0`. -/
theorem not_isInvariantPolynomial_X_add_X :
    ¬ Matrix.IsInvariantPolynomial
      (MvPolynomial.X ((0, 1) : Fin 2 × Fin 2) + MvPolynomial.X ((1, 0) : Fin 2 × Fin 2) :
        MvPolynomial (Fin 2 × Fin 2) ℂ) := by
  intro h
  have := h !![1, 0; 0, 0] !![0, 1; 0, 0]
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- The diagonal entry `X₀₀`, which is also unchanged by transposition, is not an invariant
polynomial on `M_2(ℂ)`: conjugating `[[1, 0], [0, 0]]` by the swap of the two coordinates gives
`[[0, 0], [0, 1]]`. -/
theorem not_eval_conj_X_zero_zero :
    ¬ ∀ X T : Matrix (Fin 2) (Fin 2) ℂ, IsUnit T →
      MvPolynomial.eval (fun ij => (T * X * T⁻¹) ij.1 ij.2)
          (MvPolynomial.X ((0, 0) : Fin 2 × Fin 2)) =
        MvPolynomial.eval (fun ij => X ij.1 ij.2) (MvPolynomial.X ((0, 0) : Fin 2 × Fin 2)) := by
  intro h
  have hT : IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]
  have hinv : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![0, 1; 1, 0] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have := h !![1, 0; 0, 0] !![0, 1; 1, 0] hT
  rw [hinv] at this
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- Hence `X₀₀` is not an invariant polynomial on `M_2(ℂ)`, by the conjugation form of the
definition. -/
theorem not_isInvariantPolynomial_X_zero_zero :
    ¬ Matrix.IsInvariantPolynomial
      (MvPolynomial.X ((0, 0) : Fin 2 × Fin 2) : MvPolynomial (Fin 2 × Fin 2) ℂ) := fun h =>
  not_eval_conj_X_zero_zero ((isInvariantPolynomial_complex_iff 2 _).mp h)

/-- The determinant of a complex matrix is unchanged by conjugation, by the conjugation form of
the definition applied to the invariant polynomial `det`. -/
theorem det_conj_of_isInvariantPolynomial (n : ℕ) (X T : Matrix (Fin n) (Fin n) ℂ)
    (hT : IsUnit T) :
    MvPolynomial.eval (fun ij => (T * X * T⁻¹) ij.1 ij.2) (Matrix.mvPolynomialX _ _ ℂ).det =
      MvPolynomial.eval (fun ij => X ij.1 ij.2) (Matrix.mvPolynomialX _ _ ℂ).det :=
  (isInvariantPolynomial_complex_iff n _).mp isInvariantPolynomial_det X T hT

end Transpose

end ChernWeilSanity
