/-
Tests for the real Chern-Weil class of an invariant polynomial.
-/
import Canon.Geometry.Manifold.VectorBundle.RealChernWeilClass
import Canon.Lemmas.Manifold.ChernWeil.LineRealClass
import Canon.Lemmas.Manifold.ChernWeil.TorusClass
import Canon.Lemmas.Manifold.VectorBundle.RealChernWeil
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for `CovariantDerivative.IsRealChernWeilClass`

General facts, for a connection on a smooth real vector bundle:

* only invariant polynomials have a class, the fibre dimension is the size of the matrices, and
  the entry `X₀₁` of the two by two matrices has no class;
* the curvature tensor, the form and the class are unique, the form exists as soon as there is a
  curvature tensor, whatever the bases, and the class is additive in the polynomial;
* a product of `q` one-forms stands for the form `det (φ_j v_i)`;
* every smooth connection has a curvature tensor and a class, the form being closed, and all smooth
  connections on a bundle have the same class.

Examples:

* the trivial connection on a product bundle has the class `P(0)` in degree zero and zero in the
  others, and that of the constant polynomial one is not zero;
* for an endomorphism `L` of the fibre the connection `d + x L dy` over the plane has the
  curvature `L dx ∧ dy`: the form of the trace is `tr L dx ∧ dy`, and that of the constant `1` in
  degree zero;
* on the line bundle over the plane the connection `d + x dy` has for `1 + X` a class given by
  `1` and `dx ∧ dy`; its form of `X` is neither zero nor `- dx ∧ dy`;
* over `ℝ⁴` the connection `d + x₀ dx₁ + x₂ dx₃` has the curvature `dx₀ ∧ dx₁ + dx₂ ∧ dx₃`, and
  the form of `X²` takes the value `2` on the standard basis;
* over the torus of dimension four the line bundles with `iR/2π = w = a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃` are
  real bundles of rank two, whose class of `tr X²` in degree four is `-8π² [w]²`, which is not zero.
-/

namespace CovariantDerivative

noncomputable section

open Bundle
open scoped Manifold ContDiff IsMulCommutative

set_option maxSynthPendingDepth 3

/-- A product of `q` one-forms takes the vectors `v_i` to the determinant of the values. -/
theorem formComponent_ιMulti {T : Type*} [AddCommGroup T] [Module ℝ T] {q : ℕ}
    (φ : Fin q → Module.Dual ℝ T) (v : Fin q → T) :
    ExteriorAlgebra.formComponent q (ExteriorAlgebra.ιMulti ℝ q φ) v =
      Matrix.det (Matrix.of fun i j => φ j (v i)) := by
  rw [ExteriorAlgebra.formComponent, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp [exteriorPower.alternatingMapLinearEquiv_symm_apply]

/-- In the even part of an exterior algebra the square of `a b + c d` is `2 a b c d`. -/
theorem bilin_add_bilin_sq {W : Type*} [AddCommGroup W] [Module ℝ W] (a b c d : W) :
    ((((CliffordAlgebra.even.ι (0 : QuadraticForm ℝ W)).bilin a b +
        (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ W)).bilin c d) ^ 2 :
      CliffordAlgebra.even (0 : QuadraticForm ℝ W)) : ExteriorAlgebra ℝ W) =
      (2 : ℝ) • ExteriorAlgebra.ιMulti ℝ 4 ![a, b, c, d] := by
  let B := (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ W)).bilin
  have hsq : ∀ a b c d : W, ((B a b * B c d : CliffordAlgebra.even (0 : QuadraticForm ℝ W)) :
      ExteriorAlgebra ℝ W) = ExteriorAlgebra.ιMulti ℝ 4 ![a, b, c, d] := fun a b c d => by
    simp [B, ExteriorAlgebra.ιMulti_apply]
    exact mul_assoc (ExteriorAlgebra.ι ℝ a) _ _
  have hrep : ∀ a b : W, B a b * B a b = 0 := fun a b => by
    refine Subtype.ext ((hsq a b a b).trans ?_)
    exact (ExteriorAlgebra.ιMulti ℝ 4).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  change (((B a b + B c d) ^ 2 : CliffordAlgebra.even (0 : QuadraticForm ℝ W)) :
    ExteriorAlgebra ℝ W) = _
  rw [pow_two, mul_add, add_mul, add_mul, hrep, hrep, zero_add, add_zero,
    mul_comm (B c d) (B a b), Subalgebra.coe_add, hsq, two_smul]

/-- An alternating form on a finite-dimensional normed space is continuous. -/
theorem exists_toAlternatingMap_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {q : ℕ} (f : E [⋀^Fin q]→ₗ[ℝ] ℝ) :
    ∃ a : E [⋀^Fin q]→L[ℝ] ℝ, a.toAlternatingMap = f := by
  classical
  let b := Module.finBasis ℝ E
  have h : ⇑f = fun m => ∑ r : Fin q → Fin (Module.finrank ℝ E),
      (∏ i, b.equivFunL (m i) (r i)) • f fun i => b (r i) := by
    funext m
    conv_lhs => rw [show m = fun i => ∑ j, b.equivFunL (m i) j • b j from
      funext fun i => (b.sum_repr (m i)).symm]
    change f.toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => f.toMultilinearMap.map_smul_univ _ _
  refine ⟨⟨⟨f.toMultilinearMap, ?_⟩, f.map_eq_zero_of_eq'⟩, rfl⟩
  change Continuous ⇑f
  rw [h]
  fun_prop

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι] {cov : CovariantDerivative I F V} {P Q : MvPolynomial (ι × ι) ℝ}
  {η η' : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
  {c c' : (q : ℕ) → Manifold.deRhamCohomology I M q}

/-- Only invariant polynomials have a class. -/
theorem IsRealChernWeilClass.isInvariantPolynomial (h : cov.IsRealChernWeilClass P c) :
    Matrix.IsInvariantPolynomial P := by
  obtain ⟨η, ⟨-, hP, -⟩, -⟩ := h
  exact hP

/-- The fibre dimension is the size of the matrices. -/
theorem IsRealChernWeilClass.finrank_eq_card (h : cov.IsRealChernWeilClass P c) (x : M) :
    Module.finrank ℝ (V x) = Fintype.card ι := by
  obtain ⟨η, ⟨-, -, hV, -⟩, -⟩ := h
  obtain ⟨s⟩ := hV x
  exact Module.finrank_eq_card_basis s

/-- The entry `X₀₁` of the two by two matrices, which is not invariant, has no class. -/
theorem not_isRealChernWeilClass_X_zero_one
    (c : (q : ℕ) → Manifold.deRhamCohomology I M q) :
    ¬ cov.IsRealChernWeilClass (MvPolynomial.X ((0, 1) : Fin 2 × Fin 2)) c := by
  intro h
  have h1 := h.isInvariantPolynomial !![1, 0; 0, 0] !![0, 1; 0, 0]
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- The form does not depend on any choice of bases: it is unique. -/
theorem IsRealChernWeilForm.unique (h : cov.IsRealChernWeilForm P η)
    (h' : cov.IsRealChernWeilForm P η') : η = η' := by
  have h0 := h
  obtain ⟨hc, -, hV, K, hK, -⟩ := h0
  let e := fun x : M =>
    (Module.finBasis ℝ E : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
  let s := fun x => (hV x).some
  have := hc
  obtain ⟨-, h1⟩ := (hK.isRealChernWeilForm_iff e s).1 h
  obtain ⟨-, h2⟩ := (hK.isRealChernWeilForm_iff e s).1 h'
  funext q x
  exact ContinuousAlternatingMap.toAlternatingMap_injective ((h1 q x).trans (h2 q x).symm)

/-- The class is the class of the form, whichever closed representative is given. -/
theorem IsRealChernWeilClass.eq_mk (h : cov.IsRealChernWeilClass P c)
    (ζ : (q : ℕ) → LinearMap.ker (Manifold.extDerivLinear I M q))
    (hζ : cov.IsRealChernWeilForm P fun q => (ζ q).1.1) (q : ℕ) :
    c q = Submodule.Quotient.mk (ζ q) := by
  obtain ⟨η, hη, hc⟩ := h
  rw [hc q]
  exact congrArg _ (Subtype.ext (Subtype.ext (congrFun (hη.unique hζ) q)))

/-- The class is determined by the polynomial and the connection. -/
theorem IsRealChernWeilClass.unique (h : cov.IsRealChernWeilClass P c)
    (h' : cov.IsRealChernWeilClass P c') : c = c' := by
  obtain ⟨η, hη, hc⟩ := h
  funext q
  rw [hc q, h'.eq_mk η hη q]

/-- The form exists for every invariant polynomial, as soon as the connection is smooth and has a
curvature tensor: the values of the polynomial in the various bases agree. -/
theorem exists_isRealChernWeilForm [ContMDiffCovariantDerivative cov ∞]
    {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℝ] V x)}
    (hK : cov.IsRealCurvatureTensor K) (hP : Matrix.IsInvariantPolynomial P)
    (s : ∀ x, Module.Basis ι ℝ (V x)) : ∃ η, cov.IsRealChernWeilForm P η := by
  let e := fun x : M =>
    (Module.finBasis ℝ E : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
  have h : ∀ (q : ℕ) (x : M) (f : TangentSpace I x [⋀^Fin q]→ₗ[ℝ] ℝ),
      ∃ a : TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, a.toAlternatingMap = f :=
    fun q x f => exists_toAlternatingMap_eq (E := E) f
  choose g hg using h
  exact ⟨fun q x => g q x _, (hK.isRealChernWeilForm_iff e s).2 ⟨hP, fun q x => hg q x _⟩⟩

/-- The class is additive in the polynomial. -/
theorem IsRealChernWeilClass.add (h : cov.IsRealChernWeilClass P c)
    (h' : cov.IsRealChernWeilClass Q c') : cov.IsRealChernWeilClass (P + Q) (c + c') := by
  obtain ⟨η, ⟨hs, hP, hV, K, hK, h⟩, hc⟩ := h
  obtain ⟨ζ, ⟨-, hQ, -, K', hK', h'⟩, hc'⟩ := h'
  obtain rfl := hK.unique hK'
  refine ⟨η + ζ, ⟨hs, fun X Y => by rw [map_add, map_add, hP X Y, hQ X Y], hV, K, hK,
    fun q x d e s => ?_⟩, fun q => ?_⟩
  · rw [map_add]
    change (((η q).1.1 + (ζ q).1.1) x).toAlternatingMap = _
    exact (congrArg₂ (· + ·) (h q x d e s) (h' q x d e s)).trans (map_add _ _ _).symm
  · rw [Pi.add_apply, hc q, hc' q]
    rfl

end General

/-- Over a point, too, the entry `X₀₁` has no class, whatever the connection. -/
theorem not_isRealChernWeilClass_X_zero_one_point :
    ∀ (cov : CovariantDerivative 𝓘(ℝ, Fin 0 → ℝ) (Fin 2 → ℝ)
        (Trivial (Fin 0 → ℝ) (Fin 2 → ℝ)))
      (c : (q : ℕ) → Manifold.deRhamCohomology 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) q),
      ¬ cov.IsRealChernWeilClass (MvPolynomial.X ((0, 1) : Fin 2 × Fin 2)) c :=
  fun _ c => not_isRealChernWeilClass_X_zero_one c

section Examples

open Bundle.Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A form with constant values on a normed space is closed. -/
def constForm {q : ℕ} (a : E [⋀^Fin q]→L[ℝ] ℝ) :
    LinearMap.ker (Manifold.extDerivLinear 𝓘(ℝ, E) E q) :=
  ⟨⟨fun _ => a, (Manifold.isSmoothForm_self_iff _).2 contDiff_const⟩, by
    refine LinearMap.mem_ker.2 ?_
    change Manifold.extDeriv 𝓘(ℝ, E) (M := E) (fun _ : E => a) = 0
    rw [Manifold.extDeriv_self]
    funext x
    ext v
    simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rfl⟩

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The trivial connection.**  On a product bundle with a fibre having a basis indexed by `ι`
the connection `d` has, for an invariant polynomial `P`, the class `P(0)` in degree zero and the
classes zero in the other degrees. -/
theorem isRealChernWeilClass_connectionOfForm_zero {ι : Type*} [Fintype ι]
    (s : Module.Basis ι ℝ F) {P : MvPolynomial (ι × ι) ℝ}
    (hP : Matrix.IsInvariantPolynomial P) :
    ∃ c, (connectionOfForm (fun _ : E => (0 : E →L[ℝ] F →L[ℝ] F))).IsRealChernWeilClass P c ∧
      c 0 = Submodule.Quotient.mk (constForm
        (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (MvPolynomial.constantCoeff P))) ∧
      ∀ q, q ≠ 0 → c q = 0 := by
  have hK : (connectionOfForm (fun _ : E => (0 : E →L[ℝ] F →L[ℝ] F))).IsRealCurvatureTensor
      fun _ => 0 :=
    (isRealCurvatureTensor_connectionOfForm_iff contDiff_const _).2 fun _ _ _ _ => by simp
  let θ : (q : ℕ) → E [⋀^Fin q]→L[ℝ] ℝ := fun q =>
    match q with
    | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (MvPolynomial.constantCoeff P)
    | q + 1 => 0
  refine ⟨fun q => Submodule.Quotient.mk (constForm (θ q)), ⟨fun q => constForm (θ q), ?_,
    fun q => rfl⟩, rfl, fun q hq => ?_⟩
  · refine (isRealChernWeilForm_connectionOfForm_iff (K := fun _ => 0) contDiff_const hK
      (Module.finBasis ℝ E) s fun q _ => θ q).2 ⟨hP, fun q x => ?_⟩
    have h0 : (fun ij : ι × ι => (Module.finBasis ℝ E).realEvenOfTwoForm fun v w =>
        s.repr ((0 : E [⋀^Fin 2]→L[ℝ] (F →L[ℝ] F)) ![v, w] (s ij.1)) ij.2) = 0 :=
      funext fun ij => Module.Basis.realEvenOfTwoForm_zero_of_forall _ fun v w => by simp
    rw [h0, MvPolynomial.aeval_zero]
    match q with
    | 0 =>
      ext v
      exact (ExteriorAlgebra.formComponent_zero_algebraMap _ v).symm
    | q + 1 => exact (ExteriorAlgebra.formComponent_algebraMap_of_ne q.succ_ne_zero _).symm
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    refine (congrArg Submodule.Quotient.mk ?_).trans (Submodule.Quotient.mk_zero _)
    exact Subtype.ext (Subtype.ext rfl)

/-- The class of the constant polynomial one is not zero. -/
theorem exists_isRealChernWeilClass_one_ne_zero :
    ∃ c, (connectionOfForm (fun _ : E => (0 : E →L[ℝ] ℝ →L[ℝ] ℝ))).IsRealChernWeilClass
      (1 : MvPolynomial (Unit × Unit) ℝ) c ∧ c 0 ≠ 0 := by
  obtain ⟨c, hc, h0, -⟩ := isRealChernWeilClass_connectionOfForm_zero (E := E)
    (Module.Basis.singleton Unit ℝ) (P := 1) fun X Y => by simp
  refine ⟨c, hc, fun h => ?_⟩
  have h1 : (constForm (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
      (MvPolynomial.constantCoeff (1 : MvPolynomial (Unit × Unit) ℝ)))).1.1 ∈
        Manifold.exactForms 𝓘(ℝ, E) E 0 := by
    have h' := h0.symm.trans h
    exact Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h')
  have h2 : ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
      (MvPolynomial.constantCoeff (1 : MvPolynomial (Unit × Unit) ℝ)) = 0 :=
    congrFun ((Submodule.mem_bot ℝ).1 h1) 0
  exact one_ne_zero (α := ℝ) (by simpa using DFunLike.congr_fun h2 ![])

/-- The one-form `x L dy` on the plane with values in the endomorphisms of `F`. -/
def planeAt (L : F →L[ℝ] F) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] F →L[ℝ] F :=
  p.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight L

theorem contDiff_planeAt (L : F →L[ℝ] F) : ContDiff ℝ ∞ (planeAt L) :=
  contDiff_fst.smul contDiff_const

theorem planeAt_apply (L : F →L[ℝ] F) (p v : ℝ × ℝ) (z : F) :
    planeAt L p v z = (p.1 * v.2) • L z := by
  simp [planeAt, smul_smul]

/-- The curvature of `d + x L dy` is `L dx ∧ dy`. -/
theorem isRealCurvatureTensor_planeAt (L : F →L[ℝ] F) :
    (connectionOfForm (planeAt L)).IsRealCurvatureTensor fun _ =>
      wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) L := by
  refine (isRealCurvatureTensor_connectionOfForm_iff (contDiff_planeAt L) _).2
    fun x v w z => ?_
  have hd : ∀ v w : ℝ × ℝ,
      fderiv ℝ (fun y => planeAt L y w z) x v = (v.1 * w.2) • L z := by
    intro v w
    have h1 : (fun y => planeAt L y w z) =
        ⇑((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w.2 • L z)) := by
      funext y
      simp [planeAt_apply, smul_smul]
    rw [h1, ContinuousLinearMap.fderiv]
    simp [smul_smul]
  rw [hd v w, hd w v]
  erw [wedgeSMul_apply]
  simp only [planeAt_apply, map_smul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  change (v.1 * w.2 - w.1 * v.2) • L z = _
  module

/-- The element of `c dx ∧ dy` in the standard basis. -/
theorem realEvenOfTwoForm_plane (e : Module.Basis (Fin 2) ℝ (ℝ × ℝ)) (c : ℝ) :
    e.realEvenOfTwoForm (fun v w => c * (v.1 * w.2 - w.1 * v.2)) =
      c • (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ (ℝ × ℝ)))).bilin
        (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) :=
  e.realEvenOfTwoForm_mul_wedge c (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

/-- **The trace on the plane, in every rank.**  For the connection `d + x L dy` the form of the
trace is `tr L dx ∧ dy` in degree two and zero in the other degrees. -/
theorem isRealChernWeilForm_planeAt_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Module.Basis ι ℝ F) (L : F →L[ℝ] F)
    {η : (q : ℕ) → ℝ × ℝ → (ℝ × ℝ) [⋀^Fin q]→L[ℝ] ℝ}
    (hη : (connectionOfForm (planeAt L)).IsRealChernWeilForm (∑ i : ι, MvPolynomial.X (i, i)) η)
    (x : ℝ × ℝ) :
    η 2 x ![(1, 0), (0, 1)] = LinearMap.trace ℝ F L.toLinearMap ∧ η 0 x = 0 := by
  let e : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.finTwoProd ℝ
  obtain ⟨-, h⟩ := (isRealChernWeilForm_connectionOfForm_iff (contDiff_planeAt L)
    (isRealCurvatureTensor_planeAt L) e s η).1 hη
  have hel : ∀ i j : ι, e.realEvenOfTwoForm (fun v w => s.repr
      (wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) L ![v, w] (s i))
        j) = s.repr (L (s i)) j •
      (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ (ℝ × ℝ)))).bilin
        (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) := by
    intro i j
    rw [← realEvenOfTwoForm_plane e]
    congr 1
    funext v w
    rw [wedgeSMul_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    ring
  have ht : LinearMap.trace ℝ F L.toLinearMap = ∑ i, s.repr (L (s i)) i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ s]
    simp [Matrix.trace, LinearMap.toMatrix_apply]
  have key : ∀ q, (η q x).toAlternatingMap = LinearMap.trace ℝ F L.toLinearMap •
      ExteriorAlgebra.formComponent q (ExteriorAlgebra.ι ℝ (LinearMap.fst ℝ ℝ ℝ) *
        ExteriorAlgebra.ι ℝ (LinearMap.snd ℝ ℝ ℝ)) := by
    intro q
    rw [h q x, map_sum]
    simp only [MvPolynomial.aeval_X, hel]
    rw [← Finset.sum_smul, ← ht, Subalgebra.coe_smul, map_smul]
    rfl
  refine ⟨?_, ?_⟩
  · have h2 := DFunLike.congr_fun (key 2) ![(1, 0), (0, 1)]
    rw [AlternatingMap.smul_apply, ExteriorAlgebra.formComponent_two_ι_mul_ι] at h2
    simpa using h2
  · refine ContinuousAlternatingMap.toAlternatingMap_injective ((key 0).trans ?_)
    rw [ExteriorAlgebra.formComponent_ι_mul_ι_of_ne (by norm_num), smul_zero]
    rfl

/-- **A class of mixed degree.**  On the line bundle over the plane, the connection `d + x dy` has
for `1 + X` the class of the forms `1` and `dx ∧ dy`. -/
theorem isRealChernWeilClass_planeAt_one_add_X :
    ∃ c, (connectionOfForm (planeAt (ContinuousLinearMap.id ℝ ℝ))).IsRealChernWeilClass
        (1 + MvPolynomial.X ((), ()) : MvPolynomial (Unit × Unit) ℝ) c ∧
      c 0 = Submodule.Quotient.mk (constForm (ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ)
        (Fin 0) (1 : ℝ))) ∧
      c 2 = Submodule.Quotient.mk (constForm
        (wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (1 : ℝ))) := by
  let e : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.finTwoProd ℝ
  let θ : (q : ℕ) → (ℝ × ℝ) [⋀^Fin q]→L[ℝ] ℝ := fun q =>
    match q with
    | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0) (1 : ℝ)
    | 2 => wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (1 : ℝ)
    | _ => 0
  refine ⟨fun q => Submodule.Quotient.mk (constForm (θ q)), ⟨fun q => constForm (θ q), ?_,
    fun q => rfl⟩, rfl, rfl⟩
  refine (isRealChernWeilForm_connectionOfForm_iff
    (contDiff_planeAt (ContinuousLinearMap.id ℝ ℝ)) (isRealCurvatureTensor_planeAt _) e
    (Module.Basis.singleton Unit ℝ) fun q _ => θ q).2 ⟨fun X Y => ?_, fun q x => ?_⟩
  · have h : X * Y = Y * X := by
      ext i j
      simp [Matrix.mul_apply, mul_comm]
    rw [h]
  rw [map_add, map_one, MvPolynomial.aeval_X]
  have hel : e.realEvenOfTwoForm (fun v w => (Module.Basis.singleton Unit ℝ).repr
      (wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ) ![v, w] (Module.Basis.singleton Unit ℝ ())) ()) =
      (1 : ℝ) • (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ (ℝ × ℝ)))).bilin
        (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) := by
    rw [← realEvenOfTwoForm_plane e]
    congr 1
    funext v w
    rw [wedgeSMul_apply]
    simp
  rw [hel, one_smul]
  change (θ q).toAlternatingMap = ExteriorAlgebra.formComponent q
    (algebraMap ℝ (ExteriorAlgebra ℝ (Module.Dual ℝ (ℝ × ℝ))) 1 +
      ExteriorAlgebra.ι ℝ (LinearMap.fst ℝ ℝ ℝ) * ExteriorAlgebra.ι ℝ (LinearMap.snd ℝ ℝ ℝ))
  rw [map_add]
  match q with
  | 0 =>
    rw [ExteriorAlgebra.formComponent_ι_mul_ι_of_ne (by norm_num), add_zero]
    ext v
    exact (ExteriorAlgebra.formComponent_zero_algebraMap _ v).symm
  | 2 =>
    rw [ExteriorAlgebra.formComponent_algebraMap_of_ne (by norm_num), zero_add]
    ext v
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    erw [ExteriorAlgebra.formComponent_two_ι_mul_ι, hv, wedgeSMul_apply]
    simp
  | 1 | q + 3 =>
    rw [ExteriorAlgebra.formComponent_algebraMap_of_ne (by omega),
      ExteriorAlgebra.formComponent_ι_mul_ι_of_ne (by omega), add_zero]
    rfl

/-- The form of `X` for `d + x dy` is neither zero nor `- dx ∧ dy`: it is `1` on `∂x, ∂y`. -/
theorem isRealChernWeilForm_planeAt_X {η : (q : ℕ) → ℝ × ℝ → (ℝ × ℝ) [⋀^Fin q]→L[ℝ] ℝ}
    (hη : (connectionOfForm (planeAt (ContinuousLinearMap.id ℝ ℝ))).IsRealChernWeilForm
      (MvPolynomial.X ((), ()) : MvPolynomial (Unit × Unit) ℝ) η) (x : ℝ × ℝ) :
    η 2 x ![(1, 0), (0, 1)] = 1 ∧ η 2 x ![(1, 0), (0, 1)] ≠ -1 := by
  have h := (isRealChernWeilForm_planeAt_trace (Module.Basis.singleton Unit ℝ)
    (ContinuousLinearMap.id ℝ ℝ) (by simpa using hη) x).1
  rw [ContinuousLinearMap.coe_id, LinearMap.trace_id, Module.finrank_self,
    Nat.cast_one] at h
  refine ⟨h, ?_⟩
  rw [h]
  norm_num

/-- The form of `X` for `d + x dy` is `dx ∧ dy`, alone in degree two. -/
theorem isRealChernWeilForm_planeAt_X_eq :
    (connectionOfForm fun p : ℝ × ℝ =>
      p.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
        ).IsRealChernWeilForm (MvPolynomial.X ((), ()) : MvPolynomial (Unit × Unit) ℝ)
      (fun q _ => Function.update (0 : (q : ℕ) → (ℝ × ℝ) [⋀^Fin q]→L[ℝ] ℝ) 2
        (wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (1 : ℝ)) q) := by
  let e : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.finTwoProd ℝ
  refine (isRealChernWeilForm_connectionOfForm_iff
    (contDiff_planeAt (ContinuousLinearMap.id ℝ ℝ)) (isRealCurvatureTensor_planeAt _) e
    (Module.Basis.singleton Unit ℝ) _).2 ⟨fun X Y => ?_, fun q x => ?_⟩
  · have h : X * Y = Y * X := by
      ext i j
      simp [Matrix.mul_apply, mul_comm]
    rw [h]
  have hel : e.realEvenOfTwoForm (fun v w => (Module.Basis.singleton Unit ℝ).repr
      (wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ) ![v, w] (Module.Basis.singleton Unit ℝ ())) ()) =
      (1 : ℝ) • (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ (ℝ × ℝ)))).bilin
        (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) := by
    rw [← realEvenOfTwoForm_plane e]
    congr 1
    funext v w
    rw [wedgeSMul_apply]
    simp
  rw [MvPolynomial.aeval_X, hel, one_smul]
  change _ = ExteriorAlgebra.formComponent q
    (ExteriorAlgebra.ι ℝ (LinearMap.fst ℝ ℝ ℝ) * ExteriorAlgebra.ι ℝ (LinearMap.snd ℝ ℝ ℝ))
  rcases eq_or_ne q 2 with rfl | hq
  · ext v
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [Function.update_self]
    erw [ExteriorAlgebra.formComponent_two_ι_mul_ι, hv, wedgeSMul_apply]
    simp
  · rw [Function.update_of_ne hq, ExteriorAlgebra.formComponent_ι_mul_ι_of_ne hq]
    rfl

/-- The one-form `x₀ dx₁ + x₂ dx₃` on `ℝ⁴`, with values in the endomorphisms of `ℝ`. -/
def fourAt (p : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ →L[ℝ] ℝ :=
  p 0 • (ContinuousLinearMap.proj 1).smulRight (ContinuousLinearMap.id ℝ ℝ) +
    p 2 • (ContinuousLinearMap.proj 3).smulRight (ContinuousLinearMap.id ℝ ℝ)

theorem contDiff_fourAt : ContDiff ℝ ∞ fourAt := by
  unfold fourAt
  fun_prop

theorem fourAt_apply (p v : Fin 4 → ℝ) (z : ℝ) :
    fourAt p v z = (p 0 * v 1 + p 2 * v 3) * z := by
  simp [fourAt]
  ring

/-- The curvature `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` of `d + x₀ dx₁ + x₂ dx₃`. -/
def fourCurvature : (Fin 4 → ℝ) [⋀^Fin 2]→L[ℝ] (ℝ →L[ℝ] ℝ) :=
  wedgeSMul (ContinuousLinearMap.proj 0) (ContinuousLinearMap.proj 1)
      (ContinuousLinearMap.id ℝ ℝ) +
    wedgeSMul (ContinuousLinearMap.proj 2) (ContinuousLinearMap.proj 3)
      (ContinuousLinearMap.id ℝ ℝ)

theorem isRealCurvatureTensor_fourAt :
    (connectionOfForm fourAt).IsRealCurvatureTensor fun _ => fourCurvature := by
  refine (isRealCurvatureTensor_connectionOfForm_iff contDiff_fourAt _).2 fun x v w z => ?_
  have hd : ∀ v w : Fin 4 → ℝ,
      fderiv ℝ (fun y => fourAt y w z) x v = (v 0 * w 1 + v 2 * w 3) * z := by
    intro v w
    have h1 : (fun y => fourAt y w z) =
        ⇑((w 1 * z) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) +
          (w 3 * z) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2)) := by
      funext y
      simp [fourAt_apply]
      ring
    rw [h1, ContinuousLinearMap.fderiv]
    simp
    ring
  rw [hd v w, hd w v]
  simp only [fourCurvature]
  erw [ContinuousAlternatingMap.add_apply, wedgeSMul_apply, wedgeSMul_apply]
  simp [fourAt_apply]
  ring

/-- **Degree four.**  For `d + x₀ dx₁ + x₂ dx₃` on `ℝ⁴` the form of `X²` takes the value `2` on
the standard basis, and there is one. -/
theorem isRealChernWeilForm_fourAt_X_sq :
    (∃ η, (connectionOfForm fourAt).IsRealChernWeilForm
        (MvPolynomial.X ((), ()) ^ 2 : MvPolynomial (Unit × Unit) ℝ) η) ∧
      ∀ η, (connectionOfForm fourAt).IsRealChernWeilForm
          (MvPolynomial.X ((), ()) ^ 2 : MvPolynomial (Unit × Unit) ℝ) η →
        ∀ x, η 4 x (fun i => Pi.single i 1) = (2 : ℝ) := by
  have := contMDiffCovariantDerivative_connectionOfForm (n := ∞) contDiff_fourAt
  refine ⟨exists_isRealChernWeilForm isRealCurvatureTensor_fourAt (fun X Y => ?_)
    fun _ => Module.Basis.singleton Unit ℝ, fun η hη x => ?_⟩
  · have h : X * Y = Y * X := by
      ext i j
      simp [Matrix.mul_apply, mul_comm]
    rw [h]
  let e := Pi.basisFun ℝ (Fin 4)
  obtain ⟨-, h⟩ := (isRealChernWeilForm_connectionOfForm_iff contDiff_fourAt
    isRealCurvatureTensor_fourAt e (Module.Basis.singleton Unit ℝ) η).1 hη
  let p : Fin 4 → Module.Dual ℝ (Fin 4 → ℝ) := fun i => LinearMap.proj i
  let B := (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ (Fin 4 → ℝ)))).bilin
  have hel : e.realEvenOfTwoForm (fun v w => (Module.Basis.singleton Unit ℝ).repr
      (fourCurvature ![v, w] (Module.Basis.singleton Unit ℝ ())) ()) =
      B (p 0) (p 1) + B (p 2) (p 3) := by
    have h2 : (fun v w : Fin 4 → ℝ => (Module.Basis.singleton Unit ℝ).repr
        (fourCurvature ![v, w] (Module.Basis.singleton Unit ℝ ())) ()) = fun v w =>
        ∑ k : Fin 2, (1 : ℝ) * (![p 0, p 2] k v * ![p 1, p 3] k w -
          ![p 0, p 2] k w * ![p 1, p 3] k v) := by
      funext v w
      simp [fourCurvature, wedgeSMul_apply, p, Fin.sum_univ_two]
      ring
    have h3 : ∀ a b : Module.Dual ℝ (Fin 4 → ℝ),
        e.realEvenOfTwoForm (fun v w => a v * b w - a w * b v) = B a b := fun a b => by
      simpa only [one_mul, one_smul] using e.realEvenOfTwoForm_mul_wedge 1 a b
    rw [h2, e.realEvenOfTwoForm_sum_mul]
    simp [Fin.sum_univ_two, h3]
  have h4 := DFunLike.congr_fun (h 4 x) fun i => Pi.single i 1
  rw [map_pow, MvPolynomial.aeval_X] at h4
  rw [hel] at h4
  rw [bilin_add_bilin_sq, map_smul, AlternatingMap.smul_apply, formComponent_ιMulti] at h4
  have hdet : (Matrix.of fun i j : Fin 4 =>
      ![p 0, p 1, p 2, p 3] j (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p]
  erw [hdet, Matrix.det_one] at h4
  exact h4.trans (mul_one (2 : ℝ))

end Examples

section Invariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι] {cov₀ : CovariantDerivative I F V} {P : MvPolynomial (ι × ι) ℝ}

/-- **The class is an invariant of the bundle**: the form is closed, so that a class exists, and all
smooth connections have the same. -/
theorem existsUnique_isRealChernWeilClass (h₀ : ContMDiffCovariantDerivative cov₀ ∞)
    (hP : Matrix.IsInvariantPolynomial P) (s : ∀ x, Module.Basis ι ℝ (V x)) :
    ∃! c, ∀ cov : CovariantDerivative I F V, ContMDiffCovariantDerivative cov ∞ →
      cov.IsRealChernWeilClass P c := by
  obtain ⟨c, hc⟩ := exists_isRealChernWeilClass h₀ hP s
  exact ⟨c, fun _ h => hc.congr_connection h, fun c' hc' => (hc' cov₀ h₀).unique hc⟩

/-- Every smooth connection has one curvature tensor. -/
theorem existsUnique_isRealCurvatureTensor (h₀ : ContMDiffCovariantDerivative cov₀ ∞) :
    ∃! K, cov₀.IsRealCurvatureTensor K := by
  obtain ⟨K, hK⟩ := ChernWeil.exists_isCurvature (hasLeibniz cov₀) h₀
  exact ⟨K, (isRealCurvatureTensor_iff_isCurvature h₀).2 hK, fun K' hK' =>
    hK'.unique ((isRealCurvatureTensor_iff_isCurvature h₀).2 hK)⟩

end Invariance

section Torus

open Manifold Manifold.FlatTorus

/-- The trace of the square of a real matrix is an invariant polynomial. -/
theorem isInvariantPolynomial_trace_sq {ι : Type*} [Fintype ι] : Matrix.IsInvariantPolynomial
    (∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i) : MvPolynomial (ι × ι) ℝ) := by
  intro X Y
  have h : ∀ Z : Matrix ι ι ℝ, MvPolynomial.eval (fun ij : ι × ι => Z ij.1 ij.2)
      (∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i)) = (Z * Z).trace := fun Z => by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h, h, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc _ Y]

/-- **A real bundle with a non-zero class.**  The line bundle over the torus of dimension four with
`iR/2π = w = a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃` is a real bundle of rank two.  For `tr X²` its class in
degree four is `-8π² [w]²`, and this is not zero if `a b ≠ 0`. -/
theorem exists_isRealChernWeilClass_torus {a b : ℤ} (hab : a * b ≠ 0) :
    ∃ (L : HermitianLineConnection (𝓡 4) (FlatTorus 4)) (hL : L.HasCurvature (lineCurvature a b))
      (c : (q : ℕ) → deRhamCohomology (𝓡 4) (FlatTorus 4) q),
      IsRealChernWeilClass L.connection.toCovariantDerivative
        (∑ i : Fin 2, ∑ j : Fin 2, MvPolynomial.X (i, j) * MvPolynomial.X (j, i)) c ∧
      c 4 = Submodule.Quotient.mk (-(8 * Real.pi ^ 2) • hL.power 2) ∧ c 4 ≠ 0 := by
  obtain ⟨L, hL⟩ : ∃ L : HermitianLineConnection (𝓡 4) (FlatTorus 4),
    L.HasCurvature (lineCurvature a b) := ⟨_, hasCurvature_lineBundle a b⟩
  obtain ⟨c, hc⟩ := exists_isRealChernWeilClass L.connection.contMDiff
    isInvariantPolynomial_trace_sq fun x => (Complex.basisOneI : Module.Basis (Fin 2) ℝ ℂ)
  have h := HermitianLineConnection.realClass_eq hL hc
  have h0 : -(8 * Real.pi ^ 2) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))
  exact ⟨L, hL, c, hc, h, h.trans_ne (smul_ne_zero h0 (mk_power_two_ne_zero hL hab))⟩

end Torus

end

end CovariantDerivative
