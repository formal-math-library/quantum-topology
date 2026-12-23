/-
Integrals over configurations of products of forms depending polynomially on a parameter.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Products of factors along a polynomial family

A factor that depends polynomially on a parameter is a combination of fixed regular factors with
polynomial coefficients.  The integral of a product of such factors is a polynomial in the
parameter, and its derivative is the sum of the integrals with one factor differentiated.

* `BVBFV.PolynomialFactor`: the factors, with `BVBFV.PolynomialFactor.derivative`.
* `BVBFV.isConfigurationIntegrable_polynomialProduct`: the products are absolutely integrable.
* `BVBFV.exists_polynomial_configurationIntegral`: the integral is a polynomial.
* `BVBFV.hasDerivAt_configurationIntegral_polynomialProduct`: its derivative.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}

variable (n k m) in
/-- A factor depending polynomially on a parameter: a combination of factors of one degree. -/
structure PolynomialFactor (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] (N : Type)
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] where
  /-- The form degree. -/
  degree : ℕ
  /-- The number of terms. -/
  order : ℕ
  /-- The factors combined. -/
  term : Fin order → PointFactor n k m M N
  /-- They have the degree. -/
  degree_term : ∀ i, (term i).degree = degree
  /-- The coefficients. -/
  coeff : Fin order → Polynomial ℝ

variable {P : PolarisedManifold n} {G : GaugeData n P.M P.N}

namespace PolynomialFactor

/-- The derivative in the parameter. -/
def derivative (F : PolynomialFactor n k m P.M P.N) : PolynomialFactor n k m P.M P.N :=
  { F with coeff := fun i => Polynomial.derivative (F.coeff i) }

/-- A factor which does not depend on the parameter. -/
def const (j : PointFactor n k m P.M P.N) : PolynomialFactor n k m P.M P.N where
  degree := j.degree
  order := 1
  term _ := j
  degree_term _ := rfl
  coeff _ := 1

/-- The terms are regular. -/
def IsRegular (F : PolynomialFactor n k m P.M P.N) : Prop :=
  ∀ i, (F.term i).IsRegular

variable (G) in
/-- The value at a configuration and a parameter. -/
def form (t : ℝ) (x : Fin k → P.M) (y : Fin m → P.N) (F : PolynomialFactor n k m P.M P.N) :
    ConfigurationVector n k m [⋀^Fin F.degree]→L[ℝ] ℝ :=
  ∑ i, (F.coeff i).eval t • castDegree (F.degree_term i) ((F.term i).value G x y)

variable (G) in
/-- The value as a homogeneous form. -/
def hom (t : ℝ) (x : Fin k → P.M) (y : Fin m → P.N) (F : PolynomialFactor n k m P.M P.N) :
    HomForm (ConfigurationVector n k m) :=
  ⟨F.degree, F.form G t x y⟩

/-- The value of a factor which does not depend on the parameter. -/
theorem hom_const (t : ℝ) (x : Fin k → P.M) (y : Fin m → P.N)
    (j : PointFactor n k m P.M P.N) :
    (const j).hom G t x y = ⟨j.degree, j.value G x y⟩ := by
  refine congrArg (Sigma.mk j.degree) ?_
  refine (Fin.sum_univ_one _).trans ?_
  simp only [const, Polynomial.eval_one]
  exact one_smul ℝ _

/-- The derivative of a regular factor is regular. -/
theorem IsRegular.derivative {F : PolynomialFactor n k m P.M P.N} (hF : F.IsRegular) :
    F.derivative.IsRegular :=
  hF

end PolynomialFactor

/-- A form with renamed degree is the same homogeneous form. -/
theorem sigma_castDegree {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p q : ℕ}
    (h : p = q) (a : V [⋀^Fin p]→L[ℝ] ℝ) : (⟨q, castDegree h a⟩ : HomForm V) = ⟨p, a⟩ := by
  subst h
  rfl

/-- A polynomial factor in a product is the combination of the products with its terms. -/
theorem wedgeValue_polynomialFactor (pre post : List (HomForm (ConfigurationVector n k m)))
    (F : PolynomialFactor n k m P.M P.N) (t : ℝ) (x : Fin k → P.M) (y : Fin m → P.N) {N : ℕ}
    (w : Fin N → ConfigurationVector n k m) :
    wedgeValue (pre ++ F.hom G t x y :: post) w = ∑ i, (F.coeff i).eval t *
      wedgeValue (pre ++ ⟨(F.term i).degree, (F.term i).value G x y⟩ :: post) w := by
  rw [PolynomialFactor.hom, PolynomialFactor.form, wedgeValue_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wedgeValue_smul, sigma_castDegree]

/-- A product of polynomial factors is a combination of fixed regular products with polynomial
coefficients, and so is its derivative in the parameter, factor by factor. -/
theorem exists_polynomialProduct_expansion (L : List (PolynomialFactor n k m P.M P.N))
    (hL : ∀ F ∈ L, F.IsRegular) :
    ∀ pre : List (PointFactor n k m P.M P.N), (∀ j ∈ pre, j.IsRegular) →
      ∃ (κ : Type) (_ : Fintype κ) (p : κ → Polynomial ℝ)
        (C : κ → List (PointFactor n k m P.M P.N)), (∀ c, ∀ j ∈ C c, j.IsRegular) ∧
        ∀ (t : ℝ) (x : Fin k → P.M) (y : Fin m → P.N) (N : ℕ)
          (w : Fin N → ConfigurationVector n k m),
          wedgeValue ((pre.map fun j => (⟨j.degree, j.value G x y⟩ :
              HomForm (ConfigurationVector n k m))) ++
                L.map (PolynomialFactor.hom G t x y)) w =
            (∑ c, (p c).eval t * wedgeValue ((C c).map fun j => (⟨j.degree, j.value G x y⟩ :
              HomForm (ConfigurationVector n k m))) w) ∧
          (∑ c, (Polynomial.derivative (p c)).eval t *
              wedgeValue ((C c).map fun j => (⟨j.degree, j.value G x y⟩ :
                HomForm (ConfigurationVector n k m))) w) =
            ∑ i : Fin L.length, wedgeValue ((pre.map fun j => (⟨j.degree, j.value G x y⟩ :
              HomForm (ConfigurationVector n k m))) ++
                (L.set i (L.get i).derivative).map (PolynomialFactor.hom G t x y)) w := by
  induction L with
  | nil =>
    intro pre hpre
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => pre, fun _ => hpre, fun t x y N w => ?_⟩
    simp
  | cons F L ih =>
    intro pre hpre
    have hterm : ∀ i, ∀ j ∈ pre ++ [F.term i], j.IsRegular := fun i j hj => by
      rcases List.mem_append.1 hj with h | h
      · exact hpre j h
      · exact (List.mem_singleton.1 h) ▸ hL F List.mem_cons_self i
    choose κ hκ p C hC hexp using fun i =>
      ih (fun F' hF' => hL F' (List.mem_cons_of_mem F hF')) (pre ++ [F.term i]) (hterm i)
    refine ⟨Σ i, κ i, inferInstance, fun c => F.coeff c.1 * p c.1 c.2, fun c => C c.1 c.2,
      fun c => hC c.1 c.2, fun t x y N w => ?_⟩
    have hval := fun i => (hexp i t x y N w).1
    have hder := fun i => (hexp i t x y N w).2
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append] at hval hder
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, wedgeValue_polynomialFactor, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hval i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [Polynomial.eval_mul, mul_assoc]
    · rw [Fintype.sum_sigma]
      simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hder, ← hval]
      refine (Eq.trans ?_ (Fin.sum_univ_succ _).symm)
      simp only [List.get_cons_zero, Fin.val_zero, List.set_cons_zero, Fin.val_succ,
        List.set_cons_succ, List.get_cons_succ', List.map_cons, wedgeValue_polynomialFactor,
        PolynomialFactor.derivative]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L.length)))]

variable (G) in
/-- A product of polynomial factors as a top form on configurations. -/
abbrev polynomialProduct (L : List (PolynomialFactor n k m P.M P.N)) (t : ℝ) (x : Fin k → P.M)
    (y : Fin m → P.N) (w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) : ℂ :=
  (wedgeValue (L.map (PolynomialFactor.hom G t x y)) w : ℂ)

variable {L : List (PolynomialFactor n k m P.M P.N)}

/-- **A product of polynomial factors is absolutely integrable.** -/
theorem isConfigurationIntegrable_polynomialProduct (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hL : ∀ F ∈ L, F.IsRegular) (t : ℝ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (polynomialProduct G L t) := by
  obtain ⟨κ, _, p, C, hC, hexp⟩ := exists_polynomialProduct_expansion (G := G) L hL [] (by simp)
  have h := (configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation)
    (Finset.univ : Finset κ) _ fun c _ =>
      isConfigurationIntegrable_regular hincl heta (C c) (hC c) (((p c).eval t : ℝ) : ℂ)).1
  refine Eq.mp (congrArg _ (funext fun x => funext fun y => funext fun w => ?_)) h
  have he := (hexp t x y _ w).1
  simp only [List.map_nil, List.nil_append] at he
  rw [polynomialProduct, he, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]

/-- **The integral of a product of polynomial factors is a polynomial** in the parameter, whose
derivative is the sum of the integrals with one factor differentiated. -/
theorem exists_polynomial_configurationIntegral (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hL : ∀ F ∈ L, F.IsRegular) :
    ∃ p : Polynomial ℂ, ∀ t : ℝ,
      configurationIntegral P.orientation P.boundaryOrientation (polynomialProduct G L t) =
          p.eval (t : ℂ) ∧
        ∑ i : Fin L.length, configurationIntegral P.orientation P.boundaryOrientation
            (polynomialProduct G (L.set i (L.get i).derivative) t) =
          (Polynomial.derivative p).eval (t : ℂ) := by
  obtain ⟨κ, _, p, C, hC, hexp⟩ := exists_polynomialProduct_expansion (G := G) L hL [] (by simp)
  set I : κ → ℂ := fun c => configurationIntegral P.orientation P.boundaryOrientation
    fun x y w => (wedgeValue ((C c).map fun j => (⟨j.degree, j.value G x y⟩ :
      HomForm (ConfigurationVector n k m))) w : ℂ)
  refine ⟨∑ c, (p c).map Complex.ofRealHom * Polynomial.C (I c), fun t => ?_⟩
  have hev : ∀ q : Polynomial ℝ, (q.map Complex.ofRealHom).eval (t : ℂ) = ((q.eval t : ℝ) : ℂ) :=
    fun q => by
      rw [← Complex.ofRealHom_eq_coe t, Polynomial.eval_map_apply]
      rfl
  have hint : ∀ q : κ → Polynomial ℝ,
      configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        ∑ c, (((q c).eval t : ℝ) : ℂ) * (wedgeValue ((C c).map fun j =>
          (⟨j.degree, j.value G x y⟩ : HomForm (ConfigurationVector n k m))) w : ℂ)) =
        ∑ c, (((q c).eval t : ℝ) : ℂ) * I c := fun q => by
    rw [(configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation)
      (Finset.univ : Finset κ) _ fun c _ =>
        isConfigurationIntegrable_regular hincl heta (C c) (hC c) (((q c).eval t : ℝ) : ℂ)).2]
    exact Finset.sum_congr rfl fun c _ =>
      configurationIntegral_mul_left P.orientation P.boundaryOrientation _ _
  have hset : ∀ i : Fin L.length, ∀ F ∈ L.set i (L.get i).derivative, F.IsRegular :=
    fun i F hF => by
      rcases List.mem_or_eq_of_mem_set hF with h | h
      · exact hL F h
      · exact h ▸ (hL _ (List.get_mem _ _)).derivative
  simp only [Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_C,
    mul_zero, add_zero, Polynomial.derivative_map, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, hev]
  refine ⟨?_, ?_⟩
  · rw [← hint p]
    refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
    have he := (hexp t x y _ w).1
    simp only [List.map_nil, List.nil_append] at he
    rw [polynomialProduct, he, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
  · rw [← hint fun c => Polynomial.derivative (p c),
      ← (configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation)
        (Finset.univ : Finset (Fin L.length)) _ fun i _ =>
          isConfigurationIntegrable_polynomialProduct hincl heta (hset i) t).2]
    refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
    have he := (hexp t x y _ w).2
    simp only [List.map_nil, List.nil_append] at he
    simp only [polynomialProduct, ← Complex.ofReal_mul, ← Complex.ofReal_sum, he]

/-- **The derivative of the integral along a polynomial family.** -/
theorem hasDerivAt_configurationIntegral_polynomialProduct (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hL : ∀ F ∈ L, F.IsRegular) (t : ℝ) :
    HasDerivAt (fun t : ℝ => configurationIntegral P.orientation P.boundaryOrientation
        (polynomialProduct G L t))
      (∑ i : Fin L.length, configurationIntegral P.orientation P.boundaryOrientation
        (polynomialProduct G (L.set i (L.get i).derivative) t)) t := by
  obtain ⟨p, hp⟩ := exists_polynomial_configurationIntegral hincl heta hL
  rw [(hp t).2, funext fun s => (hp s).1]
  exact (p.hasDerivAt (t : ℂ)).comp_ofReal

end BVBFV
