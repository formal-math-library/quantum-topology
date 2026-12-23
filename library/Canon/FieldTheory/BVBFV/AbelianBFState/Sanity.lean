import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.FieldTheory.BVBFV.DistributionalFunctional.Sanity
import Canon.FieldTheory.BVBFV.TorsionHalfDensity.Sanity
import Canon.Lemmas.SharedLemmasB.AbelianMaster
import Canon.Lemmas.FieldTheory.BVBFV.CircleKernel
import Canon.Lemmas.FieldTheory.BVBFV.CircleSolution
import Canon.Lemmas.FieldTheory.BVBFV.ConjugatePair
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.GaugeFixingChange
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Transitive
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.MasterPair
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.MasterPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Glued.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Value
import Canon.Lemmas.FieldTheory.BVBFV.IntervalAction
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.StateSpace
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheory.BVBFV.State.Action
import Canon.Lemmas.FieldTheory.BVBFV.State.Distributional
import Canon.Lemmas.FieldTheory.BVBFV.State.MasterEquation
import Canon.Lemmas.FurtherNotions.BVBFV.IntervalStates
import Canon.Lemmas.FurtherNotions.BVBFV.MasterOperator
import Canon.Lemmas.FurtherNotions.BVBFV.StateOperator
import Canon.FieldTheory.BVBFV.AbelianBF.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Glued.ActionQuadratic

/-!
# Tests for states of abelian BF theory

A functional of the residual fields alone is distributional, so a half-density times the constant
is a state, as is one times the value of a field at a point, and not one times a discontinuous
functional.  It solves the master equation and a product of two conjugate coordinates does not: its
image is `ħ²` times the constant, which is therefore exact.  Equivalent states agree up to one
sign in every degree but zero, and without residual fields on the interval exactly up to one sign.
The perturbative state begins with `T` and `(i / ħ) T S`, and scales as a half-density; on a surface
with its boundary in the `A`-representation it is `T exp (i b ∮ 𝔸 / ħ)` in the residual constant `b`
and `𝔸`.  At most one functional is the state with the torsion half-density as prefactor, on the
interval exactly one; it is neither zero nor twice itself, and on the interval it is not constant.

For odd symplectic residual fields the operator of the equation takes states to states and exact
states solve the equation; equivalence is transitive and preserves states and solutions.  The states
of two gauge fixings are equivalent.  A quadratic action gives a
solution exactly when it satisfies the classical equation.  Two states paired along a common
boundary give a solution of the same form.  The modified quantum master equation of a theory without
interaction has the same solutions.

On the interval the states are computed: `exp (i 𝔹 (1) 𝔸 (0) / ħ)` with one end in each
representation, and with two equal ends the phase of `T_M` times an exponential in which the
residual constant pairs with `𝔹 (1) - 𝔹 (0)` or `𝔸 (0) - 𝔸 (1)`.  A half-density solves the equation
as soon as it does in one basis, and fibre BV integrals of solutions are solutions.
-/

noncomputable section

namespace BVBFV.AbelianBFStateSanity

open Module ConjugatePair IntervalAction
open scoped Manifold ContDiff Nat

set_option maxSynthPendingDepth 3

variable {n : ℕ} {P : PolarisedManifold n}
  {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-! ### States -/

/-- Zero is a state. -/
theorem isState_zero :
    IsState (0 : GradedBasis V → List (fields P V).Point → ℂ) :=
  ⟨fun e e' => by simp, fun _ => isDistributional_zero⟩

theorem real_smul_one (r : ℝ) :
    (r • one : List (fields P V).Point → ℂ) = (r : ℂ) • one := by
  funext l; simp [Complex.real_smul]

/-- A half-density times the constant one is a state. -/
theorem isState_weight :
    IsState fun e : GradedBasis (pair 0) =>
      weight 0 e • (one : List (fields P (pair 0)).Point → ℂ) := by
  refine ⟨isHalfDensity_weight _, fun e => ?_⟩
  show IsDistributional (weight 0 e • one : List (fields P (pair 0)).Point → ℂ)
  rw [real_smul_one]
  exact (isRegular_smul_one _).isDistributional

/-- A constant that is not zero is distributional but is no state of the pair. -/
theorem not_isState_constant :
    ¬ IsState fun _ : GradedBasis (pair 0) => (one : List (fields ends (pair 0)).Point → ℂ) := by
  intro h
  let doubled : GradedBasis (pair 0) := fun g =>
    (standard 0 g).unitsSMul fun _ => if g = 0 then Units.mk0 2 two_ne_zero else 1
  have hdet : ∀ g, (standard 0 g).det (doubled g) = (if g = 0 then (2 : ℝ) else 1) ^ dim 0 g := by
    intro g
    rw [Basis.det_apply, show (standard 0 g).toMatrix (doubled g) =
      Matrix.diagonal fun _ => if g = 0 then (2 : ℝ) else 1 from ?_, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, finrank_fin_fun]
    ext i j
    rw [Basis.toMatrix_apply, Matrix.diagonal_apply]
    simp only [doubled, Basis.unitsSMul_apply, Units.smul_def, map_smul, Finsupp.smul_apply,
      smul_eq_mul, Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp_all
  have h1 := congrArg Complex.re (congrFun (h.1 (standard 0) doubled) [])
  rw [berezinian_eq, hdet, hdet] at h1
  norm_num [dim, one, Complex.real_smul] at h1
  have h2 : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- A half-density times a functional that is not multilinear is no state. -/
theorem not_isState_of_not_formal :
    ¬ IsState fun e : GradedBasis (pair 0) =>
      weight 0 e • fun _ : List (fields ends (pair 0)).Point => (1 : ℂ) := by
  intro h
  have h1 := (h.2 (standard 0)).1.1 [] [] (Sum.inl ⟨0⟩) (0 : pair 0 0) (0 : pair 0 0)
  norm_num [weight_standard] at h1

open DiscModel in
/-- **A half-density times a linear functional that is not continuous is no state.** -/
theorem not_isState_unbounded :
    ∃ g : formsOn disc disc.aPart 0 →ₗ[ℝ] ℂ,
      ¬ IsState fun e : GradedBasis (pair 0) =>
        weight 0 e • singleField (pair 0) (Sum.inl 0 : (boundaryFields disc).Index) g := by
  obtain ⟨g, hg⟩ := exists_unbounded_functional
  refine ⟨g, fun h => ?_⟩
  have h1 := ((h.2 (standard 0)).2 0 []).1 expField tendstoUniformlyOn_expField
  have h2 : (fun j => (weight 0 (standard 0) •
      singleField (pair 0) (Sum.inl 0 : (boundaryFields disc).Index) g)
        [⟨Sum.inr (Sum.inl 0), expField j⟩]) = fun _ => 1 := funext fun j => by
    rw [weight_standard, one_smul]
    exact (singleField_self (V := pair 0)
      (j := (Sum.inl 0 : (boundaryFields disc).Index)) g _).trans
      (hg j)
  rw [h2] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

open DiscModel in
/-- A half-density times the value of a field at a point, a distributional kernel, is a state. -/
theorem isState_pointValue (c : disc.N) :
    IsState fun e : GradedBasis (pair 0) =>
      weight 0 e • singleField (pair 0) (Sum.inl 0 : (boundaryFields disc).Index)
        (jetValue disc c 0 ![]) := by
  refine ⟨fun e e' => ?_, fun e => ?_⟩
  · simp only [weight_eq e e', smul_smul]
  · exact (show ∀ {f : List (fields disc (pair 0)).Point → ℂ}, IsDistributional f →
        IsDistributional (weight 0 e • f) from fun {f} hf => by
      rw [← smul_one_smul ℂ (weight 0 e) f]
      exact hf.smul _) (DistributionalFunctionalSanity.isDistributional_jetValue c 0 ![])

/-! ### The master equation -/

/-- The constant half-density solves the equation. -/
theorem solves_weight (ħ : ℝ) :
    SolvesMasterEquation (form 0) ħ
      fun e : GradedBasis (pair 0) => weight 0 e • (one : List (fields P (pair 0)).Point → ℂ) := by
  intro e
  have h : IsResidual (weight 0 e • one : List (fields P (pair 0)).Point → ℂ) :=
    fun pre post i β => by simp [isResidual_one pre post i β]
  rw [quantumOperator, boundaryOperator_of_isResidual ħ h, add_zero]
  funext l
  simp [laplacian, one]

/-- The product of two conjugate coordinates is annihilated by `Ω` but is no solution. -/
theorem not_solves_dualPair {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ SolvesMasterEquation (form 0) ħ
      fun e : GradedBasis (pair 0) => dualPair (P := ends) 0 (weight 0 e) := by
  intro h
  have h1 := congrFun (h (standard 0)) []
  simp [quantumOperator_dualPair, one, weight_standard, hħ] at h1

/-- On a planar surface a linear function of the one-form part of `𝔹` is completed to a solution by
a product with two conjugate coordinates: the two terms of the equation cancel. -/
theorem solves_circle {ħ : ℝ} (hħ : ħ ≠ 0) :
    SolvesMasterEquation (form 0) ħ fun e : GradedBasis (pair 0) =>
      (weight 0 e : ℂ) • CircleSolution.combination (-(Complex.I / ħ)) := by
  intro e
  rw [quantumOperator_smul (isOddSymplectic_form 0), CircleSolution.quantumOperator_solution hħ,
    smul_zero]

/-- The operator of the equation is linear when the residual fields are odd symplectic. -/
theorem quantumOperator_smul_add {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) (ħ : ℝ)
    (c : ℂ) (f g : List (fields P V).Point → ℂ) :
    quantumOperator b ħ (c • f + g) = c • quantumOperator b ħ f + quantumOperator b ħ g :=
  BVBFV.quantumOperator_smul_add hb c f g

/-- **The equation does not depend on the basis**: a half-density that satisfies it in one graded
basis is a solution. -/
theorem solves_of_apply {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) {ħ : ℝ}
    {Ψ : GradedBasis V → List (fields P V).Point → ℂ} (hΨ : IsHalfDensity Ψ) {e : GradedBasis V}
    (h : quantumOperator b ħ (Ψ e) = 0) : SolvesMasterEquation b ħ Ψ := fun e' => by
  rw [hΨ e e', ← Complex.coe_smul, quantumOperator_smul hb, h, smul_zero]

/-- **The operator of the equation takes states to states.** -/
theorem isState_quantumOperator {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) (ħ : ℝ)
    {Ψ : GradedBasis V → List (fields P V).Point → ℂ} (hΨ : IsState Ψ) :
    IsState fun e => quantumOperator b ħ (Ψ e) :=
  FurtherNotions.BVBFV.isState_quantumOperator hb ħ hΨ

/-- **An exact state solves the master equation**: `(ħ²Δ + Ω)² = 0`. -/
theorem solves_exact {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) (ħ : ℝ)
    {χ : GradedBasis V → List (fields P V).Point → ℂ} (hχ : IsState χ) :
    SolvesMasterEquation b ħ fun e => quantumOperator b ħ (χ e) := fun e =>
  FurtherNotions.BVBFV.quantumOperator_quantumOperator hb ħ (hχ.2 e).1

/-- **The fibre BV integral of a solution is a solution**: states of more residual fields are pushed
forward to states of fewer. -/
theorem solves_of_isBVPushforward {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
    {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b)
    {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ} (hb₀ : IsOddSymplectic b₀) {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y) {L : ∀ g, Submodule ℝ (V g)}
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) {ħ : ℝ} (hħ : 0 < ħ)
    {T : GradedBasis V → ℂ} {S : List (fields P V).Point → ℂ}
    (hS : S ∈ formalFunctions (fields P V) ℂ) (hdeg : HasDegree 0 S)
    (h2 : ∀ l, l.length ≠ 2 → S l = 0) {Q : ∀ g h, V g → V h → ℝ}
    (hQ : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      S [leftPoint _ x, leftPoint _ y] = Complex.I / ħ * (Q g h x y : ℂ))
    (hnd : ∀ g, ∀ x ∈ L g, (∀ h, ∀ w ∈ L h, Q g h x w = 0) → x = 0)
    {Ψ₀ : GradedBasis V₀ → List (fields P V₀).Point → ℂ}
    (h : IsBVPushforward b Φ L Q (√ħ : ℂ) (fun e => T e • exponential S (h2 [] (by simp))) Ψ₀)
    (hΨ : SolvesMasterEquation b ħ fun e => T e • exponential S (h2 [] (by simp))) :
    SolvesMasterEquation b₀ ħ Ψ₀ := by
  have h1 : ∀ e, T e • exponential S (h2 [] (by simp)) = T e • exp S := fun e => by
    rw [exponential_eq_exp]
  obtain ⟨Ψ₁, h'⟩ := exists_isPushforward_exp hb hb₀ hΦ hL hħ.ne' hS hdeg h2 hQ hnd
    h.2.2.2.2.1 h.2.2.2.2.2.1 T h1
  obtain rfl := h.unique (h'.isBVPushforward hħ)
  have h3 : ∀ e, T e • exponential S (h2 [] (by simp)) = T e • mul (exp S) one := fun e => by
    rw [mul_one', h1]
  simp only [h3] at h' hΨ
  exact .of_isPushforward hb hb₀ hΦ hL hħ.ne' hS hdeg h2 hQ (n := 0) one_mem (fun l hl => by
    cases l <;> simp_all [one]) h' hΨ

/-- **The equation for an effective action**: a non-zero half-density times `exp (i S / ħ)`, with a
quadratic `S` of degree zero, solves it exactly when `(S, S) / 2` is, up to the sign of `Ω`, the
derivative of `S` along the differential of the boundary fields. -/
theorem solves_exponential_iff {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b)
    {ħ : ℝ} (hħ : ħ ≠ 0) {T : GradedBasis V → ℂ} (hT : ∃ e, T e ≠ 0)
    {S : List (fields P V).Point → ℂ} (hf : S ∈ formalFunctions _ ℂ)
    (h2 : ∀ l, l.length ≠ 2 → S l = 0) (hS : HasDegree 0 S) :
    SolvesMasterEquation b ħ (fun e =>
        T e • exponential ((Complex.I / ħ) • S) (by simp [h2 [] (by simp)])) ↔
      ∀ x y, 2⁻¹ * derivativePairing b (fun _ v => S [leftPoint (boundaryFields P) v, x])
        (fun _ v => S [leftPoint (boundaryFields P) v, y]) +
          (-1) ^ (n + 1) * (boundaryVectorField P).derivation S [x, y] = 0 := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [← linear_boundaryDerivative, GradedMap.derivation_linear _ hf, exponential_eq_exp]
  have h1 : SolvesMasterEquation b ħ (fun e => T e • exp ((Complex.I / ħ) • S)) ↔
      quantumOperator b ħ (exp ((Complex.I / ħ) • S)) = 0 := by
    refine ⟨fun h => ?_, fun h e => by rw [quantumOperator_smul hb, h, smul_zero]⟩
    obtain ⟨e, he⟩ := hT
    have h3 := h e
    rw [quantumOperator_smul hb] at h3
    exact (smul_eq_zero.1 h3).resolve_left he
  rw [h1, quantumOperator_exp_eq_zero_iff hb (Submodule.smul_mem _ _ hf)
    (fun l hl => by simp [h2 l hl]) (hS.smul _)]
  refine forall₂_congr fun x y => ?_
  have hd : derivativePairing b
      (fun _ v => ((Complex.I / (ħ : ℂ)) • S) [leftPoint (boundaryFields P) v, x])
      (fun _ v => ((Complex.I / (ħ : ℂ)) • S) [leftPoint (boundaryFields P) v, y]) =
        (Complex.I / ħ) ^ 2 • derivativePairing b (fun _ v => S [leftPoint (boundaryFields P) v, x])
          (fun _ v => S [leftPoint (boundaryFields P) v, y]) := by
    simp only [derivativePairing, smul_finsum]
    refine finsum_congr fun g => finsum_congr fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [quadraticMasterPair, hd, derivation_smul, boundaryCoeff, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  field_simp
  rw [Complex.I_sq, neg_one_mul, mul_zero, neg_eq_zero]

/-! ### Equivalence -/

theorem quantumOperator_zero (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ) :
    quantumOperator b ħ (0 : List (fields P V).Point → ℂ) = 0 := by
  have h : laplacian b (0 : List (fields P V).Point → ℂ) = 0 := by funext l; simp [laplacian]
  simp [quantumOperator, h,
    boundaryOperator_of_isResidual ħ (f := (0 : List (fields P V).Point → ℂ)) fun _ _ _ _ => rfl]

/-- A state is equivalent to itself and to its negative. -/
theorem areEquivalent_self_neg (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ)
    (Ψ : GradedBasis V → List (fields P V).Point → ℂ) :
    AreEquivalent b ħ Ψ Ψ ∧ AreEquivalent b ħ Ψ (-Ψ) :=
  ⟨⟨1, Or.inl rfl, 0, isState_zero, fun _ _ _ => rfl, fun e => by simp [quantumOperator_zero]⟩,
    ⟨-1, Or.inr rfl, 0, isState_zero, fun _ _ _ => rfl, fun e => by
      simp [quantumOperator_zero]⟩⟩

theorem quantumOperator_neg (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ)
    (f : List (fields P V).Point → ℂ) :
    quantumOperator b ħ (-f) = -quantumOperator b ħ f := by
  have hd : (boundaryVectorField P).derivation (-f) = -(boundaryVectorField P).derivation f := by
    have h := (boundaryVectorField (V := V) P).derivation_smul_add (-2 : ℂ) f f
    rwa [show (-2 : ℂ) • f + f = -f by module, show (-2 : ℂ) • (boundaryVectorField P).derivation f +
      (boundaryVectorField P).derivation f = -(boundaryVectorField P).derivation f by module] at h
  have hl : laplacian b (-f) = -laplacian b f := by
    funext l; simp [laplacian, finsum_neg_distrib]
  simp only [quantumOperator, abelianBoundaryOperator, hd, hl, smul_neg, neg_add]

/-- Equivalence is symmetric. -/
theorem areEquivalent_symm (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ)
    {Ψ Ψ' : GradedBasis V → List (fields P V).Point → ℂ} (h : AreEquivalent b ħ Ψ Ψ') :
    AreEquivalent b ħ Ψ' Ψ := by
  obtain ⟨ε, hε, χ, hstate, hdeg, hχ⟩ := h
  rcases hε with rfl | rfl
  · refine ⟨1, Or.inl rfl, -χ, ⟨fun e e' => ?_, fun e => by simpa using (hstate.2 e).smul (-1)⟩,
      fun e l hl => by simp [hdeg e l hl], fun e => ?_⟩
    · simp only [Pi.neg_apply, hstate.1 e e', smul_neg]
    · rw [Pi.neg_apply, quantumOperator_neg, ← hχ e]; simp
  · refine ⟨-1, Or.inr rfl, χ, hstate, hdeg, fun e => ?_⟩
    rw [← hχ e]; simp [add_comm]

/-- **Equivalence is transitive** when the residual fields are odd symplectic. -/
theorem areEquivalent_trans {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) {ħ : ℝ}
    {Ψ Ψ' Ψ'' : GradedBasis V → List (fields P V).Point → ℂ} (h : AreEquivalent b ħ Ψ Ψ')
    (h' : AreEquivalent b ħ Ψ' Ψ'') : AreEquivalent b ħ Ψ Ψ'' :=
  h.trans hb h'

/-- **A state equivalent to a solution of the master equation is a solution.** -/
theorem solves_of_areEquivalent {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) {ħ : ℝ}
    {Ψ Ψ' : GradedBasis V → List (fields P V).Point → ℂ} (h : AreEquivalent b ħ Ψ Ψ')
    (hΨ : SolvesMasterEquation b ħ Ψ) : SolvesMasterEquation b ħ Ψ' := by
  obtain ⟨ε, -, χ, hχ, -, heq⟩ := h
  intro e
  rw [show Ψ' e = ε • Ψ e + quantumOperator b ħ (χ e) from eq_add_of_sub_eq' (heq e),
    quantumOperator_smul_add hb, hΨ e, smul_zero, zero_add]
  exact solves_exact hb ħ hχ e

/-- **What is equivalent to a state is a state.** -/
theorem isState_of_areEquivalent {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) {ħ : ℝ}
    {Ψ Ψ' : GradedBasis V → List (fields P V).Point → ℂ} (h : AreEquivalent b ħ Ψ Ψ')
    (hΨ : IsState Ψ) : IsState Ψ' := by
  obtain ⟨ε, -, χ, hχ, -, heq⟩ := h
  have hΩ := isState_quantumOperator hb ħ hχ
  rw [show Ψ' = fun e => ε • Ψ e + quantumOperator b ħ (χ e) from
    funext fun e => eq_add_of_sub_eq' (heq e)]
  exact ⟨fun e e' => by simp only [hΨ.1 e e', hΩ.1 e e', smul_add, smul_comm ε],
    fun e => ((hΨ.2 e).smul ε).add (hΩ.2 e)⟩

/-- The constant half-density is exact, so equivalent to zero. -/
theorem areEquivalent_zero_weight {ħ : ℝ} (hħ : ħ ≠ 0) :
    AreEquivalent (form 0) ħ 0
      fun e : GradedBasis (pair 0) =>
        weight 0 e • (one : List (fields P (pair 0)).Point → ℂ) := by
  refine ⟨1, Or.inl rfl, fun e => dualPair 0 ((weight 0 e : ℂ) / (ħ ^ 2 : ℝ)),
    ⟨fun e e' => ?_, fun e =>
      (isRegular_of_isResidual (dualPair_mem 0 _) (isResidual_dualPair 0 _)).isDistributional⟩,
    fun e => hasDegree_dualPair 0 _, fun e => ?_⟩
  · funext l
    have hw : (weight 0 e' : ℂ) =
        ((|berezinian e e'| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * weight 0 e := by
      exact_mod_cast weight_eq e e'
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> simp [dualPair, Complex.real_smul]
    rw [hw]; ring_nf
  · rw [quantumOperator_dualPair, mul_div_cancel₀ _ (by exact_mod_cast pow_ne_zero 2 hħ)]
    funext l
    simp [Complex.real_smul]

/-- For one pair on a surface an exact state ties its part without residual fields to the part in
both coordinates: the two terms of `ħ²Δ + Ω` enter with the same `ħ`. -/
theorem relation_of_areEquivalent_zero {P : PolarisedManifold 1} {ħ : ℝ}
    {Ψ : GradedBasis (pair 0) → List (fields P (pair 0)).Point → ℂ}
    (h : AreEquivalent (form 0) ħ 0 Ψ) (e : GradedBasis (pair 0)) (α : formsOn P P.aPart 0) :
    (ħ : ℂ) * Ψ e [CircleKernel.unitPoint P (-1), CircleKernel.unitPoint P 0,
        ⟨Sum.inr (Sum.inl 0), α⟩] =
      Complex.I * Ψ e [CircleKernel.dPoint α] := by
  obtain ⟨ε, -, χ, hstate, -, hχ⟩ := h
  have h1 : Ψ e = quantumOperator (form 0) ħ (χ e) := by simpa using hχ e
  rw [h1, CircleKernel.quantumOperator_unitPoints (hstate.2 e).1,
    CircleKernel.quantumOperator_dPoint (hstate.2 e).1]
  ring

/-- Exact terms have degree zero: in every other degree equivalent states agree up to the sign. -/
theorem eq_of_areEquivalent (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ)
    {Ψ Ψ' : GradedBasis V → List (fields P V).Point → ℂ} (h : AreEquivalent b ħ Ψ Ψ') :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ e l, (fields P V).listDegree l ≠ 0 → Ψ' e l = ε * Ψ e l := by
  obtain ⟨ε, hε, χ, hstate, hdeg, hχ⟩ := h
  refine ⟨ε, hε, fun e l hl => ?_⟩
  have hΩ : abelianBoundaryOperator P ħ (χ e) l = 0 := by
    rw [abelianBoundaryOperator_eq P ħ (hstate.2 e).1, Pi.smul_apply,
      hasDegree_derivation (boundaryDerivative P) (hdeg e) l (by simpa using hl), smul_zero]
  have hΔ : laplacian b (χ e) l = 0 := by
    have h0 : ∀ (g : ℤ) (v : V g) (w : V (-1 - g)),
        χ e (leftPoint (boundaryFields P) w :: leftPoint (boundaryFields P) v :: l) = 0 := by
      intro g v w
      refine hdeg e _ ?_
      simp only [GradedSpace.listDegree, List.map_cons, List.sum_cons] at hl ⊢
      show (-1 - g) + (g + _) ≠ -1
      intro h
      exact hl (by linarith)
    simp [laplacian, h0]
  have h1 := congrFun (hχ e) l
  simpa [quantumOperator, hΔ, hΩ, sub_eq_zero] using h1

/-- On the interval without residual fields exact terms vanish: equivalence is equality up to
sign. -/
theorem eq_or_eq_neg_of_areEquivalent (b : ∀ g h, noFields g →ₗ[ℝ] noFields h →ₗ[ℝ] ℝ) (ħ : ℝ)
    {Ψ Ψ' : GradedBasis noFields → List (fields ends noFields).Point → ℂ}
    (h : AreEquivalent b ħ Ψ Ψ') : Ψ' = Ψ ∨ Ψ' = -Ψ := by
  obtain ⟨ε, hε, χ, hstate, -, hχ⟩ := h
  have hzero : ∀ e, quantumOperator b ħ (χ e) = 0 := fun e =>
    quantumOperator_eq_zero_of_ends b ħ (hstate.2 e).1
  rcases hε with rfl | rfl
  · exact Or.inl (funext fun e => by simpa [hzero e, sub_eq_zero] using hχ e)
  · exact Or.inr (funext fun e => by simpa [hzero e, add_eq_zero_iff_eq_neg] using hχ e)

/-- A state that is not zero is not equivalent to its double. -/
theorem not_areEquivalent_double (b : ∀ g h, noFields g →ₗ[ℝ] noFields h →ₗ[ℝ] ℝ) (ħ : ℝ) :
    ¬ AreEquivalent b ħ (fun _ => (one : List (fields ends noFields).Point → ℂ))
      (fun _ => (2 : ℂ) • one) := by
  intro h
  rcases eq_or_eq_neg_of_areEquivalent b ħ h with h1 | h1 <;>
  · have h2 := congrFun (congrFun h1
      (fun g => (Pi.basisFun ℝ (Fin 0)).reindex (finCongr (finrank_fin_fun ℝ).symm))) []
    norm_num [one] at h2

/-! ### The perturbative state -/

/-- On two fields the state is `(i / ħ) T` times the action, on none it is `T`. -/
theorem perturbativeState_apply (G : GaugeFixing P) (ħ : ℝ)
    (T : GradedBasis (ResidualFields P) → ℂ) (e : GradedBasis (ResidualFields P))
    (x y : (stateFields P).Point) :
    perturbativeState G ħ T e [] = T e ∧
      perturbativeState G ħ T e [x, y] = T e * (Complex.I / ħ * effectiveAction G [x, y]) := by
  refine ⟨by simp [perturbativeState, actionExponential, exponential, pow, one], ?_⟩
  simp [perturbativeState, actionExponential, exponential, pow, mul, one, splits, effectiveAction,
    Finset.sum_range_succ, GradedSpace.listDegree]

/-- **The state is an exponential**: on `m` copies of each of two fields, the first of degree zero
and without self-action, it is `T m! (i S / ħ) ^ m`. -/
theorem perturbativeState_replicate (G : GaugeFixing P) (ħ : ℝ)
    (T : GradedBasis (ResidualFields P) → ℂ) (e : GradedBasis (ResidualFields P))
    {x y : (stateFields P).Point} (hx : (stateFields P).degree x.1 = 0)
    (h : effectiveAction G [x, x] = 0) (m : ℕ) :
    perturbativeState G ħ T e (List.replicate m x ++ List.replicate m y) =
      T e * (m ! * (Complex.I / ħ * effectiveAction G [x, y]) ^ m) := by
  have hS := isQuadratic_complexAction G (Complex.I / (ħ : ℂ))
  set S := (Complex.I / (ħ : ℂ)) • complexAction G
  have hL := hS.isLinearFunctional x
  have hxy : insertion x S [y] = Complex.I / ħ * effectiveAction G [x, y] := rfl
  have hmul : ∀ (k : ℕ) (g : List (stateFields P).Point → ℂ),
      mul (insertion x S) g (List.replicate (k + 1) y) =
        (k + 1) * (insertion x S [y] * g (List.replicate k y)) := by
    intro k
    induction k with
    | zero =>
      intro g
      rw [List.replicate_succ, mul_linear_cons hL, List.replicate_zero, mul_linear_nil hL]
      push_cast
      ring
    | succ k ih =>
      intro g
      rw [List.replicate_succ, mul_linear_cons hL, ih, hx, koszulSign_zero_left]
      show _ + 1 * (_ * (_ * g (List.replicate (k + 1) y))) = _
      push_cast
      ring
  have hexp : exp S (List.replicate m x ++ List.replicate m y) =
      m ! * (Complex.I / ħ * effectiveAction G [x, y]) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, exp_cons_append hS,
        mul_linear_eq_zero hL _ fun z hz => by
          rw [List.eq_of_mem_replicate hz]
          show _ * ((effectiveAction G [x, x] : ℝ) : ℂ) = 0
          rw [h, Complex.ofReal_zero, mul_zero], hmul, ih, hx, koszulSign_zero_left, hxy,
        Nat.factorial_succ]
      push_cast
      ring
  rw [perturbativeState_eq]
  exact congrArg (T e * ·) hexp

/-- **On a surface with its boundary in the `A`-representation the state is
`T exp (i b ∮ 𝔸 / ħ)`** in the residual constant `b` and the one-form `𝔸`. -/
theorem exists_constant_surface {P : PolarisedManifold 1} (hP : P.aPart = Set.univ) :
    ∃ b : ResidualFields P 0, ∀ (G : GaugeFixing P) (ħ : ℝ)
      (T : GradedBasis (ResidualFields P) → ℂ) (e : GradedBasis (ResidualFields P))
      (α : (boundaryFields P).space (Sum.inl 1)) (m : ℕ),
      perturbativeState G ħ T e (List.replicate m (leftPoint (boundaryFields P) b) ++
          List.replicate m ⟨Sum.inr (Sum.inl 1), α⟩) =
        T e * (m ! * (Complex.I / ħ * Manifold.integral (𝓡 1) P.boundaryOrientation α.1) ^ m) := by
  refine ⟨residualB P 0 (P.classB 0 (AbelianBFSanity.constantB hP)), fun G ħ T e α m => ?_⟩
  refine (perturbativeState_replicate G ħ T e (y := ⟨Sum.inr (Sum.inl 1), α⟩) rfl
    (by simp [effectiveAction, orderedAction, leftPoint]) m).trans ?_
  exact congrArg (fun r : ℝ => T e * (m ! * (Complex.I / ħ * (r : ℂ)) ^ m))
    ((AbelianBFSanity.action_constantB hP G α).trans (by norm_num))

/-- The perturbative state scales as a half-density when `T` does. -/
theorem isHalfDensity_perturbativeState (G : GaugeFixing P) (ħ : ℝ)
    {T : GradedBasis (ResidualFields P) → ℂ} (hT : IsHalfDensity T) :
    IsHalfDensity (perturbativeState G ħ T) := by
  intro e e'
  funext l
  simp [perturbativeState, hT e e', Complex.real_smul, mul_assoc]

/-- The perturbative state of a half-density is a state. -/
theorem isState_perturbative (G : GaugeFixing P) {ħ : ℝ}
    {T : GradedBasis (ResidualFields P) → ℂ} (hT : IsHalfDensity T) :
    IsState (perturbativeState G ħ T) :=
  isState_perturbativeState G hT

/-- In every dimension the perturbative state solves the master equation for the pairing of the
residual fields, with the sign `(-1) ^ d` of the term of two boundary fields. -/
theorem solves_perturbative {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) (G : GaugeFixing P) {ħ : ℝ} (hħ : ħ ≠ 0)
    (T : GradedBasis (ResidualFields P) → ℂ) :
    SolvesMasterEquation b ħ (perturbativeState G ħ T) :=
  solvesMasterEquation_perturbativeState G hb hħ T

/-- For the torsion half-density the perturbative state is the state of abelian BF theory: it is a
state and solves the master equation. -/
theorem perturbativeState_torsion
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) (G : GaugeFixing P) {ħ : ℝ} (hħ : ħ ≠ 0)
    {T : GradedBasis (ResidualFields P) → ℂ} (hT : IsTorsionHalfDensity P ħ T) :
    IsState (perturbativeState G ħ T) ∧ SolvesMasterEquation b ħ (perturbativeState G ħ T) :=
  ⟨isState_perturbative G hT.1, solves_perturbative hb G hħ T⟩

/-- On the interval the state of two fields is not zero, so it is not the constant `T`. -/
theorem perturbativeState_interval :
    perturbativeState IntervalModel.gauge 1 (fun _ => (1 : ℂ)) someBasis
      [⟨Sum.inr (Sum.inr 0), rightForm⟩, constantField] ≠ 0 := by
  rw [(perturbativeState_apply IntervalModel.gauge 1 _ _ _ _).2]
  simpa using effectiveAction_interval_ne_zero

/-! ### The state with the torsion half-density -/

/-- A gauge fixing has at most one state. -/
theorem isAbelianState_unique {G : GaugeFixing P} {ħ : ℝ}
    {ψ ψ' : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (h : IsAbelianState G ħ ψ) (h' : IsAbelianState G ħ ψ') : ψ = ψ' := by
  obtain ⟨T, hT, rfl⟩ := h
  obtain ⟨T', hT', rfl⟩ := h'
  rw [hT'.eq hT]

/-- Every gauge fixing of the interval without `A`-ends has exactly one state, for every `ħ`. -/
theorem existsUnique_isAbelianState (G : GaugeFixing IntervalModel.free) (ħ : ℝ) :
    ∃! ψ, IsAbelianState G ħ ψ := by
  have h : IsAbelianState G ħ (perturbativeState G ħ _) :=
    ⟨_, TorsionHalfDensitySanity.isTorsionHalfDensity_none (one_ne_zero (α := ℝ)) ħ, rfl⟩
  exact ⟨_, h, fun ψ hψ => isAbelianState_unique hψ h⟩

/-- At `ħ = 0`, outside the source's domain, the state is the torsion half-density alone. -/
theorem isAbelianState_planck_zero (G : GaugeFixing P)
    (ψ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ) :
    IsAbelianState G 0 ψ ↔ ∃ T, IsTorsionHalfDensity P 0 T ∧ ψ = fun e => T e • one := by
  have h : actionExponential G 0 = one := by
    funext l
    rw [actionExponential, exponential, Finset.sum_eq_single 0 (fun m _ hm => ?_) (by simp)]
    · simp [pow]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      simp [pow, mul]
  rw [IsAbelianState, ← h]
  rfl

/-- On no field the state is the torsion half-density, on two `(i / ħ)` times it times the action.
-/
theorem isAbelianState_apply {G : GaugeFixing P} {ħ : ℝ}
    {ψ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    {T : GradedBasis (ResidualFields P) → ℂ} (h : IsAbelianState G ħ ψ)
    (hT : IsTorsionHalfDensity P ħ T) (e : GradedBasis (ResidualFields P))
    (x y : (stateFields P).Point) :
    ψ e [] = T e ∧ ψ e [x, y] = T e * (Complex.I / ħ * effectiveAction G [x, y]) := by
  obtain ⟨T', hT', rfl⟩ := h
  rw [hT'.eq hT]
  exact perturbativeState_apply G ħ T e x y

/-- On a surface with its boundary in the `A`-representation the state of every gauge fixing is
`T_M exp (i b ∮ 𝔸 / ħ)` in the residual constant `b` and the one-form `𝔸`. -/
theorem isAbelianState_surface {P : PolarisedManifold 1} (hP : P.aPart = Set.univ) :
    ∃ b : ResidualFields P 0, ∀ {G : GaugeFixing P} {ħ : ℝ}
      {ψ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}, IsAbelianState G ħ ψ →
      ∀ e (α : (boundaryFields P).space (Sum.inl 1)) (m : ℕ),
        ψ e (List.replicate m (leftPoint (boundaryFields P) b) ++
            List.replicate m ⟨Sum.inr (Sum.inl 1), α⟩) =
          ψ e [] *
            (m ! * (Complex.I / ħ * Manifold.integral (𝓡 1) P.boundaryOrientation α.1) ^ m) := by
  obtain ⟨b, hb⟩ := exists_constant_surface hP
  refine ⟨b, ?_⟩
  rintro G ħ ψ ⟨T, -, rfl⟩ e α m
  rw [hb, (perturbativeState_apply G ħ T e (leftPoint _ b) (leftPoint _ b)).1]

/-- The state is a state and solves the master equation. -/
theorem isState_solves_of_isAbelianState
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)
    {G : GaugeFixing P} {ħ : ℝ} (hħ : ħ ≠ 0)
    {ψ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (h : IsAbelianState G ħ ψ) : IsState ψ ∧ SolvesMasterEquation b ħ ψ := by
  obtain ⟨T, hT, rfl⟩ := h
  exact perturbativeState_torsion hb G hħ hT

/-- The state does not vanish without fields at some basis. -/
theorem exists_apply_nil_ne_zero {G : GaugeFixing P} {ħ : ℝ} (hħ : 0 < ħ)
    {ψ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (h : IsAbelianState G ħ ψ) : ∃ e, ψ e [] ≠ 0 := by
  obtain ⟨T, ⟨-, -, -, k, hA, hB, e, t, -, -, ht, hval⟩, rfl⟩ := h
  refine ⟨e, ?_⟩
  simp only [perturbativeState, actionExponential_eq, Pi.smul_apply, smul_eq_mul, exp_nil, mul_one,
    hval]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.ofReal_ne_zero.2 ht.pos.ne')
  · exact (Complex.cpow_ne_zero_iff).2 (Or.inl (Complex.ofReal_ne_zero.2
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hħ.ne')))
  · exact (Complex.cpow_ne_zero_iff).2 (Or.inl
      (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hħ.ne')))

/-- Zero is no state of a gauge fixing. -/
theorem not_isAbelianState_zero (G : GaugeFixing P) {ħ : ℝ} (hħ : 0 < ħ) :
    ¬ IsAbelianState G ħ 0 := fun h =>
  (exists_apply_nil_ne_zero hħ h).elim fun _ he => he rfl

/-- Twice the state is not the state: the normalisation is fixed. -/
theorem not_isAbelianState_two_smul {G : GaugeFixing P} {ħ : ℝ} (hħ : 0 < ħ)
    {ψ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (h : IsAbelianState G ħ ψ) : ¬ IsAbelianState G ħ ((2 : ℂ) • ψ) := by
  intro h2
  obtain ⟨e, he⟩ := exists_apply_nil_ne_zero hħ h
  have h1 := congrFun (congrFun (isAbelianState_unique h2 h) e) []
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  exact he (by linear_combination h1)

/-- On the interval the state exists and is not constant: on two fields it is not zero. -/
theorem exists_isAbelianState_interval :
    ∃ ψ e, IsAbelianState IntervalModel.gauge 1 ψ ∧
      ψ e [⟨Sum.inr (Sum.inr 0), rightForm⟩, constantField] ≠ 0 := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isAbelianState IntervalModel.gauge 1
  obtain ⟨e, he⟩ := exists_apply_nil_ne_zero one_pos hψ
  obtain ⟨T, hT, rfl⟩ := hψ
  rw [(perturbativeState_apply IntervalModel.gauge 1 T e constantField constantField).1] at he
  refine ⟨_, e, ⟨T, hT, rfl⟩, ?_⟩
  rw [(perturbativeState_apply IntervalModel.gauge 1 T e _ _).2]
  simpa [he] using effectiveAction_interval_ne_zero

/-! ### The states of the intervals -/

section Intervals

open IntervalEdge IntervalModel IntervalPropagator TorsionHalfDensitySanity
open FurtherNotions.BVBFV (basisA basisB constantA constantB effectiveAction_gauge
  effectiveAction_gaugeA effectiveAction_mixedGauge)

/-- **With one end in each representation the state is `exp (i 𝔹 (1) 𝔸 (0) / ħ)`**: there are no
residual fields and `T_M` is one. -/
theorem exists_isAbelianState_mixed (ħ : ℝ) : ∃ ψ, IsAbelianState mixedGauge ħ ψ ∧ ∀ e β α,
    ψ e [] = 1 ∧ ψ e [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inl 0), α⟩] =
      Complex.I / ħ * (β.1 (Sum.inr 0 : Ends) ![] * α.1 (Sum.inl 0 : Ends) ![] : ℝ) := by
  have hT : IsTorsionHalfDensity (interval leftEnd) ħ fun _ => 1 := by
    have h : leftEnd = {Sum.inl 0} := Set.ext fun x =>
      ⟨fun ⟨u, hu⟩ => hu ▸ congrArg Sum.inl (Subsingleton.elim u 0), fun hx => ⟨0, hx.symm⟩⟩
    rw [h]
    exact isTorsionHalfDensity_mixed ħ
  refine ⟨_, ⟨_, hT, rfl⟩, fun e β α => ?_⟩
  have h := perturbativeState_apply mixedGauge ħ (fun _ => 1) e
    ⟨Sum.inr (Sum.inr 0), β⟩ ⟨Sum.inr (Sum.inl 0), α⟩
  exact ⟨h.1, h.2.trans (by rw [one_mul, ← effectiveAction_mixedGauge β α])⟩

/-- **With two `B`-ends the state is `(2πħ) ^ (-1/4) (-iħ) ^ (1/4)` without fields**, and its part
linear in the residual constant and the boundary field is `(i / ħ) (𝔹 (1) - 𝔹 (0))` times that. -/
theorem exists_isAbelianState_twoB (ħ : ℝ) : ∃ ψ, IsAbelianState gauge ħ ψ ∧
    ψ basisB [] = ((2 * Real.pi * ħ : ℝ) : ℂ) ^ (-(1 / 4) : ℂ) * (-Complex.I * ħ) ^ (1 / 4 : ℂ) ∧
    ∀ β, ψ basisB [⟨Sum.inr (Sum.inr 0), β⟩, constantB] = ψ basisB [] *
      (Complex.I / ħ * (β.1 (Sum.inr 0 : Ends) ![] - β.1 (Sum.inl 0 : Ends) ![] : ℝ)) := by
  have hk : bettiNone = Pi.single 0 1 := funext fun | 0 => rfl | _ + 1 => rfl
  refine ⟨_, ⟨_, isTorsionHalfDensity_none (one_ne_zero (α := ℝ)) ħ, rfl⟩, ?_, fun β => ?_⟩
  · rw [(perturbativeState_apply gauge ħ _ basisB constantB constantB).1, noneDensity,
      berezinian_self (finite_setOf_nontrivial_residualFields none), hk, phase_degree_zero]
    simp
  · have h := perturbativeState_apply gauge ħ
      (noneDensity one_ne_zero (neg_ne_zero.2 (inv_ne_zero one_ne_zero)) ħ) basisB
      ⟨Sum.inr (Sum.inr 0), β⟩ constantB
    rw [h.2, h.1, ← effectiveAction_gauge β]

/-- **With two `A`-ends the state is `(2πħ) ^ (1/4) (-iħ) ^ (3/4)` without fields**, and its part
linear in the residual constant and the boundary field is `(i / ħ) (𝔸 (0) - 𝔸 (1))` times that. -/
theorem exists_isAbelianState_twoA (ħ : ℝ) : ∃ ψ, IsAbelianState gaugeA ħ ψ ∧
    ψ basisA [] = ((2 * Real.pi * ħ : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (-Complex.I * ħ) ^ (3 / 4 : ℂ) ∧
    ∀ α, ψ basisA [constantA, ⟨Sum.inr (Sum.inl 0), α⟩] = ψ basisA [] *
      (Complex.I / ħ * (α.1 (Sum.inl 0 : Ends) ![] - α.1 (Sum.inr 0 : Ends) ![] : ℝ)) := by
  have hk : bettiBoth = Pi.single 1 1 := funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl
  refine ⟨_, ⟨_, isTorsionHalfDensity_interval (one_ne_zero (α := ℝ)) ħ, rfl⟩, ?_, fun α => ?_⟩
  · rw [(perturbativeState_apply gaugeA ħ _ basisA constantA constantA).1, intervalDensity,
      berezinian_self (finite_setOf_nontrivial_residualFields both), hk, phase_degree_one]
    simp
  · have h := perturbativeState_apply gaugeA ħ (intervalDensity one_ne_zero ħ) basisA constantA
      ⟨Sum.inr (Sum.inl 0), α⟩
    rw [h.2, h.1, ← effectiveAction_gaugeA α]

end Intervals

/-- **The states of two gauge fixings are equivalent.** -/
theorem areEquivalent_of_isAbelianState
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)
    {G G' : GaugeFixing P} {ħ : ℝ} (hħ : ħ ≠ 0)
    {ψ ψ' : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (h : IsAbelianState G ħ ψ) (h' : IsAbelianState G' ħ ψ') : AreEquivalent b ħ ψ ψ' := by
  obtain ⟨T, hT, rfl⟩ := h
  obtain ⟨T', hT', rfl⟩ := h'
  rw [hT'.eq hT]
  exact areEquivalent_perturbativeState hb hħ hT.1 G G'

/-- **Gluing**: the pairing of two states along a common boundary is `T₁ T₂` times the exponential
of a quadratic action, and solves the master equation. -/
theorem glued_of_isAbelianState {P₁ P₂ : PolarisedManifold n} (K : BoundaryGluing P₁ P₂ P)
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    {G₁ : GaugeFixing P₁} {G₂ : GaugeFixing P₂} {ħ : ℝ} (hħ : ħ ≠ 0)
    {ψ₁ : GradedBasis (ResidualFields P₁) → List (stateFields P₁).Point → ℂ}
    {ψ₂ : GradedBasis (ResidualFields P₂) → List (stateFields P₂).Point → ℂ}
    {Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields K).Point → ℂ}
    (h₁ : IsAbelianState G₁ ħ ψ₁) (h₂ : IsAbelianState G₂ ħ ψ₂) (h : IsGluedState K ħ ψ₁ ψ₂ Ψ) :
    SolvesMasterEquation (pairForm b₁ b₂) ħ Ψ ∧
      ∃ (S : List (gluedFields K).Point → ℂ) (h2 : ∀ l, l.length ≠ 2 → S l = 0),
        ∀ e₁ e₂ e, (∀ g, Set.range (e g) =
            Set.range (fun i => ((e₁ g i, 0) : PairResidual P₁ P₂ g)) ∪
              Set.range (fun i => ((0, e₂ g i) : PairResidual P₁ P₂ g))) →
          Ψ e = (ψ₁ e₁ [] * ψ₂ e₂ []) • exponential S (h2 [] (by simp)) := by
  obtain ⟨T₁, -, rfl⟩ := h₁
  obtain ⟨T₂, -, rfl⟩ := h₂
  obtain ⟨c, -, hc, hprod⟩ := K.exists_gluedConstant G₁ G₂ hħ h
  refine ⟨K.solvesMasterEquation_gluedState G₁ G₂ hħ hb₁ hb₂ h, K.gluedExponent G₁ G₂ hħ,
    (K.isQuadratic_gluedExponent G₁ G₂ hħ).2.2, fun e₁ e₂ e he => ?_⟩
  rw [hc e, hprod e₁ e₂ e he, exponential_eq_exp]
  simp [perturbativeState, actionExponential_eq]

open SharedLemmasB GradedSpace in
/-- **The modified quantum master equation of an interaction.**  Without interaction a series
without vertices solves it exactly when its values at all `ħ`, read on the fields of the theory,
solve the master equation. -/
theorem solvesModifiedQME_iff {gf : GaugeFixing P} {c : ResidualBases gf}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)
    {F : List (c.gaugeData.variables Unit).Point → StateRing} (V : Interaction n P.M Unit)
    [IsEmpty V.Monomial] {Ψ : ℝ → GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (hΨ : ∀ ħ, ħ ≠ 0 → IsState (Ψ ħ)) (e : GradedBasis (ResidualFields P))
    (hF : ∀ l K, PowerSeries.coeff (K + 1) (F l) = 0)
    (h : ∀ ħ (hħ : ħ ≠ 0) l, hbarValue hħ (F l) = comap (abelianVariables c) (Ψ ħ e) l) :
    QuantisationTheory.BVBFV.SolvesModifiedQME V c F ↔
      ∀ ħ, ħ ≠ 0 → SolvesMasterEquation b ħ (Ψ ħ) :=
  SharedLemmasB.solvesModifiedQME_iff hb V hΨ e hF h

/-! ### In plain coordinates -/

/-- **Equivalence is an equivalence relation** when the residual fields are odd symplectic, and it
preserves states and solutions of the master equation. -/
theorem equivalence_areEquivalent {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b)
    (ħ : ℝ) :
    Equivalence (AreEquivalent (P := P) b ħ) ∧
      ∀ Ψ Ψ' : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ,
        AreEquivalent b ħ Ψ Ψ' → (IsState Ψ ↔ IsState Ψ') ∧
          (SolvesMasterEquation b ħ Ψ ↔ SolvesMasterEquation b ħ Ψ') :=
  ⟨⟨fun Ψ => (areEquivalent_self_neg b ħ Ψ).1, areEquivalent_symm b ħ, areEquivalent_trans hb⟩,
    fun _ _ h => ⟨⟨isState_of_areEquivalent hb h, isState_of_areEquivalent hb
      (areEquivalent_symm b ħ h)⟩, ⟨solves_of_areEquivalent hb h, solves_of_areEquivalent hb
        (areEquivalent_symm b ħ h)⟩⟩⟩

/-- **One coordinate `q` of degree `0` and its conjugate `p` of degree `-1`.**  A constant
half-density is a state, solves the master equation and is equivalent to zero.  The product `q p`
is a state and no solution. -/
theorem exists_conjugate_coordinates (P : PolarisedManifold n) {ħ : ℝ} (hħ : ħ ≠ 0) :
    ∃ (V : ℤ → Type) (_ : ∀ g, AddCommGroup (V g)) (_ : ∀ g, Module ℝ (V g)) (q : V 0 ≃ₗ[ℝ] ℝ)
      (p : V (-1) ≃ₗ[ℝ] ℝ) (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (T : GradedBasis V → ℝ)
      (Φ Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ),
      (∀ g, g ≠ 0 → g ≠ -1 → Subsingleton (V g)) ∧ IsOddSymplectic b ∧
      (∀ v w, b 0 (-1) v w = q v * p w) ∧ IsHalfDensity T ∧ T ≠ 0 ∧
      (∀ e l, Φ e l = if l.length = 0 then (T e : ℂ) else 0) ∧
      (∀ e v w, Ψ e [⟨Sum.inl ⟨0⟩, v⟩, ⟨Sum.inl ⟨-1⟩, w⟩] = T e * (q v * p w)) ∧
      (∀ e l, l.length ≠ 2 → Ψ e l = 0) ∧
      (IsState Φ ∧ SolvesMasterEquation b ħ Φ ∧ AreEquivalent b ħ 0 Φ) ∧
      (IsState Ψ ∧ ¬ SolvesMasterEquation b ħ Ψ) := by
  let _ : Unique (Fin (dim 0 0)) := inferInstanceAs (Unique (Fin 1))
  let _ : Unique (Fin (dim 0 (-1))) := inferInstanceAs (Unique (Fin 1))
  refine ⟨pair 0, inferInstance, inferInstance, LinearEquiv.funUnique _ ℝ ℝ,
    LinearEquiv.funUnique _ ℝ ℝ, form 0, weight 0, fun e => weight 0 e • one,
    fun e => dualPair 0 (weight 0 e), fun g h0 h1 => ?_, isOddSymplectic_form 0, fun v w => ?_,
    fun e e' => weight_eq e e', fun h => ?_, fun e l => ?_, fun e v w => ?_, fun e l hl => ?_,
    ⟨isState_weight, solves_weight ħ, areEquivalent_zero_weight hħ⟩,
    ⟨fun e e' => ?_, fun e => (isRegular_of_isResidual (dualPair_mem 0 _)
      (isResidual_dualPair 0 _)).isDistributional⟩, fun h => ?_⟩
  · have : IsEmpty (Fin (dim 0 g)) := by rw [dim, if_neg (by omega)]; infer_instance
    infer_instance
  · rw [form, if_pos (by omega)]
    simp [entrySum]
  · have := congrFun h (standard 0)
    rw [weight_standard] at this
    exact one_ne_zero this
  · simp [one, Complex.real_smul]
  · simp [dualPair, coordAt, entrySum]
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> simp_all [dualPair]
  · funext l
    have hw : (weight 0 e' : ℂ) =
        ((|berezinian e e'| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * weight 0 e := by
      exact_mod_cast weight_eq e e'
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> simp [dualPair, Complex.real_smul]
    rw [hw]; ring_nf
  · have h1 := congrFun (h (standard 0)) []
    simp [quantumOperator_dualPair, one, weight_standard, hħ] at h1

end BVBFV.AbelianBFStateSanity

namespace Supplements.AbelianBFState

open BVBFV BVBFV.ConjugatePair BVBFV.AbelianBFStateSanity
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

variable {n : ℕ} {P : PolarisedManifold n}
  {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-! ### The space of states -/

/-- **States form a complex vector space.** -/
theorem isState_smul_add (c : ℂ) {Ψ Ψ' : GradedBasis V → List (fields P V).Point → ℂ}
    (h : IsState Ψ) (h' : IsState Ψ') : IsState (c • Ψ + Ψ') :=
  ⟨fun e e' => by
      simp only [Pi.add_apply, Pi.smul_apply, h.1 e e', h'.1 e e', smul_add, smul_comm c],
    fun e => ((h.2 e).smul c).add (h'.2 e)⟩

/-- **Distributional functionals are given by distributional forms**: a formal function of residual
and boundary fields is distributional exactly when for all residual arguments `r` its values at
fields `y` on the parts `∂₁M` and `∂₂M`, of any degrees, are the integrals over
`(∂₁M)^m₁ × (∂₂M)^m₂` of the product of their pull-backs against one distributional form `γ`. -/
theorem isDistributional_iff_distributionalForm (f : List (fields P V).Point → ℂ) :
    IsDistributional f ↔ f ∈ formalFunctions (fields P V) ℂ ∧
      ∀ (r : List (GradedSpace.ofDegrees V).Point) (m₁ m₂ : ℕ),
        ∃ γ ∈ distributionalForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) ℂ,
          ∀ y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point, (∀ a, (y a).1.isLeft = a.isLeft) →
            f (r.map (fun x => ⟨Sum.inl x.1, x.2⟩) ++
              (boundaryFactors m₁ m₂).map fun a => ⟨Sum.inr (y a).1, (y a).2⟩) =
                γ (boundaryProduct y) :=
  isDistributional_iff_exists_distributionalForm

/-- **The space of states of the source**: a half-density is a state exactly when it is a sum over
`m₁` and `m₂` of functionals `τ ∫ R_{m₁m₂}(a, b) π₁₁*𝔸 ⋯ π₁ₘ₁*𝔸 π₂₁*𝔹 ⋯ π₂ₘ₂*𝔹` of the boundary
superfields for distributional forms `R_{m₁m₂}` on `(∂₁M)^m₁ × (∂₂M)^m₂` with values in the
half-densities on the residual fields; the constant factor `τ`, a power of the torsion of the
boundary, does not change the space. -/
theorem isState_iff_distributionalForm {τ : ℂ} (hτ : τ ≠ 0)
    (Ψ : GradedBasis V → List (fields P V).Point → ℂ) :
    IsState Ψ ↔ (∀ e, Ψ e ∈ formalFunctions (fields P V) ℂ) ∧
      ∃ R : ∀ m₁ m₂, distributionalForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂)
          (formalHalfDensities V),
        ∀ e r (x : List (boundaryFields P).Point),
          Ψ e (r.map (fun x => ⟨Sum.inl x.1, x.2⟩) ++ x.map fun x => ⟨Sum.inr x.1, x.2⟩) =
            τ * ∑ m ∈ Finset.HasAntidiagonal.antidiagonal x.length,
              (superfieldIntegral (R m.1 m.2).1 x).1 e r :=
  isState_iff_exists_distributionalForm hτ

/-- **On the residual fields `V_M` of `M`** the states are the products of the half-density `T_M`
with the distributional functionals of residual and boundary fields, each in exactly one way. -/
theorem isState_residualFields_iff {ħ : ℝ} (hħ : 0 < ħ) {T : GradedBasis (ResidualFields P) → ℂ}
    (hT : IsTorsionHalfDensity P ħ T)
    (Ψ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ) :
    IsState Ψ ↔ ∃! F, IsDistributional F ∧ Ψ = fun e => T e • F := by
  obtain ⟨hhalf, b, hb, k, hA, hB, e, t, hdual, he, ht, hval⟩ := hT
  have hTe : T e ≠ 0 := by
    rw [hval]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.ofReal_ne_zero.2 ht.pos.ne')
    · exact (Complex.cpow_ne_zero_iff).2 (Or.inl (Complex.ofReal_ne_zero.2
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hħ.ne')))
    · exact (Complex.cpow_ne_zero_iff).2 (Or.inl
        (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hħ.ne')))
  constructor
  · intro h
    refine ⟨(T e)⁻¹ • Ψ e, ⟨(h.2 e).smul _, funext fun e' => ?_⟩, fun F hF => ?_⟩
    · rw [h.1 e e', hhalf e e', smul_smul, smul_mul_assoc, mul_inv_cancel₀ hTe, smul_one_smul]
    · rw [hF.2, smul_smul, inv_mul_cancel₀ hTe, one_smul]
  · rintro ⟨F, ⟨hF, rfl⟩, -⟩
    refine ⟨fun e e' => ?_, fun e => hF.smul _⟩
    simp only [hhalf e e', smul_assoc]

/-- **Without residual fields** a state is a distributional functional of the boundary fields. -/
theorem isState_noFields_iff (Ψ : GradedBasis noFields → List (fields P noFields).Point → ℂ) :
    IsState Ψ ↔ ∃ F, IsDistributional F ∧ Ψ = fun _ => F := by
  refine ⟨fun h => ?_, ?_⟩
  · let e : GradedBasis noFields := fun g =>
      (Pi.basisFun ℝ (Fin 0)).reindex (finCongr (Module.finrank_fin_fun ℝ).symm)
    refine ⟨Ψ e, h.2 e, funext fun e' => ?_⟩
    rw [h.1 e e', berezinian_noFields, abs_one, Real.one_rpow, one_smul]
  · rintro ⟨F, hF, rfl⟩
    exact ⟨fun e e' => by rw [berezinian_noFields, abs_one, Real.one_rpow, one_smul], fun _ => hF⟩

/-! ### The two terms of the master equation -/

/-- **Exactly one multiple of a product with two conjugate coordinates** completes a linear function
of the one-form part of `𝔹` on a planar surface to a solution: this fixes the size, the phase and
the power of `ħ` of the two terms of the equation against each other. -/
theorem solves_circle_iff {ħ : ℝ} (hħ : ħ ≠ 0) (c : ℂ) :
    (SolvesMasterEquation (form 0) ħ fun e : GradedBasis (pair 0) =>
      (weight 0 e : ℂ) • CircleSolution.combination c) ↔ c = -(Complex.I / ħ) := by
  refine ⟨fun h => ?_, fun h => h ▸ solves_circle hħ⟩
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h1 := congrFun (h (standard 0)) [⟨Sum.inr (Sum.inr 0), CircleSolution.height⟩]
  beta_reduce at h1
  rw [weight_standard, Complex.ofReal_one, one_smul, CircleSolution.quantumOperator_combination,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
    or_iff_left CircleSolution.exists_derivAt_ne_zero] at h1
  push_cast at h1
  field_simp
  exact mul_left_cancel₀ hħ' (by linear_combination h1)

/-- At `ħ = 0`, outside the source's domain, every half-density is a solution. -/
theorem solves_planck_zero (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ)
    (Ψ : GradedBasis V → List (fields P V).Point → ℂ) : SolvesMasterEquation b 0 Ψ := fun e => by
  simp [quantumOperator, abelianBoundaryOperator]

end Supplements.AbelianBFState

end
