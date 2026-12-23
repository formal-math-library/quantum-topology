/-
Tests for critical points, the Hessian, trajectories and the complex of a marked bifold.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.InstantonFloer.Webs.HolonomyPerturbation.Sanity
import Canon.InstantonFloer.Webs.Web.Sanity
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Homology
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.Homology
import Canon.Lemmas.GaugeAnalysis.StrongMarking.Dumbbell
import Canon.Lemmas.GaugeAnalysis.StrongMarking.Monopole
import Canon.Lemmas.GaugeAnalysis.StrongMarking.Trajectories
import Canon.Lemmas.GaugeAnalysis.TwistedTorus
import Canon.Lemmas.GaugeAnalysis.TwistedTorusGauge
import Canon.Lemmas.GaugeAnalysis.TwistedTorusMarking
import Canon.Lemmas.GaugeAnalysis.WebCovariance
import Canon.Lemmas.GaugeAnalysis.WebConformalValues
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.GaugeAnalysis.WebDegenerate
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.GaugeAnalysis.WebFlowEnds
import Canon.Lemmas.GaugeAnalysis.WebFlowLines
import Canon.Lemmas.GaugeAnalysis.WebFlowLinesHessian
import Canon.Lemmas.GaugeAnalysis.WebFlowReversal
import Canon.Lemmas.GaugeAnalysis.WebFlowValue
import Canon.Lemmas.GaugeAnalysis.WebFloer.HessianSymmetric
import Canon.Lemmas.GaugeAnalysis.WebFloer.HessianValues
import Canon.Lemmas.GaugeAnalysis.WebFloer.Velocity
import Canon.Lemmas.GaugeAnalysis.WebGradientExamples.Gradient
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane
import Canon.Lemmas.GaugeAnalysis.WebHessianLinearisation
import Canon.Lemmas.GaugeAnalysis.WebHomologyValues
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.Index
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.GaugeAnalysis.WebObstructed.Index
import Canon.Lemmas.GaugeAnalysis.WebProductSphere.Data
import Canon.Lemmas.GaugeAnalysis.WebProductSphere.Monopole
import Canon.Lemmas.GaugeAnalysis.WebSpectralFlow.Ends
import Canon.Lemmas.GaugeAnalysis.WebTorusComplex
import Canon.Lemmas.GaugeAnalysis.WebTrajectoryClass
import Canon.Lemmas.GaugeAnalysis.WebTrajectoryCount
import Canon.Lemmas.GaugeAnalysis.WebsExamples.LinearisedValues
import Canon.Lemmas.GaugeAnalysis.WebsExamples.SphereKernel
import Canon.Lemmas.GaugeAnalysis.WideTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SmoothLift
import Canon.Lemmas.Supplements.InstantonWeb.WideSum

/-!
# Tests for the instanton complex of a marked bifold

On space without perturbation the flat connections are critical and the connection `x₁ J dx₀` is
not; at the product connection the extended Hessian is the flat operator, constant sections lie in
its kernel, and a path of flat connections that moves is no trajectory.  The bifold with no points
has one class of critical points, no trajectory of index one, and homology of dimension one.

Without perturbation the critical connections are the flat ones, on every bifold.  Brackets, the
volume factor, linearisation and gauge directions fix the extended Hessian.  Trajectories and their
index are unchanged by translation in time, goodness passes to lower indices and fails at a
degenerate critical point, as at the product connection of a vertex.  A connection may be
degenerate through 1-forms alone.  Two critical points give one generator exactly if they are
isomorphic, and the entries of the differential are the parities of the counts of trajectories.

The source takes closed bifolds with strong marking, on which marked connections have no
automorphisms.  There the differential counts the trajectories that start at one connection.
Marking data near a vertex are strong, and the three-sphere with the dumbbell has data with such a
marking; the marking of the circle times the sphere by a circle is not strong.  The homology of the
flat three-torus and of the three-sphere with the marked Hopf link is computed.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

namespace FloerComplexSanity

open FlatModel BifoldSanity BifoldConnectionSanity HolonomyPerturbationSanity

/-- The perturbation with no terms. -/
abbrev noTerms : Perturbation (smoothAtlas 3) univ ∅ := []

theorem pderiv_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 3) (c : F)
    (x : Coord 3) : pderiv μ (fun _ => c) x = 0 := by
  simp [pderiv]

theorem pderiv_coord_smul (μ k : Fin 3) (a : End3) (x : Coord 3) :
    pderiv μ (fun y : Coord 3 => y k • a) x =
      (EuclideanSpace.single μ (1 : ℝ) : Coord 3) k • a := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := x)).smul_const a
  rw [pderiv]
  erw [h.fderiv]
  simp [zero_smul_end]

theorem gram_flat (x : Coord 3) : flatMetric.gram () x = 1 := rfl

theorem form_zero_apply (x : Coord 3) (μ : Fin 3) :
    (0 : FrameOneForm (smoothAtlas 3)) () x μ = 0 := rfl

theorem section_zero_apply (x : Coord 3) : (0 : FrameZeroForm (smoothAtlas 3)) () x = 0 := rfl

theorem sub_apply_form (a b : FrameOneForm (smoothAtlas 3)) (x : Coord 3) (μ : Fin 3) :
    (a - b) () x μ = a () x μ - b () x μ := rfl

theorem neg_apply_section (a : FrameZeroForm (smoothAtlas 3)) (x : Coord 3) :
    (-a) () x = -a () x := rfl

theorem mul_zero_end (a : End3) : a * 0 = 0 := mul_zero a

theorem zero_mul_end (a : End3) : 0 * a = 0 := zero_mul a

/-- The star of `J dx₁ ∧ dx₂` is `J dx₀`. -/
theorem starTwo_flat (μ : Fin 3) :
    starTwo flatMetric
        (fun _ _ a b => if a = 1 ∧ b = 2 then generator else
          if a = 2 ∧ b = 1 then -generator else 0) () 0 μ =
      if μ = 0 then generator else 0 := by
  fin_cases μ <;>
    simp [starTwo, flatMetric, Fin.sum_univ_three, Matrix.one_apply, zero_smul_end, smul_zero_end]

/-- The curvature of `x₁ J dx₀` is `-J dx₀ ∧ dx₁`. -/
theorem curvature_shearForm (x : Coord 3) :
    curvature shearForm () x 0 1 = -generator ∧ curvature shearForm () x 1 0 = generator := by
  simp [curvature, pderiv_const, pderiv_coord_smul, shearForm]

/-- Two constant components that do not commute have their commutator as curvature. -/
theorem curvature_commutator (x : Coord 3) :
    curvature (A := smoothAtlas 3)
        (fun _ _ μ => if μ = 0 then generator else if μ = 1 then generator' else 0) () x 0 1 =
      generator * generator' - generator' * generator := by
  simp [curvature, pderiv_const]

theorem vectorField_noTerms (B : FrameOneForm (smoothAtlas 3)) :
    vectorField flatMetric noTerms spaceLift B = starTwo flatMetric (curvature B) := by
  rw [vectorField, gradient_nil, add_zero]

/-- The components `c J dx₀`. -/
def constForm (c : ℝ) : FrameOneForm (smoothAtlas 3) :=
  fun _ _ μ => if μ = 0 then c • generator else 0

theorem vectorField_constForm (c : ℝ) (x : Coord 3) (μ : Fin 3) :
    vectorField flatMetric noTerms spaceLift (constForm c) () x μ = 0 := by
  have hF : ∀ a b, curvature (constForm c) () x a b = 0 := fun a b => by
    refine ContinuousLinearMap.ext fun v => ?_
    fin_cases a <;> fin_cases b <;> simp [curvature, constForm, pderiv_const]
  rw [vectorField_noTerms]
  simp [starTwo, hF, smul_zero_end]

/-- Without perturbation the flat connection `c J dx₀` is critical. -/
theorem constForm_mem_criticalForms (c : ℝ) :
    constForm c ∈ criticalForms flatMetric noTerms spaceLift :=
  ⟨isConnection_trivialBundle contDiff_const, fun _ x _ =>
    funext fun μ => vectorField_constForm c x μ⟩

/-- The connection `x₁ J dx₀` has curvature and is not critical. -/
theorem shearForm_notMem_criticalForms :
    shearForm ∉ criticalForms flatMetric noTerms spaceLift := fun h => by
  have e := congrFun (h.2 () 0 (mem_univ _)) 2
  rw [vectorField_noTerms] at e
  have hF := curvature_shearForm 0
  simp [starTwo, flatMetric, Matrix.one_apply, hF.1, zero_smul_end] at e
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [generator, ofMatrix_apply] at this

theorem gradientDeriv_noTerms (B b : FrameOneForm (smoothAtlas 3)) :
    noTerms.gradientDeriv flatMetric spaceLift B b = 0 := by
  funext i x μ
  simp [Perturbation.gradientDeriv, gradient_nil]

/-- At the product connection the extended Hessian sends `(x₀ J, x₀ J dx₀)` to
`(J, -J dx₀)`, as it is `(-d^* b, *db - dγ)`. -/
theorem extendedHessian_product (x : Coord 3) :
    (extendedHessian flatMetric noTerms spaceLift productForm
        (fun _ y => y 0 • generator, fun _ y μ => if μ = 0 then y 0 • generator else 0)).1 () x =
      generator ∧
    (extendedHessian flatMetric noTerms spaceLift productForm
        (fun _ y => y 0 • generator, fun _ y μ => if μ = 0 then y 0 • generator else 0)).2 () x 0 =
      -generator := by
  have hraised : ∀ μ, raised flatMetric
      (fun _ y ν => if ν = 0 then y 0 • generator else 0) () μ =
        fun y => if μ = 0 then y 0 • generator else 0 := fun μ => by
    funext y
    fin_cases μ <;> simp [raised, flatMetric, Matrix.one_apply, zero_smul_end, smul_zero_end]
  constructor
  · show -covAdjoint flatMetric productForm
      (fun _ y ν => if ν = 0 then y 0 • generator else 0) () x = generator
    simp [covAdjoint, hraised, gram_flat, Fin.sum_univ_three, pderiv_const, pderiv_coord_smul,
      productForm]
  · have h1 : ∀ ν : Fin 3, ν ≠ 0 → (fun y : Coord 3 => if ν = 0 then y 0 • generator else 0) =
        fun _ => (0 : End3) := fun ν h => by funext y; simp [h]
    simp [extendedHessian, gradientDeriv_noTerms, sub_apply_form, starTwo, covCurl, covDeriv,
      gram_flat, Matrix.one_apply, pderiv_const, pderiv_coord_smul, productForm, zero_smul_end]

/-- The pair of a constant section and zero. -/
def constPair : FramePair (smoothAtlas 3) := (fun _ _ => generator, 0)

/-- On space the product connection is degenerate: constant sections lie in the kernel. -/
theorem not_isNondegenerate_product :
    ¬ IsNondegenerate flatMetric noTerms spaceLift productForm := fun h => by
  have h1 : trivialBundle.IsZeroForm constPair.1 := by
    refine ⟨fun _ => contDiffOn_const, fun _ x hx => absurd (mem_univ x) hx,
      fun _ _ => star_generator, fun i j U ψ _ r _ _ => ?_⟩
    simp [trivialBundle, constPair]
  have h2 : trivialBundle.IsOneForm constPair.2 := by
    refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => ?_, ?_⟩
    · show star (0 : End3) = -0
      rw [star_zero_end, neg_zero]
    · intro i j U ψ _ r _ _ μ
      simp [constPair, smul_zero_end]
  have hk : ∀ x : Coord 3, (extendedHessian flatMetric noTerms spaceLift productForm constPair).1 ()
      x = 0 ∧
      (extendedHessian flatMetric noTerms spaceLift productForm constPair).2 () x = 0 := fun x => by
    refine ⟨?_, funext fun μ => ?_⟩
    · have hz : ∀ μ : Fin 3, raised flatMetric constPair.2 () μ = fun _ => (0 : End3) := fun μ => by
        funext y; simp [raised, constPair, form_zero_apply, smul_zero_end]
      simp [extendedHessian, neg_apply_section, covAdjoint, hz, pderiv_const, productForm,
        gram_flat]
    · simp [extendedHessian, gradientDeriv_noTerms, sub_apply_form, starTwo, covCurl, covDeriv,
        constPair, form_zero_apply, pderiv_const, productForm]
  have e := congrFun (congrFun (congrArg Prod.fst (h constPair h1 h2 fun i x _ => hk x)) ()) 0
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [constPair, generator, ofMatrix_apply, section_zero_apply] at this

/-- The constant components `J dx₀ + J' dx₁` in two directions that do not commute. -/
def crossForm : FrameOneForm (smoothAtlas 3) :=
  fun _ _ μ => if μ = 0 then generator else if μ = 1 then generator' else 0

/-- The kernel is taken among the pairs, not the sections alone: with two components that do not
commute no section is parallel, and still the 1-form `J dx₀ - J' dx₁` is killed. -/
theorem not_isNondegenerate_cross :
    ¬ IsNondegenerate flatMetric noTerms spaceLift crossForm := fun h => by
  let b : FrameOneForm (smoothAtlas 3) :=
    fun _ _ μ => if μ = 0 then generator else if μ = 1 then -generator' else 0
  have hb : trivialBundle.IsOneForm b := by
    refine ⟨fun _ _ => contDiffOn_const, fun _ x hx => absurd (mem_univ x) hx,
      fun _ _ μ => ?_, fun i j V ψ hl r hr _ μ => ?_⟩
    · fin_cases μ <;> simp [b, star_generator, star_zero_end]
      show star (-generator') = generator'
      exact (star_neg (R := End3) generator').trans ((congrArg Neg.neg star_generator').trans
        (neg_neg generator'))
    · obtain ⟨he, e⟩ := smoothAtlas_lift hl hr
      simp [b, jacobian_of_eventuallyEq_id he, trivialBundle, Matrix.one_apply, zero_smul_end,
        Fin.sum_univ_three]
      fin_cases μ <;> simp
  have mn : ∀ p q : End3, p * -q = -(p * q) := fun p q => mul_neg p q
  have nm : ∀ p q : End3, -p * q = -(p * q) := fun p q => neg_mul p q
  have e := h (0, b) ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl,
    fun _ _ => star_zero_end.trans neg_zero.symm, fun _ _ _ _ _ _ _ _ => by simp [trivialBundle]⟩
    hb fun i x _ => ⟨?_, funext fun μ => ?_⟩
  · have := congrArg (fun u : FramePair (smoothAtlas 3) =>
      u.2 () 0 0 (EuclideanSpace.single 1 1) 2) e
    simp [b, generator, ofMatrix_apply] at this
    exact one_ne_zero this
  · refine (GaugeAnalysis.extendedHessian_fst_of_const spaceLift (i := i) (fun _ => rfl)
      (b := crossForm i x) (e := b i x) (fun _ => rfl) (fun _ => rfl) x).trans ?_
    simp [crossForm, b, mn, nm, Fin.sum_univ_three]
  · refine (GaugeAnalysis.extendedHessian_snd_of_const spaceLift (i := i) (fun _ => rfl)
      (b := crossForm i x) (e := b i x) (c := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      x μ).trans ?_
    fin_cases μ <;> simp [crossForm, b, mn, nm]
    abel

/-- The product connection with its trivial marking. -/
def productMarked : MarkedConnection (smoothAtlas 3) univ ∅ where
  bundle := trivialBundle
  form := constForm 0
  isConnection := isConnection_trivialBundle contDiff_const
  spin := spaceLift
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- On space the zero perturbation is not good. -/
theorem not_isTwoGood : ¬ IsGoodUpTo flatMetric noTerms 2 := fun h => by
  have e : productForm = constForm 0 := by
    funext i x μ; fin_cases μ <;> simp [productForm, constForm, zero_smul_end]
  exact not_isNondegenerate_product
    (e ▸ (Supplements.isGoodOver h productMarked (constForm_mem_criticalForms 0)).1)

theorem isExpSmall_zero (T : Set ℝ) :
    IsExpSmall T fun _ => (0 : FramePair (smoothAtlas 3)) :=
  ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ⟨by simp, fun μ => by simp⟩⟩⟩

/-- The constant path at a flat connection is a trajectory. -/
theorem isFlowLine_constant (c : ℝ) :
    IsFlowLine flatMetric noTerms spaceLift (constForm c) (constForm c) fun _ => constForm c := by
  refine ⟨fun _ => (constForm_mem_criticalForms c).1, fun i μ => contDiffOn_const,
    fun t i μ x _ => ?_, ?_, ?_⟩
  · obtain ⟨⟩ := i
    simp [vectorField_constForm]
  · simpa using! isExpSmall_zero (Iic 0)
  · simpa using! isExpSmall_zero (Ici 0)

/-- A path that moves among flat connections is no trajectory. -/
theorem not_isFlowLine_moving (α β : FrameOneForm (smoothAtlas 3)) :
    ¬ IsFlowLine flatMetric noTerms spaceLift α β fun t => constForm t := fun h => by
  have e := h.2.2.1 0 () 0 0 (mem_univ _)
  rw [vectorField_constForm, add_zero] at e
  have hd : HasDerivAt (fun s : ℝ => constForm s () 0 0) generator 0 := by
    have := (hasDerivAt_id (0 : ℝ)).smul_const generator
    simpa [constForm] using! this
  rw [hd.deriv] at e
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [generator, ofMatrix_apply] at this

/-! ### Critical points and the extended Hessian on any bifold -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) (π : Perturbation A U w)

/-- Without perturbation the critical points are the flat connections of the marked bundle. -/
theorem mem_criticalForms_iff_flat {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    (B : FrameOneForm A) :
    B ∈ criticalForms g ([] : Perturbation A U w) L ↔
      P.IsConnection B ∧ ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0 :=
  GaugeAnalysis.mem_criticalSet_nil_iff g L

/-- Without perturbation isomorphic marked connections are critical together, whatever their
frames. -/
theorem mem_criticalForms_iff_of_isIso {c c' : MarkedConnection A U w} {τ : FrameZeroForm A}
    (h : c.IsIso c' τ) :
    c'.form ∈ criticalForms g ([] : Perturbation A U w) c'.spin ↔
      c.form ∈ criticalForms g ([] : Perturbation A U w) c.spin :=
  GaugeAnalysis.mem_criticalSet_nil_iff_of_isIso g h

/-- The block on 1-forms is the linearisation of the vector field `*F`. -/
theorem extendedHessian_eq_linearisation {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    {B b : FrameOneForm A} {i : A.Index} {x : Coord 3}
    (hB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x)
    (hb : ∀ μ, DifferentiableAt ℝ (fun y => b i y μ) x) (μ : Fin 3) :
    (extendedHessian g ([] : Perturbation A U w) L B (0, b)).2 i x μ =
      deriv (fun s : ℝ => vectorField g ([] : Perturbation A U w) L (B + s • b) i x μ) 0 :=
  GaugeAnalysis.extendedHessian_eq_deriv_vectorField g L hB hb μ

/-- The vector field at a point is the star of the curvature plus the gradient there. -/
theorem vectorField_apply {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A)
    (i : A.Index) (x : Coord 3) (μ : Fin 3) :
    vectorField g π L B i x μ = starTwo g (curvature B) i x μ + π.gradient g L B i x μ :=
  rfl

/-- With a perturbation the block on 1-forms linearises `*F + V` wherever the gradient is
differentiable along the line. -/
theorem extendedHessian_eq_linearisation_perturbed {P : BifoldBundle A}
    (L : SpinLift P (U \ (S ∪ w))) {B b : FrameOneForm A} {i : A.Index} {x : Coord 3}
    (hB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x)
    (hb : ∀ μ, DifferentiableAt ℝ (fun y => b i y μ) x) (μ : Fin 3)
    (hV : DifferentiableAt ℝ (fun s : ℝ => π.gradient g L (B + s • b) i x μ) 0) :
    (extendedHessian g π L B (0, b)).2 i x μ =
      deriv (fun s : ℝ => vectorField g π L (B + s • b) i x μ) 0 := by
  have h := (GaugeAnalysis.hasDerivAt_vectorField_line g L hB hb μ).add hV.hasDerivAt
  have e : (fun s : ℝ => vectorField g π L (B + s • b) i x μ) =
      (fun s : ℝ => vectorField g ([] : Perturbation A U w) L (B + s • b) i x μ) +
        fun s : ℝ => π.gradient g L (B + s • b) i x μ := by
    funext s
    simp [vectorField, gradient_nil_eq]
  rw [e, h.deriv]
  show starTwo g (covCurl B b) i x μ + π.gradientDeriv g L B b i x μ - covDeriv B 0 i x μ = _
  simp [Perturbation.gradientDeriv, covDeriv, pderiv]

/-- At a flat connection the directions along the orbit of the gauge group are annihilated by the
block on 1-forms. -/
theorem extendedHessian_gauge {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    {B : FrameOneForm A} {γ : FrameZeroForm A} {i : A.Index} {x : Coord 3}
    (hB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x) (hγ : ContDiffAt ℝ ∞ (γ i) x)
    (hF : ∀ μ ν, curvature B i x μ ν = 0) :
    (extendedHessian g ([] : Perturbation A U w) L B (0, covDeriv B γ)).2 i x = 0 :=
  GaugeAnalysis.extendedHessian_covDeriv_of_flat g L hB hγ hF

/-- On an oriented atlas the unperturbed operator sends sections and 1-forms of the adjoint bundle
to sections and 1-forms of it. -/
theorem extendedHessian_forms {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    (hA : A.IsOriented) {B : FrameOneForm A} (hB : P.IsConnection B) {γ : FrameZeroForm A}
    {b : FrameOneForm A} (hγ : P.IsZeroForm γ) (hb : P.IsOneForm b) :
    ∃ γ' b', P.IsZeroForm γ' ∧ P.IsOneForm b' ∧ ∀ i, ∀ x ∈ A.domain i,
      (extendedHessian g ([] : Perturbation A U w) L B (γ, b)).1 i x = γ' i x ∧
        (extendedHessian g ([] : Perturbation A U w) L B (γ, b)).2 i x = b' i x :=
  let ⟨v, hv, h⟩ := GaugeAnalysis.exists_pairForms_extendedHessian_nil g L hA hB (u := (γ, b)) ⟨hγ, hb⟩
  ⟨v.1, v.2, hv.1, hv.2, h⟩

/-! ### Trajectories, their index and goodness -/

/-- Translation in time acts on the trajectories between two connections. -/
theorem isFlowLine_translate {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))}
    {α β : FrameOneForm A} {B : ℝ → FrameOneForm A} (hα : P.IsConnection α)
    (hβ : P.IsConnection β) (h : IsFlowLine g π L α β B) (s : ℝ) :
    IsFlowLine g π L α β fun t => B (t + s) :=
  GaugeAnalysis.isFlowLine_comp_add hα hβ h s

/-- A trajectory has one pair of ends. -/
theorem isFlowLine_ends {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))}
    {α β α' β' : FrameOneForm A} {B : ℝ → FrameOneForm A} (hα : P.IsConnection α)
    (hβ : P.IsConnection β) (hα' : P.IsConnection α') (hβ' : P.IsConnection β')
    (h : IsFlowLine g π L α β B) (h' : IsFlowLine g π L α' β' B) : α = α' ∧ β = β' :=
  GaugeAnalysis.ends_unique_of_isFlowLine hα hβ hα' hβ' h h'

/-- A stationary path is a trajectory only at a critical point, and only from it to itself. -/
theorem isFlowLine_stationary_iff {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))}
    {α β C : FrameOneForm A} (hα : P.IsConnection α) (hβ : P.IsConnection β) :
    IsFlowLine g π L α β (fun _ => C) ↔ C ∈ criticalForms g π L ∧ α = C ∧ β = C :=
  GaugeAnalysis.isFlowLine_const_iff hα hβ

/-- Run backwards, a trajectory is one between the exchanged ends only if it is stationary: the
flow has a direction. -/
theorem isFlowLine_reverse_iff {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))}
    {α β : FrameOneForm A} {B : ℝ → FrameOneForm A} (hα : P.IsConnection α)
    (hβ : P.IsConnection β) (h : IsFlowLine g π L α β B) :
    IsFlowLine g π L β α (fun t => B (-t)) ↔
      α ∈ criticalForms g π L ∧ α = β ∧ B = fun _ => α :=
  GaugeAnalysis.isFlowLine_reverse_iff hα hβ h

/-- On an eigenform of the curl with eigenvalue `k` in a Euclidean chart a trajectory moves with
velocity `-k B`: it descends. -/
theorem isFlowLine_velocity {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) {i : A.Index}
    (hg : ∀ y, g.gram i y = 1) {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (h : IsFlowLine g ([] : Perturbation A U w) L α β B) {c k t : ℝ}
    (hB : ∀ y, B t i y = GaugeAnalysis.curlEigen c k y) {x : Coord 3} (hx : x ∈ A.domain i)
    (μ : Fin 3) : deriv (fun s => B s i x μ) t = -(k • B t i x μ) := by
  rw [← GaugeAnalysis.vectorField_curlEigen L hg hB x μ]
  exact eq_neg_of_add_eq_zero_left (h.2.2.1 t i μ x hx)

/-- A translated path has the same index, so that the index is one of unparametrised
trajectories. -/
theorem hasIndex_translate {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    (B : ℝ → FrameOneForm A) (s : ℝ) (d : ℤ) :
    HasIndex g π L (fun t => B (t + s)) d ↔ HasIndex g π L B d :=
  GaugeAnalysis.hasIndex_comp_add_iff g π L s

/-- A translate of a regular path is regular. -/
theorem isRegular_translate {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    (B : ℝ → FrameOneForm A) (s : ℝ) :
    IsRegular g π L (fun t => B (t + s)) ↔ IsRegular g π L B :=
  GaugeAnalysis.isRegular_comp_add_iff g π L s

/-- Without perturbation a path has at most one index. -/
theorem hasIndex_unique {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    {B : ℝ → FrameOneForm A} {d d' : ℤ} (h : HasIndex g ([] : Perturbation A U w) L B d)
    (h' : HasIndex g ([] : Perturbation A U w) L B d') : d = d' :=
  GaugeAnalysis.hasIndex_nil_unique g L h h'

/-- The linearised operator sends zero to zero. -/
theorem linearizedOperator_zero {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    (B : ℝ → FrameOneForm A) : AgreeOnCharts (linearizedOperator g π L B 0) 0 := by
  intro t i x _
  have hr : ∀ μ, raised g (0 : FrameOneForm A) i μ = fun _ => 0 := fun μ => by
    funext y
    simp [raised, smul_zero_end]
  have hs : ∀ s : ℝ, B t + s • (0 : FrameOneForm A) = B t := fun s => by
    funext j y ν
    show B t j y ν + s • (0 : End3) = B t j y ν
    rw [smul_zero_end, add_zero]
  constructor
  · simp [linearizedOperator, extendedHessian, covAdjoint, hr, pderiv]
  · funext μ
    simp [linearizedOperator, extendedHessian, starTwo, covCurl, covDeriv, pderiv,
      Perturbation.gradientDeriv, hs]

/-- Without kernel the index is not positive: the kernel counts positively. -/
theorem hasIndex_nonpos_of_injective {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    {B : ℝ → FrameOneForm A} {d : ℤ} (h : HasIndex g π L B d)
    (hker : ∀ u ∈ cylinderSections P,
      AgreeOnCharts (linearizedOperator g π L B u) 0 → u = 0) : d ≤ 0 := by
  obtain ⟨k, m, v, z, hd, hv, hv', -, -, -⟩ := h
  have hk : k = 0 := by
    by_contra hne
    exact hv.ne_zero (⟨0, Nat.pos_of_ne_zero hne⟩ : Fin k) (hker _ (hv' _).1 (hv' _).2)
  omega

set_option synthInstance.maxHeartbeats 80000 in
/-- A regular path has index at least zero: regular moduli spaces of negative dimension are
empty. -/
theorem hasIndex_nonneg_of_isRegular {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    {B : ℝ → FrameOneForm A} {d : ℤ} (h : HasIndex g π L B d) (hreg : IsRegular g π L B) :
    0 ≤ d := by
  obtain ⟨k, m, v, z, hd, -, -, -, hz, hu⟩ := h
  have hm : m = 0 := by
    by_contra hne
    have hzero := GaugeAnalysis.zero_mem_cylinderSections P
    let j : Fin m := ⟨0, Nat.pos_of_ne_zero hne⟩
    obtain ⟨u, hu₁, hu₂⟩ := hreg _ ((GaugeAnalysis.decayingSections P).neg_mem (hz j))
    obtain ⟨c, -, huniq⟩ := hu 0 hzero
    have h0 := huniq 0 ⟨0, hzero, fun t i x hx => by
      rw [Finset.sum_eq_zero fun l _ => by rw [Pi.zero_apply, zero_smul ℝ (z l)], add_zero]
      exact linearizedOperator_zero g π L B t i x hx⟩
    have h1 := huniq (Pi.single j 1) ⟨u, hu₁, fun t i x hx => by
      rw [Finset.sum_eq_single j
        (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_smul ℝ (z l)]) (by simp),
        Pi.single_eq_same, one_smul ℝ (z j)]
      obtain ⟨e1, e2⟩ := hu₂ t i x hx
      simp [e1, e2]⟩
    have e := congrFun (h1.trans h0.symm) j
    rw [Pi.single_eq_same, Pi.zero_apply] at e
    exact one_ne_zero e
  omega

/-- A perturbation that is good up to an index is good up to each smaller one. -/
theorem isGoodUpTo_of_le {j k : ℤ} (hjk : j ≤ k) (h : IsGoodUpTo g π k) : IsGoodUpTo g π j :=
  GaugeAnalysis.isGoodUpTo_mono hjk h

/-- Up to the index of goodness trajectories are regular, so none of them has negative index. -/
theorem hasIndex_nonneg_of_isGoodUpTo {k : ℤ} (h : IsGoodUpTo g π k) (c : MarkedConnection A U w)
    {β : FrameOneForm A} {B : ℝ → FrameOneForm A} {d : ℤ}
    (hc : c.form ∈ criticalForms g π c.spin) (hβ : β ∈ criticalForms g π c.spin)
    (hB : IsFlowLine g π c.spin c.form β B) (hd : HasIndex g π c.spin B d) (hdk : d ≤ k) : 0 ≤ d :=
  hasIndex_nonneg_of_isRegular g π c.spin hd
    ((Supplements.isGoodOver h c hc).2 β hβ B hB d hdk hd)

/-- Without perturbation the moduli spaces of index zero of good data hold the stationary lines
alone: such a trajectory stands at one critical point, and none joins two different ones. -/
theorem stationary_of_isGoodUpTo_index_zero {k : ℤ} (hk : 0 ≤ k)
    (h : IsGoodUpTo g ([] : Perturbation A U w) k) (c : MarkedConnection A U w)
    {β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (hc : c.form ∈ criticalForms g ([] : Perturbation A U w) c.spin)
    (hβ : β ∈ criticalForms g ([] : Perturbation A U w) c.spin)
    (hB : IsFlowLine g ([] : Perturbation A U w) c.spin c.form β B)
    (h0 : HasIndex g ([] : Perturbation A U w) c.spin B 0) :
    (∀ t, B t = c.form) ∧ β = c.form := by
  obtain ⟨e, e'⟩ := GaugeAnalysis.eq_const_of_isRegular_index_zero hc.1 hβ.1 hB
    ((Supplements.isGoodOver h c hc).2 β hβ B hB 0 hk h0) h0
  exact ⟨fun t => congrFun e t, e'.symm⟩

/-- One degenerate critical point spoils goodness up to every index. -/
theorem not_isGoodUpTo_of_degenerate (c : MarkedConnection A U w)
    (hc : c.form ∈ criticalForms g π c.spin) (h : ¬ IsNondegenerate g π c.spin c.form) (k : ℤ) :
    ¬ IsGoodUpTo g π k :=
  GaugeAnalysis.not_isGoodUpTo_of_degenerate c hc h k

/-- An oriented atlas with convex charts, a metric and a good perturbation that is a finite sum of
cylinder functions are data for the complex. -/
def dataOfGood (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (h : ∀ k, IsGoodUpTo g π k) : FloerData I S U w :=
  ⟨A, ho, hA, g, π, h 2⟩

/-- Criticality and non-degeneracy depend on the isomorphism class of the marked connection alone,
for every perturbation. -/
theorem criticalForms_isNondegenerate_iff_of_isIso [IsManifold I ∞ M] [T2Space M]
    {c c' : MarkedConnection A U w} {τ : FrameZeroForm A} (h : c.IsIso c' τ) :
    (c'.form ∈ criticalForms g π c'.spin ↔ c.form ∈ criticalForms g π c.spin) ∧
      (IsNondegenerate g π c'.spin c'.form ↔ IsNondegenerate g π c.spin c.form) :=
  ⟨GaugeAnalysis.mem_criticalSet_iff_of_isIso g π h, GaugeAnalysis.isNondegenerate_iff_of_isIso g π h⟩

/-- The formal dimension of a trajectory does not depend on the choices of kernel and cokernel,
whatever the perturbation. -/
theorem trajectory_index_unique [IsManifold I ∞ M] [T2Space M] {P : BifoldBundle A}
    {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm A} {B : ℝ → FrameOneForm A} {d d' : ℤ}
    (hB : IsFlowLine g π L α β B) (h : HasIndex g π L B d) (h' : HasIndex g π L B d') : d = d' :=
  GaugeAnalysis.hasIndex_unique_of_isConnection g π L hB.1 h h'

/-- At a connection the extended Hessian of every perturbation is linear on the pairs of a section
and a 1-form of the adjoint bundle. -/
theorem extendedHessian_additive [IsManifold I ∞ M] [T2Space M] {P : BifoldBundle A}
    (L : SpinLift P (U \ (S ∪ w))) {B : FrameOneForm A} (hB : P.IsConnection B)
    {u v : FramePair A} (hu : P.IsZeroForm u.1 ∧ P.IsOneForm u.2)
    (hv : P.IsZeroForm v.1 ∧ P.IsOneForm v.2) (c : ℝ) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) :
    (extendedHessian g π L B (u + c • v)).1 i x =
        (extendedHessian g π L B u).1 i x + c • (extendedHessian g π L B v).1 i x ∧
      (extendedHessian g π L B (u + c • v)).2 i x =
        (extendedHessian g π L B u).2 i x + c • (extendedHessian g π L B v).2 i x :=
  GaugeAnalysis.extendedHessian_linear g π L hB hu hv c hx

/-- At a non-degenerate connection no non-zero 1-form in the Coulomb slice is killed by the
linearised gradient. -/
theorem eq_zero_of_isNondegenerate [IsManifold I ∞ M] [T2Space M] {P : BifoldBundle A}
    {L : SpinLift P (U \ (S ∪ w))} {B b : FrameOneForm A} (h : IsNondegenerate g π L B)
    (hb : P.IsOneForm b) (hgauge : ∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0)
    (hlin : ∀ i, ∀ x ∈ A.domain i, ∀ μ,
      starTwo g (covCurl B b) i x μ + π.gradientDeriv g L B b i x μ = 0) : b = 0 :=
  GaugeAnalysis.eq_zero_of_isNondegenerate g π h hb hgauge hlin

/-! ### The critical set -/

/-- The space of marked connections up to isomorphism. -/
abbrev ConfigurationSpace (A : BifoldAtlas 3 I M S) (U w : Set M) : Type _ :=
  Quot fun c c' : MarkedConnection A U w => ∃ τ, c.IsIso c' τ

/-- The point of this space that a point of the critical set is. -/
def configuration : criticalSet g π → ConfigurationSpace A U w :=
  Quot.map (fun c => c.1) fun _ _ h => h

/-- Two marked connections are one point of the space exactly if they are isomorphic. -/
theorem configurationSpace_eq_iff (c c' : MarkedConnection A U w) :
    (Quot.mk _ c : ConfigurationSpace A U w) = Quot.mk _ c' ↔ ∃ τ, c.IsIso c' τ := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel x y h => exact h
  | refl x => exact ⟨_, GaugeAnalysis.BifoldConnection.isIso_refl x⟩
  | symm x y _ h =>
    obtain ⟨τ, h⟩ := h
    exact ⟨_, GaugeAnalysis.BifoldConnection.isIso_symm h⟩
  | trans x y z _ _ h h' =>
    obtain ⟨τ, h⟩ := h
    obtain ⟨τ', h'⟩ := h'
    exact ⟨_, GaugeAnalysis.BifoldConnection.isIso_trans h h'⟩

/-- The critical set is a subset of the space of marked connections up to isomorphism. -/
theorem configuration_injective : Function.Injective (configuration g π) := by
  rintro ⟨c⟩ ⟨c'⟩ h
  exact Quot.sound ((configurationSpace_eq_iff c.1 c'.1).1 h)

/-- A marked connection represents a point of the critical set exactly if the gradient of the
functional vanishes at it. -/
theorem mem_range_configuration_iff [IsManifold I ∞ M] [T2Space M] (c : MarkedConnection A U w) :
    Quot.mk _ c ∈ range (configuration g π) ↔
      ∀ i, ∀ x ∈ A.domain i, vectorField g π c.spin c.form i x = 0 := by
  refine ⟨?_, fun h => ⟨Quot.mk _ ⟨c, c.isConnection, h⟩, rfl⟩⟩
  rintro ⟨⟨c'⟩, h⟩
  obtain ⟨τ, hτ⟩ := (configurationSpace_eq_iff c'.1 c).1 h
  exact ((GaugeAnalysis.mem_criticalSet_iff_of_isIso g π hτ).2 c'.2).2

/-- Without perturbation the critical set is the representation variety: the classes of the flat
marked connections. -/
theorem mem_range_configuration_iff_flat [IsManifold I ∞ M] [T2Space M]
    (c : MarkedConnection A U w) :
    Quot.mk _ c ∈ range (configuration g ([] : Perturbation A U w)) ↔
      ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature c.form i x μ ν = 0 := by
  refine (mem_range_configuration_iff g [] c).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact ((mem_criticalForms_iff_flat g c.spin c.form).1 ⟨c.isConnection, h⟩).2
  · exact ((mem_criticalForms_iff_flat g c.spin c.form).2 ⟨c.isConnection, h⟩).2

/-- On space the flat connections `0` and `-J dx₀` are one point of the critical set. -/
theorem criticalSet_flat_eq :
    (Quot.mk _ ⟨flatMarked 0, constForm_mem_criticalForms 0⟩ : criticalSet flatMetric noTerms) =
      Quot.mk _ ⟨flatMarked (-1), constForm_mem_criticalForms (-1)⟩ :=
  Quot.sound ⟨_, isIso_rotated.1⟩

/-- A differentiable function whose partial derivatives are smooth multiples of it is smooth. -/
theorem contDiff_of_parallel {τ : Coord 3 → End3} {b : Coord 3 → Fin 3 → End3}
    (hb : ∀ μ, ContDiff ℝ ∞ fun x => b x μ) (hτ : Differentiable ℝ τ)
    (h : ∀ x μ, pderiv μ τ x = -(b x μ * τ x)) : ContDiff ℝ ∞ τ := by
  have e : fderiv ℝ τ = fun x => ∑ μ,
      (EuclideanSpace.proj (𝕜 := ℝ) μ).smulRight (-(b x μ * τ x)) := by
    refine funext fun x => ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun μ => ?_)
    simp [← h, pderiv]
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 hτ.continuous
  | succ n ih =>
    refine (contDiff_succ_iff_fderiv (n := n)).2 ⟨hτ, by simp, ?_⟩
    rw [e]
    refine ContDiff.sum fun μ _ => ?_
    have hm : ContDiff ℝ n fun x => -(b x μ * τ x) := ((contDiff_infty.1 (hb μ) n).mul ih).neg
    exact contDiff_const.smulRight hm

/-- The product connection on space with no marked region. -/
def unmarked : MarkedConnection (smoothAtlas 3) ∅ ∅ where
  bundle := trivialBundle
  form := constForm 0
  isConnection := isConnection_trivialBundle contDiff_const
  spin := flatLift (by simp)
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- On space with no marked region and without perturbation the critical set is one point: every
flat connection is isomorphic to the product connection. -/
theorem card_criticalSet_space :
    Nat.card (criticalSet flatMetric ([] : Perturbation (smoothAtlas 3) ∅ ∅)) = 1 := by
  have h0 : unmarked.form ∈
      criticalForms flatMetric ([] : Perturbation (smoothAtlas 3) ∅ ∅) unmarked.spin :=
    (mem_criticalForms_iff_flat _ _ _).2 ⟨unmarked.isConnection, fun i x _ μ ν => by
      simp [unmarked, curvature, constForm, zero_smul_end, pderiv_const]⟩
  refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨unmarked, h0⟩, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨u, τ, -, hd, hl, hp⟩ := FarTopology.Excision.ParallelFrame.exists_frame
    c.isConnection (i := ()) rfl fun x μ ν =>
      ((mem_criticalForms_iff_flat _ _ _).1 hc).2 () x (mem_univ _) μ ν
  have hτ := contDiff_of_parallel (fun μ => contDiffOn_univ.1 (c.isConnection.1 () μ)) hd hp
  refine (Quot.sound ⟨fun _ => τ, ⟨fun _ => hτ.contDiffOn,
    fun _ x _ => FurtherProofs.InstantonKnot.Official.isRotation_of_lifts (hl x),
    fun _ _ x y hx _ e => ?_⟩, fun _ x _ μ => ?_, fun _ _ _ _ => 1,
    fun _ _ _ _ _ _ _ _ _ h => h.1.elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.1.elim,
    fun _ _ _ _ _ _ _ => continuousOn_const⟩).symm
  · obtain rfl : x = y := e
    exact (congrArg (· * τ x) (c.bundle.transition_self () x hx)).trans
      ((one_mul _).trans (mul_one _).symm)
  · have e : (constForm 0) () x μ = 0 := by simp [constForm, zero_smul_end]
    calc c.form () x μ * τ x = 0 - pderiv μ τ x := by rw [hp, zero_sub, neg_neg]
      _ = τ x * constForm 0 () x μ - pderiv μ τ x := by rw [e, mul_zero_end]

/-- The connection `x₁ J dx₀` represents no point of the critical set. -/
theorem shearMarked_notMem_range :
    Quot.mk _ shearMarked ∉ range (configuration flatMetric noTerms) := fun h =>
  shearForm_notMem_criticalForms
    ⟨shearMarked.isConnection, (mem_range_configuration_iff flatMetric noTerms shearMarked).1 h⟩

/-- No isomorphism leads from the one marking of the product connection off the axis to the other,
whatever the rotations. -/
theorem not_isIso_markings (τ : FrameZeroForm (smoothAtlas 3)) :
    ¬ twistedMarked.IsIso untwistedMarked τ := fun h => by
  have hτ : ContDiff ℝ ∞ (τ ()) := contDiffOn_univ.1 (h.1.1 ())
  have hd (x : Coord 3) : fderiv ℝ (τ ()) x = 0 := by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun μ => ?_)
    simpa [twistedMarked, untwistedMarked, pderiv, zero_smul_end, mul_zero_end, zero_mul_end]
      using h.2.1 () x (mem_univ _) μ
  have hc (x : Coord 3) : τ () x = τ () 0 :=
    is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hτ.differentiable (by simp)) hd x 0
  have hr := h.1.2.1 () 0 (mem_univ _)
  obtain ⟨q, hq⟩ := FarTopology.Excision.ParallelFrame.exists_lifts hr
  have hs := (GaugeAnalysis.BifoldConnection.isIso_symm h).1.2.1 () 0 (mem_univ _)
  -- the constant rotation back is an automorphism of the second marking
  have h2 : untwistedMarked.IsIso untwistedMarked fun _ _ => star (τ () 0) := by
    refine ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => hs, fun _ _ _ _ _ _ _ => ?_⟩,
      fun _ x _ μ => ?_, fun _ _ _ _ => star q, fun _ _ _ _ _ _ _ _ _ _ => ?_,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ => continuousOn_const⟩
    · exact (one_mul _).trans (mul_one _).symm
    · simp [untwistedMarked, pderiv, zero_smul_end]
    · exact (one_mul (star (τ () 0))).symm ▸ GaugeAnalysis.BifoldConnection.liftsRotation_star hr hq
    · exact (mul_one _).trans (one_mul _).symm
  have h3 := (GaugeAnalysis.BifoldConnection.isIso_trans h h2).2.2
  have e : (fun i x => star (τ () 0) * τ i x : FrameZeroForm (smoothAtlas 3)) = fun _ _ => 1 :=
    funext fun _ => funext fun x => (congrArg (star (τ () 0) * ·) (hc x)).trans hr.1
  rw [e] at h3
  exact not_isCompatible_twistedMarking h3

/-- The marking counts: the product connection with the two markings of the complement of the axis
gives two points of the critical set. -/
theorem criticalSet_markings :
    ∃ x y : criticalSet flatMetric ([] : Perturbation (smoothAtlas 3) offLine ∅), x ≠ y ∧
      configuration _ _ x = Quot.mk _ twistedMarked ∧
        configuration _ _ y = Quot.mk _ untwistedMarked := by
  have hF : ∀ i, ∀ x ∈ (smoothAtlas 3).domain i, ∀ μ ν, curvature (constForm 0) i x μ ν = 0 :=
    fun i x _ μ ν => by simp [curvature, constForm, zero_smul_end, pderiv_const]
  have hB (c : MarkedConnection (smoothAtlas 3) offLine ∅) (hc : c.form = constForm 0) :
      c.form ∈ criticalForms flatMetric ([] : Perturbation (smoothAtlas 3) offLine ∅) c.spin :=
    (mem_criticalForms_iff_flat _ _ _).2 ⟨c.isConnection, hc ▸ hF⟩
  refine ⟨Quot.mk _ ⟨twistedMarked, hB _ rfl⟩, Quot.mk _ ⟨untwistedMarked, hB _ rfl⟩, fun h => ?_,
    rfl, rfl⟩
  obtain ⟨τ, hτ⟩ := (configurationSpace_eq_iff _ _).1 (congrArg (configuration _ _) h)
  exact not_isIso_markings τ hτ

/-! ### Generators, the differential and homology -/

variable (a : FloerData I S U w)

/-- Two critical points give the same generator exactly if they are isomorphic as marked
connections. -/
theorem criticalClass_eq_iff (c c' : a.CriticalPoint) :
    (Quot.mk _ c : a.CriticalClass) = Quot.mk _ c' ↔ ∃ τ, c.1.IsIso c'.1 τ :=
  GaugeAnalysis.criticalClass_eq_iff a c c'

/-- The generators are classes of marked connections: where the marking data admit none, there is no
generator. -/
theorem isEmpty_criticalClass_of_isEmpty [IsEmpty (MarkedConnection a.atlas U w)] :
    IsEmpty a.CriticalClass :=
  ⟨fun x => isEmptyElim (Quot.exists_rep x).choose.1⟩

/-- The entry from `x` to `y` is the parity of the number of unparametrised trajectories of index
one from `x` to `y`. -/
theorem differential_entry [Finite a.CriticalClass] (x y : a.CriticalClass) :
    a.differential (Finsupp.single x 1) y =
      ((Nat.card (a.UnparametrisedTrajectory x y) : ℕ) : ZMod 2) :=
  GaugeAnalysis.differential_single a x y

/-- The stated default: a generator whose row has infinitely many non-zero entries goes to
zero. -/
theorem differential_infinite_row (x : a.CriticalClass)
    (h : {y | ((Nat.card (a.UnparametrisedTrajectory x y) : ℕ) : ZMod 2) ≠ 0}.Infinite) :
    a.differential (Finsupp.single x 1) = 0 := by
  rw [FloerData.differential, Finsupp.linearCombination_single, one_smul]
  refine finsum_of_infinite_support ?_
  simpa [Function.support] using h

/-- One trajectory of index one from `x` to `y`, the only classes, gives `d x = y` and `d y = 0`. -/
theorem differential_of_one_trajectory {x y : a.CriticalClass} (hxy : x ≠ y)
    (hall : ∀ z, z = x ∨ z = y) (h1 : Nat.card (a.UnparametrisedTrajectory x y) = 1)
    (h0 : ∀ p q, (p, q) ≠ (x, y) → IsEmpty (a.Trajectory p q)) :
    a.differential (Finsupp.single x 1) = Finsupp.single y 1 ∧
      a.differential (Finsupp.single y 1) = 0 :=
  GaugeAnalysis.differential_single_of_one_trajectory a hxy hall h1 h0

/-- A translate of a trajectory is a trajectory between the same classes and the same
unparametrised one. -/
theorem trajectory_translate {x y : a.CriticalClass} (T : a.Trajectory x y) (s : ℝ) :
    ∃ T' : a.Trajectory x y, T'.1.1 = T.1.1 ∧ (∀ t, T'.1.2 t = T.1.2 (t + s)) ∧
      (Quot.mk _ T' : a.UnparametrisedTrajectory x y) = Quot.mk _ T :=
  GaugeAnalysis.exists_trajectory_translate a T s

/-- Two trajectories are one unparametrised trajectory exactly if, after a translation, one
isomorphism of marked connections, lifts included, carries one to the other at all times. -/
theorem unparametrisedTrajectory_eq_iff {x y : a.CriticalClass} (T T' : a.Trajectory x y) :
    (Quot.mk _ T : a.UnparametrisedTrajectory x y) = Quot.mk _ T' ↔
      ∃ τ s, ∀ t, (GaugeAnalysis.trajectorySlice a T (t + s)).IsIso
        (GaugeAnalysis.trajectorySlice a T' t) τ :=
  GaugeAnalysis.unparametrisedTrajectory_eq_iff a T T'

/-- The trajectory `T'` is `T` moved in time, up to an isomorphism of marked connections. -/
def IsShift {x y : a.CriticalClass} (T T' : a.Trajectory x y) : Prop :=
  ∃ τ s, ∀ t, (GaugeAnalysis.trajectorySlice a T (t + s)).IsIso (GaugeAnalysis.trajectorySlice a T' t) τ

/-- A family of trajectories that are all shifts of one counts once in the differential, and the
shifts of two that are no shifts of one another count as nothing: entries are taken up to
translation and modulo two. -/
theorem differential_up_to_translation [Finite a.CriticalClass] {x y : a.CriticalClass}
    (T₁ T₂ : a.Trajectory x y) :
    ((∀ T', IsShift a T₁ T') → a.differential (Finsupp.single x 1) y = 1) ∧
      (¬ IsShift a T₁ T₂ → (∀ T', IsShift a T₁ T' ∨ IsShift a T₂ T') →
        a.differential (Finsupp.single x 1) y = 0) :=
  ⟨GaugeAnalysis.differential_single_eq_one_of_translates a T₁,
    GaugeAnalysis.differential_single_eq_zero_of_two a T₁ T₂⟩

/-- Two classes joined by one trajectory cancel in the homology. -/
theorem subsingleton_homology_of_one_trajectory {x y : a.CriticalClass} (hxy : x ≠ y)
    (hall : ∀ z, z = x ∨ z = y) (h1 : Nat.card (a.UnparametrisedTrajectory x y) = 1)
    (h0 : ∀ p q, (p, q) ≠ (x, y) → IsEmpty (a.Trajectory p q)) : Subsingleton a.homology :=
  GaugeAnalysis.subsingleton_homology_of_one_trajectory a hxy hall h1 h0

/-- If the square of the differential is zero, the dimension of the homology is the number of
generators less twice the rank of the differential. -/
theorem finrank_homology [Finite a.CriticalClass] (h : a.differential ∘ₗ a.differential = 0) :
    Module.finrank (ZMod 2) a.homology +
      2 * Module.finrank (ZMod 2) (LinearMap.range a.differential) = Nat.card a.CriticalClass :=
  GaugeAnalysis.finrank_homology_add a h

/-- One class without trajectories of index one gives `ZMod 2`. -/
theorem homology_of_one_class [Unique a.CriticalClass] (h : ∀ x y, IsEmpty (a.Trajectory x y)) :
    Nonempty (a.homology ≃ₗ[ZMod 2] ZMod 2) :=
  GaugeAnalysis.nonempty_homology_equiv_of_unique a h

end General

/-! ### Brackets and the volume factor -/

/-- The generators about the first two axes do not commute: their bracket is not minus itself. -/
theorem bracket_ne_neg :
    generator * generator' - generator' * generator ≠
      -(generator * generator' - generator' * generator) := fun h => by
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 0 1) 1) h
  simp [generator, generator', ofMatrix_apply, Fin.sum_univ_three, mul_apply_eq_comp] at this
  all_goals linarith

/-- The connection and the 1-form with the constant components `J dx₀` and `J' dx₀`: the part on
sections of the image is their bracket `[J, J']`. -/
theorem extendedHessian_bracket (x : Coord 3) :
    (extendedHessian flatMetric noTerms spaceLift
        (fun _ _ μ => if μ = 0 then generator else 0)
        (0, fun _ _ μ => if μ = 0 then generator' else 0)).1 () x =
      generator * generator' - generator' * generator := by
  refine Eq.trans (GaugeAnalysis.extendedHessian_fst_of_const spaceLift (fun _ => rfl)
    (b := fun μ : Fin 3 => if μ = 0 then generator else 0)
    (e := fun μ : Fin 3 => if μ = 0 then generator' else 0) (fun _ => rfl) (fun _ => rfl) x) ?_
  simp

/-- The Euclidean metric scaled by four. -/
def scaledMetric : BifoldMetric (smoothAtlas 3) where
  gram _ _ := (4 : ℝ) • 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one.smul (by norm_num)
  gram_lift i j V ψ hl r hr := by
    simp [jacobian_of_eventuallyEq_id (smoothAtlas_lift (U := V) hl hr).1]

/-- Lengths doubled, the divergence of `x₀ J dx₀` is a quarter of what it was. -/
theorem extendedHessian_scaled (x : Coord 3) :
    (extendedHessian scaledMetric noTerms spaceLift productForm
        (0, fun _ y μ => if μ = 0 then y 0 • generator else 0)).1 () x =
      (1 / 4 : ℝ) • generator := by
  have hinv : ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = (1 / 4 : ℝ) • 1 :=
    Matrix.inv_eq_right_inv (by simp [smul_smul])
  have hdet : ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 8 ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one]; norm_num
  have hraised : ∀ μ : Fin 3, raised scaledMetric
      (fun _ y ν => if ν = 0 then y 0 • generator else 0) () μ =
        fun y => if μ = 0 then y 0 • ((2 : ℝ) • generator) else 0 := fun μ => by
    funext y
    have e : (8 : ℝ) * (4⁻¹ * y 0) = y 0 * 2 := by ring
    fin_cases μ <;>
      simp [raised, scaledMetric, hinv, hdet, Matrix.one_apply, smul_smul,
        zero_smul_end, smul_zero_end, e]
  show -covAdjoint scaledMetric productForm
    (fun _ y ν => if ν = 0 then y 0 • generator else 0) () x = _
  have hgram : scaledMetric.gram () x = (4 : ℝ) • 1 := rfl
  simp only [covAdjoint, hraised, hgram, hdet]
  simp [Fin.sum_univ_three, pderiv_const, productForm, smul_smul]
  simp_rw [← smul_smul]
  rw [pderiv_coord_smul]
  simp [smul_smul]
  norm_num

/-- With lengths doubled the star of `J dx₁ ∧ dx₂` is half of `J dx₀`. -/
theorem starTwo_scaled (μ : Fin 3) :
    starTwo scaledMetric
        (fun _ _ a b => if a = 1 ∧ b = 2 then generator else
          if a = 2 ∧ b = 1 then -generator else 0) () 0 μ =
      if μ = 0 then (1 / 2 : ℝ) • generator else 0 := by
  refine (GaugeAnalysis.starTwo_of_conformal (φ := fun _ => (2 : ℝ)) (g := scaledMetric) two_pos
    (show (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = (2 : ℝ) ^ 2 • 1 by norm_num) _ μ).trans ?_
  fin_cases μ <;> simp [smul_zero_end]

open GaugeAnalysis.CylinderExamples GaugeAnalysis.GradientExamples in
/-- The perturbation enters the vector field with the sign of `CS + f`: at the winding connection
the cylinder function of the linking torus adds a positive multiple of `J` along the core. -/
theorem vectorField_perturbed :
    ∃ k : ℝ, 0 < k ∧
      vectorField flatMetric [(1, linkingDatum)] twistedLift (windingConnection (1 / 2)) ()
          (pt 0 2 0) 2 =
        vectorField flatMetric ([] : Perturbation (smoothAtlas 3) univ FlatModel.axis) twistedLift
          (windingConnection (1 / 2)) () (pt 0 2 0) 2 + k • generator := by
  obtain ⟨k, hk, e⟩ := gradient_linkingDatum_core one_pos flatMetric fun _ _ => by simp; rfl
  refine ⟨k, hk, ?_⟩
  refine (vectorField_apply flatMetric [(1, linkingDatum)] twistedLift _ _ _ _).trans
    (Eq.trans ?_ (congrArg (· + k • generator)
      (vectorField_apply flatMetric ([] : Perturbation (smoothAtlas 3) univ FlatModel.axis)
        twistedLift _ _ _ _).symm))
  erw [e, gradient_nil_eq, inv_one, one_mul]
  exact (congrArg (· + k • generator) (add_zero _)).symm

/-! ### A non-degenerate example -/

open InstantonFloer.Admissible.TorusModel in
/-- On the flat three-torus the product connection in frames with the holonomy of the Klein
four-group is a non-degenerate critical marked connection. -/
theorem torus_nondegenerate :
    GaugeAnalysis.TwistedTorus.markedConnection.form ∈
        criticalForms metric ([] : Perturbation atlas ∅ ∅)
          GaugeAnalysis.TwistedTorus.markedConnection.spin ∧
      IsNondegenerate metric ([] : Perturbation atlas ∅ ∅)
        GaugeAnalysis.TwistedTorus.markedConnection.spin
        GaugeAnalysis.TwistedTorus.markedConnection.form :=
  GaugeAnalysis.TwistedTorus.markedConnection_nondegenerate

open InstantonFloer.Admissible.TorusModel in
/-- Marked on all of the three-torus with monodromy `-1` round a circle, as for an odd class, that
connection is a non-degenerate critical point of the unperturbed functional. -/
theorem torus_odd_nondegenerate :
    GaugeAnalysis.TwistedTorus.circleConnection.form ∈
        criticalForms metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle)
          GaugeAnalysis.TwistedTorus.circleConnection.spin ∧
      IsNondegenerate metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle)
        GaugeAnalysis.TwistedTorus.circleConnection.spin
        GaugeAnalysis.TwistedTorus.circleConnection.form :=
  GaugeAnalysis.TwistedTorus.circleConnection_nondegenerate

open InstantonFloer.Admissible.TorusModel in
/-- The constant trajectory at that connection is regular, and its index is zero alone. -/
theorem torus_index_zero :
    IsFlowLine metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle)
        GaugeAnalysis.TwistedTorus.circleConnection.spin GaugeAnalysis.TwistedTorus.circleConnection.form
        GaugeAnalysis.TwistedTorus.circleConnection.form
        (fun _ => GaugeAnalysis.TwistedTorus.circleConnection.form) ∧
      IsRegular metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle)
        GaugeAnalysis.TwistedTorus.circleConnection.spin
        (fun _ => GaugeAnalysis.TwistedTorus.circleConnection.form) ∧
      ∀ d, HasIndex metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle)
        GaugeAnalysis.TwistedTorus.circleConnection.spin
        (fun _ => GaugeAnalysis.TwistedTorus.circleConnection.form) d ↔ d = 0 :=
  ⟨GaugeAnalysis.WebIndexValue.circleConnection_hasIndex.2.2.1,
    GaugeAnalysis.WebIndexValue.circleConnection_hasIndex.2.2.2.1,
    GaugeAnalysis.WebIndexValue.circleConnection_hasIndex.2.2.2.2⟩

open InstantonFloer.Admissible.TorusModel in
/-- **A good perturbation with critical points and a trajectory.**  On the flat three-torus marked
along a circle the zero perturbation is good up to every index.  There is a critical point, and the
stationary trajectory at it has index zero and is regular. -/
theorem torus_isGoodUpTo :
    (∀ k, IsGoodUpTo metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle) k) ∧
      ∃ c : MarkedConnection atlas univ GaugeAnalysis.TwistedTorus.dualCircle,
        c.form ∈ criticalForms metric
            ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle) c.spin ∧
          IsFlowLine metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle) c.spin
              c.form c.form (fun _ => c.form) ∧
            HasIndex metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle) c.spin
                (fun _ => c.form) 0 ∧
              IsRegular metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle)
                c.spin fun _ => c.form :=
  ⟨FurtherProofs.InstantonKnot.TorusClasses.isGoodUpTo_nil,
    GaugeAnalysis.TwistedTorus.circleConnection,
    GaugeAnalysis.TwistedTorus.circleConnection_nondegenerate.1,
    GaugeAnalysis.WebIndexValue.circleConnection_hasIndex.2.2.1,
    (GaugeAnalysis.WebIndexValue.circleConnection_hasIndex.2.2.2.2 0).2 rfl,
    GaugeAnalysis.WebIndexValue.circleConnection_hasIndex.2.2.2.1⟩

open InstantonFloer.Admissible.TorusModel in
/-- At the product connection of the trivial bundle on the flat torus the twelve constant pairs of
a section and a 1-form are the cokernel and there is no kernel: the index of the constant
trajectory is minus twelve and nothing else, and it is not regular. -/
theorem torus_product_index {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) :
    (∀ d, HasIndex metric ([] : Perturbation atlas U w) L (fun _ => (0 : FrameOneForm atlas)) d ↔
      d = -12) ∧
    ¬ IsRegular metric ([] : Perturbation atlas U w) L fun _ => (0 : FrameOneForm atlas) :=
  ⟨fun _ => GaugeAnalysis.WebObstructed.hasIndex_product_iff L,
    GaugeAnalysis.WebObstructed.not_isRegular_product L⟩

open InstantonFloer.Admissible.TorusModel in
/-- **A good perturbation on a closed manifold**, written out.  On some closed flat 3-manifold with
a marking the zero perturbation is good up to every index, and there is a critical connection: it is
non-degenerate, and the stationary trajectory at it is regular of index zero. -/
theorem exists_closed_isGoodUpTo :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) (g : BifoldMetric A) (w : Set M)
      (c : MarkedConnection A univ w),
      CompactSpace M ∧ ConnectedSpace M ∧ (∀ i x, g.gram i x = 1) ∧
      (∀ k : ℤ, IsGoodUpTo g ([] : Perturbation A univ w) k) ∧
      c.form ∈ criticalForms g [] c.spin ∧ IsNondegenerate g [] c.spin c.form ∧
      IsFlowLine g [] c.spin c.form c.form (fun _ => c.form) ∧
      (∀ d, HasIndex g [] c.spin (fun _ => c.form) d ↔ d = 0) ∧
      IsRegular g [] c.spin fun _ => c.form :=
  ⟨Torus, _, _, atlas, metric, _, GaugeAnalysis.TwistedTorus.circleConnection, inferInstance,
    InstantonFloer.TorusAxis.connectedSpace, fun _ _ => rfl, torus_isGoodUpTo.1, torus_odd_nondegenerate.1,
    torus_odd_nondegenerate.2, torus_index_zero.1, torus_index_zero.2.2, torus_index_zero.2.1⟩

open InstantonFloer.Admissible.TorusModel SharedLemmasB.TrivialInstantons in
/-- **A closed manifold where it is not good**, written out.  On some closed flat 3-manifold without
marked curve the product connection is critical and degenerate, and the stationary trajectory at it
has index `-12` and is not regular. -/
theorem exists_closed_not_isGoodUpTo :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) (g : BifoldMetric A)
      (c : MarkedConnection A univ ∅),
      CompactSpace M ∧ ConnectedSpace M ∧ (∀ i x, g.gram i x = 1) ∧
      (∀ k : ℤ, ¬ IsGoodUpTo g ([] : Perturbation A univ ∅) k) ∧
      c.form ∈ criticalForms g [] c.spin ∧ ¬ IsNondegenerate g [] c.spin c.form ∧
      (∀ d, HasIndex g [] c.spin (fun _ => c.form) d ↔ d = -12) ∧
      ¬ IsRegular g [] c.spin fun _ => c.form :=
  ⟨Torus, _, _, atlas, metric, trivialMarked atlas, inferInstance,
    InstantonFloer.TorusAxis.connectedSpace, fun _ _ => rfl,
    not_isGoodUpTo_trivial _ _, trivial_mem_criticalSet _ _, not_isNondegenerate_trivial _ _,
    (torus_product_index (trivialLift atlas)).1, (torus_product_index (trivialLift atlas)).2⟩

open GaugeAnalysis.FlowEnds in
/-- A trajectory that moves: on space, flat on its one chart, the logistic profile runs from the
flat connection `constPlane 1` in the past to the product connection in the future, and it is none
with the two ends exchanged. -/
theorem logistic_isFlowLine :
    IsFlowLine ballMetric ([] : Perturbation ballAtlas univ ∅) ballLift (constPlane 1)
        (constPlane 0) logisticPath ∧
      ¬ IsFlowLine ballMetric ([] : Perturbation ballAtlas univ ∅) ballLift (constPlane 0)
        (constPlane 1) logisticPath ∧
      constPlane 1 ≠ constPlane 0 :=
  ⟨isFlowLine_logisticPath, not_isFlowLine_logisticPath_swap, constPlane_one_ne_zero⟩

open InstantonFloer.Admissible.TorusModel in
/-- Gauge fixing is part of the extended Hessian: at the non-degenerate connection of the twisted
torus a non-zero pair is killed by its second row alone. -/
theorem torus_gauge_direction {U w : Set Torus}
    (L : SpinLift GaugeAnalysis.TwistedTorus.bundle (U \ (∅ ∪ w))) :
    ∃ u : FramePair atlas, GaugeAnalysis.TwistedTorus.bundle.IsZeroForm u.1 ∧
      GaugeAnalysis.TwistedTorus.bundle.IsOneForm u.2 ∧
      (∀ i, ∀ x ∈ atlas.domain i,
        (extendedHessian metric ([] : Perturbation atlas U w) L 0 u).2 i x = 0) ∧ u ≠ 0 :=
  GaugeAnalysis.TwistedTorus.exists_gauge_direction L

open InstantonFloer.Admissible.TorusModel in
/-- Only sections of the adjoint bundle count: a constant component function, which is none on the
twisted torus, is killed by both rows at that connection. -/
theorem torus_constant_kernel {U w : Set Torus}
    (L : SpinLift GaugeAnalysis.TwistedTorus.bundle (U \ (∅ ∪ w))) :
    ∃ u : FramePair atlas,
      extendedHessian metric ([] : Perturbation atlas U w) L 0 u = 0 ∧ u ≠ 0 :=
  ⟨_, GaugeAnalysis.TwistedTorus.constant_kernel L⟩

open InstantonFloer.Admissible.TorusModel in
/-- The twisted torus has no cohomology of `d_A` in degree one: the 1-forms in the kernel of `*d_A`
are the images of `d_A`. -/
theorem torus_closed_is_exact {b : FrameOneForm atlas}
    (hb : GaugeAnalysis.TwistedTorus.markedConnection.bundle.IsOneForm b)
    (hc : ∀ i, ∀ x ∈ atlas.domain i, ∀ μ ν,
      covCurl GaugeAnalysis.TwistedTorus.markedConnection.form b i x μ ν = 0) :
    ∃ γ, GaugeAnalysis.TwistedTorus.markedConnection.bundle.IsZeroForm γ ∧ ∀ i, ∀ x ∈ atlas.domain i,
      b i x = covDeriv GaugeAnalysis.TwistedTorus.markedConnection.form γ i x := by
  obtain ⟨hB, hF⟩ := (GaugeAnalysis.mem_criticalSet_nil_iff metric _).1 torus_nondegenerate.1
  have hA : atlas.IsOriented := fun i j V ψ hl r hr => by simp [jacobian_lift hl hr]
  exact ((GaugeAnalysis.isNondegenerate_nil_iff _ metric hA hB hF).1 torus_nondegenerate.2).2 b hb hc

section ProductSphere

open GaugeAnalysis.WebProductSphere

attribute [local instance] fact_plane fact_space

/-- The circle times the sphere is closed, and the curve that marks it is not empty. -/
theorem productSphere_closed :
    CompactSpace GaugeAnalysis.WebProductSphere.M ∧ GaugeAnalysis.WebProductSphere.curve.Nonempty :=
  ⟨exists_floerData.2.1, exists_floerData.2.2.1⟩

/-- Marked so, it has no flat connection: the zero perturbation is good up to every index, and
the complex has no generator and homology of dimension zero, where that of the bifold with no
points has one of each. -/
theorem productSphere_complex :
    (∀ k, IsGoodUpTo GaugeAnalysis.WebProductSphere.metric
        ([] : Perturbation GaugeAnalysis.WebProductSphere.atlas univ GaugeAnalysis.WebProductSphere.curve)
        k) ∧
      Nat.card GaugeAnalysis.WebProductSphere.floerData.CriticalClass = 0 ∧
      Module.finrank (ZMod 2) GaugeAnalysis.WebProductSphere.floerData.homology = 0 :=
  ⟨isGoodUpTo_nil, @Nat.card_of_isEmpty _ isEmpty_criticalClass,
    @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ subsingleton_homology⟩

/-- It has marked connections all the same: that of the monopole is degenerate and is no critical
point, so goodness asks non-degeneracy of the critical points alone. -/
theorem productSphere_monopole :
    monopole.form ∉ criticalForms GaugeAnalysis.WebProductSphere.metric
        ([] : Perturbation GaugeAnalysis.WebProductSphere.atlas univ GaugeAnalysis.WebProductSphere.curve)
        monopole.spin ∧
      ¬ IsNondegenerate GaugeAnalysis.WebProductSphere.metric
        ([] : Perturbation GaugeAnalysis.WebProductSphere.atlas univ GaugeAnalysis.WebProductSphere.curve)
        monopole.spin monopole.form :=
  ⟨notMem_criticalSet monopole, not_isNondegenerate_monopole⟩

end ProductSphere

/-! ### Closed bifolds with strong marking -/

section Strong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The marking data `(U, w)` are strong: no marked connection has an automorphism other than the
identity. -/
def IsStrong (A : BifoldAtlas 3 I M S) (U w : Set M) : Prop :=
  ∀ (c : MarkedConnection A U w) (τ : FrameZeroForm A), c.IsIso c τ →
    ∀ i, ∀ x ∈ A.domain i, τ i x = 1

/-- Then two marked connections are isomorphic in one way at most. -/
theorem isIso_unique (h : IsStrong A U w) {c c' : MarkedConnection A U w} {τ τ' : FrameZeroForm A}
    (hτ : c.IsIso c' τ) (hτ' : c.IsIso c' τ') {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    τ i x = τ' i x := by
  have e := h c _ (GaugeAnalysis.BifoldConnection.isIso_trans hτ
    (GaugeAnalysis.BifoldConnection.isIso_symm hτ')) i x hx
  obtain ⟨q, hq⟩ := FarTopology.Excision.ParallelFrame.exists_lifts (hτ'.1.2.1 i x hx)
  have hr := (FarTopology.Excision.ParallelFrame.lifts_star hq).2
  calc τ i x = τ' i x * star (τ' i x) * τ i x := by rw [hr, one_mul]
    _ = τ' i x := by rw [mul_assoc, e, mul_one]

/-- The trajectories of index one that start at the critical connection `c`, on its own marked
bundle, and end in the class `y`. -/
def pathsFrom {a : FloerData I S U w} (c : a.CriticalPoint) (y : a.CriticalClass) :
    Set (ℝ → FrameOneForm a.atlas) :=
  {B | ∃ (β : FrameOneForm a.atlas) (hβ : β ∈ criticalForms a.metric a.perturbation c.1.spin),
    IsFlowLine a.metric a.perturbation c.1.spin c.1.form β B ∧
      HasIndex a.metric a.perturbation c.1.spin B 1 ∧
        Quot.mk _ ⟨⟨c.1.bundle, β, hβ.1, c.1.spin, c.1.isMarking⟩, hβ⟩ = y}

/-- **With strong marking** the entry of the differential from the class of `c` to `y` counts the
trajectories from the connection `c` itself, modulo two and up to translation in time alone. -/
theorem differential_of_isStrong {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    [IsManifold I ∞ M] [T2Space M] {a : FloerData I S U w} [Finite a.CriticalClass]
    (h : IsStrong a.atlas U w) (c : a.CriticalPoint) (y : a.CriticalClass) :
    a.differential (Finsupp.single (Quot.mk _ c) 1) y =
      ((Nat.card (Quot fun B B' : pathsFrom c y => ∃ s, ∀ t, B'.1 t = B.1 (t + s)) : ℕ) :
        ZMod 2) :=
  have ⟨e⟩ := GaugeAnalysis.StrongMarking.nonempty_unparametrisedTrajectory_equiv h c y
    (X := pathsFrom c y) fun _ => Iff.rfl
  (differential_entry a _ y).trans (congrArg _ (Nat.card_congr e).symm)

/-- On a connected bifold marking data are strong if they cover a neighbourhood of a vertex: the
centre of a chart with the Klein four-group. -/
theorem isStrong_of_vertex [PreconnectedSpace M] {i : A.Index} (hi : A.axes i = Finset.univ)
    (h0 : (0 : Coord 3) ∈ A.domain i) (hU : U \ w ∈ 𝓝 (A.chart i 0)) : IsStrong A U w :=
  fun _ _ hτ _ _ hx => GaugeAnalysis.StrongMarking.eq_one_of_vertex hτ hi h0 hU hx

attribute [local instance] SphereModel.fact_four in
/-- **The case of the source.**  The three-sphere, singular along the dumbbell and a Hopf link, is
a closed bifold, and it has data for all marking data that cover a neighbourhood of an end of the
segment of the dumbbell, which are strong.  Flat connections do not exist, so the complex has no
generator and the homology is zero. -/
theorem exists_strong_data {U w : Set ThreeSphere}
    (hU : U \ w ∈ 𝓝 (toSphere (FlatModel.pt 1 0 0))) :
    CompactSpace ThreeSphere ∧ ConnectedSpace ThreeSphere ∧
      ∃ a : FloerData (𝓡 3) (sharpSet WebSanity.dumbbell (1 / 10)) U w,
        IsStrong a.atlas U w ∧ Nat.card a.CriticalClass = 0 ∧
          Module.finrank (ZMod 2) a.homology = 0 := by
  have hK : GaugeAnalysis.SharpBridge.IsDumbbell WebSanity.dumbbell := rfl
  obtain ⟨a, -, -, -, -, he, hs⟩ := GaugeAnalysis.SharpBridge.exists_floerData hK (r := 1 / 10)
    (by norm_num) le_rfl U w
  exact ⟨inferInstance, { GaugeAnalysis.StrongMarking.preconnectedSpace_threeSphere with
      toNonempty := ⟨toSphere 0⟩ }, a,
    fun c τ hτ i x hx => GaugeAnalysis.StrongMarking.eq_one_of_dumbbell hK hU hτ hx,
    Nat.card_of_isEmpty, Module.finrank_zero_of_subsingleton⟩

open GaugeAnalysis.WebProductSphere in
attribute [local instance] fact_plane fact_space in
/-- The circle times the sphere is closed, but its marking by a circle is not strong: the half turn
about the axis of the monopole is an automorphism.  Its data lie outside the source's case. -/
theorem productSphere_not_isStrong :
    ¬ IsStrong GaugeAnalysis.WebProductSphere.floerData.atlas univ GaugeAnalysis.WebProductSphere.curve :=
  fun h => GaugeAnalysis.StrongMarking.rotation_pi_ne_one
    (h monopole _ GaugeAnalysis.StrongMarking.isIso_monopole (true, true) 0 (mem_univ _))

end Strong

open InstantonFloer.Admissible.TorusModel in
/-- An index with a kernel: where four eigenvalues of the operator rise through zero and eight fall,
the index is the spectral flow `4 - 8`, and it is no other number. -/
theorem torus_path_index {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) :
    HasIndex metric ([] : Perturbation atlas U w) L GaugeAnalysis.WebSpectralFlow.path (4 - 8) ∧
      ∀ d, d ≠ 4 - 8 →
        ¬ HasIndex metric ([] : Perturbation atlas U w) L GaugeAnalysis.WebSpectralFlow.path d :=
  ⟨(GaugeAnalysis.WebSpectralFlow.hasIndex_path_iff L).2 rfl,
    fun _ hd h => hd ((GaugeAnalysis.WebSpectralFlow.hasIndex_path_iff L).1 h)⟩

open InstantonFloer.Admissible.TorusModel in
/-- Along that path a non-zero decaying pair solves the linearised equation. -/
theorem torus_path_kernel {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) :
    ∃ u ∈ cylinderSections bundle, u ≠ 0 ∧ AgreeOnCharts
      (linearizedOperator metric ([] : Perturbation atlas U w) L GaugeAnalysis.WebSpectralFlow.path u)
      0 :=
  GaugeAnalysis.WebSpectralFlow.exists_kernel_path L

open InstantonFloer.Admissible.TorusModel in
/-- Along that path the operator is not onto. -/
theorem torus_path_not_isRegular {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) :
    ¬ IsRegular metric ([] : Perturbation atlas U w) L GaugeAnalysis.WebSpectralFlow.path :=
  GaugeAnalysis.WebSpectralFlow.not_isRegular_path L

open InstantonFloer.Admissible.TorusModel in
/-- At each time but zero the connection of that path is non-degenerate, so the index counts the
eigenvalues that cross zero. -/
theorem torus_path_nondegenerate {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) {t : ℝ}
    (ht : t ≠ 0) :
    IsNondegenerate metric ([] : Perturbation atlas U w) L (GaugeAnalysis.WebSpectralFlow.path t) :=
  GaugeAnalysis.WebSpectralFlow.isNondegenerate_path L ht

/-- The pair of a section and a 1-form constant in the frames with the components `v`. -/
abbrev constantPair (v : Fin 4 → Fin 3 → ℝ) (t : ℝ) :
    FramePair InstantonFloer.Admissible.TorusModel.atlas :=
  GaugeAnalysis.WebIndexValue.pairOf (GaugeAnalysis.WebSpectralFlow.constantQuad v) t

open InstantonFloer.Admissible.TorusModel GaugeAnalysis.WebSpectralFlow in
/-- Four constant pairs have an eigenvalue that rises through zero along the path, by the sign of
`t`, in their section part. -/
theorem torus_path_rising {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) (j : Fin 4) (t : ℝ)
    {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) :
    (extendedHessian metric ([] : Perturbation atlas U w) L (path t)
        (constantPair (risingVector j) t)).1 i x =
      (2 * (slope * Real.tanh t)) • (constantPair (risingVector j) t).1 i x :=
  (extendedHessian_rising L j t hx).1

open InstantonFloer.Admissible.TorusModel GaugeAnalysis.WebSpectralFlow in
/-- The same in their 1-form part. -/
theorem torus_path_rising_form {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) (j : Fin 4)
    (t : ℝ) {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) :
    (extendedHessian metric ([] : Perturbation atlas U w) L (path t)
        (constantPair (risingVector j) t)).2 i x =
      (2 * (slope * Real.tanh t)) • (constantPair (risingVector j) t).2 i x :=
  (extendedHessian_rising L j t hx).2

open InstantonFloer.Admissible.TorusModel GaugeAnalysis.WebSpectralFlow in
/-- Eight have one that falls through zero: the index is the flow of the eigenvalues counted
positively upwards. -/
theorem torus_path_falling {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) (j : Fin 8) (t : ℝ)
    {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) :
    (extendedHessian metric ([] : Perturbation atlas U w) L (path t)
        (constantPair (fallingVector j) t)).2 i x =
      (-1 * (slope * Real.tanh t)) • (constantPair (fallingVector j) t).2 i x :=
  (extendedHessian_falling L j t hx).2

/-- The linearised operator at the time `t` reads the connection of that time: along `t J dx₀` it
sends a constant section `a` to `-t [J, a]` in the first component. -/
theorem linearizedOperator_moving {P : BifoldBundle (smoothAtlas 3)}
    (L : SpinLift P ((univ : Set (Coord 3)) \ (∅ ∪ ∅))) (a : End3) (t : ℝ) (x : Coord 3) :
    (linearizedOperator flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) L
        (fun s _ _ μ => if μ = 0 then s • generator else 0)
        (fun _ => ((fun _ _ => a), (0 : FrameOneForm (smoothAtlas 3)))) t).2 () x 0 =
      -(t • (generator * a - a * generator)) :=
  GaugeAnalysis.WebsExamples.linearizedOperator_moving L a t x

/-- It adds the derivative in time: at the product connection the section `t a` goes to `a`. -/
theorem linearizedOperator_velocity {P : BifoldBundle (smoothAtlas 3)}
    (L : SpinLift P ((univ : Set (Coord 3)) \ (∅ ∪ ∅))) (a : End3) (t : ℝ) (x : Coord 3) :
    (linearizedOperator flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) L
        (fun _ _ _ _ => 0)
        (fun s => ((fun _ _ => s • a), (0 : FrameOneForm (smoothAtlas 3)))) t).1 () x = a :=
  GaugeAnalysis.WebsExamples.linearizedOperator_velocity L a t x

/-- Two perturbations change the linearised operator by the difference of the derivatives of their
gradients. -/
theorem linearizedOperator_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}
    (g : BifoldMetric A) (π ρ : Perturbation A U w) (L : SpinLift P (U \ (S ∪ w)))
    (B : ℝ → FrameOneForm A) (u : ℝ → FramePair A) (t : ℝ) :
    linearizedOperator g π L B u t - linearizedOperator g ρ L B u t =
      (0, π.gradientDeriv g L (B t) (u t).2 - ρ.gradientDeriv g L (B t) (u t).2) := by
  simp [linearizedOperator, extendedHessian]

open GaugeAnalysis.CylinderExamples GaugeAnalysis.GradientExamples in
/-- The perturbation counts in the linearised operator: at the product connection the cylinder
function of the linking torus adds to the image of the winding `J dθ` a positive multiple of `J`
along the core. -/
theorem linearizedOperator_perturbed :
    ∃ k : ℝ, 0 < k ∧
      (linearizedOperator flatMetric [(1, linkingDatum)] twistedLift (fun _ => windingConnection 0)
          (fun _ => (0, windingConnection 1)) 0).2 () (pt 0 2 0) 2 =
        (linearizedOperator flatMetric ([] : Perturbation (smoothAtlas 3) univ FlatModel.axis)
          twistedLift (fun _ => windingConnection 0) (fun _ => (0, windingConnection 1)) 0).2 ()
            (pt 0 2 0) 2 + k • generator := by
  have hg : flatMetric = GaugeAnalysis.GradientExamples.scaledMetric 1 one_ne_zero := by
    simp [GaugeAnalysis.GradientExamples.scaledMetric]
  have hpos : 0 < densityBump.normed MeasureTheory.volume 0 := by
    have h : 0 ∈ Function.support (densityBump.normed MeasureTheory.volume) := by
      rw [densityBump.support_normed_eq]
      exact Metric.mem_ball_self (by norm_num [densityBump])
    exact lt_of_le_of_ne (densityBump.nonneg_normed _) (Ne.symm h)
  have h0 : Perturbation.gradientDeriv ([] : Perturbation (smoothAtlas 3) univ FlatModel.axis)
      flatMetric twistedLift (windingConnection 0) (windingConnection 1) () (pt 0 2 0) 2 = 0 := by
    simp only [Perturbation.gradientDeriv, gradient_nil_eq]
    exact deriv_const _ _
  refine ⟨Real.pi / 2 * tubeWeight (pt 0 2 0) * turnField (pt 0 2 0) 2, ?_, ?_⟩
  · have hp : discPoint 0 0 = 0 := by ext k; fin_cases k <;> rfl
    have := Real.pi_pos
    simp [tubeWeight, turnField, hp]
    positivity
  · have h := congrArg (fun z => z.2 () (pt 0 2 0) 2) (linearizedOperator_sub flatMetric
      [(1, linkingDatum)] ([] : Perturbation (smoothAtlas 3) univ FlatModel.axis) twistedLift
      (fun _ => windingConnection 0) (fun _ => (0, windingConnection 1)) 0)
    rw [← (gradientDeriv_linking (pt 0 2 0) 2).1, ← hg]
    exact sub_eq_iff_eq_add'.1 (h.trans ((congrArg₂ (· - ·) rfl h0).trans (sub_zero _)))

/-- Agreement on the charts compares the sections and not only the 1-forms. -/
theorem not_agreeOnCharts_section {a : End3} (ha : a ≠ 0) :
    ¬ AgreeOnCharts (A := smoothAtlas 3)
      (fun _ => ((fun _ _ => a), (0 : FrameOneForm (smoothAtlas 3)))) 0 :=
  GaugeAnalysis.WebsExamples.not_agreeOnCharts_section ha

section Sphere

open InstantonWeb.SphereModel InstantonWeb.CylinderModel

attribute [local instance] InstantonWeb.SphereModel.fact_four

/-- The product connection of the round three-sphere, marked everywhere. -/
abbrev sphereProduct : MarkedConnection sphereCharts univ ∅ :=
  GaugeAnalysis.WebIrregular.productMarked sphereCharts GaugeAnalysis.WebIrregular.axes_sphereCharts

/-- On the round three-sphere the product connection is degenerate through constant sections
alone: the 1-form of a pair in the kernel vanishes. -/
theorem sphere_kernel :
    ¬ IsNondegenerate sphereMetric ([] : Perturbation sphereCharts univ ∅) sphereProduct.spin
        sphereProduct.form ∧
      ∀ u : FramePair sphereCharts,
        sphereProduct.bundle.IsZeroForm u.1 → sphereProduct.bundle.IsOneForm u.2 →
          (∀ i, ∀ x ∈ sphereCharts.domain i,
            (extendedHessian sphereMetric ([] : Perturbation sphereCharts univ ∅) sphereProduct.spin
                sphereProduct.form u).1 i x = 0 ∧
              (extendedHessian sphereMetric ([] : Perturbation sphereCharts univ ∅)
                  sphereProduct.spin
                sphereProduct.form u).2 i x = 0) →
            u.2 = 0 :=
  GaugeAnalysis.WebsExamples.sphere_kernel

end Sphere

/-! ### The extended Hessian on a closed bifold -/

section Closed

open MeasureTheory GaugeAnalysis.Marking

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {B : FrameOneForm A}
  {U w : Set M} (L : SpinLift P (U \ ((∅ : Set M) ∪ w))) (g : BifoldMetric A)

/-- The inner product of two pairs of a section and a 1-form: the integral of their product. -/
def innerPairs (P : BifoldBundle A) (u v : FramePair A) : ℝ :=
  ∫ p, GaugeAnalysis.pairProduct (GaugeAnalysis.bifoldRiemannMetric g) g P u v p
    ∂(Riemannian.volumeMeasure (GaugeAnalysis.bifoldRiemannMetric g))

/-- The two entries off the diagonal of the matrix of the operator, `-d_A` and `-d^*_A`, are
adjoint on a closed manifold. -/
theorem extendedHessian_offDiagonal (hA : A.IsOriented) (hB : P.IsConnection B)
    {γ : FrameZeroForm A} {b : FrameOneForm A} (hγ : P.IsZeroForm γ) (hb : P.IsOneForm b) :
    innerPairs g P (extendedHessian g ([] : Perturbation A U w) L B (γ, 0))
        ((0 : FrameZeroForm A), b) =
      innerPairs g P ((γ, 0) : FramePair A)
        (extendedHessian g ([] : Perturbation A U w) L B (0, b)) :=
  GaugeAnalysis.integral_pairProduct_extendedHessian_symm L g hA hB
    ⟨hγ, (GaugeAnalysis.pairForms P).zero_mem.2⟩
    ⟨(GaugeAnalysis.pairForms P).zero_mem.1, hb⟩

/-- The entry `*d_A` on the diagonal is self-adjoint there. -/
theorem extendedHessian_diagonal (hA : A.IsOriented) (hB : P.IsConnection B)
    {b b' : FrameOneForm A} (hb : P.IsOneForm b) (hb' : P.IsOneForm b') :
    innerPairs g P (extendedHessian g ([] : Perturbation A U w) L B (0, b))
        ((0 : FrameZeroForm A), b') =
      innerPairs g P ((0, b) : FramePair A)
        (extendedHessian g ([] : Perturbation A U w) L B (0, b')) :=
  GaugeAnalysis.integral_pairProduct_extendedHessian_symm L g hA hB
    ⟨(GaugeAnalysis.pairForms P).zero_mem.1, hb⟩
    ⟨(GaugeAnalysis.pairForms P).zero_mem.1, hb'⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A flat connection there is degenerate exactly if `d_A` has cohomology in degree zero or one: a
parallel section other than zero, or a closed 1-form that is not exact. -/
theorem degenerate_iff_cohomology (hA : A.IsOriented) (hB : P.IsConnection B)
    (hF : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0) :
    ¬ IsNondegenerate g ([] : Perturbation A U w) L B ↔
      (∃ γ, P.IsZeroForm γ ∧ γ ≠ 0 ∧ ∀ i, ∀ x ∈ A.domain i, covDeriv B γ i x = 0) ∨
        ∃ b, P.IsOneForm b ∧ (∀ i, ∀ x ∈ A.domain i, ∀ μ ν, covCurl B b i x μ ν = 0) ∧
          ∀ γ, P.IsZeroForm γ → ∃ i, ∃ x ∈ A.domain i, b i x ≠ covDeriv B γ i x := by
  rw [GaugeAnalysis.isNondegenerate_nil_iff L g hA hB hF, not_and_or]
  push Not
  exact or_congr (exists_congr fun γ => and_congr_right fun _ => and_comm) Iff.rfl

end Closed

/-! ### Non-examples -/

/-- The stationary path at `x₁ J dx₀`, which has curvature, is no trajectory. -/
theorem not_isFlowLine_shear :
    ¬ IsFlowLine flatMetric noTerms spaceLift shearForm shearForm fun _ => shearForm := fun h =>
  shearForm_notMem_criticalForms
    ((GaugeAnalysis.isFlowLine_const_iff (h.1 0) (h.1 0)).1 h).1

open VertexModel in
/-- The product connection at a vertex has no parallel section, but the form `J dx₀` is in the
kernel: it is degenerate, and no index bounds a range of goodness. -/
theorem vertex_degenerate :
    ¬ IsNondegenerate GaugeAnalysis.vertexMetric ([] : Perturbation vertexAtlas ∅ ∅)
        (GaugeAnalysis.vertexLift vertexBundle) (fun _ _ _ => 0) ∧
      ∀ k, ¬ IsGoodUpTo GaugeAnalysis.vertexMetric ([] : Perturbation vertexAtlas ∅ ∅) k :=
  have hT := fun _ hf _ hs => congrArg signMatrix (signTo_signAct hf hs)
  ⟨GaugeAnalysis.not_isNondegenerate_vertex isConnection_vertexBundle hT,
    GaugeAnalysis.not_isGoodUpTo_vertex isConnection_vertexBundle hT⟩

open VertexModel in
/-- On sections alone the extended Hessian at a vertex is injective, so that the kernel there
needs the 1-forms. -/
theorem vertex_sections_injective {γ : FrameZeroForm vertexAtlas}
    (hγ : vertexBundle.IsZeroForm γ)
    (h : ∀ i x, (extendedHessian GaugeAnalysis.vertexMetric ([] : Perturbation vertexAtlas ∅ ∅)
      (GaugeAnalysis.vertexLift vertexBundle) (fun _ _ _ => 0) (γ, 0)).2 i x = 0) : γ = 0 :=
  GaugeAnalysis.eq_zero_of_extendedHessian_section
    (fun _ hf _ hs => congrArg signMatrix (signTo_signAct hf hs)) hγ h

/-- A stationary path at `J dx₀` does not tend to the product connection. -/
theorem not_isFlowLine_const_ne :
    ¬ IsFlowLine flatMetric noTerms spaceLift (constForm 0) (constForm 0)
      fun _ => constForm 1 := fun h => by
  have e := ((GaugeAnalysis.isFlowLine_const_iff (constForm_mem_criticalForms 0).1
    (constForm_mem_criticalForms 0).1).1 h).2.1
  have := congrArg (fun B : FrameOneForm (smoothAtlas 3) =>
    B () 0 0 (EuclideanSpace.single 1 1) 2) e
  simp [constForm, generator, ofMatrix_apply] at this

/-! ### The shape of the charts -/

section Atlases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w : Set M}

/-- **Goodness is a property of the bifold**, not of its charts, whatever their shape: it is the
same for one metric on two atlases. -/
theorem isGoodUpTo_of_two_atlases {A B : BifoldAtlas 3 I M S} {h : A.IsJoined B}
    {h' : B.IsJoined A} {g : BifoldMetric A} {g' : BifoldMetric B} (hg : g.Agrees h h' g')
    (ho : (A.joint B h h').IsOriented) (π : Perturbation A U w) (k : ℤ) :
    IsGoodUpTo g' (π.onAtlas B) k ↔ IsGoodUpTo g π k :=
  isGoodUpTo_iff hg ho π k

/-- Over convex charts every bifold bundle has frames, and the connections in these frames are
enough. -/
theorem isGoodUpTo_iff_of_convex {A : BifoldAtlas 3 I M S} (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (g : BifoldMetric A) (π : Perturbation A U w) (k : ℤ) :
    IsGoodUpTo g π k ↔ ∀ c : MarkedConnection A U w, c.form ∈ criticalForms g π c.spin →
      IsNondegenerate g π c.spin c.form ∧ ∀ β ∈ criticalForms g π c.spin,
        ∀ B : ℝ → FrameOneForm A, IsFlowLine g π c.spin c.form β B →
          RegularUpTo k (HasIndex g π c.spin B) (IsRegular g π c.spin B) :=
  Supplements.isGoodUpTo_iff_isGoodOver ho hA

/-- **The complex does not depend on the atlas.**  For the same metric and perturbation on two
atlases the critical points correspond up to isomorphism, and the differentials agree. -/
theorem complex_of_two_atlases {a b : FloerData I S U w} (h : a.IsSame b) :
    ∃ e : a.CriticalClass ≃ b.CriticalClass,
      (∀ (c : a.CriticalPoint) (c' : b.CriticalPoint), e (Quot.mk _ c) = Quot.mk _ c' ↔
        c.1.Corresponds h.isJoined h.isJoined' c'.1) ∧
      b.differential ∘ₗ (Finsupp.domLCongr e : a.Chain ≃ₗ[ZMod 2] b.Chain).toLinearMap =
        (Finsupp.domLCongr e : a.Chain ≃ₗ[ZMod 2] b.Chain).toLinearMap ∘ₗ a.differential :=
  FloerData.exists_differential_eq h

/-- So the homology is the same. -/
theorem homology_of_two_atlases {a b : FloerData I S U w} (h : a.IsSame b) :
    Nonempty (a.homology ≃ₗ[ZMod 2] b.homology) :=
  FloerData.nonempty_homology_equiv h

end Atlases

/-- The small charts of the three-torus and all its positive charts are charts of one bifold. -/
theorem isOriented_wideTorus (h : InstantonFloer.Admissible.TorusModel.atlas.IsJoined
      GaugeAnalysis.WideTorus.atlas)
    (h' : GaugeAnalysis.WideTorus.atlas.IsJoined InstantonFloer.Admissible.TorusModel.atlas) :
    (InstantonFloer.Admissible.TorusModel.atlas.joint GaugeAnalysis.WideTorus.atlas h h').IsOriented :=
  have ho := GaugeAnalysis.WideTorus.isOriented_atlas
  Supplements.isOriented_of_isRestriction (Supplements.joint_isRestriction
    GaugeAnalysis.WideTorus.isRestriction_atlas (f' := id) fun _ => ⟨subset_rfl, fun _ _ => rfl⟩)
    (BifoldAtlas.isOriented_joint (h := GaugeAnalysis.WideTorus.atlas.exists_lift)
      (h' := GaugeAnalysis.WideTorus.atlas.exists_lift) ho ho ho)

/-- **Charts that are not convex.**  Among all positive charts of the three-torus is one that goes
round a torus which a coordinate circle crosses once, so that no connection marked by the circle has
frames over them.  The zero perturbation is good over these charts all the same, as it is over
balls, where there are critical points. -/
theorem exists_isGoodUpTo_of_wide_charts :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) (g : BifoldMetric A) (w : Set M),
      CompactSpace M ∧ A.IsOriented ∧ (∃ i, ¬ Convex ℝ (A.domain i)) ∧
      IsEmpty (MarkedConnection A univ w) ∧
      (∃ (B : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) (f : B.Index → A.Index),
        B.IsRestriction A f ∧ Nonempty (MarkedConnection B univ w)) ∧
      ∀ k : ℤ, IsGoodUpTo g ([] : Perturbation A univ w) k := by
  obtain ⟨h, h'⟩ := GaugeAnalysis.WideTorus.isRestriction_atlas.isJoined
  obtain ⟨g, hg⟩ := BifoldMetric.exists_agrees InstantonFloer.Admissible.TorusModel.metric h' h
  exact ⟨InstantonFloer.Admissible.TorusModel.Torus, inferInstance, inferInstance,
    GaugeAnalysis.WideTorus.atlas, g, GaugeAnalysis.TwistedTorus.dualCircle, inferInstance,
    GaugeAnalysis.WideTorus.isOriented_atlas, ⟨_, GaugeAnalysis.WideTorus.not_convex_domain_slab⟩,
    GaugeAnalysis.WideTorus.isEmpty_markedConnection,
    ⟨_, _, GaugeAnalysis.WideTorus.isRestriction_atlas, ⟨GaugeAnalysis.TwistedTorus.circleConnection⟩⟩,
    fun k => (isGoodUpTo_of_two_atlases hg (isOriented_wideTorus h' h) [] k).2
      (torus_isGoodUpTo.1 k)⟩

/-- **Bundles without frames over the charts count.**  Take two three-tori, the second marked along a
circle, with charts over which no marked connection has frames.  Over smaller charts there is a flat
one that is the product connection on the first torus, and it is degenerate.  So the zero
perturbation is not good, whatever the metric. -/
theorem exists_not_isGoodUpTo_of_unframed :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) (g : BifoldMetric A) (w : Set M),
      CompactSpace M ∧ A.IsOriented ∧ IsEmpty (MarkedConnection A univ w) ∧
      ∀ k : ℤ, ¬ IsGoodUpTo g ([] : Perturbation A univ w) k := by
  obtain ⟨h, h'⟩ := GaugeAnalysis.WideTorus.isRestriction_atlas.isJoined
  obtain ⟨g, -⟩ := BifoldMetric.exists_agrees InstantonFloer.Admissible.TorusModel.metric h' h
  exact ⟨InstantonFloer.Admissible.TorusModel.Torus ⊕ InstantonFloer.Admissible.TorusModel.Torus,
    inferInstance, inferInstance, _,
    GaugeAnalysis.ExcisionDataExample.sumMetric InstantonFloer.Admissible.TorusModel.metric g, _,
    inferInstance, GaugeAnalysis.ExcisionDataExample.isOriented_sumAtlas
      GaugeAnalysis.TwistedTorus.isOriented_atlas GaugeAnalysis.WideTorus.isOriented_atlas,
    Supplements.WideSum.isEmpty_markedConnection _, Supplements.WideSum.not_isGoodUpTo _ _⟩

/-! ### Two charts, orientation and the linearised operator -/

/-- Space with its one chart is oriented. -/
theorem isOriented_smoothAtlas : (smoothAtlas 3).IsOriented := fun i j V ψ hl r hr => by
  rw [jacobian_of_eventuallyEq_id (smoothAtlas_lift (U := V) hl hr).1]
  simp

/-- The reflection of the first coordinate. -/
def flip (x : Coord 3) : Coord 3 := pt (-x 0) (x 1) (x 2)

theorem flip_flip (x : Coord 3) : flip (flip x) = x :=
  coord_ext fun k => by fin_cases k <;> simp [flip]

theorem contDiff_flip : ContDiff ℝ ∞ flip := by
  have c : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact (c 0).neg
  · exact c 1
  · exact c 2

/-- The linear reflection. -/
def flipL : Coord 3 →L[ℝ] Coord 3 :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (pt (-1) 0 0) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (pt 0 1 0) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (pt 0 0 1)

theorem flip_eq : flip = (flipL : Coord 3 → Coord 3) :=
  funext fun x => coord_ext fun k => by fin_cases k <;> simp [flip, flipL]

/-- The identity or the reflection. -/
def view (b : Bool) (x : Coord 3) : Coord 3 := if b then flip x else x

theorem view_view (b : Bool) (x : Coord 3) : view b (view b x) = x := by
  cases b <;> simp [view, flip_flip]

theorem contDiff_view (b : Bool) : ContDiff ℝ ∞ (view b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_flip

/-- Space in two charts of opposite orientations. -/
def twoSided : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅ where
  Index := Bool
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart := view
  continuousOn_chart b := (contDiff_view b).continuous.continuousOn
  isOpen_image b U hU _ := by
    rw [image_eq_preimage_of_inverse (view_view b) (view_view b)]
    exact hU.preimage (contDiff_view b).continuous
  chart_eq_iff b x _ y _ := by
    constructor
    · intro h
      have := congrArg (view b) h
      rw [view_view, view_view] at this
      exact ⟨1, one_mem_signGroup _, by simpa using this.symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨false, p, mem_univ _, rfl⟩
  contMDiffAt_chart b x _ _ := contMDiffAt_iff_contDiffAt.2 (contDiff_view b).contDiffAt
  bijective_mfderiv b x _ _ := by
    rw [mfderiv_eq_fderiv]
    cases b
    · change Function.Bijective (fderiv ℝ (id : Coord 3 → Coord 3) x)
      rw [fderiv_id]
      exact Function.bijective_id
    · change Function.Bijective (fderiv ℝ flip x)
      rw [flip_eq, flipL.fderiv, ← flip_eq]
      exact Function.Involutive.bijective flip_flip
  exists_lift i j x _ y _ h := ⟨univ, fun r => view j (view i r), isOpen_univ, mem_univ _,
    subset_rfl, by show view j (view i x) = y; rw [show view i x = view j y from h, view_view],
    fun _ _ => mem_univ _,
    ((contDiff_view j).comp (contDiff_view i)).contDiffOn, fun r _ => view_view j _⟩

/-- Space in two charts of opposite orientations carries no data for the complex, whatever the
marking, the metric and the perturbation. -/
theorem no_data_twoSided {U w : Set (Coord 3)}
    (a : FloerData (M := Coord 3) 𝓘(ℝ, Coord 3) (∅ : Set (Coord 3)) U w) :
    a.atlas ≠ twoSided := fun e => by
  have hA : twoSided.IsOriented := e ▸ a.isOriented
  have hl : twoSided.IsLift false true univ flip :=
    ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _, contDiff_flip.contDiffOn,
      fun r _ => by simp [twoSided, view, flip_flip]⟩
  have hj : jacobian flip 0 = Matrix.diagonal ![-1, 1, 1] := by
    ext a b
    rw [jacobian, flip_eq, Matrix.of_apply, flipL.fderiv]
    fin_cases a <;> fin_cases b <;> simp [flipL, Matrix.diagonal]
  have := hA false true univ flip hl 0 (mem_univ _)
  rw [hj, Matrix.det_diagonal] at this
  simp [Fin.prod_univ_three] at this
  norm_num [Matrix.cons_val] at this

/-- Space or space without the origin. -/
def hole (b : Bool) : Set (Coord 3) := if b then {0}ᶜ else univ

theorem isOpen_hole (b : Bool) : IsOpen (hole b) := by
  cases b
  · exact isOpen_univ
  · exact isOpen_compl_singleton

/-- Space in two charts, one of which leaves out the origin. -/
def holedAtlas : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅ where
  Index := Bool
  axes _ := ∅
  card_axes _ := by simp
  domain := hole
  isOpen_domain := isOpen_hole
  stable_domain _ s hs x hx := by rwa [mem_signGroup_empty.1 hs, signAct_one]
  chart _ := id
  continuousOn_chart _ := continuousOn_id
  isOpen_image _ U hU _ := by simpa using hU
  chart_eq_iff _ x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨false, p, mem_univ _, rfl⟩
  contMDiffAt_chart _ _ _ _ := contMDiffAt_id
  bijective_mfderiv _ x _ _ := by
    rw [mfderiv_id]
    exact Function.bijective_id
  exists_lift i j x hx y hy h := ⟨hole i ∩ hole j, id, (isOpen_hole i).inter (isOpen_hole j),
    ⟨hx, by rwa [show x = y from h]⟩, inter_subset_left, h, fun _ hr => hr.2, contDiffOn_id,
    fun _ _ => rfl⟩

/-- Over the complement of a point bundles need not have a frame, so an atlas with such a chart
carries no data for the complex, whatever the marking, the metric and the perturbation. -/
theorem no_data_holed {U w : Set (Coord 3)}
    (a : FloerData (M := Coord 3) 𝓘(ℝ, Coord 3) (∅ : Set (Coord 3)) U w) :
    a.atlas ≠ holedAtlas := fun e => by
  have h : ∀ i, Convex ℝ (holedAtlas.domain i) := e ▸ a.convex_domain
  have hx : (EuclideanSpace.single 0 1 : Coord 3) ≠ 0 := by simp
  refine h true (x := EuclideanSpace.single 0 1) hx (y := -EuclideanSpace.single 0 1)
    (neg_ne_zero.2 hx) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) ?_
  simp

/-- Flat space without perturbation is no data for the complex: the product connection is
degenerate. -/
theorem flat_noTerms_no_data
    (a : FloerData (M := Coord 3) 𝓘(ℝ, Coord 3) (∅ : Set (Coord 3)) univ ∅) :
    ¬ (a.atlas = smoothAtlas 3 ∧ HEq a.metric flatMetric ∧ HEq a.perturbation noTerms) := by
  obtain ⟨A, -, -, g, π, h⟩ := a
  rintro ⟨rfl, hg, hπ⟩
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hπ
  exact not_isTwoGood h

/-- Regularity up to the index two says nothing of index three and all of index one. -/
theorem regularUpTo_two :
    RegularUpTo 2 (fun d => d = 3) False ∧ ¬ RegularUpTo 2 (fun d => d = 1) False :=
  ⟨fun d h e => absurd h (by omega), fun h => h 1 (by norm_num) rfl⟩

/-- Regularity up to the index two asks it of the index two. -/
theorem regularUpTo_boundary : ¬ RegularUpTo 2 (fun d => d = 2) False :=
  fun h => h 2 le_rfl rfl

/-- Agreement on the charts is reflexive. -/
theorem agreeOnCharts_refl (u : ℝ → FramePair (smoothAtlas 3)) : AgreeOnCharts u u :=
  fun _ _ _ _ => ⟨rfl, rfl⟩

/-- At the time `0` of a constant path the linearised operator is the extended Hessian at the
connection of that time. -/
theorem linearizedOperator_constForm :
    (linearizedOperator flatMetric noTerms spaceLift (fun _ => constForm 1)
        (fun _ => ((fun _ _ => generator'), (0 : FrameOneForm (smoothAtlas 3)))) 0).2 () 0 0 =
      -(generator * generator' - generator' * generator) := by
  show deriv (fun _ : ℝ => (0 : End3)) 0 +
      (starTwo flatMetric (covCurl (constForm 1) 0) () 0 0 +
        noTerms.gradientDeriv flatMetric spaceLift (constForm 1) 0 () 0 0 -
        covDeriv (constForm 1) (fun _ _ => generator') () 0 0) = _
  refine ContinuousLinearMap.ext fun v => ?_
  simp [gradientDeriv_noTerms, starTwo, covCurl, covDeriv, constForm, pderiv_const,
    form_zero_apply]

/-- The flat metric in two charts. -/
def doubleMetric : BifoldMetric doubleAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    have e : ψ =ᶠ[𝓝 r] id := by
      filter_upwards [hl.1.mem_nhds hr] with q hq
      exact hl.2.2.2.2 q hq
    simp [jacobian_of_eventuallyEq_id e]

/-- The lift over no points. -/
def voidLift : SpinLift changeBundle ((∅ : Set (Coord 3)) \ (∅ ∪ ∅)) where
  pieces := ∅
  isOpen_piece _ h := h.elim
  exists_piece _ h := h.1.elim
  lift _ _ _ _ := 1
  liftsRotation _ h := h.elim
  lift_comp _ h := h.elim
  continuousOn_lift _ h := h.elim

/-- Where the frames of two charts rotate, the flat connection gives a constant trajectory. -/
theorem isFlowLine_change :
    IsFlowLine doubleMetric ([] : Perturbation doubleAtlas ∅ ∅) voidLift changeForm changeForm
      fun _ => changeForm := by
  have hF : ∀ i x a b, curvature changeForm i x a b = 0 := fun i x a b => by
    refine ContinuousLinearMap.ext fun v => ?_
    fin_cases a <;> fin_cases b <;> simp [curvature, changeForm, pderiv]
  have hz : IsExpSmall (A := doubleAtlas) (Iic 0)
      (fun _ => ((0 : FrameZeroForm doubleAtlas), changeForm - changeForm)) ∧
      IsExpSmall (A := doubleAtlas) (Ici 0)
      (fun _ => ((0 : FrameZeroForm doubleAtlas), changeForm - changeForm)) := by
    constructor <;>
      exact ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ⟨by simp, fun μ => by simp⟩⟩⟩
  refine ⟨fun _ => isConnection_change, fun i μ => contDiffOn_const, fun t i μ x _ => ?_, hz⟩
  simp [vectorField, gradient_nil_eq, starTwo, hF, smul_zero_end]

/-! ### The bifold with no points -/

/-- The manifold with no points. -/
abbrev NoPoints : Type := ↥(⊥ : TopologicalSpace.Opens (Coord 3))

/-- Its atlas, with no chart. -/
def voidAtlas : BifoldAtlas 3 𝓘(ℝ, Coord 3) NoPoints ∅ where
  Index := Empty
  axes := nofun
  card_axes := nofun
  domain := nofun
  isOpen_domain := nofun
  stable_domain := nofun
  chart := nofun
  continuousOn_chart := nofun
  isOpen_image := nofun
  chart_eq_iff := nofun
  chart_mem_iff := nofun
  exists_chart p := p.2.elim
  contMDiffAt_chart := nofun
  bijective_mfderiv := nofun
  exists_lift := nofun

/-- Its metric. -/
def voidMetric : BifoldMetric voidAtlas :=
  ⟨nofun, nofun, nofun, nofun⟩

theorem pair_eq (u v : FramePair voidAtlas) : u = v :=
  Prod.ext (funext nofun) (funext nofun)

theorem path_eq (u v : ℝ → FramePair voidAtlas) : u = v := funext fun _ => pair_eq _ _

/-- Its zero perturbation is good up to every index: the constant trajectory is regular. -/
theorem voidGood (k : ℤ) : IsGoodUpTo voidMetric ([] : Perturbation voidAtlas univ ∅) k :=
  fun _ f _ _ _ _ _ =>
    ⟨fun _ _ _ _ => Prod.ext (funext fun i => (f i).elim) (funext fun i => (f i).elim),
      fun _ _ _ _ _ _ _ v hv => ⟨v, hv, fun _ i => (f i).elim⟩⟩

/-- The data of the bifold with no points. -/
def voidData : FloerData (M := NoPoints) 𝓘(ℝ, Coord 3) (∅ : Set NoPoints) univ ∅ where
  atlas := voidAtlas
  isOriented := nofun
  convex_domain := nofun
  metric := voidMetric
  perturbation := []
  isGood := voidGood 2

/-- Its marked connection. -/
def voidMarked : MarkedConnection voidAtlas univ ∅ where
  bundle :=
    { transition := nofun, isRotation := nofun, transition_self := nofun, transition_comp := nofun
      exists_extension := nofun, nontrivial_action := nofun }
  form := nofun
  isConnection := ⟨nofun, nofun, nofun, nofun⟩
  spin :=
    { pieces := ∅, isOpen_piece := fun _ h => h.elim, exists_piece := fun m _ => m.2.elim
      lift := fun _ _ _ _ => 1, liftsRotation := fun _ h => h.elim
      lift_comp := fun _ h => h.elim, continuousOn_lift := fun _ h => h.elim }
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- The index along any path on the bifold with no points is zero. -/
theorem hasIndex_void_iff (c : MarkedConnection voidAtlas univ ∅)
    (B : ℝ → FrameOneForm voidAtlas) (d : ℤ) :
    HasIndex voidMetric ([] : Perturbation voidAtlas univ ∅) c.spin B d ↔ d = 0 := by
  constructor
  · rintro ⟨k, m, v, z, hd, hv, -, -, hz, hu⟩
    have hk : k = 0 := by
      by_contra h
      exact hv.ne_zero (⟨0, Nat.pos_of_ne_zero h⟩ : Fin k) (path_eq _ _)
    have hm : m = 0 := by
      by_contra h
      obtain ⟨c₀, -, huniq⟩ := hu (z ⟨0, Nat.pos_of_ne_zero h⟩) (hz _)
      have any : ∀ c₁ : Fin m → ℝ, c₁ = c₀ := fun c₁ => huniq c₁
        ⟨z ⟨0, Nat.pos_of_ne_zero h⟩, hz _, fun _ i => i.elim⟩
      have := congrFun ((any 1).trans (any 0).symm) ⟨0, Nat.pos_of_ne_zero h⟩
      simp at this
    omega
  · rintro rfl
    refine ⟨0, 0, Fin.elim0, Fin.elim0, by simp, linearIndependent_empty_type, fun j => j.elim0,
      fun u _ _ => by rw [path_eq u 0]; exact zero_mem _, fun j => j.elim0, fun y hy => ?_⟩
    exact ⟨Fin.elim0, ⟨y, hy, fun _ i => i.elim⟩, fun c _ => funext fun j => j.elim0⟩

/-- Its marked connection is a non-degenerate critical point, and it is critical for the empty
perturbation. -/
theorem isNondegenerate_void :
    voidMarked.form ∈
        criticalForms voidMetric ([] : Perturbation voidAtlas univ ∅) voidMarked.spin ∧
      IsNondegenerate voidMetric ([] : Perturbation voidAtlas univ ∅) voidMarked.spin
        voidMarked.form :=
  ⟨⟨voidMarked.isConnection, nofun⟩, fun u _ _ _ => pair_eq u 0⟩

/-- The bifold with no points has one class of critical points. -/
theorem card_criticalClass : Nat.card voidData.CriticalClass = 1 := by
  have h : Subsingleton voidData.CriticalClass := ⟨fun a b => by
    refine Quot.induction_on₂ a b fun c c' => Quot.sound ⟨nofun, ⟨nofun, nofun, nofun⟩, nofun, ?_⟩
    exact ⟨fun _ _ _ _ => 1, fun p _ => p.1.elim, fun p _ => p.1.elim, fun p _ => p.1.elim⟩⟩
  have : Nonempty voidData.CriticalClass :=
    ⟨Quot.mk _ ⟨voidMarked, ⟨voidMarked.isConnection, nofun⟩⟩⟩
  exact Nat.card_unique

/-- It has no trajectory of index one. -/
theorem differential_void : voidData.differential = 0 := by
  have hT : ∀ x y, IsEmpty (voidData.UnparametrisedTrajectory x y) := fun x y =>
    ⟨fun q => Quot.inductionOn q fun T => by
      obtain ⟨-, -, -, -, hd, -, -⟩ := T.2
      exact absurd ((hasIndex_void_iff _ _ _).1 hd) one_ne_zero⟩
  refine Finsupp.lhom_ext fun x c => ?_
  simp [FloerData.differential]

/-- Its homology has dimension one. -/
theorem finrank_homology_void : Module.finrank (ZMod 2) voidData.homology = 1 := by
  have hb : voidData.boundaries = ⊥ := by
    rw [FloerData.boundaries, differential_void, LinearMap.range_zero]
    exact (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext (by simpa using hx)
  have hc : voidData.cycles = ⊤ := by
    rw [FloerData.cycles, differential_void, LinearMap.ker_zero]
  have e : voidData.homology ≃ₗ[ZMod 2] voidData.Chain :=
    (Submodule.quotEquivOfEqBot _ hb).trans
      ((LinearEquiv.ofEq _ _ hc).trans Submodule.topEquiv)
  have hone := card_criticalClass
  have := (Nat.card_eq_one_iff_unique.1 hone).1
  obtain ⟨x⟩ := (Nat.card_eq_one_iff_unique.1 hone).2
  have : Fintype voidData.CriticalClass := Fintype.ofSubsingleton x
  rw [e.finrank_eq, Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, hone]

/-- It is closed and strongly marked: a case of the source with homology. -/
theorem void_isStrong : CompactSpace NoPoints ∧ IsStrong voidData.atlas univ ∅ ∧
    Nontrivial voidData.homology :=
  have : IsEmpty NoPoints := ⟨fun p => p.2.elim⟩
  ⟨inferInstance, fun _ _ _ i => i.elim, Module.nontrivial_of_finrank_pos (R := ZMod 2) <| by
    rw [finrank_homology_void]; exact one_pos⟩

/-- On the flat three-torus marked along a circle the critical set has two points. -/
theorem torus_criticalSet : Nat.card (criticalSet GaugeAnalysis.WebTorusComplex.torusData.metric
    GaugeAnalysis.WebTorusComplex.torusData.perturbation) = 2 :=
  GaugeAnalysis.WebTorusComplex.card_criticalClass

/-- The flat three-torus marked along a circle has two generators and homology of dimension two. -/
theorem torus_homology : Nat.card GaugeAnalysis.WebTorusComplex.torusData.CriticalClass = 2 ∧
    Module.finrank (ZMod 2) GaugeAnalysis.WebTorusComplex.torusData.homology = 2 :=
  ⟨GaugeAnalysis.WebTorusComplex.card_criticalClass, GaugeAnalysis.WebTorusComplex.finrank_homology⟩

/-- **The complex of a closed manifold**, written out: two generators, no differential and homology
of dimension two. -/
theorem exists_closed_complex :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (w : Set M) (a : FloerData (𝓡 3) (∅ : Set M) univ w),
      CompactSpace M ∧ ConnectedSpace M ∧ (∀ i x, a.metric.gram i x = 1) ∧ a.perturbation = [] ∧
      Nat.card a.CriticalClass = 2 ∧ a.differential = 0 ∧ Module.finrank (ZMod 2) a.homology = 2 :=
  ⟨InstantonFloer.Admissible.TorusModel.Torus, _, _, _, GaugeAnalysis.WebTorusComplex.torusData,
    inferInstance, InstantonFloer.TorusAxis.connectedSpace, fun _ _ => rfl, rfl, GaugeAnalysis.WebTorusComplex.card_criticalClass,
    GaugeAnalysis.differential_eq_zero _ fun _ _ => ⟨fun ⟨_, _, _, _, _, h, _⟩ =>
      Int.not_even_one (FurtherNotions.InstantonFloer.even_of_hasIndex_torus _ h)⟩,
    GaugeAnalysis.WebTorusComplex.finrank_homology⟩

open GaugeAnalysis.EmptyWebValue in
/-- The three-sphere with the marked Hopf link has one generator and homology of dimension one. -/
theorem sphere_homology {r : ℝ} (hr : 0 < r) :
    Nat.card (roundSharpData hr).data.CriticalClass = 1 ∧
      Module.finrank (ZMod 2) (roundSharpData hr).data.homology = 1 :=
  ⟨Nat.card_unique, (nonempty_homology_equiv hr).elim fun e => e.finrank_eq.trans (by simp)⟩

end FloerComplexSanity

end InstantonWeb

end
