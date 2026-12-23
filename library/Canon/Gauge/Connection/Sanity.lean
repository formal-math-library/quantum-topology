import Canon.Gauge.Connection
import Canon.Lemmas.Analysis.ExpPowLimit
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Gauge.CovariantSquare
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.SphereTangent
import Canon.SU2Rep.LieAlgebra
import Mathlib.Algebra.Lie.Classical
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Tests for connections on the trivial bundle

The Lie algebra: it contains zero, is closed under real multiples, and its elements exponentiate
into the group; for `SU(n)` it consists of the skew-Hermitian matrices of trace zero (Mathlib's
skew-adjoint elements in `sl(n, ℂ)`), and is closed under sums and commutators but not under
products; for `U(n)` it is Mathlib's `skewAdjoint`; for `SU(2)` it is `SU2Rep.su2`; the
trivial group has the zero Lie algebra; `2πi` times the identity exponentiates to the identity
matrix but is not in the Lie algebra of `SU(2)`.  For every closed group it is a Lie algebra over
the real numbers, a subspace that contains the commutators of its elements.  For a monoid that is
not a group the Lie algebra is that of its group of invertible elements: it is zero for the closed
unit ball of the reals.

Connections: for `SU(n)` they are exactly the smooth one-forms with skew-Hermitian values of trace
zero, and they form a real vector space; forms with affine coefficients on a normed space give
examples, among them connections on three-dimensional space; `X dt` is a connection on the
segment `[0, 1]`, a compact manifold with two charts; a form with a value outside the Lie
algebra, or a form that is not smooth, is not a connection.

Flatness: the curvature on two vectors is `dA (u, v) + A u * A v - A v * A u`; the trivial
connection and all connections on manifolds of dimension at most one are flat; on
three-dimensional space `J dx₀` is flat and not trivial, and `J dx₀ + K dx₁` is not flat; a
connection with constant coefficients is flat exactly when its values commute, so that
`X dx + Y dy` is not flat for non-commuting `X`, `Y` in the Lie algebra of `SU(2)`; the
connection `x X dy` is not flat although its wedge square vanishes; and the Heisenberg connection
`(P + y P Q) dx + Q dy` is flat although neither its exterior derivative nor its wedge square
vanishes.  When the values of a connection commute, flatness means that its form is closed.
On a normed space the curvature is `F (u, v) = ∂ᵤ (A v) - ∂ᵥ (A u) + [A u, A v]`, so that flatness
is the classical equation of zero curvature; for a flat connection `d_A ∘ d_A = 0`.  A connection
`A` gives a covariant derivative in Mathlib's sense on the trivial vector bundle with fibre the
algebra, `∇ σ = dσ + A σ`.

On any manifold: for a smooth function `f` and `X` in the Lie algebra, `X df` is a flat
connection.  On the unit sphere of `ℝ⁴`, a closed three-manifold: the `SU(2)`-connection `J dx₁`
is flat and not trivial, and `J dx₁ + K dx₂` is not flat.  On the flat torus `ℝᵈ / ℤᵈ` every
linear map from `ℝᵈ` to the Lie algebra is a connection with constant coefficients, flat exactly
when its values commute: on the three-torus `J dx₀` is flat and `J dx₀ + K dx₁` is not.
-/

namespace Gauge.ConnectionSanity

open Matrix Metric
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

/-! ### The Lie algebra of a group of matrices -/

section LieAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Zero lies in the Lie algebra of every group. -/
theorem zero_mem_lieAlgebra (G : Submonoid 𝔸) : (0 : 𝔸) ∈ lieAlgebra G := fun t => by
  rw [smul_zero, NormedSpace.exp_zero]
  exact G.one_mem

/-- The Lie algebra is closed under real multiples. -/
theorem smul_mem_lieAlgebra {G : Submonoid 𝔸} {X : 𝔸} (hX : X ∈ lieAlgebra G) (c : ℝ) :
    c • X ∈ lieAlgebra G := fun t => by
  rw [smul_smul]
  exact hX (t * c)

/-- The exponential of an element of the Lie algebra of `G` lies in `G`. -/
theorem exp_mem_of_mem_lieAlgebra {G : Submonoid 𝔸} {X : 𝔸} (hX : X ∈ lieAlgebra G) :
    NormedSpace.exp X ∈ G := by
  have h := hX 1
  rwa [one_smul] at h

/-- The Lie algebra of the whole algebra is the whole algebra. -/
theorem lieAlgebra_top : lieAlgebra (⊤ : Submonoid 𝔸) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ => Submonoid.mem_top _

/-- The Lie algebra of the trivial group is zero. -/
theorem lieAlgebra_bot [CompleteSpace 𝔸] : lieAlgebra (⊥ : Submonoid 𝔸) = {0} := by
  ext X
  constructor
  · intro hX
    have h1 : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => (1 : 𝔸) :=
      funext fun t => Submonoid.mem_bot.1 (hX t)
    have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    rw [h1] at h2
    exact (h2.unique (hasDerivAt_const (0 : ℝ) (1 : 𝔸))).trans rfl
  · rintro rfl
    exact zero_mem_lieAlgebra _

/-- The one-parameter group of an element of the Lie algebra of `G` consists of invertible
elements whose inverses lie in `G`: when `G` is only a monoid, its Lie algebra is the Lie
algebra of its group of invertible elements. -/
theorem isUnit_exp_and_inverse_exp_mem [CompleteSpace 𝔸] {G : Submonoid 𝔸} {X : 𝔸}
    (hX : X ∈ lieAlgebra G) (t : ℝ) :
    IsUnit (NormedSpace.exp (t • X)) ∧ Ring.inverse (NormedSpace.exp (t • X)) ∈ G := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine ⟨NormedSpace.isUnit_exp _, ?_⟩
  rw [Ring.inverse_exp, ← neg_smul]
  exact hX (-t)

/-- The Lie algebra of a closed group is a closed subset of the algebra. -/
theorem isClosed_lieAlgebra [CompleteSpace 𝔸] {G : Submonoid 𝔸} (hG : IsClosed (G : Set 𝔸)) :
    IsClosed (lieAlgebra G) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have h : lieAlgebra G = ⋂ t : ℝ, (fun X : 𝔸 => NormedSpace.exp (t • X)) ⁻¹' (G : Set 𝔸) := by
    ext X
    simp [lieAlgebra]
  rw [h]
  exact isClosed_iInter fun t =>
    hG.preimage (NormedSpace.exp_continuous.comp (continuous_const_smul t))

/-- The one-parameter groups in `G` act on the Lie algebra of `G` by conjugation. -/
theorem exp_mul_mul_exp_neg_mem_lieAlgebra [CompleteSpace 𝔸] {G : Submonoid 𝔸} {X Y : 𝔸}
    (hX : X ∈ lieAlgebra G) (hY : Y ∈ lieAlgebra G) :
    NormedSpace.exp X * Y * NormedSpace.exp (-X) ∈ lieAlgebra G := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  intro t
  have hc : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hc' : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  have h := NormedSpace.exp_units_conj
    ⟨NormedSpace.exp X, NormedSpace.exp (-X), hc, hc'⟩ (t • Y)
  rw [← smul_mul_assoc, ← mul_smul_comm]
  refine (congrArg (· ∈ G) h).mpr (G.mul_mem (G.mul_mem ?_ (hY t)) ?_)
  · simpa using hX 1
  · simpa using hX (-1)

/-- The Lie algebra of a closed group of matrices, or of any closed monoid `G` in a complete
normed algebra with `‖1‖ = 1`, is a Lie algebra over the real numbers: a real subspace of the
algebra that contains the commutators of its elements. -/
theorem exists_submodule_coe_eq_lieAlgebra [CompleteSpace 𝔸] [NormOneClass 𝔸]
    {G : Submonoid 𝔸} (hG : IsClosed (G : Set 𝔸)) :
    ∃ L : Submodule ℝ 𝔸, (L : Set 𝔸) = lieAlgebra G ∧ ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L := by
  have hadd : ∀ {X Y : 𝔸}, X ∈ lieAlgebra G → Y ∈ lieAlgebra G → X + Y ∈ lieAlgebra G := by
    intro X Y hX hY t
    have hd : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * NormedSpace.exp (s • Y))
        (X + Y) 0 := by
      have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)).fun_mul
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ))
      simpa [NormedSpace.exp_zero] using h1
    refine hG.mem_of_tendsto (ComplementaryLemmas.tendsto_pow_exp_of_hasDerivAt
      (by simp [NormedSpace.exp_zero]) hd t) (Filter.Eventually.of_forall fun n => ?_)
    exact G.pow_mem (G.mul_mem (hX _) (hY _)) n
  refine ⟨⟨⟨⟨lieAlgebra G, hadd⟩, zero_mem_lieAlgebra G⟩,
    fun c X hX => smul_mem_lieAlgebra hX c⟩, rfl, fun X hX Y hY => ?_⟩
  have hd : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X)))
      (X * Y - Y * X) 0 := by
    have h1 := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)).mul_const Y).fun_mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ))
    simpa [NormedSpace.exp_zero, sub_eq_add_neg] using h1
  refine (isClosed_lieAlgebra hG).mem_of_tendsto hd.tendsto_slope
    (Filter.Eventually.of_forall fun s => smul_mem_lieAlgebra ?_ _)
  rw [vsub_eq_sub, sub_eq_add_neg]
  refine hadd (exp_mul_mul_exp_neg_mem_lieAlgebra (smul_mem_lieAlgebra hX s) hY) ?_
  simpa [NormedSpace.exp_zero] using smul_mem_lieAlgebra hY (-1)

end LieAlgebra

/-- The closed unit ball of the real numbers is a multiplicative monoid that is not a group: its
invertible elements with inverse in the ball are `1` and `-1`.  Its Lie algebra is zero, since
both `exp (t X)` and `exp (-t X)` have to lie in the ball. -/
theorem lieAlgebra_unitClosedBall : lieAlgebra (Submonoid.unitClosedBall ℝ) = {0} := by
  ext X
  constructor
  · intro hX
    have h1 := hX 1
    have h2 := hX (-1)
    rw [Submonoid.mem_unitClosedBall, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs, Real.abs_exp,
      Real.exp_le_one_iff] at h1 h2
    simp only [smul_eq_mul, one_mul, neg_mul] at h1 h2
    exact le_antisymm h1 (by linarith)
  · rintro rfl
    exact zero_mem_lieAlgebra _

/-- The Lie algebra of `SU(n)` consists of the skew-Hermitian matrices of trace zero. -/
theorem lieAlgebra_specialUnitaryGroup (n : ℕ) :
    lieAlgebra (specialUnitaryGroup (Fin n) ℂ) = {X | Xᴴ = -X ∧ X.trace = 0} :=
  Set.ext fun X => mem_lieAlgebra_specialUnitaryGroup_iff X

/-- The Lie algebra of `U(n)` consists of the skew-Hermitian matrices. -/
theorem lieAlgebra_unitaryGroup (n : ℕ) :
    lieAlgebra (unitaryGroup (Fin n) ℂ) = {X | Xᴴ = -X} :=
  Set.ext fun X => mem_lieAlgebra_unitaryGroup_iff X

/-- The Lie algebra of `U(n)` is Mathlib's set of skew-adjoint matrices. -/
theorem lieAlgebra_unitaryGroup_eq_skewAdjoint (n : ℕ) :
    lieAlgebra (unitaryGroup (Fin n) ℂ) =
      (skewAdjoint (Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  ext X
  rw [mem_lieAlgebra_unitaryGroup_iff, SetLike.mem_coe, skewAdjoint.mem_iff]
  rfl

/-- The Lie algebra of `SU(n)` consists of the skew-adjoint matrices in Mathlib's special linear
Lie algebra `sl(n, ℂ)`. -/
theorem lieAlgebra_specialUnitaryGroup_eq_skewAdjoint_inter_sl (n : ℕ) :
    lieAlgebra (specialUnitaryGroup (Fin n) ℂ) =
      (skewAdjoint (Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ)) ∩
        (LieAlgebra.SpecialLinear.sl (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  ext X
  rw [mem_lieAlgebra_specialUnitaryGroup_iff, Set.mem_inter_iff, SetLike.mem_coe,
    skewAdjoint.mem_iff, SetLike.mem_coe]
  exact Iff.rfl

/-- The Lie algebra of `SU(2)` is the space `SU2Rep.su2`. -/
theorem lieAlgebra_specialUnitaryGroup_two :
    lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) = (SU2Rep.su2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
  Set.ext fun X => mem_lieAlgebra_specialUnitaryGroup_iff X

/-- The diagonal matrix with entries `i`, `-i` lies in the Lie algebra of `SU(2)`. -/
theorem diag_mem_lieAlgebra :
    (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace_fin_two]

/-- The identity matrix does not lie in the Lie algebra of `SU(2)`. -/
theorem one_not_mem_lieAlgebra :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff]
  rintro ⟨-, h⟩
  simp at h

/-- The exponential of `2πi` times the identity matrix is the identity, an element of `SU(2)`,
but `2πi` times the identity does not lie in the Lie algebra of `SU(2)`: the whole one-parameter
group has to lie in the group. -/
theorem two_pi_I_smul_one_not_mem_lieAlgebra :
    ((2 * Real.pi * Complex.I : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∉
      lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff]
  rintro ⟨-, h⟩
  simp [Real.pi_ne_zero] at h

/-- The Lie algebra of `SU(n)` is closed under addition: with the real multiples it is a real
vector space. -/
theorem add_mem_lieAlgebra_specialUnitaryGroup {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ))
    (hY : Y ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ)) :
    X + Y ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff] at hX hY ⊢
  exact ⟨by rw [conjTranspose_add, hX.1, hY.1, neg_add], by rw [trace_add, hX.2, hY.2, add_zero]⟩

/-- The Lie algebra of `SU(n)` is closed under the commutator `X * Y - Y * X`, the bracket that
enters the curvature. -/
theorem mul_sub_mul_mem_lieAlgebra_specialUnitaryGroup {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ))
    (hY : Y ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ)) :
    X * Y - Y * X ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff] at hX hY ⊢
  refine ⟨?_, by rw [trace_sub, trace_mul_comm X Y, sub_self]⟩
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX.1, hY.1]
  simp

/-- The product of two elements of the Lie algebra of `SU(2)` need not lie in it: the square of
the diagonal matrix with entries `i`, `-i` is minus the identity. -/
theorem diag_mul_diag_not_mem_lieAlgebra :
    (!![Complex.I, 0; 0, -Complex.I] * !![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ) ∉ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff]
  rintro ⟨-, h⟩
  simp [Matrix.trace_fin_two] at h

/-! ### Connections -/

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The form of the trivial connection is zero. -/
theorem trivial_apply (x : M) (v : TangentSpace I x) : Connection.trivial I M G x ![v] = 0 :=
  rfl

/-- A connection is determined by its form. -/
theorem connection_ext (A B : Connection I M G) (h : ∀ x : M, A x = B x) : A = B := by
  cases A
  cases B
  congr
  exact funext h

/-- For `G = SU(n)`, the connections are exactly the smooth one-forms whose values are
skew-Hermitian matrices of trace zero. -/
theorem exists_connection_specialUnitaryGroup_iff {n : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    (∃ A : Connection I M (specialUnitaryGroup (Fin n) ℂ), ∀ x : M, A x = η x) ↔
      Manifold.IsSmoothForm I η ∧
        ∀ (x : M) (v : TangentSpace I x), (η x ![v])ᴴ = -η x ![v] ∧ (η x ![v]).trace = 0 := by
  constructor
  · rintro ⟨A, hA⟩
    have hη : η = A.toFun := (funext hA).symm
    rw [hη]
    exact ⟨A.smooth', fun x v =>
      (mem_lieAlgebra_specialUnitaryGroup_iff _).1 (A.mem_lieAlgebra' x ![v])⟩
  · rintro ⟨hs, hv⟩
    refine ⟨⟨η, hs, fun x w => ?_⟩, fun x => rfl⟩
    have hw : w = ![w 0] := by
      funext j
      fin_cases j
      rfl
    rw [hw]
    exact (mem_lieAlgebra_specialUnitaryGroup_iff _).2 (hv x (w 0))

/-- On a normed space, every one-form with affine coefficients and values in the Lie algebra of
`G` is a connection. -/
theorem exists_connection_affine (L : E →L[ℝ] 𝔸) (T : E →L[ℝ] E →L[ℝ] 𝔸)
    (h : ∀ x v : E, L v + T x v ∈ lieAlgebra G) :
    ∃ A : Connection 𝓘(ℝ, E) E G, ∀ x v : E, A x ![v] = L v + T x v :=
  ⟨⟨fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1) (L + T x),
    (Manifold.isSmoothForm_self_iff _).2
      (ContinuousAlternatingMap.contDiff_ofSubsingleton_add_apply L T),
    fun x w => h x (w 0)⟩, fun _ _ => rfl⟩

/-- On the line, `X dt` is a connection for every `X` in the Lie algebra of `G`. -/
theorem exists_connection_line {X : 𝔸} (hX : X ∈ lieAlgebra G) :
    ∃ A : Connection 𝓘(ℝ, ℝ) ℝ G, ∀ t v : ℝ, A t ![v] = v • X := by
  obtain ⟨A, hA⟩ := exists_connection_affine (G := G) (ContinuousLinearMap.toSpanSingleton ℝ X) 0
    (fun x v => by
      simp only [ContinuousLinearMap.toSpanSingleton_apply, _root_.zero_apply,
        add_zero]
      exact fun t => by
        rw [smul_smul]
        exact hX (t * v))
  exact ⟨A, fun t v => by simpa using hA t v⟩

end Connection

/-- No `SU(2)`-connection on the line takes the value `1`, which is not in the Lie algebra. -/
theorem not_exists_connection_apply_eq_one :
    ¬ ∃ A : Connection 𝓘(ℝ, ℝ) ℝ (specialUnitaryGroup (Fin 2) ℂ), A 0 ![1] = 1 := by
  rintro ⟨A, hA⟩
  have h := (mem_lieAlgebra_specialUnitaryGroup_iff _).1 (A.mem_lieAlgebra' 0 ![1])
  rw [hA] at h
  have h2 := h.2
  simp at h2

/-- No connection on the line has the form `|t| dt`, which is not smooth. -/
theorem not_exists_connection_abs :
    ¬ ∃ A : Connection 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ), ∀ t : ℝ, A t ![1] = |t| := by
  rintro ⟨A, hA⟩
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (show ℝ [⋀^Fin 1]→L[ℝ] ℝ from A t)) :=
    (Manifold.isSmoothForm_self_iff (E := ℝ) (V := ℝ) (k := 1) A.toFun).1 A.smooth'
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => (show ℝ [⋀^Fin 1]→L[ℝ] ℝ from A t) ![1]) :=
    (ContinuousAlternatingMap.apply ℝ ℝ ℝ ![(1 : ℝ)]).contDiff.comp h1
  have h3 : (fun t : ℝ => (show ℝ [⋀^Fin 1]→L[ℝ] ℝ from A t) ![1]) = fun t : ℝ => |t| :=
    funext hA
  rw [h3] at h2
  exact not_differentiableAt_abs_zero ((h2.differentiable (by simp)).differentiableAt)

/-- No connection on the line has the form `t |t| dt`, which is continuously differentiable but
not smooth. -/
theorem not_exists_connection_mul_abs :
    ¬ ∃ A : Connection 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ), ∀ t : ℝ, A t ![(1 : ℝ)] = t * |t| := by
  rintro ⟨A, hA⟩
  refine Real.not_contDiff_two_mul_abs ?_
  rw [show (fun t : ℝ => t * |t|) = fun t : ℝ => A t ![(1 : ℝ)] from funext fun t => (hA t).symm]
  exact (Manifold.IsSmoothForm.contDiff_apply_one A.smooth').of_le (WithTop.coe_le_coe.2 le_top)

/-! ### Curvature and flatness -/

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The curvature on two tangent vectors: `F (u, v) = dA (u, v) + A u * A v - A v * A u`. -/
theorem curvature_apply (A : Connection I M G) (x : M) (u v : TangentSpace I x) :
    A.curvature x ![u, v] =
      Manifold.extDeriv I A x ![u, v] + (A x ![u] * A x ![v] - A x ![v] * A x ![u]) :=
  congrArg (Manifold.extDeriv I A.toFun x ![u, v] + ·)
    (Manifold.wedgeOne_apply_one (ContinuousLinearMap.mul ℝ 𝔸) A.toFun A.toFun x u v)

/-- A connection is flat exactly when its curvature vanishes on every pair of tangent vectors. -/
theorem isFlat_iff_forall_apply (A : Connection I M G) :
    A.IsFlat ↔ ∀ (x : M) (u v : TangentSpace I x), A.curvature x ![u, v] = 0 := by
  constructor
  · intro h x u v
    rw [h x]
    rfl
  · intro h x
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0, w 1] := by
      funext j
      fin_cases j <;> rfl
    rw [hw]
    exact h x (w 0) (w 1)

/-- The trivial connection is flat. -/
theorem isFlat_trivial : (Connection.trivial I M G).IsFlat := by
  rw [isFlat_iff_forall_apply]
  intro x u v
  rw [curvature_apply]
  have h0 : Manifold.extDeriv I (Connection.trivial I M G).toFun = 0 := by
    have h := Manifold.extDeriv_smul (I := I) (0 : ℝ)
      (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸)
    rw [zero_smul, zero_smul] at h
    exact h
  have h1 : Manifold.extDeriv I (Connection.trivial I M G).toFun x ![u, v] = 0 := by
    rw [h0]
    rfl
  rw [show Manifold.extDeriv I (Connection.trivial I M G) x ![u, v] = 0 from h1]
  have h2 : ∀ w : TangentSpace I x, Connection.trivial I M G x ![w] = 0 := fun _ => rfl
  rw [h2, h2]
  simp

/-- Every connection on the line is flat: there are no two-forms on the line. -/
theorem isFlat_of_line (A : Connection 𝓘(ℝ, ℝ) ℝ G) : A.IsFlat := by
  intro x
  refine ContinuousAlternatingMap.ext fun w : Fin 2 → ℝ => ?_
  refine AlternatingMap.map_linearDependent
    (show ℝ [⋀^Fin 2]→L[ℝ] 𝔸 from A.curvature x).toAlternatingMap w ?_
  intro hw
  have h := hw.fintype_card_le_finrank
  simp at h

/-- The curvature of a connection with affine coefficients on a normed space. -/
theorem curvature_apply_of_affine {L : E →L[ℝ] 𝔸} {T : E →L[ℝ] E →L[ℝ] 𝔸}
    (A : Connection 𝓘(ℝ, E) E G) (hA : ∀ x v : E, A x ![v] = L v + T x v) (x u v : E) :
    A.curvature x ![u, v] =
      T u v - T v u + ((L u + T x u) * (L v + T x v) - (L v + T x v) * (L u + T x u)) := by
  refine (curvature_apply A x u v).trans ?_
  rw [hA, hA]
  exact congrArg (· + ((L u + T x u) * (L v + T x v) - (L v + T x v) * (L u + T x u)))
    (Manifold.extDeriv_apply_of_forall_apply_eq_add hA x u v)

/-- A connection with constant coefficients on a normed space is flat exactly when its values
commute. -/
theorem isFlat_iff_of_const {L : E →L[ℝ] 𝔸} (A : Connection 𝓘(ℝ, E) E G)
    (hA : ∀ x v : E, A x ![v] = L v) : A.IsFlat ↔ ∀ u v : E, L u * L v = L v * L u := by
  have hA' : ∀ x v : E, A x ![v] = L v + (0 : E →L[ℝ] E →L[ℝ] 𝔸) x v := fun x v => by
    simpa using hA x v
  rw [isFlat_iff_forall_apply]
  constructor
  · intro h u v
    have h1 := h 0 u v
    rw [curvature_apply_of_affine A hA'] at h1
    simpa [sub_eq_zero] using h1
  · refine fun h x (u : E) (v : E) => ?_
    refine (curvature_apply_of_affine A hA' x u v).trans ?_
    simp [h u v]

end Flat

/-! ### Connections on the plane -/

section Plane

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The curvature of the connection `x X dy` on the plane is `X dx ∧ dy`. -/
theorem curvature_fst_smul_dy {X : 𝔸} (A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) G)
    (hA : ∀ p v : ℝ × ℝ, A p ![v] = (p.1 * v.2) • X) (p u v : ℝ × ℝ) :
    A.curvature p ![u, v] = (u.1 * v.2 - v.1 * u.2) • X := by
  have hA' : ∀ p v : ℝ × ℝ, A p ![v] = (0 : ℝ × ℝ →L[ℝ] 𝔸) v +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight X)) p v := fun p v => by
    rw [hA p v]
    simp [smul_smul]
  refine (curvature_apply_of_affine A hA' p u v).trans ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', FunLike.coe_smul, Pi.smul_apply,
    _root_.zero_apply, zero_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

/-- For `X ≠ 0` in the Lie algebra of `G`, the form `x X dy` is a connection on the plane that is
not flat, although its wedge square vanishes. -/
theorem exists_connection_not_isFlat_fst_smul_dy {X : 𝔸} (hX : X ∈ lieAlgebra G) (hX0 : X ≠ 0) :
    ∃ A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) G,
      (∀ p v : ℝ × ℝ, A p ![v] = (p.1 * v.2) • X) ∧ ¬ A.IsFlat := by
  obtain ⟨A, hA⟩ := exists_connection_affine (G := G) (0 : ℝ × ℝ →L[ℝ] 𝔸)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight X))
    (fun p v => by
      simp only [_root_.zero_apply, zero_add, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_smul,
        Pi.smul_apply, smul_smul]
      exact smul_mem_lieAlgebra hX _)
  have hA' : ∀ p v : ℝ × ℝ, A p ![v] = (p.1 * v.2) • X := fun p v => by
    rw [hA p v]
    simp [smul_smul]
  refine ⟨A, hA', fun hflat => hX0 ?_⟩
  have h := curvature_fst_smul_dy A hA' 0 (1, 0) (0, 1)
  rw [(isFlat_iff_forall_apply A).1 hflat 0 (1, 0) (0, 1)] at h
  simpa using h.symm

/-- The form `(P + y P Q) dx + Q dy` on the plane is a flat connection when `Q P = 0` and
`Q Q = 0`: its exterior derivative is `-P Q dx ∧ dy` and its wedge square is `P Q dx ∧ dy`. -/
theorem isFlat_of_mul_eq_zero {P Q : 𝔸} (hQP : Q * P = 0) (hQQ : Q * Q = 0)
    (A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) G)
    (hA : ∀ p v : ℝ × ℝ, A p ![v] = v.1 • (P + p.2 • (P * Q)) + v.2 • Q) : A.IsFlat := by
  have hA' : ∀ p v : ℝ × ℝ, A p ![v] =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q) v +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (P * Q))) p v := fun p v => by
    rw [hA p v]
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_smul,
      Pi.smul_apply, smul_add, smul_smul]
    rw [mul_comm v.1 p.2]
    abel
  rw [isFlat_iff_forall_apply]
  refine fun p (u : ℝ × ℝ) (v : ℝ × ℝ) => ?_
  refine (curvature_apply_of_affine A hA' p u v).trans ?_
  have hQPQ : Q * (P * Q) = 0 := by rw [← mul_assoc, hQP, zero_mul]
  have hPQQ : P * Q * Q = 0 := by rw [mul_assoc, hQQ, mul_zero]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_smul,
    Pi.smul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hQP, hQQ, hQPQ,
    hPQQ, smul_zero, add_zero, mul_assoc]
  module

end Plane

/-- On the plane, the `SU(2)`-connection `X dx + Y dy`, with `X` the diagonal matrix of entries
`i`, `-i` and `Y` the rotation matrix, is not flat: `X` and `Y` do not commute. -/
theorem exists_connection_not_isFlat_specialUnitaryGroup :
    ∃ A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (specialUnitaryGroup (Fin 2) ℂ),
      (∀ p v : ℝ × ℝ, A p ![v] =
        v.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        v.2 • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧ ¬ A.IsFlat := by
  have hX : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈ SU2Rep.su2 := by
    refine ⟨?_, by simp [Matrix.trace_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hY : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ SU2Rep.su2 := by
    refine ⟨?_, by simp [Matrix.trace_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨A, hA⟩ := exists_connection_affine (G := specialUnitaryGroup (Fin 2) ℂ)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) 0
    (fun p v => by
      rw [lieAlgebra_specialUnitaryGroup_two]
      simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.zero_apply, add_zero]
      exact SU2Rep.su2.add_mem (SU2Rep.su2.smul_mem _ hX) (SU2Rep.su2.smul_mem _ hY))
  have hA' : ∀ p v : ℝ × ℝ, A p ![v] =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) v :=
    fun p v => by simpa using hA p v
  refine ⟨A, fun p v => by simpa using hA p v, fun hflat => ?_⟩
  have h := (isFlat_iff_of_const A hA').1 hflat (1, 0) (0, 1)
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact Complex.I_ne_zero (CharZero.eq_neg_self_iff.1 h01)

/-- The Heisenberg example: with `P`, `Q` the elementary `3 × 3` matrices at the places `(0, 1)`
and `(1, 2)`, the form `(P + y P Q) dx + Q dy` is a flat connection on the plane, although
neither its exterior derivative nor its wedge square vanishes. -/
theorem exists_connection_isFlat_heisenberg :
    ∃ A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (⊤ : Submonoid (Matrix (Fin 3) (Fin 3) ℝ)),
      (∀ p v : ℝ × ℝ, A p ![v] = v.1 • (Matrix.single 0 1 1 + p.2 • Matrix.single 0 2 1) +
        v.2 • Matrix.single 1 2 1) ∧ A.IsFlat := by
  have hPQ : (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.single 1 2 1 =
      Matrix.single 0 2 1 := by simp
  have hQP : (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.single 0 1 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have hQQ : (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.single 1 2 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  obtain ⟨A, hA⟩ := exists_connection_affine (G := (⊤ : Submonoid (Matrix (Fin 3) (Fin 3) ℝ)))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℝ))
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) ℝ)))
    (fun p v => by
      rw [lieAlgebra_top]
      exact Set.mem_univ _)
  have hA' : ∀ p v : ℝ × ℝ, A p ![v] =
      v.1 • ((Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ) + p.2 • Matrix.single 0 2 1) +
        v.2 • Matrix.single 1 2 1 := fun p v => by
    rw [hA p v]
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_smul,
      Pi.smul_apply, smul_add, smul_smul]
    rw [mul_comm v.1 p.2]
    abel
  refine ⟨A, hA', isFlat_of_mul_eq_zero hQP hQQ A ?_⟩
  rw [hPQ]
  exact hA'

/-! ### Connections on three-dimensional space and on a compact manifold -/

section MoreConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- For `G = SU(n)` the connections form a real vector space: sums and real multiples of
connections are connections. -/
theorem exists_connection_add_smul {n : ℕ} (A A' : Connection I M (specialUnitaryGroup (Fin n) ℂ))
    (c : ℝ) :
    ∃ B : Connection I M (specialUnitaryGroup (Fin n) ℂ), ∀ x : M, B x = A x + c • A' x := by
  refine (exists_connection_specialUnitaryGroup_iff (A.toFun + c • A'.toFun)).2
    ⟨A.smooth'.add (A'.smooth'.const_smul c), fun x v => ?_⟩
  have h := (mem_lieAlgebra_specialUnitaryGroup_iff _).1 (A.mem_lieAlgebra' x ![v])
  have h' := (mem_lieAlgebra_specialUnitaryGroup_iff _).1 (A'.mem_lieAlgebra' x ![v])
  have hval : (A.toFun + c • A'.toFun) x ![v] = A x ![v] + c • A' x ![v] := rfl
  rw [hval]
  constructor
  · rw [conjTranspose_add, conjTranspose_smul, h.1, h'.1, star_trivial, smul_neg, neg_add]
  · rw [trace_add, trace_smul, h.2, h'.2, smul_zero, add_zero]

end MoreConnection

/-- On three-dimensional space, with the model of the three-manifolds of the sources, the
`SU(2)`-connection `J dx₀ + K dx₁` is not flat; here `J` is the diagonal matrix of entries
`i`, `-i` and `K` is the rotation matrix. -/
theorem exists_connection_euclidean_three_not_isFlat :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v : EuclideanSpace ℝ (Fin 3), A x ![v] =
        v 0 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        v 1 • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧ ¬ A.IsFlat := by
  have hX : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈ SU2Rep.su2 := by
    refine ⟨?_, by simp [Matrix.trace_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hY : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ SU2Rep.su2 := by
    refine ⟨?_, by simp [Matrix.trace_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨A, hA⟩ := exists_connection_affine (G := specialUnitaryGroup (Fin 2) ℂ)
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) 0
    (fun p v => by
      rw [lieAlgebra_specialUnitaryGroup_two]
      simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.zero_apply,
        add_zero]
      exact SU2Rep.su2.add_mem (SU2Rep.su2.smul_mem _ hX) (SU2Rep.su2.smul_mem _ hY))
  have hA' : ∀ x v : EuclideanSpace ℝ (Fin 3), A x ![v] =
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) v :=
    fun p v => by simpa using hA p v
  refine ⟨A, fun p v => by simpa using hA p v, fun hflat => ?_⟩
  have h := (isFlat_iff_of_const A hA').1 hflat (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1)
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact Complex.I_ne_zero (CharZero.eq_neg_self_iff.1 h01)

/-- On three-dimensional space the `SU(2)`-connection `J dx₀` is flat and is not the trivial
connection: a flat connection need not be trivial. -/
theorem exists_connection_euclidean_three_isFlat :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v : EuclideanSpace ℝ (Fin 3), A x ![v] =
        v 0 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧ A.IsFlat ∧
        A ≠ Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3))
          (specialUnitaryGroup (Fin 2) ℂ) := by
  obtain ⟨A, hA⟩ := exists_connection_affine (G := specialUnitaryGroup (Fin 2) ℂ)
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) 0
    (fun p v => by
      simp only [ContinuousLinearMap.smulRight_apply, _root_.zero_apply, add_zero]
      exact smul_mem_lieAlgebra diag_mem_lieAlgebra _)
  have hA' : ∀ x v : EuclideanSpace ℝ (Fin 3), A x ![v] =
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) v :=
    fun p v => by simpa using hA p v
  refine ⟨A, fun p v => by simpa using hA p v, (isFlat_iff_of_const A hA').2 fun u v => ?_,
    fun htriv => ?_⟩
  · simp only [ContinuousLinearMap.smulRight_apply, smul_mul_assoc, mul_smul_comm]
    rw [smul_comm]
  · have h1 := hA' 0 (EuclideanSpace.single 0 1)
    rw [htriv] at h1
    have h2 : Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (specialUnitaryGroup (Fin 2) ℂ)
        0 ![EuclideanSpace.single 0 1] = 0 := rfl
    rw [h2] at h1
    have h00 := congrFun (congrFun h1 0) 0
    simp at h00
    exact Complex.I_ne_zero h00.symm

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- Every connection on a manifold of dimension at most one is flat: there are no two-forms. -/
theorem isFlat_of_finrank_le_one [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E ≤ 1)
    (A : Connection I M G) : A.IsFlat := by
  intro x
  refine ContinuousAlternatingMap.ext fun w : Fin 2 → E => ?_
  refine AlternatingMap.map_linearDependent
    (show E [⋀^Fin 2]→L[ℝ] 𝔸 from A.curvature x).toAlternatingMap w ?_
  intro hw
  have h := hw.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h
  omega

/-- On the segment `[0, 1]`, a compact manifold with boundary that needs two charts, `X dt` is a
connection for every `X` in the Lie algebra of `G`; its value on the unit tangent vector is `X`
at every point, end points included, and it is flat. -/
theorem exists_connection_Icc {X : 𝔸} (hX : X ∈ lieAlgebra G) :
    ∃ A : Connection (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) G,
      (∀ z : Set.Icc (0 : ℝ) 1, A z ![1] = X) ∧ A.IsFlat := by
  -- the one-form `dt`
  have hdt : Manifold.IsSmoothForm (𝓡∂ 1) (Manifold.extDeriv (𝓡∂ 1)
      (fun w : Set.Icc (0 : ℝ) 1 =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) w) (Fin 0) (w : ℝ))) :=
    Manifold.IsSmoothForm.extDeriv
      ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_subtypeVal_Icc)
  have hval : ∀ z : Set.Icc (0 : ℝ) 1, Manifold.extDeriv (𝓡∂ 1)
      (fun w : Set.Icc (0 : ℝ) 1 =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) w) (Fin 0) (w : ℝ)) z
        ![1] = 1 := fun z =>
    (Manifold.extDeriv_constOfIsEmpty_apply (fun w : Set.Icc (0 : ℝ) 1 => (w : ℝ)) z
      ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero) 1).trans
      (mfderiv_subtypeVal_Icc_one z)
  let A : Connection (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) G :=
    ⟨fun z => (ContinuousLinearMap.toSpanSingleton ℝ X).compContinuousAlternatingMap
      (Manifold.extDeriv (𝓡∂ 1) (fun w : Set.Icc (0 : ℝ) 1 =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) w) (Fin 0) (w : ℝ)) z),
      fun x₀ => ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ
        (EuclideanSpace ℝ (Fin 1)) ℝ 𝔸 (Fin 1)) (ContinuousLinearMap.toSpanSingleton ℝ X)
          ).contDiff.comp_contDiffOn (hdt x₀),
      fun z v s => by
        change NormedSpace.exp (s • (Manifold.extDeriv (𝓡∂ 1) (fun w : Set.Icc (0 : ℝ) 1 =>
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) w) (Fin 0) (w : ℝ)) z v •
            X)) ∈ G
        rw [smul_smul]
        exact hX _⟩
  refine ⟨A, fun z => ?_, isFlat_of_finrank_le_one (by simp) A⟩
  change Manifold.extDeriv (𝓡∂ 1) (fun w : Set.Icc (0 : ℝ) 1 =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) w) (Fin 0) (w : ℝ)) z ![1] •
      X = X
  rw [hval z, one_smul]

end Compact

/-! ### Connections `X df`, and connections on the three-sphere -/

section Exact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- On any manifold, for a smooth real function `f` and `X` in the Lie algebra, the form `X df`
is a connection, and it is flat. -/
theorem exists_connection_mvfderiv_smul {X : 𝔸} (hX : X ∈ lieAlgebra G) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∃ A : Connection I M G,
      (∀ (x : M) (v : TangentSpace I x), A x ![v] = mvfderiv I f x v • X) ∧ A.IsFlat := by
  have hF : ContMDiff I 𝓘(ℝ, 𝔸) ∞ (fun y => ContinuousLinearMap.toSpanSingleton ℝ X (f y)) :=
    (ContinuousLinearMap.toSpanSingleton ℝ X).contMDiff.comp hf
  have hη : Manifold.IsSmoothForm I (fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0)
        (ContinuousLinearMap.toSpanSingleton ℝ X (f y))) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 hF
  have hval : ∀ (x : M) (v : TangentSpace I x),
      Manifold.extDeriv I (fun y =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0)
          (ContinuousLinearMap.toSpanSingleton ℝ X (f y))) x ![v] = mvfderiv I f x v • X := by
    intro x v
    rw [Manifold.extDeriv_constOfIsEmpty_apply _ x ((hF x).mdifferentiableAt (by simp))]
    have h1 := Manifold.mvfderiv_clm_comp (ContinuousLinearMap.toSpanSingleton ℝ X)
      ((hf x).mdifferentiableAt (by simp))
    exact (congrArg (fun T : TangentSpace I x →L[ℝ] 𝔸 => T v) h1).trans (by simp)
  refine ⟨⟨_, hη.extDeriv, fun x w => ?_⟩, hval, ?_⟩
  · have hw : w = ![w 0] := by
      funext j
      fin_cases j
      rfl
    rw [hw, hval]
    exact smul_mem_lieAlgebra hX _
  · rw [isFlat_iff_forall_apply]
    intro x u v
    rw [curvature_apply]
    have h0 : Manifold.extDeriv I (Manifold.extDeriv I (fun y =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0)
          (ContinuousLinearMap.toSpanSingleton ℝ X (f y)))) x ![u, v] = 0 := by
      rw [Manifold.extDeriv_extDeriv hη]
      rfl
    refine (congrArg₂ (· + ·) h0 (congrArg₂ (· - ·) (congrArg₂ (· * ·) (hval x u) (hval x v))
      (congrArg₂ (· * ·) (hval x v) (hval x u)))).trans ?_
    simp only [smul_mul_assoc, mul_smul_comm, zero_add]
    rw [smul_comm, sub_self]

/-- When the values of a connection commute with each other at every point, as for a commutative
group, the connection is flat exactly when its form is closed: `F = dA`. -/
theorem isFlat_iff_extDeriv_eq_zero_of_commute (A : Connection I M G)
    (hA : ∀ (x : M) (u v : TangentSpace I x), A x ![u] * A x ![v] = A x ![v] * A x ![u]) :
    A.IsFlat ↔ Manifold.extDeriv I A = 0 := by
  rw [isFlat_iff_forall_apply]
  constructor
  · intro h
    funext x
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0, w 1] := by
      funext j
      fin_cases j <;> rfl
    have h1 := h x (w 0) (w 1)
    rw [curvature_apply, hA x (w 0) (w 1), sub_self, add_zero] at h1
    rw [hw]
    exact h1
  · intro h x u v
    rw [curvature_apply, hA x u v, sub_self, add_zero, h]
    rfl

end Exact

/-! ### The equation of zero curvature in coordinates, and `d_A ∘ d_A = 0` -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- On a normed space the curvature is given by the classical formula in coordinates:
`F (u, v) = ∂ᵤ (A v) - ∂ᵥ (A u) + [A u, A v]`, where `∂ᵤ` is the derivative in the direction
`u`. -/
theorem curvature_apply_normedSpace (A : Connection 𝓘(ℝ, E) E G) (x u v : E) :
    A.curvature x ![u, v] =
      fderiv ℝ (fun y : E => A y ![v]) x u - fderiv ℝ (fun y : E => A y ![u]) x v +
        (A x ![u] * A x ![v] - A x ![v] * A x ![u]) := by
  refine (curvature_apply A x u v).trans ?_
  have hsm : ContDiff ℝ ∞ (fun y : E => (show E [⋀^Fin 1]→L[ℝ] 𝔸 from A y)) :=
    (Manifold.isSmoothForm_self_iff (E := E) (V := 𝔸) (k := 1) A.toFun).1 A.smooth'
  have hd : DifferentiableAt ℝ (fun y : E => (show E [⋀^Fin 1]→L[ℝ] 𝔸 from A y)) x :=
    (hsm.differentiable (by simp)).differentiableAt
  have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  have hext : Manifold.extDeriv 𝓘(ℝ, E) A x ![u, v] =
      fderiv ℝ (fun y : E => A y ![v]) x u - fderiv ℝ (fun y : E => A y ![u]) x v := by
    refine (congrArg (fun ζ : E [⋀^Fin 2]→L[ℝ] 𝔸 => ζ ![u, v])
      (congrFun (Manifold.extDeriv_self (E := E) (V := 𝔸) (k := 1) A.toFun) x)).trans ?_
    rw [extDeriv_apply hd, Fin.sum_univ_two, h0, h1]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]
    rfl
  exact congrArg (· + (A x ![u] * A x ![v] - A x ![v] * A x ![u])) hext

/-- On a normed space a connection is flat exactly when
`∂ᵤ (A v) - ∂ᵥ (A u) + [A u, A v] = 0` for all vectors `u`, `v` at every point: the classical
equation of zero curvature. -/
theorem isFlat_normedSpace_iff (A : Connection 𝓘(ℝ, E) E G) :
    A.IsFlat ↔ ∀ x u v : E,
      fderiv ℝ (fun y : E => A y ![v]) x u - fderiv ℝ (fun y : E => A y ![u]) x v +
        (A x ![u] * A x ![v] - A x ![v] * A x ![u]) = 0 := by
  rw [isFlat_iff_forall_apply]
  exact ⟨fun h x u v => (curvature_apply_normedSpace A x u v).symm.trans (h x u v),
    fun h x u v => (curvature_apply_normedSpace A x u v).trans (h x u v)⟩

/-- For a flat connection `A` the covariant exterior derivative `d_A η = dη + [A ∧ η]` of forms
with values in the algebra squares to zero: `d_A (d_A η) = 0` for every smooth form `η`, so that
the forms make a complex.  The bracket is the commutator. -/
theorem extDeriv_add_wedgeOne_commutator_twice_of_isFlat {k : ℕ} {A : Connection I M G}
    (hA : A.IsFlat) {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸}
    (hη : Manifold.IsSmoothForm I η) :
    Manifold.extDeriv I (Manifold.extDeriv I η + Manifold.wedgeOne I
        (ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip) A.toFun η) +
      Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip)
        A.toFun (Manifold.extDeriv I η + Manifold.wedgeOne I
          (ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip) A.toFun η) = 0 :=
  hA.extDeriv_add_wedgeOne_commutator_twice hη

end Coordinates

/-! ### The covariant derivative of a connection -/

section Covariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

omit [IsManifold I ∞ M] in
/-- A section of the trivial vector bundle with fibre `𝔸` is differentiable at a point exactly
when the corresponding `𝔸`-valued function is. -/
theorem mdifferentiableAt_trivial_section (σ : M → 𝔸) (x : M) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, 𝔸))
        (fun y => Bundle.TotalSpace.mk' 𝔸 (E := Bundle.Trivial M 𝔸) y (σ y)) x ↔
      MDifferentiableAt I 𝓘(ℝ, 𝔸) σ x := by
  rw [mdifferentiableAt_section]
  rfl

/-- A connection `A` on the trivial `G`-bundle defines a covariant derivative, in Mathlib's
sense, on the trivial vector bundle with fibre `𝔸`, on which matrices act by left multiplication:
the covariant derivative of a section `σ` along a tangent vector `v` is `dσ (v) + A (v) σ`. -/
theorem exists_covariantDerivative_apply (A : Connection I M G) :
    ∃ cov : CovariantDerivative I 𝔸 (Bundle.Trivial M 𝔸),
      ∀ (σ : M → 𝔸) (x : M) (v : TangentSpace I x),
        cov σ x v = mvfderiv I σ x v + A x ![v] * σ x := by
  refine ⟨⟨fun σ x => mvfderiv I (σ : M → 𝔸) x +
    ((ContinuousLinearMap.mul ℝ 𝔸).flip (σ x)).comp
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) 𝔸 (0 : Fin 1)).symm (A x)),
    ?_, ?_⟩, ?_⟩
  · intro σ σ' x hσ hσ' _
    rw [mdifferentiableAt_trivial_section] at hσ hσ'
    ext v
    have := mvfderiv_add hσ hσ'
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', this, Pi.add_apply,
      mul_add]
    abel
  · intro σ g x hσ hg _
    rw [mdifferentiableAt_trivial_section] at hσ
    ext v
    have := mvfderiv_smul hg hσ
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', this, Pi.smul_apply',
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply, mul_smul_comm,
      smul_add]
    abel
  · intro σ x v
    have h : (fun _ : Fin 1 => v) = ![v] := by
      funext i
      simp
    change mvfderiv I σ x v + _ * σ x = _
    rw [← h]
    rfl

end Covariant

section Sphere

/-- On the unit sphere of `ℝ⁴`, a closed three-manifold, the `SU(2)`-connection `J dx₁` is flat
and is not the trivial connection; here `J` is the diagonal matrix of entries `i`, `-i`, and
the value of `dx₁` on a tangent vector is the coordinate of index `1` of its image in `ℝ⁴`. -/
theorem exists_connection_sphere_isFlat :
    ∃ A : Connection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v, A x ![v] = mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧ A.IsFlat ∧
      A ≠ Connection.trivial (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (Subtype.val :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := contMDiff_coe_sphere
  obtain ⟨A, hA, hflat⟩ := exists_connection_mvfderiv_smul diag_mem_lieAlgebra
    ((EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contMDiff.comp hι)
  have hA' : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) x),
      A x ![v] = mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro x v
    have h1 := Manifold.mvfderiv_clm_comp
      (EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      ((hι x).mdifferentiableAt (by simp))
    rw [hA x v]
    exact congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] ℝ =>
      T v • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) h1
  refine ⟨A, hA', hflat, fun htriv => ?_⟩
  obtain ⟨b, hb⟩ := Manifold.exists_basis_mvfderiv_coe_sphere_eq_single 3
    ⟨EuclideanSpace.single 0 1, by simp⟩ rfl
  have h1 := hA' ⟨EuclideanSpace.single 0 1, by simp⟩
    (b (finCongr finrank_euclideanSpace_fin.symm 0))
  rw [htriv, hb 0, trivial_apply] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2
  exact Complex.I_ne_zero h2.symm

/-- On the unit sphere of `ℝ⁴` the `SU(2)`-connection `J dx₁ + K dx₂` is not flat; here `J` is
the diagonal matrix of entries `i`, `-i` and `K` is the rotation matrix. -/
theorem exists_connection_sphere_not_isFlat :
    ∃ A : Connection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v, A x ![v] =
        mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
            (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 2 •
            (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧ ¬ A.IsFlat := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (Subtype.val :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := contMDiff_coe_sphere
  have hK : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
    rw [lieAlgebra_specialUnitaryGroup_two]
    refine ⟨?_, by simp [Matrix.trace_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hcoord : ∀ (j : Fin 4) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (v : TangentSpace (𝓡 3) x),
      mvfderiv (𝓡 3) (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) y) x v =
      mvfderiv (𝓡 3) (Subtype.val :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v j := by
    intro j x v
    exact congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] ℝ => T v)
      (Manifold.mvfderiv_clm_comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        ((hι x).mdifferentiableAt (by simp)))
  obtain ⟨A₁, hA₁, hflat₁⟩ := exists_connection_mvfderiv_smul diag_mem_lieAlgebra
    ((EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contMDiff.comp hι)
  obtain ⟨A₂, hA₂, hflat₂⟩ := exists_connection_mvfderiv_smul hK
    ((EuclideanSpace.proj (2 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contMDiff.comp hι)
  obtain ⟨B, hB⟩ := exists_connection_add_smul A₁ A₂ 1
  have hBval : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) x),
      B x ![v] =
        mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
            (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 2 •
            (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro x v
    rw [hB x]
    change A₁ x ![v] + (1 : ℝ) • A₂ x ![v] = _
    rw [one_smul, hA₁, hA₂]
    exact congrArg₂ (fun a b : ℝ => a • (!![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ) + b • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ))
      (hcoord 1 x v) (hcoord 2 x v)
  refine ⟨B, hBval, fun hflat => ?_⟩
  -- the form of `B` is closed
  have hd₁ : Manifold.extDeriv (𝓡 3) A₁.toFun = 0 :=
    (isFlat_iff_extDeriv_eq_zero_of_commute A₁ fun x u v => by
      rw [hA₁, hA₁, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]).1 hflat₁
  have hd₂ : Manifold.extDeriv (𝓡 3) A₂.toFun = 0 :=
    (isFlat_iff_extDeriv_eq_zero_of_commute A₂ fun x u v => by
      rw [hA₂, hA₂, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]).1 hflat₂
  have hd : Manifold.extDeriv (𝓡 3) B.toFun = 0 := by
    have hfun : B.toFun = A₁.toFun + (1 : ℝ) • A₂.toFun := funext hB
    rw [hfun, Manifold.extDeriv_add A₁.smooth' (A₂.smooth'.const_smul 1), Manifold.extDeriv_smul,
      hd₁, hd₂, smul_zero, add_zero]
  obtain ⟨b, hb⟩ := Manifold.exists_basis_mvfderiv_coe_sphere_eq_single 3
    ⟨EuclideanSpace.single 0 1, by simp⟩ rfl
  have h := (isFlat_iff_forall_apply B).1 hflat ⟨EuclideanSpace.single 0 1, by simp⟩
    (b (finCongr finrank_euclideanSpace_fin.symm 0))
    (b (finCongr finrank_euclideanSpace_fin.symm 1))
  rw [curvature_apply, hBval, hBval, hb 0, hb 1, hd] at h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

end Sphere

/-! ### Connections on the flat torus -/

section Torus

open Manifold

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- On the flat torus `ℝᵈ / ℤᵈ`, every linear map `L` from `ℝᵈ` to the Lie algebra is a
connection, the constant connection of value `L` (in coordinates `L e₀ dx₀ + ⋯`); it is flat
exactly when the values of `L` commute with each other. -/
theorem exists_connection_flatTorus {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] 𝔸)
    (hL : ∀ v, L v ∈ lieAlgebra G) :
    ∃ A : Connection (𝓡 d) (FlatTorus d) G,
      (∀ (q : FlatTorus d) (v : EuclideanSpace ℝ (Fin d)), A q ![v] = L v) ∧
        (A.IsFlat ↔ ∀ u v, L u * L v = L v * L u) := by
  set η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin 1]→L[ℝ] 𝔸 := fun _ =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) 𝔸 (0 : Fin 1) L with hη
  have hsm : IsSmoothForm (𝓡 d) η := (FlatTorus.isSmoothForm_iff η).mpr contDiff_const
  have hd : Manifold.extDeriv (𝓡 d) η = 0 := by
    apply FlatTorus.pullback_injective
    rw [FlatTorus.pullback_extDeriv]
    funext z
    have hc : FlatTorus.pullback η = fun _ =>
        ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) 𝔸 (0 : Fin 1) L :=
      rfl
    have h0 : _root_.extDeriv (fun _ : EuclideanSpace ℝ (Fin d) =>
        ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) 𝔸 (0 : Fin 1) L)
        z = 0 := by
      rw [_root_.extDeriv, fderiv_fun_const]
      ext v
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rw [hc, h0]
    rfl
  obtain ⟨A, hA⟩ : ∃ A : Connection (𝓡 d) (FlatTorus d) G, A.toFun = η :=
    ⟨⟨η, hsm, fun q w => hL _⟩, rfl⟩
  have hAv : ∀ (q : FlatTorus d) (v : EuclideanSpace ℝ (Fin d)), A q ![v] = L v := by
    intro q v
    rw [hA]
    rfl
  have hcurv : ∀ (q : FlatTorus d) (u v : TangentSpace (𝓡 d) q),
      A.curvature q ![u, v] = L u * L v - L v * L u := by
    intro q u v
    rw [curvature_apply]
    have h1 : Manifold.extDeriv (𝓡 d) A q ![u, v] = 0 := by
      rw [hA, hd]
      rfl
    rw [h1, zero_add]
    exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (hAv q u) (hAv q v))
      (congrArg₂ (· * ·) (hAv q v) (hAv q u))
  refine ⟨A, hAv, ?_⟩
  rw [isFlat_iff_forall_apply]
  constructor
  · intro h u v
    exact sub_eq_zero.1 ((hcurv (FlatTorus.proj 0) u v).symm.trans (h (FlatTorus.proj 0) u v))
  · intro h q u v
    rw [hcurv, h u v, sub_self]

/-- On the flat three-torus `ℝ³ / ℤ³`, a closed three-manifold, the `SU(2)`-connection `J dx₀`
is flat; here `J` is the diagonal matrix of entries `i`, `-i`. -/
theorem exists_connection_flatTorus_isFlat :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        A q ![v] = v 0 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      A.IsFlat := by
  obtain ⟨A, hA, hflat⟩ := exists_connection_flatTorus
    (G := specialUnitaryGroup (Fin 2) ℂ)
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
      (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
    (fun v => smul_mem_lieAlgebra diag_mem_lieAlgebra _)
  refine ⟨A, fun q v => hA q v, hflat.2 fun u v => ?_⟩
  simp only [ContinuousLinearMap.smulRight_apply, smul_mul_smul_comm]
  rw [mul_comm]

/-- On the flat three-torus the `SU(2)`-connection `J dx₀ + K dx₁` is not flat; here `J` is the
diagonal matrix of entries `i`, `-i` and `K` is the rotation matrix. -/
theorem exists_connection_flatTorus_not_isFlat :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        A q ![v] = v 0 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          v 1 • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ A.IsFlat := by
  have hK : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
    rw [lieAlgebra_specialUnitaryGroup_two]
    refine ⟨?_, by simp [Matrix.trace_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨A, hA, hflat⟩ := exists_connection_flatTorus
    (G := specialUnitaryGroup (Fin 2) ℂ)
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ))
    (fun v => add_mem_lieAlgebra_specialUnitaryGroup (smul_mem_lieAlgebra diag_mem_lieAlgebra _)
      (smul_mem_lieAlgebra hK _))
  refine ⟨A, fun q v => hA q v, fun h => ?_⟩
  have h1 := hflat.1 h (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have h01 := congrFun (congrFun h1 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact Complex.I_ne_zero (by linear_combination (1 / 2 : ℂ) * h01)

end Torus

end

end Gauge.ConnectionSanity
