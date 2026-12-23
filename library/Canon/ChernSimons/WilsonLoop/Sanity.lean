/-
Tests for the Wilson loop observable of an `SL(2,ℂ)` connection on the 3-sphere along a knot.
-/
import Canon.ChernSimons.WilsonLoop
import Canon.Lemmas.ChernSimons.WilsonLoop
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Tests for the Wilson loop observable

The tests are in four groups.

* Characters.  A function on `SL(2,ℂ)` that is invariant under conjugation on a part stable
  under conjugation is a function on the conjugacy classes of the part
  (`ChernSimons.classFunction`), and for it the observable is what the source says: the value of
  the function at the holonomy (`isWilsonLoopValue_classFunction_iff`).  The examples are
  `traceCharacter`, the trace of the matrix, on the whole group, and `regularCharacter`, the
  function `2 / |tr² - 4|` on the matrices with `tr² ≠ 4`: its domain is the set of the regular
  semisimple elements, and its formula is that of the character of a principal series
  representation with trivial parameters (no representation is constructed here).
* General properties.  The value is unique; it is computed from the holonomy over one period
  from any base point when the connection has values of trace zero
  (`isWilsonLoopValue_iff_of_isHolonomy_basePoint`), the holonomy then being a matrix of
  determinant `1`; it is the same for a gauge transform `g A g⁻¹ + (dg) g⁻¹` of the connection
  (`isWilsonLoopValue_gauge_iff`); for the trivial connection it is the value of the character
  at the class of `1`.
* Families indexed by the boundary data `(l, m)`: the order of the two eigenvalues, and the
  principal series formula with parameter `log |m|`, whose observable depends on `m`.
* Explicit connections along the great circle `t ↦ (cos t, sin t, 0, 0)`, the image of the plane
  circle in the 3-sphere.  For the one-form `(x₀ dx₁ - x₁ dx₀) diag (z, -z)` the holonomy is
  `diag (exp (2πz), exp (-2πz))`.  For the one-form `(x₀ dx₁ - x₁ dx₀) F` with the upper
  triangular `F = (i/2, q (x₀ + i x₁); 0, -i/2)`, whose values at different points of the circle
  do not commute, the holonomy from the base point of the parameter `a` is
  `(-1, -2πq exp (i a); 0, -1)`: the matrix depends on the base point, the value of the
  observable does not; it is `-2` for the trace, and the observable of `regularCharacter` is not
  defined at this connection.  The negative of this one-form has the holonomy `-1`, which for
  `q ≠ 0` is not conjugate to the holonomy of the one-form: the observable depends on the sign
  of the connection (`isWilsonLoopValue_parabolic_and_not_neg`).
-/

namespace ChernSimons.WilsonLoopSanity

open scoped Manifold Real ContDiff

open Set Complex

/-! ### Characters -/

/-- Example. The trace of the matrix, the character of the representation of `SL(2,ℂ)` on `ℂ²`,
as a function on all conjugacy classes. -/
noncomputable def traceCharacter :
    (ConjClasses.mk '' (univ : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)) :
      Set (ConjClasses (Matrix.SpecialLinearGroup (Fin 2) ℂ))) → ℂ :=
  classFunction univ fun g => (g : Matrix (Fin 2) (Fin 2) ℂ).trace

/-- The value of `traceCharacter` at the class of a matrix is the trace of the matrix. -/
theorem traceCharacter_mk (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hg : ConjClasses.mk g ∈ ConjClasses.mk '' (univ : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ))) :
    traceCharacter ⟨ConjClasses.mk g, hg⟩ = (g : Matrix (Fin 2) (Fin 2) ℂ).trace :=
  classFunction_mk (fun _ _ _ => mem_univ _) (fun g _ h => trace_conj g h) hg

/-- The regular semisimple elements of `SL(2,ℂ)`: the matrices `g` with `tr(g)² ≠ 4`. -/
def regularSet : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  {g | (g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 ≠ 4}

/-- Example of the kind of the source. The function `2 / |tr² - 4|` on the classes of the
regular semisimple elements: for `g` conjugate to `diag (a, a⁻¹)` it is `2 / |a - a⁻¹|²`, the
formula of the character of the principal series representation with trivial parameters. -/
noncomputable def regularCharacter :
    (ConjClasses.mk '' regularSet : Set (ConjClasses (Matrix.SpecialLinearGroup (Fin 2) ℂ))) → ℂ :=
  classFunction regularSet fun g => ((2 / ‖(g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 - 4‖ : ℝ) : ℂ)

/-- The set of the regular semisimple elements is stable under conjugation. -/
theorem conj_mem_regularSet (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (hg : g ∈ regularSet)
    (h : Matrix.SpecialLinearGroup (Fin 2) ℂ) : h * g * h⁻¹ ∈ regularSet := by
  show _ ≠ _
  rw [trace_conj]
  exact hg

/-- The class of a matrix is in the domain of `regularCharacter` exactly when the matrix is
regular semisimple. -/
theorem mk_mem_image_regularSet_iff {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} :
    ConjClasses.mk g ∈ ConjClasses.mk '' regularSet ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 ≠ 4 :=
  mk_mem_image_iff conj_mem_regularSet

/-- The value of `regularCharacter` at the class of a regular semisimple matrix. -/
theorem regularCharacter_mk (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hg : ConjClasses.mk g ∈ ConjClasses.mk '' regularSet) :
    regularCharacter ⟨ConjClasses.mk g, hg⟩ =
      ((2 / ‖(g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 - 4‖ : ℝ) : ℂ) :=
  classFunction_mk conj_mem_regularSet (fun g _ h => by rw [trace_conj]) hg

/-! ### General properties of the observable -/

section General

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : ℂˣ → ℂˣ → Set (ConjClasses (Matrix.SpecialLinearGroup (Fin 2) ℂ))}
  {χ : ∀ l m, D l m → ℂ} {l m : ℂˣ}
  {A : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
    TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} {w w' : ℂ}

/-- The value of the observable from the holonomy: if the holonomy of `A` along `K` on
`[0, 2π]` is `U`, with the matrix `g` of `SL(2,ℂ)` for its value at `2π`, then the observable is
defined at `A` if and only if the class of `g` is in the domain of the character, and its value
is that of the character at this class. -/
theorem isWilsonLoopValue_iff_of_isHolonomy
    (hU : Manifold.IsHolonomy (𝓡 3) A 0 (2 * π) (K 0) U) (hg : U (2 * π) = g) :
    IsWilsonLoopValue K D χ l m A w ↔
      ∃ h : ConjClasses.mk g ∈ D l m, w = χ l m ⟨ConjClasses.mk g, h⟩ := by
  constructor
  · rintro ⟨g', hg', U', hU', hU'g, hw⟩
    have h1 : U' (2 * π) = U (2 * π) :=
      hU.2.2.2.2 U' hU'.2.2.1 hU'.2.2.2.1 (right_mem_Icc.2 Real.two_pi_pos.le)
    have h2 : g' = g := Subtype.ext (hU'g.symm.trans (h1.trans hg))
    subst h2
    exact ⟨hg', hw⟩
  · rintro ⟨h, hw⟩
    exact ⟨g, h, U, hU, hg, hw⟩

/-- The observable has at most one value at a connection. -/
theorem isWilsonLoopValue_unique (h : IsWilsonLoopValue K D χ l m A w)
    (h' : IsWilsonLoopValue K D χ l m A w') : w = w' := by
  obtain ⟨g, hg, U, hU, hUg, hw⟩ := h
  obtain ⟨_, hw'⟩ := (isWilsonLoopValue_iff_of_isHolonomy hU hUg).1 h'
  rw [hw, hw']

/-- The observable is not defined at a connection that has no holonomy around the knot. -/
theorem not_isWilsonLoopValue_of_forall_not_isHolonomy
    (h : ∀ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ, ¬ Manifold.IsHolonomy (𝓡 3) A 0 (2 * π) (K 0) U) :
    ¬ IsWilsonLoopValue K D χ l m A w := by
  rintro ⟨g, hg, U, hU, -⟩
  exact h U hU

/-- The form of the source: for a function `f` on `SL(2,ℂ)` invariant under conjugation on a
part `D₀` stable under conjugation, taken as a function on conjugacy classes, the observable is
defined at `A` if and only if the holonomy of `A` around the knot is a matrix `g` of `D₀`, and
its value is `f g`. -/
theorem isWilsonLoopValue_classFunction_iff {D₀ : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    {f : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ} (hD : ∀ g ∈ D₀, ∀ h, h * g * h⁻¹ ∈ D₀)
    (hf : ∀ g ∈ D₀, ∀ h, f (h * g * h⁻¹) = f g) :
    IsWilsonLoopValue K (fun _ _ => ConjClasses.mk '' D₀) (fun _ _ => classFunction D₀ f) l m A w ↔
      ∃ g ∈ D₀, ∃ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
        Manifold.IsHolonomy (𝓡 3) A 0 (2 * π) (K 0) U ∧ U (2 * π) = g ∧ w = f g := by
  constructor
  · rintro ⟨g, hg, U, hU, hUg, hw⟩
    exact ⟨g, (mk_mem_image_iff hD).1 hg, U, hU, hUg, hw.trans (classFunction_mk hD hf hg)⟩
  · rintro ⟨g, hg, U, hU, hUg, hw⟩
    exact ⟨g, mem_image_of_mem _ hg, U, hU, hUg, hw.trans (classFunction_mk hD hf _).symm⟩

/-- The holonomy around the knot of a connection with values in `sl(2,ℂ)`, the matrices of
trace zero, is a matrix of determinant `1`: for the connections of the source the holonomy lies
in `SL(2,ℂ)`. -/
theorem det_eq_one_of_isHolonomy (hA : ∀ x v, (A x v).trace = 0)
    (hU : Manifold.IsHolonomy (𝓡 3) A 0 (2 * π) (K 0) U) : (U (2 * π)).det = 1 :=
  ChernSimons.det_eq_one_of_isHolonomy (K.contMDiff 0) (fun _ _ => hA _ _) hU
    (right_mem_Icc.2 Real.two_pi_pos.le)

/-- The trivial connection: its holonomy is `1`, and the observable has the value of the
character at the class of `1`, when this class is in the domain of the character. -/
theorem isWilsonLoopValue_zero_iff :
    IsWilsonLoopValue K D χ l m
        (fun x => (0 : TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) w ↔
      ∃ h : ConjClasses.mk (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) ∈ D l m,
        w = χ l m ⟨ConjClasses.mk 1, h⟩ :=
  isWilsonLoopValue_iff_of_isHolonomy (isHolonomy_zero_matrix (K.contMDiff 0) Real.two_pi_pos) rfl

/-- **Independence of the base point.**  For a connection with values of trace zero, the
observable is computed from the holonomy once around the knot from any base point `K 0 t₀`: if
the holonomy of `A` along `K` on `[t₀, t₀ + 2π]` has the value `g` at `t₀ + 2π`, then the
observable is defined at `A` if and only if the class of `g` is in the domain of the character,
and its value is that of the character at this class. -/
theorem isWilsonLoopValue_iff_of_isHolonomy_basePoint (hA : ∀ x v, (A x v).trace = 0) {t₀ : ℝ}
    (hU : Manifold.IsHolonomy (𝓡 3) A t₀ (t₀ + 2 * π) (K 0) U) (hg : U (t₀ + 2 * π) = g) :
    IsWilsonLoopValue K D χ l m A w ↔
      ∃ h : ConjClasses.mk g ∈ D l m, w = χ l m ⟨ConjClasses.mk g, h⟩ := by
  obtain ⟨V, p, hV, hVg⟩ :=
    exists_isHolonomy_zero_conj (K.contMDiff 0) Real.two_pi_pos (K.periodic 0) hA hU hg
  have e : ConjClasses.mk (p * g * p⁻¹) = ConjClasses.mk g :=
    ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨p⁻¹, by group⟩)
  rw [isWilsonLoopValue_iff_of_isHolonomy hV hVg, e]

/-- **Gauge invariance.**  Let `γ` be a map from the 3-sphere to the complex `2 × 2` matrices of
determinant `1`, with differentiable entries, and let `A'` be the gauge transform
`γ A γ⁻¹ + (dγ) γ⁻¹` of the connection `A`.  The observable is defined at `A'` if and only if it
is defined at `A`, with the same value. -/
theorem isWilsonLoopValue_gauge_iff
    {A' : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 2) (Fin 2) ℂ}
    (hγ : ∀ i j, MDifferentiable (𝓡 3) 𝓘(ℝ, ℂ) fun y => γ y i j) (hdet : ∀ x, (γ x).det = 1)
    (hA' : ∀ x v, A' x v = γ x * A x v * (γ x).adjugate +
      (Matrix.of fun i j => mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => γ y i j) x v) * (γ x).adjugate) :
    IsWilsonLoopValue K D χ l m A' w ↔ IsWilsonLoopValue K D χ l m A w := by
  have hper : K 0 (2 * π) = K 0 0 := by
    have h := K.periodic 0 0
    rwa [zero_add] at h
  obtain ⟨p, hp⟩ : ∃ p : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (p : Matrix (Fin 2) (Fin 2) ℂ) = γ (K 0 0) := ⟨⟨γ (K 0 0), hdet _⟩, rfl⟩
  constructor
  · rintro ⟨v, hv, V, hV, hVv, hw⟩
    have hU := isHolonomy_gauge_symm (K.contMDiff 0) hγ hdet hA' hV
    have h1 : (γ (K 0 (2 * π))).adjugate * V (2 * π) * γ (K 0 0) =
        ((p⁻¹ * v * p⁻¹⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hper, hVv, ← hp]
      exact adjugate_mul_mul_eq_coe p v
    have e : ConjClasses.mk (p⁻¹ * v * p⁻¹⁻¹) = ConjClasses.mk v :=
      ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨p, by group⟩)
    rw [isWilsonLoopValue_iff_of_isHolonomy hU h1, e]
    exact ⟨hv, hw⟩
  · rintro ⟨u, hu, U, hU, hUu, hw⟩
    have hV := isHolonomy_gauge (K.contMDiff 0) hγ hdet hA' hU
    have h1 : γ (K 0 (2 * π)) * U (2 * π) * (γ (K 0 0)).adjugate =
        ((p * u * p⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hper, hUu, ← hp]
      exact mul_mul_adjugate_eq_coe p u
    have e : ConjClasses.mk (p * u * p⁻¹) = ConjClasses.mk u :=
      ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨p⁻¹, by group⟩)
    rw [isWilsonLoopValue_iff_of_isHolonomy hV h1, e]
    exact ⟨hu, hw⟩

end General

/-! ### The trivial connection -/

section Trivial

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {l m : ℂˣ} {w : ℂ}

/-- For the trivial connection and the trace the observable has the value `2`, on every
knot. -/
theorem isWilsonLoopValue_traceCharacter_zero_iff :
    IsWilsonLoopValue K (fun _ _ => ConjClasses.mk '' univ) (fun _ _ => traceCharacter) l m
      (fun x => (0 : TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) w ↔ w = 2 := by
  rw [isWilsonLoopValue_zero_iff]
  have h1 : ∀ h, traceCharacter ⟨ConjClasses.mk 1, h⟩ = 2 := fun h => by
    rw [traceCharacter_mk]
    simp
  exact ⟨fun ⟨h, hw⟩ => hw.trans (h1 h),
    fun hw => ⟨mem_image_of_mem _ (mem_univ _), hw.trans (h1 _).symm⟩⟩

/-- Non-example. The observable of `regularCharacter` is not defined at the trivial connection:
the holonomy `1` is not a regular element. -/
theorem not_isWilsonLoopValue_regularCharacter_zero :
    ¬ IsWilsonLoopValue K (fun _ _ => ConjClasses.mk '' regularSet) (fun _ _ => regularCharacter) l m
      (fun x => (0 : TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) w := by
  rw [isWilsonLoopValue_zero_iff]
  rintro ⟨h, -⟩
  apply mk_mem_image_regularSet_iff.1 h
  simp
  norm_num

end Trivial

/-! ### Connections along the great circle -/

section Examples

variable {D : ℂˣ → ℂˣ → Set (ConjClasses (Matrix.SpecialLinearGroup (Fin 2) ℂ))}
  {χ : ∀ l m, D l m → ℂ} {l m : ℂˣ} {w : ℂ}

/-- Example. For the one-form `(x₀ dx₁ - x₁ dx₀) diag (z, -z)` on the 3-sphere and the great
circle `t ↦ (cos t, sin t, 0, 0)`, the holonomy is `diag (exp (2πz), exp (-2πz))`, and the
observable has the value of the character at the class of this matrix. -/
theorem isWilsonLoopValue_diag_iff (z : ℂ) :
    IsWilsonLoopValue Knot.unknot.toSphere D χ l m (circleForm fun _ => diagCoeff z) w ↔
      ∃ h : ConjClasses.mk (diagSL (2 * π * z)) ∈ D l m,
        w = χ l m ⟨ConjClasses.mk (diagSL (2 * π * z)), h⟩ := by
  have h1 := isHolonomy_circleForm_diag z Real.two_pi_pos
  have h2 : diagHol z 0 (2 * π) = diagSL (2 * π * z) := by
    have h3 := diagHol_add z 0 (2 * π)
    rw [zero_add] at h3
    rw [h3]
    congr 2
    push_cast
    ring
  exact isWilsonLoopValue_iff_of_isHolonomy h1 h2

/-- For the diagonal connection and the trace the observable has the value
`exp (2πz) + exp (-2πz)`. -/
theorem isWilsonLoopValue_traceCharacter_diag_iff (z : ℂ) :
    IsWilsonLoopValue Knot.unknot.toSphere (fun _ _ => ConjClasses.mk '' univ) (fun _ _ => traceCharacter) l m
        (circleForm fun _ => diagCoeff z) w ↔
      w = exp (2 * π * z) + exp (-(2 * π * z)) := by
  rw [isWilsonLoopValue_diag_iff]
  have h1 : ∀ h, traceCharacter ⟨ConjClasses.mk (diagSL (2 * π * z)), h⟩ =
      exp (2 * π * z) + exp (-(2 * π * z)) := fun h => by
    rw [traceCharacter_mk, trace_diagSL]
  exact ⟨fun ⟨h, hw⟩ => hw.trans (h1 h),
    fun hw => ⟨mem_image_of_mem _ (mem_univ _), hw.trans (h1 _).symm⟩⟩

/-- For the diagonal connection with `z = i/4` the holonomy is `diag (i, -i)`, a regular
element of trace `0`, and the observable of `regularCharacter` has the value `1/2`. -/
theorem isWilsonLoopValue_regularCharacter_diag_iff :
    IsWilsonLoopValue Knot.unknot.toSphere (fun _ _ => ConjClasses.mk '' regularSet) (fun _ _ => regularCharacter) l m
      (circleForm fun _ => diagCoeff (I / 4)) w ↔ w = 1 / 2 := by
  rw [isWilsonLoopValue_diag_iff]
  have h1 : (diagSL (2 * π * (I / 4)) : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    rw [trace_diagSL]
    have h2 : (2 : ℂ) * π * (I / 4) = (π / 2 : ℂ) * I := by ring
    have h3 : -((π / 2 : ℂ) * I) = -(π / 2 : ℂ) * I := by ring
    have h4 := Complex.cos_pi_div_two
    rw [Complex.cos] at h4
    rw [h2, h3]
    linear_combination 2 * h4
  have h5 : ConjClasses.mk (diagSL (2 * π * (I / 4))) ∈ ConjClasses.mk '' regularSet := by
    rw [mk_mem_image_regularSet_iff, h1]
    norm_num
  have h6 : ∀ h, regularCharacter ⟨ConjClasses.mk (diagSL (2 * π * (I / 4))), h⟩ = 1 / 2 :=
    fun h => by
      rw [regularCharacter_mk, h1]
      norm_num
  exact ⟨fun ⟨h, hw⟩ => hw.trans (h6 h), fun hw => ⟨h5, hw.trans (h6 _).symm⟩⟩

/-- Example. For the one-form `(x₀ dx₁ - x₁ dx₀) F` with the upper triangular
`F = (i/2, q (x₀ + i x₁); 0, -i/2)` and the great circle, the holonomy is the matrix
`(-1, -2πq; 0, -1)`, and the observable has the value of the character at the class of this
matrix. -/
theorem isWilsonLoopValue_parabolic_iff (q : ℂ) :
    IsWilsonLoopValue Knot.unknot.toSphere D χ l m (circleForm (parabolicCoeff q)) w ↔
      ∃ h : ConjClasses.mk (negUnipotentSL (-(2 * π * q))) ∈ D l m,
        w = χ l m ⟨ConjClasses.mk (negUnipotentSL (-(2 * π * q))), h⟩ := by
  have h1 := isHolonomy_circleForm_parabolic q Real.two_pi_pos
  have h2 : parabolicHol q 0 (2 * π) = negUnipotentSL (-(2 * π * q)) := by
    have h3 := parabolicHol_add_two_pi q 0
    rw [zero_add] at h3
    rw [h3]
    simp
  exact isWilsonLoopValue_iff_of_isHolonomy h1 h2

/-- For this connection and the trace the observable has the value `-2`. -/
theorem isWilsonLoopValue_traceCharacter_parabolic_iff (q : ℂ) :
    IsWilsonLoopValue Knot.unknot.toSphere (fun _ _ => ConjClasses.mk '' univ) (fun _ _ => traceCharacter) l m
      (circleForm (parabolicCoeff q)) w ↔ w = -2 := by
  rw [isWilsonLoopValue_parabolic_iff]
  have h1 : ∀ h, traceCharacter ⟨ConjClasses.mk (negUnipotentSL (-(2 * π * q))), h⟩ = -2 :=
    fun h => by rw [traceCharacter_mk, trace_negUnipotentSL]
  exact ⟨fun ⟨h, hw⟩ => hw.trans (h1 h),
    fun hw => ⟨mem_image_of_mem _ (mem_univ _), hw.trans (h1 _).symm⟩⟩

/-- Non-example. The observable of `regularCharacter` is not defined at this connection: the
holonomy has the trace `-2` and is not a regular element. -/
theorem not_isWilsonLoopValue_regularCharacter_parabolic (q : ℂ) :
    ¬ IsWilsonLoopValue Knot.unknot.toSphere (fun _ _ => ConjClasses.mk '' regularSet) (fun _ _ => regularCharacter) l m
      (circleForm (parabolicCoeff q)) w := by
  rw [isWilsonLoopValue_parabolic_iff]
  rintro ⟨h, -⟩
  apply mk_mem_image_regularSet_iff.1 h
  rw [trace_negUnipotentSL]
  norm_num

/-- For the negative of this connection the holonomy is the central matrix `-1`, for every
`q`: the upper entry of the solution returns to `0` after one period. -/
theorem isWilsonLoopValue_neg_parabolic_iff (q : ℂ) :
    IsWilsonLoopValue Knot.unknot.toSphere D χ l m (fun x => -circleForm (parabolicCoeff q) x) w ↔
      ∃ h : ConjClasses.mk (negUnipotentSL 0) ∈ D l m,
        w = χ l m ⟨ConjClasses.mk (negUnipotentSL 0), h⟩ :=
  isWilsonLoopValue_iff_of_isHolonomy (isHolonomy_neg_circleForm_parabolic q Real.two_pi_pos)
    (negParabolicHol_two_pi q)

/-- The sign of the connection matters.  For `q ≠ 0` and a character `ψ` whose domain is the
class of the matrix `(-1, -2πq; 0, -1)` alone, the observable is defined at this connection `A`,
and it is not defined at `-A`, whose holonomy `-1` is not conjugate to that of `A`. -/
theorem isWilsonLoopValue_parabolic_and_not_neg {q : ℂ} (hq : q ≠ 0)
    (ψ : ({ConjClasses.mk (negUnipotentSL (-(2 * π * q)))} :
      Set (ConjClasses (Matrix.SpecialLinearGroup (Fin 2) ℂ))) → ℂ) :
    IsWilsonLoopValue Knot.unknot.toSphere (fun _ _ => {ConjClasses.mk (negUnipotentSL (-(2 * π * q)))}) (fun _ _ => ψ) l m
        (circleForm (parabolicCoeff q)) (ψ ⟨ConjClasses.mk (negUnipotentSL (-(2 * π * q))), rfl⟩) ∧
      ∀ v : ℂ, ¬ IsWilsonLoopValue Knot.unknot.toSphere
        (fun _ _ => {ConjClasses.mk (negUnipotentSL (-(2 * π * q)))}) (fun _ _ => ψ) l m
        (fun x => -circleForm (parabolicCoeff q) x) v := by
  refine ⟨(isWilsonLoopValue_parabolic_iff q).2 ⟨rfl, rfl⟩, fun v hv => ?_⟩
  obtain ⟨h, -⟩ := (isWilsonLoopValue_neg_parabolic_iff q).1 hv
  exact mk_negUnipotentSL_zero_ne (neg_ne_zero.2 (mul_ne_zero
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hq)) h

/-- From the base point of the parameter `a` the holonomy of this connection around the great
circle is the matrix `(-1, -2πq exp (i a); 0, -1)`. -/
theorem isHolonomy_parabolic_basePoint (q : ℂ) (a : ℝ) :
    Manifold.IsHolonomy (𝓡 3) (circleForm (parabolicCoeff q)) a (a + 2 * π)
        (Knot.unknot.toSphere 0) (parabolicHol q a) ∧
      parabolicHol q a (a + 2 * π) = negUnipotentSL (-(2 * π * q * exp (a * I))) :=
  ⟨isHolonomy_circleForm_parabolic q (by linarith [Real.two_pi_pos]), parabolicHol_add_two_pi q a⟩

/-- The holonomy matrix depends on the base point: for `q ≠ 0` the matrices from the base
points of the parameters `π` and `0` are different; they are conjugate, and the observable does
not see the difference. -/
theorem negUnipotentSL_basePoint_ne {q : ℂ} (hq : q ≠ 0) :
    negUnipotentSL (-(2 * π * q * exp (π * I))) ≠ negUnipotentSL (-(2 * π * q * exp (0 * I))) :=
  negUnipotentSL_exp_pi_ne hq

end Examples

/-! ### Families of characters indexed by the boundary data -/

section Boundary

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {w : ℂ}

/-- The observable reads the character at the longitude eigenvalue first and the meridian
eigenvalue second: for the family whose function at `(l, m)` is the constant `l`, its value at
the trivial connection is `l`. -/
theorem isWilsonLoopValue_longitude_zero_iff (l m : ℂˣ) :
    IsWilsonLoopValue K (fun _ _ => univ) (fun l _ _ => (l : ℂ)) l m
      (fun x => (0 : TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) w ↔ w = (l : ℂ) := by
  rw [isWilsonLoopValue_zero_iff]
  exact ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨mem_univ _, hw⟩⟩

/-- Example of the kind of the source, depending on the boundary data. On a regular semisimple
matrix with eigenvalues `a` and `a⁻¹` it is `(|a| ^ s + |a| ^ (-s)) / |a - a⁻¹|²` for
`s = log |m|`, the formula of the character of a spherical principal series representation with
the parameter `s`; here `|a| + |a|⁻¹ = (|t - 2| + |t + 2|) / 2` for the trace `t`. -/
noncomputable def principalCharacter (_l m : ℂˣ) :
    (ConjClasses.mk '' regularSet : Set (ConjClasses (Matrix.SpecialLinearGroup (Fin 2) ℂ))) → ℂ :=
  classFunction regularSet fun g =>
    ((2 * Real.cosh (Real.log ‖(m : ℂ)‖ * Real.arcosh
        ((‖(g : Matrix (Fin 2) (Fin 2) ℂ).trace - 2‖ + ‖(g : Matrix (Fin 2) (Fin 2) ℂ).trace + 2‖)
          / 4)) / ‖(g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 - 4‖ : ℝ) : ℂ)

/-- The value of `principalCharacter` at the class of a regular semisimple matrix. -/
theorem principalCharacter_mk (l m : ℂˣ) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hg : ConjClasses.mk g ∈ ConjClasses.mk '' regularSet) :
    principalCharacter l m ⟨ConjClasses.mk g, hg⟩ =
      ((2 * Real.cosh (Real.log ‖(m : ℂ)‖ * Real.arcosh
        ((‖(g : Matrix (Fin 2) (Fin 2) ℂ).trace - 2‖ + ‖(g : Matrix (Fin 2) (Fin 2) ℂ).trace + 2‖)
          / 4)) / ‖(g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 - 4‖ : ℝ) : ℂ) :=
  classFunction_mk conj_mem_regularSet (fun g _ h => by rw [trace_conj]) hg

/-- For boundary data with `|m| = 1` the character is `regularCharacter`. -/
theorem principalCharacter_of_norm_eq_one (l : ℂˣ) {m : ℂˣ} (hm : ‖(m : ℂ)‖ = 1) :
    principalCharacter l m = regularCharacter := by
  funext c
  obtain ⟨c, hc⟩ := c
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  rw [principalCharacter_mk, regularCharacter_mk, hm]
  simp

/-- The dependence on the boundary data at a connection with holonomy conjugate to
`diag (e, e⁻¹)`: for `|m| = e` the value is `t / (t² - 4)`, `t = e + e⁻¹`. -/
theorem isWilsonLoopValue_principalCharacter_diag_iff (l : ℂˣ) {m : ℂˣ}
    (hm : ‖(m : ℂ)‖ = Real.exp 1) :
    IsWilsonLoopValue Knot.unknot.toSphere (fun _ _ => ConjClasses.mk '' regularSet)
        principalCharacter l m (circleForm fun _ => diagCoeff (1 / (2 * π))) w ↔
      w = (((Real.exp 1 + Real.exp (-1)) /
        ((Real.exp 1 + Real.exp (-1)) ^ 2 - 4) : ℝ) : ℂ) := by
  rw [isWilsonLoopValue_diag_iff]
  have hz : (2 * π * (1 / (2 * π)) : ℂ) = 1 := by
    field_simp [ofReal_ne_zero.2 Real.pi_ne_zero]
  simp only [hz]
  set t := Real.exp 1 + Real.exp (-1) with ht
  have h1 : (diagSL 1 : Matrix (Fin 2) (Fin 2) ℂ).trace = (t : ℂ) := by
    rw [trace_diagSL, ht]
    push_cast
    rfl
  have h2 : 2 < t := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    linarith [Real.exp_pos (-1)]
  have h3 : 0 < t ^ 2 - 4 := by nlinarith
  have h4 : ConjClasses.mk (diagSL 1) ∈ ConjClasses.mk '' regularSet := by
    rw [mk_mem_image_regularSet_iff, h1]
    norm_cast
    linarith
  have h5 : ∀ h, principalCharacter l m ⟨ConjClasses.mk (diagSL 1), h⟩ =
      ((t / (t ^ 2 - 4) : ℝ) : ℂ) := fun h => by
    have e1 : ‖(t : ℂ) - 2‖ = t - 2 := by
      rw [show (t : ℂ) - 2 = ((t - 2 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have e2 : ‖(t : ℂ) + 2‖ = t + 2 := by
      rw [show (t : ℂ) + 2 = ((t + 2 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have e3 : ‖(t : ℂ) ^ 2 - 4‖ = t ^ 2 - 4 := by
      rw [show (t : ℂ) ^ 2 - 4 = ((t ^ 2 - 4 : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_eq_abs, abs_of_pos h3]
    rw [principalCharacter_mk, h1, e1, e2, e3, hm, Real.log_exp, one_mul,
      show (t - 2 + (t + 2)) / 4 = t / 2 by ring, Real.cosh_arcosh (by linarith)]
    congr 1
    ring
  exact ⟨fun ⟨h, hw⟩ => hw.trans (h5 h), fun hw => ⟨h4, hw.trans (h5 _).symm⟩⟩

end Boundary

end ChernSimons.WilsonLoopSanity
