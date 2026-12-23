import Canon.Gauge.SUConnection
import Canon.Gauge.Connection.Sanity
import Canon.Lemmas.Gauge.PlaneConnection
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Gauge.VectorSpace

/-!
# Tests for connections on the trivial `SU(n)`-bundle

The `SU(n)`-connections are the forms of the connections of `Gauge.Connection` for the special
unitary group: exactly the smooth one-forms with skew-Hermitian values of trace zero.  Their
values exponentiate into `SU(n)`, and they form a real vector space containing the product
connection.  On the three-torus, a closed oriented three-manifold, `J dx₀` and
`(cos (2π x₁) J + sin (2π x₁) K) dx₂` are `SU(2)`-connections.  A form with a value that is not
skew-Hermitian, or with a skew-Hermitian value of non-zero trace, is not an `SU(2)`-connection,
and the only `SU(1)`-connection is zero.
-/

namespace Gauge.SUConnectionSanity

open Matrix Manifold
open scoped Manifold ContDiff Matrix.Norms.L2Operator

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Link. The form of every connection, in the sense of `Gauge.Connection`, for the special
unitary group of Mathlib is an `SU(n)`-connection. -/
theorem isSUConnection_toFun {n : ℕ} (A : Connection I M (specialUnitaryGroup (Fin n) ℂ)) :
    IsSUConnection I M n A.toFun :=
  ⟨A, rfl⟩

/-- Property. The `SU(n)`-connections are exactly the smooth one-forms whose values are
skew-Hermitian matrices of trace zero. -/
theorem isSUConnection_iff {n : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    IsSUConnection I M n η ↔
      Manifold.IsSmoothForm I η ∧
        ∀ (x : M) (v : TangentSpace I x), (η x ![v])ᴴ = -η x ![v] ∧ (η x ![v]).trace = 0 := by
  rw [← ConnectionSanity.exists_connection_specialUnitaryGroup_iff η]
  exact ⟨fun ⟨A, hA⟩ => ⟨A, fun x => congrFun hA x⟩, fun ⟨A, hA⟩ => ⟨A, funext hA⟩⟩

/-- Property. The values of an `SU(n)`-connection are skew-Hermitian. -/
theorem conjTranspose_apply {n : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (h : IsSUConnection I M n η) (x : M) (v : TangentSpace I x) : (η x ![v])ᴴ = -η x ![v] :=
  (((isSUConnection_iff η).1 h).2 x v).1

/-- Property. The values of an `SU(n)`-connection have trace zero. -/
theorem trace_apply {n : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (h : IsSUConnection I M n η) (x : M) (v : TangentSpace I x) : (η x ![v]).trace = 0 :=
  (((isSUConnection_iff η).1 h).2 x v).2

/-- Property. The exponential of a value of an `SU(n)`-connection is a unitary matrix of
determinant one. -/
theorem exp_apply_mem {n : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (h : IsSUConnection I M n η) (x : M) (v : TangentSpace I x) :
    NormedSpace.exp (η x ![v]) ∈ unitaryGroup (Fin n) ℂ ∧ (NormedSpace.exp (η x ![v])).det = 1 := by
  obtain ⟨A, rfl⟩ := h
  have h1 := A.mem_lieAlgebra' x ![v] 1
  rw [one_smul] at h1
  exact mem_specialUnitaryGroup_iff.1 h1

/-- Example. The product connection, whose form is zero, is an `SU(n)`-connection. -/
theorem isSUConnection_zero (n : ℕ) : IsSUConnection I M n 0 :=
  ⟨Connection.trivial I M _, rfl⟩

/-- Property. Sums and real multiples of `SU(n)`-connections are `SU(n)`-connections. -/
theorem isSUConnection_add_smul {n : ℕ}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (h : IsSUConnection I M n η) (h' : IsSUConnection I M n η') (c : ℝ) :
    IsSUConnection I M n (η + c • η') := by
  obtain ⟨A, rfl⟩ := h
  obtain ⟨A', rfl⟩ := h'
  obtain ⟨B, hB⟩ := ConnectionSanity.exists_connection_add_smul A A' c
  exact ⟨B, funext hB⟩

/-- Value. The group `SU(1)` is trivial and its only connection is the product connection. -/
theorem eq_zero_of_isSUConnection_one
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 1) (Fin 1) ℂ}
    (h : IsSUConnection I M 1 η) (x : M) (v : TangentSpace I x) : η x ![v] = 0 := by
  have h1 := trace_apply h x v
  rw [Matrix.trace_fin_one] at h1
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h1]
  rfl

end General

/-! ### The line -/

/-- Example. On the line, `X dt` is an `SU(n)`-connection for every skew-Hermitian matrix `X` of
trace zero. -/
theorem exists_isSUConnection_line {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X)
    (htr : X.trace = 0) :
    ∃ η, IsSUConnection 𝓘(ℝ, ℝ) ℝ n η ∧ ∀ t v : ℝ, η t ![v] = v • X :=
  ⟨_, ⟨Connection.line X ((mem_lieAlgebra_specialUnitaryGroup_iff X).2 ⟨hX, htr⟩), rfl⟩,
    fun _ _ => rfl⟩

/-- Property. On the line the values of an `SU(2)`-connection have trace zero. -/
theorem trace_apply_line
    (η : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (h : IsSUConnection 𝓘(ℝ, ℝ) ℝ 2 η) (t v : ℝ) : (η t ![v]).trace = 0 :=
  trace_apply h t v

/-- Property. On the line the values of an `SU(2)`-connection are skew-Hermitian. -/
theorem conjTranspose_apply_line
    (η : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (h : IsSUConnection 𝓘(ℝ, ℝ) ℝ 2 η) (t v : ℝ) : (η t ![v])ᴴ = -η t ![v] :=
  conjTranspose_apply h t v

/-- Non-example. A one-form on the line with the value `1`, which is not skew-Hermitian, is not
an `SU(2)`-connection. -/
theorem not_isSUConnection_of_apply_eq_one
    (η : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hη : η 0 ![1] = 1) : ¬ IsSUConnection 𝓘(ℝ, ℝ) ℝ 2 η := by
  intro hc
  have h : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = -1 := by
    rw [← hη]
    exact conjTranspose_apply hc 0 1
  rw [conjTranspose_one] at h
  have h00 := congrFun (congrFun h 0) 0
  norm_num at h00

/-- Non-example. A one-form on the line with the value `i` times the identity matrix, which is
skew-Hermitian but has trace `2 i`, is not an `SU(2)`-connection. -/
theorem not_isSUConnection_of_apply_eq_I_smul_one
    (η : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hη : η 0 ![1] = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ¬ IsSUConnection 𝓘(ℝ, ℝ) ℝ 2 η := by
  intro hc
  have h : (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
    rw [← hη]
    exact trace_apply hc 0 1
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h
  norm_num at h

/-! ### A closed oriented three-manifold -/

/-- Example. On the flat torus of dimension three there is an `SU(2)`-connection with form
`J dx₀`, where `J` is the matrix of `su(2)` with coordinates `(1, 0, 0)`. -/
theorem exists_isSUConnection_torus_const :
    ∃ η, IsSUConnection (𝓡 3) (FlatTorus 3) 2 η ∧
      ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), η q ![v] = v 0 • SU2Rep.su2Mat 1 0 0 := by
  obtain ⟨A, hA⟩ := exists_connection_torus_const (su2Mat_mem_lieAlgebra 1 0 0) 2
  exact ⟨_, ⟨A, rfl⟩, hA⟩

/-- Example. On the flat torus of dimension three there is an `SU(2)`-connection with form
`(cos (2π x₁) J + sin (2π x₁) K) dx₂`, where `J` and `K` are the matrices of `su(2)` with
coordinates `(1, 0, 0)` and `(0, 1, 0)`. -/
theorem exists_isSUConnection_torus_twist :
    ∃ η, IsSUConnection (𝓡 3) (FlatTorus 3) 2 η ∧
      ∀ z v : EuclideanSpace ℝ (Fin 3), η (FlatTorus.proj z) ![v] =
        v 2 • (Real.cos (2 * Real.pi * z 1) • SU2Rep.su2Mat 1 0 0 +
          Real.sin (2 * Real.pi * z 1) • SU2Rep.su2Mat 0 1 0) := by
  obtain ⟨A, hA⟩ := exists_connection_torus_twist
  exact ⟨_, ⟨A, rfl⟩, hA⟩

end Gauge.SUConnectionSanity
