/-
Tests for the Cheeger–Chern–Simons value of a connection.
-/
import Canon.Gauge.CheegerChernSimons
import Canon.Gauge.ChernSimons.Sanity
import Canon.Ptolemy.BoundaryUnipotent.Sanity
import Canon.Gauge.ChernSimonsClass
import Canon.Lemmas.FurtherTheory.BoundaryValues.Ball
import Canon.Lemmas.FurtherTheory.BoundaryValues.Unitriangular
import Canon.Lemmas.Gauge.ChernSimons.SpecialLinear
import Canon.Lemmas.Gauge.CheegerChernSimons.Basic
import Canon.Lemmas.Gauge.CheegerChernSimons.BoundaryHolonomy
import Canon.Lemmas.Gauge.CheegerChernSimons.BoundaryUnipotence
import Canon.Lemmas.Gauge.CheegerChernSimons.InvariantUnique
import Canon.Lemmas.Gauge.CheegerChernSimons.PuncturedHalfSpace
import Canon.Lemmas.Gauge.CheegerChernSimons.SigmaForm
import Canon.Lemmas.Gauge.Inclusion
import Canon.Lemmas.Gauge.CheegerChernSimons.DevelopingMap

/-!
# Tests for `Gauge.cheegerChernSimons`

* The value is the class of half the integral of the Chern–Simons form, vanishes on the trivial
  connection, changes sign with the orientation, and is `4 i` on a constant connection on the
  torus, which is not zero.
* Constant connections on the half-space: only the tangential directions are constrained, and
  they must be strictly upper triangular.
* The reduction to an `N`-bundle is given back: being unipotent on the boundary is the same as
  having the holonomies along all smooth paths in the boundary in `N`.
* The source's property of representations is given back: on a compact connected manifold a
  representation is boundary-unipotent exactly when it is, up to conjugation, the holonomy of a
  flat connection with strictly upper triangular boundary values. All these connections have the
  same value. The holonomy of a connection unipotent on the boundary sends loops in the boundary at
  the base point into a conjugate of the unipotent group, so a representation that sends such a
  loop to `diag (2, 1/2)` is no such holonomy.
* For a flat connection the integrand is the invariant form `σ(P)`, `P = trace / 2`; on a closed
  manifold the value does not depend on the section; real projective three-space has the value
  `2π²`, which is not zero.
* The condition on the boundary values is needed: on the ball the flat connections with trivial
  holonomy take the class of every real number as value.
* For `SL(2, ℂ)` the value is `4π²` times the class `Gauge.chernSimonsClass`.
-/


noncomputable section

namespace Gauge.CheegerChernSimonsSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Set Matrix

section Value

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The value is the class of half the integral of the Chern–Simons form. -/
theorem cheegerChernSimons_eq_integral (o : Manifold.Orientation I M) (A : Connection I M G) :
    cheegerChernSimons o A = QuotientAddGroup.mk
      (1 / 2 * Manifold.integral I o (chernSimons.form A)) := by
  unfold cheegerChernSimons chernSimons
  congr 1
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

/-- The trivial connection has value zero. -/
theorem cheegerChernSimons_trivial (o : Manifold.Orientation I M) :
    cheegerChernSimons o (Connection.trivial I M G) = 0 := by
  rw [cheegerChernSimons, chernSimons_trivial, mul_zero]
  rfl

/-- The value changes sign with the orientation. -/
theorem cheegerChernSimons_neg_orientation (o : Manifold.Orientation I M) (A : Connection I M G) :
    cheegerChernSimons (-o) A = -cheegerChernSimons o A := by
  rw [cheegerChernSimons, chernSimons_neg_orientation, mul_neg]
  rfl

/-- For `SL(2, ℂ)` the value is `4π²` times the Chern–Simons class. -/
theorem cheegerChernSimons_eq_chernSimonsClass (o : Manifold.Orientation I M)
    (A : Connection I M (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (c : ℂ) (hc : (c : AddCircle (1 : ℂ)) = chernSimonsClass o A) :
    cheegerChernSimons o A = QuotientAddGroup.mk (4 * (π : ℂ) ^ 2 * c) := by
  have hc' : (c : AddCircle (1 : ℂ)) = (chernSimons o A : AddCircle (1 : ℂ)) := hc
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq.1 hc'
  refine QuotientAddGroup.eq.2 ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢
  linear_combination (-(4 : ℂ) * (π : ℂ) ^ 2) * hk

end Value

/-- On the torus the connection `i (I dx₀ + J dx₁ + K dx₂)` has value `4 i`, which is not zero. -/
theorem cheegerChernSimons_flatTorus :
    cheegerChernSimons (Manifold.FlatTorus.orientation 3) (Connection.flatTorusSL2 Complex.I) =
        QuotientAddGroup.mk (4 * Complex.I) ∧
      cheegerChernSimons (Manifold.FlatTorus.orientation 3) (Connection.flatTorusSL2 Complex.I) ≠
        0 := by
  have h : cheegerChernSimons (Manifold.FlatTorus.orientation 3)
      (Connection.flatTorusSL2 Complex.I) = QuotientAddGroup.mk (4 * Complex.I) := by
    rw [cheegerChernSimons_eq_integral]
    congr 1
    have e := integral_csFormOf_flatTorusSL2 (ContinuousLinearMap.id ℝ ℂ) (2 / 3) Complex.I
    rw [ContinuousLinearMap.id_comp] at e
    erw [e]
    rw [ContinuousLinearMap.id_apply, Complex.real_smul]
    push_cast
    linear_combination (-4 : ℂ) * Complex.I * Complex.I_mul_I
  refine ⟨h, fun h0 => ?_⟩
  rw [h, QuotientAddGroup.eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have := congrArg Complex.im hk
  simp [zsmul_eq_mul, ← Complex.ofReal_pow] at this

/-- A constant connection on the half-space is unipotent on the boundary exactly when it is
strictly upper triangular on the vectors with coordinate `0` zero. -/
theorem halfSpaceTraceless_isUnipotentOnBoundary_iff {n : ℕ}
    (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hΛ : ∀ v, (Λ v).trace = 0) :
    (Connection.halfSpaceTraceless Λ hΛ).IsUnipotentOnBoundary ↔
      ∀ v, v 0 = 0 → ∀ i j, j ≤ i → Λ v i j = 0 :=
  ⟨fun h => h ⟨0, le_refl (0 : ℝ)⟩ ((mem_boundary_halfSpace_iff _).2 rfl), fun h _ _ => h⟩

/-- Coefficients of `dx₀` are unconstrained; those of `dx₁` may be strictly upper triangular and
not diagonal or strictly lower triangular. -/
theorem isUnipotentOnBoundary_halfSpace :
    (Connection.halfSpaceTraceless ((EuclideanSpace.proj (0 : Fin 3)).smulRight
        (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ))
        fun v => by simp [Matrix.trace_fin_two]).IsUnipotentOnBoundary ∧
      (Connection.halfSpaceTraceless ((EuclideanSpace.proj (1 : Fin 3)).smulRight
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ))
        fun v => by simp [Matrix.trace_fin_two]).IsUnipotentOnBoundary ∧
      ¬ (Connection.halfSpaceTraceless ((EuclideanSpace.proj (1 : Fin 3)).smulRight
        (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ))
        fun v => by simp [Matrix.trace_fin_two]).IsUnipotentOnBoundary ∧
      ¬ (Connection.halfSpaceTraceless ((EuclideanSpace.proj (2 : Fin 3)).smulRight
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ))
        fun v => by simp [Matrix.trace_fin_two]).IsUnipotentOnBoundary := by
  simp only [halfSpaceTraceless_isUnipotentOnBoundary_iff, ContinuousLinearMap.smulRight_apply]
  refine ⟨fun v hv i j _ => by simp [hv], fun v _ i j hij => ?_, fun h => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · simpa using h (EuclideanSpace.single 1 1) (by simp) 0 0 le_rfl
  · simpa using h (EuclideanSpace.single 2 1) (by simp) 1 0 (Fin.zero_le 1)

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {n : ℕ}

/-- Without boundary every connection is unipotent on the boundary. -/
theorem isUnipotentOnBoundary_of_boundary_eq_empty (hb : (𝓡∂ 3).boundary M = ∅)
    (A : Connection (𝓡∂ 3) M (specialLinearMker n)) : A.IsUnipotentOnBoundary :=
  fun x hx => by simp [hb] at hx

/-- The holonomy of a connection unipotent on the boundary along a smooth loop in the boundary is
upper unitriangular, with no condition on the velocity of the loop. -/
theorem hasHolonomy_unitriangular_of_isUnipotentOnBoundary
    {A : Connection (𝓡∂ 3) M (specialLinearMker n)}
    (hu : A.IsUnipotentOnBoundary) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* specialLinearMker n}
    (hρ : A.HasHolonomy x₀ ρ) (γ : Path x₀ x₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ.extend (Icc 0 1))
    (hb : ∀ t, γ t ∈ (𝓡∂ 3).boundary M) {i j : Fin n} (hji : j ≤ i) :
    ((ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : Matrix (Fin n) (Fin n) ℂ) - 1)
      i j = 0 :=
  hu.hasHolonomy_unitriangular hρ γ hγ hb hji

variable {x₀ : M}

/-- A representation conjugate to the holonomy of a connection unipotent on the boundary sends a
smooth loop in the boundary at the base point into a conjugate of the group of upper unitriangular
matrices. -/
theorem exists_conj_mem_unipotentSubgroup
    {A : Connection (𝓡∂ 3) M (specialLinearMker n)} (hu : A.IsUnipotentOnBoundary)
    {σ : FundamentalGroup M x₀ →* specialLinearMker n} (hh : A.HasHolonomy x₀ σ)
    {ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ} (P : SpecialLinearGroup (Fin n) ℂ)
    (hc : ∀ p, (σ p : Matrix (Fin n) (Fin n) ℂ) = ↑(P * ρ p * P⁻¹)) (γ : Path x₀ x₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ.extend (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, γ.extend t ∈ (𝓡∂ 3).boundary M ∧
      (show EuclideanSpace ℝ (Fin 3) from
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 3) γ.extend (Icc 0 1) t (1 : ℝ)) 0 = 0) :
    P * ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) * P⁻¹ ∈
        Ptolemy.unipotentSubgroup n := by
  rw [Ptolemy.Sanity.mem_unipotentSubgroup_iff]
  have key : ∀ i j : Fin n, j ≤ i →
      (↑(P * ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) * P⁻¹) :
        Matrix (Fin n) (Fin n) ℂ) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    intro i j hij
    rw [← hc]
    refine sub_eq_zero.1 (hu.hasHolonomy_unitriangular hh γ hγ (fun t => ?_) hij)
    rw [← γ.extend_extends' t]
    exact (hb t t.2).1
  exact ⟨fun i j hij => (key i j hij.le).trans (Matrix.one_apply_ne hij.ne'),
    fun i => (key i i le_rfl).trans (Matrix.one_apply_eq i)⟩

end Manifold

/-- No connection unipotent on the boundary has as holonomy a representation that sends a loop
in the boundary to a conjugate of `diag (2, 1/2)`. -/
theorem not_hasHolonomy_stretchRep_of_isUnipotentOnBoundary
    {A : Connection (𝓡∂ 3) PuncturedHalfSpace (specialLinearMker 2)}
    (hu : A.IsUnipotentOnBoundary) {σ : _ →* specialLinearMker 2}
    (hh : A.HasHolonomy _ σ) (P : SpecialLinearGroup (Fin 2) ℂ) :
    ¬ ∀ p, (σ p : Matrix (Fin 2) (Fin 2) ℂ) = ↑(P * PuncturedHalfSpace.stretchRep p * P⁻¹) := by
  intro h
  have hP := exists_conj_mem_unipotentSubgroup hu hh P h _ PuncturedHalfSpace.contMDiffOn_loop
    fun t ht => ⟨PuncturedHalfSpace.loop_extend_mem_boundary ht,
      PuncturedHalfSpace.mfderivWithin_loop_zero ht⟩
  rw [PuncturedHalfSpace.stretchRep_loop,
    Ptolemy.Sanity.mem_unipotentSubgroup_iff] at hP
  have hc : ∀ X Y : SpecialLinearGroup (Fin 2) ℂ,
      Matrix.trace ((X * Y : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.trace ((Y * X : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun X Y => Matrix.trace_mul_comm _ _
  have ht := hc (P * PuncturedHalfSpace.stretch) P⁻¹
  rw [inv_mul_cancel_left, Matrix.trace_fin_two, hP.2 0, hP.2 1, Matrix.trace_fin_two] at ht
  simp [PuncturedHalfSpace.stretch] at ht
  norm_num at ht

section Choices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space X]
  [SigmaCompactSpace X] in
/-- For a flat connection the integrand is `σ(P)` for `P = trace / 2`, the form
`(X, Y, Z) ↦ -(1/2) trace (X [Y, Z])` of the values. -/
theorem integrand_eq_sigma {A : Connection I X G} (hA : A.IsFlat) (x : X)
    (u v w : TangentSpace I x) :
    (1 / 2 : ℂ) * chernSimons.form A x ![u, v, w] =
      -(1 / 2) * (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace :=
  half_chernSimons_form_apply_of_isFlat hA x u v w

/-- On `sl(2)` the form `σ(P)` is minus the determinant of the coordinates in `h, e, f`. -/
theorem sigma_sl2 (a b c p q r i j k : ℂ) :
    -(1 / 2) * (!![a, b; c, -a] * (!![p, q; r, -p] * !![i, j; k, -i] -
        !![i, j; k, -i] * !![p, q; r, -p])).trace =
      -(!![a, b, c; p, q, r; i, j, k] : Matrix (Fin 3) (Fin 3) ℂ).det :=
  neg_half_trace_mul_lie_sl2 a b c p q r i j k

/-- On a closed three-manifold another section gives the same value. -/
theorem cheegerChernSimons_section_independent {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [CompactSpace N] (o : Manifold.Orientation (𝓡 3) N)
    {A A' : Connection (𝓡 3) N
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) ℂ →* ℂ))}
    (hA : A.IsFlat) (hA' : A'.IsFlat) (h : GaugeEquivalent A A') :
    cheegerChernSimons o A' = cheegerChernSimons o A := by
  obtain ⟨g, hg⟩ := h
  exact cheegerChernSimons_eq_of_carries o le_rfl hA hA' hg

end Choices

section Compact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ} {x₀ : M}

/-- On a compact connected manifold a representation is boundary-unipotent exactly when it is,
up to conjugation, the holonomy of a flat connection with strictly upper triangular boundary
values. -/
theorem isUnipotentOn_iff_exists_connection (o : Manifold.Orientation (𝓡∂ 3) M)
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ) :
    FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ ↔
      ∃ (A : Connection (𝓡∂ 3) M (specialLinearMker n))
        (σ : FundamentalGroup M x₀ →* specialLinearMker n) (P : SpecialLinearGroup (Fin n) ℂ),
        A.IsFlat ∧
          FurtherTheory.HasBoundaryValuesIn A (FurtherTheory.strictlyUpperTriangular n) ∧
          A.HasHolonomy x₀ σ ∧ ∀ p, (σ p : Matrix (Fin n) (Fin n) ℂ) = ↑(P * ρ p * P⁻¹) := by
  refine ⟨fun h => ?_, fun ⟨A, σ, P, hf, hu, hh, hc⟩ =>
    Connection.IsUnipotentOnBoundary.isUnipotentOn_of_hasHolonomy hu hf hh P hc⟩
  obtain ⟨v, -, A, σ, P, hf, hu, hh, hc, -⟩ :=
    exists_isFlatConnectionValue_of_isUnipotentOn o x₀ ρ h
  exact ⟨A, σ, P, hf, hu, hh, hc⟩

/-- The flat connections with strictly upper triangular boundary values and a holonomy conjugate to
`ρ` have one value: the choices of connection, section and conjugation are harmless. -/
theorem cheegerChernSimons_eq_of_hasHolonomy (o : Manifold.Orientation (𝓡∂ 3) M)
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ)
    {A A' : Connection (𝓡∂ 3) M (specialLinearMker n)} (hf : A.IsFlat) (hf' : A'.IsFlat)
    (hu : A.IsUnipotentOnBoundary) (hu' : A'.IsUnipotentOnBoundary)
    {σ σ' : FundamentalGroup M x₀ →* specialLinearMker n} (hh : A.HasHolonomy x₀ σ)
    (hh' : A'.HasHolonomy x₀ σ') (P P' : SpecialLinearGroup (Fin n) ℂ)
    (hP : ∀ p, (σ p : Matrix (Fin n) (Fin n) ℂ) = ↑(P * ρ p * P⁻¹))
    (hP' : ∀ p, (σ' p : Matrix (Fin n) (Fin n) ℂ) = ↑(P' * ρ p * P'⁻¹)) :
    cheegerChernSimons o A = cheegerChernSimons o A' := by
  have h := Connection.IsUnipotentOnBoundary.isUnipotentOn_of_hasHolonomy hu hf hh P hP
  exact IsFlatConnectionValue.eq_of_compactSpace ⟨h, A, σ, P, hf, hu, hh, hP, rfl⟩
    ⟨h, A', σ', P', hf', hu', hh', hP', rfl⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The reduction of the bundle over the boundary, read by parallel transport: the part `∂M × N` is
preserved along every smooth path in the boundary exactly when the connection is unipotent on the
boundary, so these holonomies are those of an `N`-bundle. -/
theorem isUnipotentOnBoundary_iff_holonomyAlong (A : Connection (𝓡∂ 3) M (specialLinearMker n)) :
    A.IsUnipotentOnBoundary ↔
      ∀ Γ : ℝ → M, (∀ t ∈ Icc (0 : ℝ) 1, Γ t ∈ (𝓡∂ 3).boundary M) →
        ∀ g, A.HasHolonomyAlong Γ g →
          ∀ i j, j ≤ i → g i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
  FurtherTheory.BoundaryValues.hasBoundaryValuesIn_strictlyUpper_iff A

end Compact

/-- Without a condition on the boundary values the holonomy does not determine the value: on the
ball the flat connections with trivial holonomy take the class of every real number as value. -/
theorem exists_isFlat_cheegerChernSimons_ball :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (o : Manifold.Orientation (𝓡∂ 3) M), ∀ r : ℝ, ∃ A : Connection (𝓡∂ 3) M (specialLinearMker 2),
        A.IsFlat ∧ (∀ x₀, A.HasHolonomy x₀ 1) ∧
          cheegerChernSimons o A = QuotientAddGroup.mk (r : ℂ) := by
  obtain ⟨M, _, _, _, _, _, _, o, h⟩ := FurtherTheory.BoundaryValues.exists_ball_chernSimons
  refine ⟨M, _, _, ‹_›, ‹_›, ‹_›, ‹_›, o, fun r => ?_⟩
  obtain ⟨A, hf, hh, hr⟩ := h (r / (4 * π ^ 2))
  refine ⟨A, hf, hh, ?_⟩
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [cheegerChernSimons, hr]
  congr 1
  push_cast
  field_simp

/-- A flat connection on real projective three-space has the non-zero value `2π²`. -/
theorem exists_isFlat_cheegerChernSimons_projectiveSpace :
    ∃ (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
      (A : Connection (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)
        (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))),
      A.IsFlat ∧ cheegerChernSimons o A = QuotientAddGroup.mk (2 * (π : ℂ) ^ 2) ∧
        cheegerChernSimons o A ≠ 0 := by
  obtain ⟨o, A, -, hA, hv⟩ := exists_isFlat_chernSimons_projectiveSpace_eq_half
  have h : cheegerChernSimons o (A.ofLE specialUnitaryGroup_le_mker_det) =
      QuotientAddGroup.mk (2 * (π : ℂ) ^ 2) := by
    rw [cheegerChernSimons, show chernSimons o (A.ofLE specialUnitaryGroup_le_mker_det) =
      chernSimons o A from rfl, hv]
    congr 1
    ring
  refine ⟨o, A.ofLE specialUnitaryGroup_le_mker_det, (A.isFlat_ofLE_iff _).2 hA, h, fun h0 => ?_⟩
  rw [h, QuotientAddGroup.eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  simp only [zsmul_eq_mul] at hk
  have hpi : (π : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have h2 : ((2 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    refine mul_right_cancel₀ hpi ?_
    linear_combination (1 / 2 : ℂ) * hk
  have h3 : 2 * k = 1 := Int.cast_injective h2
  omega

end Gauge.CheegerChernSimonsSanity

end
