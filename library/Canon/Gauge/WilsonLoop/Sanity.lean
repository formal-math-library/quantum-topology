/-
Tests of the Wilson loop observable: values on a circle for abelian and matrix gauge fields, the
order of the path-ordered exponential, the dependence on the representation and on the direction
of the contour, invariance under gauge transformations, reparametrisations and changes of the
base point, and paths that are not closed.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Gauge.WilsonLoop
import Canon.Lemmas.Gauge.WilsonLoop

/-!
# Tests of the Wilson loop observable

The gauge fields of the examples live on the three-manifold `ℂ × ℝ`; the contour is the unit
circle `Gauge.circlePath` of the plane `ℂ × {0}`.  The gauge field is `(x dy - y dx) X` for an
element `X` of the Lie algebra (`Gauge.circulationForm`), whose integral around the circle is
`2 π X`, or the gauge field `Gauge.twistForm`, with values in the traceless complex matrices of
size two, whose values along the circle do not commute.
-/

namespace Gauge.WilsonLoopSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Set Manifold MulOpposite

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : (x : M) → TangentSpace I x →ₗ[ℝ] 𝔤} {ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ} {a b : ℝ} {Γ : ℝ → M}

omit [IsManifold I ∞ M] in
/-- The one-form `A_ρ` sends a tangent vector `v` to the matrix `ρ (A v)`, read in the opposite
algebra. -/
theorem representationForm_apply (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ)
    (A : (x : M) → TangentSpace I x →ₗ[ℝ] 𝔤) (x : M) (v : TangentSpace I x) :
    representationForm I ρ A x v = op (ρ (A x v)) :=
  rfl

/-- A Wilson loop is taken along a closed contour. -/
theorem IsWilsonLoop.apply_left_eq_apply_right {w : ℂ} (h : IsWilsonLoop I A ρ a b Γ w) :
    Γ a = Γ b :=
  h.1

/-- The Wilson loop observable is a function of the gauge field, the representation and the
contour: at most one number is its value. -/
theorem IsWilsonLoop.unique {w w' : ℂ} (h : IsWilsonLoop I A ρ a b Γ w)
    (h' : IsWilsonLoop I A ρ a b Γ w') : w = w' := by
  obtain ⟨-, k, hk, rfl⟩ := h
  obtain ⟨-, k', hk', rfl⟩ := h'
  rw [hk.2.2.2.2 k' hk'.2.2.1 hk'.2.2.2.1 (right_mem_Icc.2 hk.1.le)]

/-- The Wilson loop is the trace of the holonomy of `A_ρ` at the end of the contour. -/
theorem isWilsonLoop_iff_of_isHolonomy {h : ℝ → (Matrix ι ι ℂ)ᵐᵒᵖ}
    (hh : IsHolonomy I (representationForm I ρ A) a b Γ h) (hΓ : Γ a = Γ b) (w : ℂ) :
    IsWilsonLoop I A ρ a b Γ w ↔ w = Matrix.trace (unop (h b)) :=
  ⟨fun hw => IsWilsonLoop.unique hw ⟨hΓ, h, hh, rfl⟩, fun hw => ⟨hΓ, h, hh, hw⟩⟩

/-- The Wilson loop is the trace of the path-ordered exponential with later times to the right.
The number `w` is the Wilson loop if and only if the contour is closed, `a < b`, the contour is
smooth on `[a, b]`, and `w` is the trace of `k b` for a map `k` to the matrices with `k a = 1`
and `k' t = k t * ρ (A (Γ' t))` on `[a, b]`, which is the only such map. -/
theorem isWilsonLoop_iff_exists_hasDerivWithinAt (w : ℂ) :
    IsWilsonLoop I A ρ a b Γ w ↔ Γ a = Γ b ∧ ∃ k : ℝ → Matrix ι ι ℂ,
      (a < b ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc a b) ∧ k a = 1 ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt k
          (k t * ρ (A (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)))) (Icc a b) t) ∧
        ∀ g : ℝ → Matrix ι ι ℂ, g a = 1 →
          (∀ t ∈ Icc a b, HasDerivWithinAt g
            (g t * ρ (A (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)))) (Icc a b) t) →
          EqOn g k (Icc a b)) ∧ w = Matrix.trace (k b) := by
  constructor
  · rintro ⟨hΓ, h, hh, rfl⟩
    have h1 : IsHolonomy I (representationForm I ρ A) a b Γ (fun t => op (unop (h t))) := hh
    exact ⟨hΓ, fun t => unop (h t), (isHolonomy_op_iff (𝔸 := Matrix ι ι ℂ)
      (Ω := representationForm I ρ A) (k := fun t => unop (h t))).1 h1, rfl⟩
  · rintro ⟨hΓ, k, hk, rfl⟩
    exact ⟨hΓ, fun t => op (k t), (isHolonomy_op_iff (𝔸 := Matrix ι ι ℂ)
      (Ω := representationForm I ρ A) (k := k)).2 hk, rfl⟩

/-- For the zero gauge field the holonomy is `1`, and the Wilson loop along any smooth closed
contour is the dimension of the representation. -/
theorem isWilsonLoop_zero (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (hab : a < b)
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc a b)) (hΓab : Γ a = Γ b) (w : ℂ) :
    IsWilsonLoop I (fun x => (0 : TangentSpace I x →ₗ[ℝ] 𝔤)) ρ a b Γ w ↔
      w = Fintype.card ι := by
  have h0 : ∀ (x : M) (v : TangentSpace I x),
      representationForm I ρ (fun x => (0 : TangentSpace I x →ₗ[ℝ] 𝔤)) x v = 0 :=
    fun x v => (congrArg op (map_zero ρ)).trans op_zero
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun _ : ℝ => (1 : (Matrix ι ι ℂ)ᵐᵒᵖ))
      (representationForm I ρ (fun x => (0 : TangentSpace I x →ₗ[ℝ] 𝔤)) (Γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)) * 1) (Icc a b) t := fun t _ => by
    rw [h0, zero_mul]
    exact hasDerivWithinAt_const t (Icc a b) (1 : (Matrix ι ι ℂ)ᵐᵒᵖ)
  have hh : IsHolonomy I (representationForm I ρ (fun x => (0 : TangentSpace I x →ₗ[ℝ] 𝔤)))
      a b Γ fun _ => 1 :=
    ⟨hab, hΓ, rfl, hd, fun k hk0 hk => eqOn_Icc_of_hasDerivWithinAt_mul (K := 0)
      (fun t _ => by rw [h0, norm_zero]) hk hd hk0⟩
  rw [isWilsonLoop_iff_of_isHolonomy hh hΓab, unop_one, Matrix.trace_one]

/-- Invariance under gauge transformations.  Let `g` be a differentiable map from `M` to the
complex matrices with inverse `g'`, and let `A` be a gauge field with values in the Lie algebra
of all matrices.  The gauge field `g' A g + g' dg` has the same Wilson loop as `A` along every
contour, in the defining representation. -/
theorem isWilsonLoop_gauge {A A' : (x : M) → TangentSpace I x →ₗ[ℝ] Matrix ι ι ℂ}
    {g g' : M → Matrix ι ι ℂ} (hg : MDifferentiable I 𝓘(ℝ, Matrix ι ι ℂ) g)
    (hg' : MDifferentiable I 𝓘(ℝ, Matrix ι ι ℂ) g') (h1 : ∀ x, g x * g' x = 1)
    (hA : ∀ (x : M) (v : TangentSpace I x), A' x v = g' x * A x v * g x +
      g' x * NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, Matrix ι ι ℂ) g x v))
    (a b : ℝ) (Γ : ℝ → M) (w : ℂ) :
    IsWilsonLoop I A' (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ) a b Γ w ↔
      IsWilsonLoop I A (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ) a b Γ w := by
  have h2 : ∀ x, g' x * g x = 1 := fun x => mul_eq_one_comm.1 (h1 x)
  have hΩ : ∀ t ∈ Icc a b,
      unop (representationForm I (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ) A' (Γ t)
          (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) =
        g' (Γ t) * unop (representationForm I (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ) A
          (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) * g (Γ t) +
        g' (Γ t) * NormedSpace.fromTangentSpace (g (Γ t)) (mfderiv I 𝓘(ℝ, Matrix ι ι ℂ) g (Γ t)
          (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) :=
    fun t _ => hA (Γ t) _
  constructor
  · rintro ⟨hΓ, h, hh, rfl⟩
    refine ⟨hΓ, _, isHolonomy_op_gauge_symm hg hg' h1 h2 hΩ hh, ?_⟩
    rw [unop_op, ← hΓ, Matrix.trace_mul_cycle, h2, one_mul]
  · rintro ⟨hΓ, h, hh, rfl⟩
    refine ⟨hΓ, _, isHolonomy_op_gauge hg hg' h1 h2 hΩ hh, ?_⟩
    rw [unop_op, ← hΓ, Matrix.trace_mul_cycle, h1, one_mul]

/-- Invariance under the gauge transformations of connections on the trivial bundle of a group
`G` of complex matrices.  If the gauge transformation `g` carries the connection `A` to `A'`,
that is `A' = g⁻¹ A g + g⁻¹ dg`, then `A` and `A'` have the same Wilson loop along every contour,
in the defining representation. -/
theorem isWilsonLoop_of_carries {G : Submonoid (Matrix ι ι ℂ)} {g : GaugeTransformation I M G}
    {A A' : Connection I M G} (hg : g.Carries A A') (a b : ℝ) (Γ : ℝ → M) (w : ℂ) :
    IsWilsonLoop I (linearOfOneForm A'.toFun) (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ)
        a b Γ w ↔
      IsWilsonLoop I (linearOfOneForm A.toFun) (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ)
        a b Γ w := by
  have hgd : MDifferentiable I 𝓘(ℝ, Matrix ι ι ℂ) g.toFun :=
    g.smooth'.mdifferentiable (by simp)
  have hgd' : MDifferentiable I 𝓘(ℝ, Matrix ι ι ℂ) fun x => Ring.inverse (g.toFun x) :=
    fun x => ((differentiableAt_inverse (𝕜 := ℝ) (g.isUnit' x)).mdifferentiableAt).comp x
      (hgd x)
  refine isWilsonLoop_gauge hgd hgd' (fun x => Ring.mul_inverse_cancel _ (g.isUnit' x))
    (fun x v => ?_) a b Γ w
  rw [linearOfOneForm_apply, linearOfOneForm_apply]
  exact hg x v

/-- Gauge equivalent connections on the trivial bundle of a group of complex matrices have the
same Wilson loop along every contour, in the defining representation. -/
theorem isWilsonLoop_of_gaugeEquivalent {G : Submonoid (Matrix ι ι ℂ)} {A A' : Connection I M G}
    (h : GaugeEquivalent A A') (a b : ℝ) (Γ : ℝ → M) (w : ℂ) :
    IsWilsonLoop I (linearOfOneForm A'.toFun) (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ)
        a b Γ w ↔
      IsWilsonLoop I (linearOfOneForm A.toFun) (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ)
        a b Γ w := by
  obtain ⟨g, hg⟩ := h
  exact isWilsonLoop_of_carries hg a b Γ w

/-- Invariance under reparametrisations.  Let `φ : [c, d] → [a, b]` be a smooth map with
`φ c = a` and `φ d = b` that has a differentiable inverse.  The Wilson loop along the
reparametrised contour `Γ ∘ φ` is the Wilson loop along `Γ`. -/
theorem IsWilsonLoop.comp_reparam {φ ψ : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hφ : ContDiffOn ℝ ∞ φ (Icc c d)) (hψ : DifferentiableOn ℝ ψ (Icc a b))
    (hφm : MapsTo φ (Icc c d) (Icc a b)) (hψm : MapsTo ψ (Icc a b) (Icc c d))
    (hφψ : ∀ t ∈ Icc a b, φ (ψ t) = t) (hψφ : ∀ s ∈ Icc c d, ψ (φ s) = s) (hφc : φ c = a)
    (hφd : φ d = b) {w : ℂ} (hw : IsWilsonLoop I A ρ a b Γ w) :
    IsWilsonLoop I A ρ c d (Γ ∘ φ) w := by
  obtain ⟨hΓ, h, hh, rfl⟩ := hw
  refine ⟨?_, h ∘ φ, isHolonomy_comp_reparam hcd hφ hψ hφm hψm hφψ hψφ hφc hh, ?_⟩
  · show Γ (φ c) = Γ (φ d)
    rw [hφc, hφd, hΓ]
  · show Matrix.trace (unop (h b)) = Matrix.trace (unop (h (φ d)))
    rw [hφd]

/-- A pure gauge field `g' dg`, the transform of the zero gauge field by a map `g` to the
matrices with inverse `g'`, has the Wilson loop of the zero gauge field along every smooth
closed contour: the dimension of the representation. -/
theorem isWilsonLoop_pureGauge {A' : (x : M) → TangentSpace I x →ₗ[ℝ] Matrix ι ι ℂ}
    {g g' : M → Matrix ι ι ℂ} (hg : MDifferentiable I 𝓘(ℝ, Matrix ι ι ℂ) g)
    (hg' : MDifferentiable I 𝓘(ℝ, Matrix ι ι ℂ) g') (h1 : ∀ x, g x * g' x = 1)
    (hA : ∀ (x : M) (v : TangentSpace I x), A' x v =
      g' x * NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, Matrix ι ι ℂ) g x v))
    (hab : a < b) (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc a b)) (hΓab : Γ a = Γ b) (w : ℂ) :
    IsWilsonLoop I A' (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ) a b Γ w ↔
      w = Fintype.card ι := by
  rw [isWilsonLoop_gauge (A := fun x => (0 : TangentSpace I x →ₗ[ℝ] Matrix ι ι ℂ)) hg hg' h1
    (fun x v => by rw [hA]; simp), isWilsonLoop_zero _ hab hΓ hΓab]

end General

/-! ### The unit circle in `ℂ × ℝ` -/

section Circle

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Along the unit circle the matrix-valued one-form of the gauge field `(x dy - y dx) X` has the
constant coefficient `ρ X`, and its holonomy is `t ↦ exp (t ρ (X))`. -/
theorem isHolonomy_circlePath (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (X : 𝔤) {b : ℝ} (hb : 0 < b) :
    IsHolonomy 𝓘(ℝ, ℂ × ℝ) (representationForm 𝓘(ℝ, ℂ × ℝ) ρ (circulationForm X)) 0 b
      circlePath fun t => op (NormedSpace.exp (t • ρ X)) :=
  isHolonomy_circlePath_of_apply
    (fun t => congrArg (fun Z => op (ρ Z)) (circulationForm_circlePath X t)) hb

/-- The Wilson loop of the gauge field `(x dy - y dx) X` around the unit circle, in a
representation `ρ`, is the trace of `exp (2 π ρ (X))`: the integral of the gauge field around the
circle is `2 π X`. -/
theorem isWilsonLoop_circlePath (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (X : 𝔤) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm X) ρ 0 (2 * Real.pi) circlePath w ↔
      w = Matrix.trace (NormedSpace.exp ((2 * Real.pi) • ρ X)) :=
  isWilsonLoop_iff_of_isHolonomy (isHolonomy_circlePath ρ X (by positivity))
    (circlePath_zero.trans circlePath_two_pi.symm) w

/-- A gauge field with the abelian Lie algebra `ℝ`, in the representation with the weights
`d i`: the Wilson loop of `c (x dy - y dx)` around the unit circle is the sum of the numbers
`exp (2 π c d i)`. -/
theorem isWilsonLoop_diagonalRep (d : ι → ℂ) (c : ℝ) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm c) (diagonalRep d) 0 (2 * Real.pi) circlePath w ↔
      w = ∑ i, Complex.exp (2 * Real.pi * c * d i) := by
  rw [isWilsonLoop_circlePath, diagonalRep_apply, smul_smul, trace_exp_smul_diagonal]
  simp

/-- A `U(1)` gauge field in the representation of charge `q`, in which `x` acts by `q x i`: the
Wilson loop of `c (x dy - y dx)` around the unit circle is `exp (2 π i q c)`. -/
theorem isWilsonLoop_charge (q : ℤ) (c : ℝ) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm c)
        (diagonalRep fun _ : Fin 1 => (q : ℂ) * Complex.I) 0 (2 * Real.pi) circlePath w ↔
      w = Complex.exp (2 * Real.pi * c * q * Complex.I) := by
  rw [isWilsonLoop_diagonalRep]
  simp [mul_assoc]

/-- The charge one Wilson loop of the `U(1)` gauge field `(1 / 4) (x dy - y dx)` around the unit
circle is `i`. -/
theorem isWilsonLoop_charge_one_quarter (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm (1 / 4 : ℝ))
        (diagonalRep fun _ : Fin 1 => ((1 : ℤ) : ℂ) * Complex.I) 0 (2 * Real.pi) circlePath w ↔
      w = Complex.I := by
  rw [isWilsonLoop_charge]
  have h : (2 * Real.pi * (1 / 4 : ℝ) * ((1 : ℤ) : ℂ) * Complex.I : ℂ) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

/-- The charge two Wilson loop of the same gauge field is `-1`: the charge matters. -/
theorem isWilsonLoop_charge_two_quarter (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm (1 / 4 : ℝ))
        (diagonalRep fun _ : Fin 1 => ((2 : ℤ) : ℂ) * Complex.I) 0 (2 * Real.pi) circlePath w ↔
      w = -1 := by
  rw [isWilsonLoop_charge]
  have h : (2 * Real.pi * (1 / 4 : ℝ) * ((2 : ℤ) : ℂ) * Complex.I : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- The maximal torus of `SU(2)` in the defining representation, with the weights `i` and `-i`:
the Wilson loop of `c (x dy - y dx)` around the unit circle is `2 cos (2 π c)`. -/
theorem isWilsonLoop_torus_su2 (c : ℝ) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm c) (diagonalRep ![Complex.I, -Complex.I]) 0
        (2 * Real.pi) circlePath w ↔
      w = ((2 * Real.cos (2 * Real.pi * c) : ℝ) : ℂ) := by
  rw [isWilsonLoop_diagonalRep, Fin.sum_univ_two]
  have h : Complex.exp (2 * Real.pi * c * ![Complex.I, -Complex.I] 0) +
      Complex.exp (2 * Real.pi * c * ![Complex.I, -Complex.I] 1) =
      ((2 * Real.cos (2 * Real.pi * c) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.cos]
    ring_nf
  rw [h]

/-- The Lie algebra of all complex matrices in its defining representation: the Wilson loop of
`(x dy - y dx) X` around the unit circle is the trace of `exp (2 π X)`. -/
theorem isWilsonLoop_id (X : Matrix ι ι ℂ) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm X)
        (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ) 0 (2 * Real.pi) circlePath w ↔
      w = Matrix.trace (NormedSpace.exp ((2 * Real.pi) • X)) :=
  isWilsonLoop_circlePath _ X w

/-- The same gauge field in the dual of the defining representation, `X ↦ -Xᵀ`: the Wilson loop
is the trace of `exp (-2 π X)`. -/
theorem isWilsonLoop_dualRep (X : Matrix ι ι ℂ) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm X) dualRep 0 (2 * Real.pi) circlePath w ↔
      w = Matrix.trace (NormedSpace.exp (-((2 * Real.pi) • X))) := by
  rw [isWilsonLoop_circlePath, dualRep_apply]
  have h : (2 * Real.pi) • -X.transpose = (-((2 * Real.pi) • X)).transpose := by
    rw [Matrix.transpose_neg, Matrix.transpose_smul, smul_neg]
  rw [h, Matrix.exp_transpose, Matrix.trace_transpose]

/-- For the matrix `X = diag (1, 0)` in the defining representation, the Wilson loop of
`(x dy - y dx) X` around the unit circle is `exp (2 π) + 1`. -/
theorem isWilsonLoop_id_diagonal (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm (Matrix.diagonal ![(1 : ℂ), 0]))
        (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ) 0 (2 * Real.pi)
        circlePath w ↔
      w = Real.exp (2 * Real.pi) + 1 := by
  rw [isWilsonLoop_id, trace_exp_smul_diagonal, Fin.sum_univ_two]
  simp

/-- In the dual representation the Wilson loop of the same gauge field is `exp (-2 π) + 1`,
another number: the Wilson loop depends on the representation. -/
theorem isWilsonLoop_dualRep_diagonal (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm (Matrix.diagonal ![(1 : ℂ), 0])) dualRep 0
        (2 * Real.pi) circlePath w ↔
      w = Real.exp (-(2 * Real.pi)) + 1 := by
  rw [isWilsonLoop_dualRep, ← neg_smul, trace_exp_smul_diagonal, Fin.sum_univ_two]
  simp

/-- The two values `exp (2 π) + 1` and `exp (-2 π) + 1` are different. -/
theorem exp_two_pi_add_one_ne :
    (Real.exp (2 * Real.pi) + 1 : ℂ) ≠ Real.exp (-(2 * Real.pi)) + 1 := by
  intro h
  have h1 : Real.exp (2 * Real.pi) = Real.exp (-(2 * Real.pi)) := by
    exact_mod_cast add_right_cancel h
  have h2 := Real.exp_injective h1
  linarith [Real.pi_pos]

/-- The unit circle followed in the other direction: the Wilson loop of `(x dy - y dx) X` is the
trace of `exp (-2 π ρ (X))`, the trace of the inverse of the holonomy. -/
theorem isWilsonLoop_circlePath_neg (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (X : 𝔤) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm X) ρ 0 (2 * Real.pi) (fun t => circlePath (-t))
        w ↔
      w = Matrix.trace (NormedSpace.exp (-((2 * Real.pi) • ρ X))) := by
  have h := isHolonomy_exp_of_const (𝔸 := (Matrix ι ι ℂ)ᵐᵒᵖ)
    (Ω := representationForm 𝓘(ℝ, ℂ × ℝ) ρ (circulationForm X))
    (Γ := fun t => circlePath (-t)) (Γ' := fun t => -circleVelocity (-t))
    (X := op (-ρ X)) (a := 0) (b := 2 * Real.pi) (by positivity)
    (contDiff_circlePath.comp contDiff_neg).contDiffOn
    (fun t _ => by
      have h1 := (hasDerivAt_circlePath (-t)).scomp t (hasDerivAt_neg t)
      rw [neg_one_smul] at h1
      exact h1.hasDerivWithinAt)
    (fun t _ => congrArg op ((congrArg ρ ((circulationForm_neg X _ _).trans
      (congrArg Neg.neg (circulationForm_circlePath X (-t))))).trans (map_neg ρ X)))
  have hΓ : (fun t : ℝ => circlePath (-t)) 0 = (fun t : ℝ => circlePath (-t)) (2 * Real.pi) := by
    show circlePath (-0) = circlePath (-(2 * Real.pi))
    rw [neg_zero, circlePath_zero]
    simp [circlePath, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  rw [isWilsonLoop_iff_of_isHolonomy h hΓ]
  simp only [sub_zero, ← op_smul, NormedSpace.exp_op, unop_op, smul_neg]

/-- Twice around the unit circle, the Wilson loop of `(x dy - y dx) X` is the trace of
`exp (4 π ρ (X))`. -/
theorem isWilsonLoop_circlePath_twice (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (X : 𝔤) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm X) ρ 0 (4 * Real.pi) circlePath w ↔
      w = Matrix.trace (NormedSpace.exp ((4 * Real.pi) • ρ X)) := by
  have hΓ : circlePath 0 = circlePath (4 * Real.pi) := by
    rw [circlePath_zero]
    have h4 : Complex.exp (((4 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨2, by push_cast; ring⟩
    rw [circlePath, h4]
  exact isWilsonLoop_iff_of_isHolonomy (isHolonomy_circlePath ρ X (by positivity)) hΓ w

/-- The unit circle followed at twice the speed, on `[0, π]`: the Wilson loop is the same as
for the parametrisation on `[0, 2 π]`. -/
theorem isWilsonLoop_circlePath_two_mul (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (X : 𝔤) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm X) ρ 0 Real.pi (fun s => circlePath (2 * s)) w ↔
      w = Matrix.trace (NormedSpace.exp ((2 * Real.pi) • ρ X)) := by
  have key : IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm X) ρ 0 Real.pi
      (fun s => circlePath (2 * s)) (Matrix.trace (NormedSpace.exp ((2 * Real.pi) • ρ X))) :=
    IsWilsonLoop.comp_reparam (φ := fun s => 2 * s) (ψ := fun t => t / 2) Real.pi_pos
      (contDiff_const.mul contDiff_id).contDiffOn
      (differentiable_id.div_const 2).differentiableOn
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t _ => by ring) (fun s _ => by ring) (by ring) (by ring)
      ((isWilsonLoop_circlePath ρ X _).2 rfl)
  exact ⟨fun hw => IsWilsonLoop.unique hw key, fun hw => hw ▸ key⟩

/-- A gauge field with values in the traceless complex matrices of size two, the Lie algebra of
`SL(2, ℂ)`, whose values along the contour do not commute: the Wilson loop of
`(x dy - y dx) [[i, 2 z̄ ^ 2], [2 z ^ 2, -i]]` around the unit circle, in the defining
representation, is `2 cosh (4 π)`.  The path-ordered exponential is
`t ↦ exp (t [[0, 2], [2, 0]]) * exp (t [[i, 0], [0, -i]])`; with later times to the left it would
have the trace `2`. -/
theorem isWilsonLoop_twistForm (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) twistForm
        (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ) 0 (2 * Real.pi)
        circlePath w ↔
      w = 2 * Complex.cosh (4 * Real.pi) := by
  have hh := isHolonomy_circlePath_of_hasDerivAt
    (Ω := representationForm 𝓘(ℝ, ℂ × ℝ)
      (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ) twistForm)
    (fun t => congrArg op (twistForm_circlePath t)) continuous_twistCoeff
    (a := 0) (b := 2 * Real.pi) (by positivity) twistHol_zero hasDerivAt_twistHol
  rw [isWilsonLoop_iff_of_isHolonomy hh (circlePath_zero.trans circlePath_two_pi.symm), unop_op,
    trace_twistHol_two_pi]

/-- The Wilson loop `2 cosh (4 π)` of the last gauge field is not the dimension `2` of the
representation, the Wilson loop of a pure gauge field. -/
theorem two_mul_cosh_four_pi_ne : (2 * Complex.cosh (4 * Real.pi) : ℂ) ≠ 2 :=
  two_mul_cosh_four_pi_ne_two

/-- The base point does not matter.  Around the unit circle from any time `s` to `s + 2 π`, the
Wilson loop of `(x dy - y dx) X` is the trace of `exp (2 π ρ (X))`, as from the time `0`. -/
theorem isWilsonLoop_circlePath_shift (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (X : 𝔤) (s : ℝ) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm X) ρ s (s + 2 * Real.pi) circlePath w ↔
      w = Matrix.trace (NormedSpace.exp ((2 * Real.pi) • ρ X)) := by
  have h := isHolonomy_exp_of_const (𝔸 := (Matrix ι ι ℂ)ᵐᵒᵖ)
    (Ω := representationForm 𝓘(ℝ, ℂ × ℝ) ρ (circulationForm X)) (Γ := circlePath)
    (Γ' := circleVelocity) (X := op (ρ X)) (a := s) (b := s + 2 * Real.pi)
    (by linarith [Real.pi_pos]) contDiff_circlePath.contDiffOn
    (fun t _ => (hasDerivAt_circlePath t).hasDerivWithinAt)
    (fun t _ => congrArg (fun Z => op (ρ Z)) (circulationForm_circlePath X t))
  rw [isWilsonLoop_iff_of_isHolonomy h (circlePath_add_two_pi s).symm]
  simp only [add_sub_cancel_left, ← op_smul, NormedSpace.exp_op, unop_op]

/-- The base point does not matter for the gauge field whose values do not commute either: from
any time `s` to `s + 2 π`, its Wilson loop around the unit circle is `2 cosh (4 π)`.  The
path-ordered exponential from the time `s` is `t ↦ (twistHol s)⁻¹ * twistHol t`, a conjugate at
the end of the one from the time `0`. -/
theorem isWilsonLoop_twistForm_shift (s : ℝ) (w : ℂ) :
    IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) twistForm
        (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ) s
        (s + 2 * Real.pi) circlePath w ↔
      w = 2 * Complex.cosh (4 * Real.pi) := by
  have hh := isHolonomy_circlePath_of_hasDerivAt
    (Ω := representationForm 𝓘(ℝ, ℂ × ℝ)
      (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ) twistForm)
    (k := fun t => twistHolInv s * twistHol t)
    (fun t => congrArg op (twistForm_circlePath t)) continuous_twistCoeff
    (a := s) (b := s + 2 * Real.pi) (by linarith [Real.pi_pos]) (twistHolInv_mul_twistHol s)
    (fun t => by
      have h := (hasDerivAt_twistHol t).const_mul (twistHolInv s)
      rwa [← mul_assoc] at h)
  rw [isWilsonLoop_iff_of_isHolonomy hh (circlePath_add_two_pi s).symm, unop_op,
    trace_twistHolInv_mul_twistHol]

/-- A segment is not a closed contour: no number is the Wilson loop of a `U(1)` gauge field
along it. -/
theorem not_isWilsonLoop_linePath (c : ℝ) (w : ℂ) :
    ¬ IsWilsonLoop 𝓘(ℝ, ℂ × ℝ) (circulationForm c)
      (diagonalRep fun _ : Fin 1 => Complex.I) 0 1 linePath w := fun h => by
  have := linePath_injective h.1
  norm_num at this

end Circle

end Gauge.WilsonLoopSanity
