/-
Tests for the odd signature operator of a connection on a closed three-manifold.
-/
import Canon.Gauge.OddSignatureOperator
import Canon.Gauge.SpectralFlow.Sanity

/-!
# Tests for the odd signature operator of a connection

The operator `(a, b) ↦ (⋆d_A a - d_A ⋆b, d_A ⋆a)` of `Gauge.oddSignatureOperator` is the
operator whose eigenvalues the spectral flow of a connection counts (`Gauge.IsSpectralFlow`),
and the tests of that count give its values on closed flat three-manifolds.

On the flat three-torus `ℝ³ / ℤ³` its domain consists of all pairs of a smooth one-form and a
smooth three-form with values in the Lie algebra.  In the coordinates of `ℝ³`, with the
covariant partial derivatives `∇ⱼ = ∂ⱼ + [A eⱼ, ·]`, the one-form part of its value on `(a, b)`
is the covariant curl of `a` minus the covariant gradient of the coefficient of `b`, and the
three-form part is the covariant divergence of `a`: this fixes the three signs of the operator
and the bracket.  The operator of the connection `X dx₀` takes the pair with the constant
coefficients `(c₀, c₁, c₂; e)` to the pair with the constant coefficients
`(-[X, e], -[X, c₂], [X, c₁]; [X, c₀])`.

For the trivial connection on the torus the kernel has four times the dimension of the Lie
algebra, one Lie algebra for each harmonic one-form `dxᵢ` and one for the volume form, and
there is no eigenvalue `μ` with `0 < |μ| < 2π`; on the Hantzsche–Wendt manifold, which has no
harmonic one-form, the kernel has the dimension of the Lie algebra.  For `SU(2)` on the torus
the operator of the trivial connection has the eigenvalue zero twelve times, and that of the
flat connection `diag(i, -i) dx₀` has it four times and has eight eigenvalues in `[0, 3]`; an
eigenvector for its eigenvalue two is written out.  For an `SU(2)`-connection that is not flat
the operators along the path from the trivial connection have the spectral flow `-8`, which
gives the class zero, and the class four for the reversed orientation.

Reversing the orientation changes the sign of the operator; for an abelian group the operator
does not depend on the connection; gauge equivalent connections have operators with the same
eigenvalues, counted with multiplicity.
-/

namespace Gauge.OddSignatureOperatorSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Manifold Module

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Link.** The odd signature operator of a connection is the operator whose eigenvalues the
spectral flow of the connection counts, the one inside `Gauge.IsSpectralFlow`. -/
theorem oddSignatureOperator_eq (A : Connection (𝓡 3) M G) :
    oddSignatureOperator A g o = IsSpectralFlow.oddSignatureOperator A g o :=
  rfl

/-- The spectral flow modulo eight of a connection is that of its odd signature operators along
the path `t ↦ t • A`: the class of their spectral flow less the multiplicity of the eigenvalue
zero of the operator of `A`. -/
theorem isSpectralFlow_iff_oddSignatureOperator (A : Connection (𝓡 3) M G) (i : ZMod 8) :
    IsSpectralFlow g o A i ↔ ∃ n : ℤ,
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A) g o) 0 1 n ∧
      ((n - SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} : ℤ) : ZMod 8) = i :=
  Iff.rfl

/-- A pair `(a, b)` lies in the domain of the operator exactly when `a` is a smooth one-form and
`b` a smooth three-form with values in the Lie algebra whose Hodge duals, a two-form and a
function, are smooth with values in the Lie algebra. -/
theorem mem_domain_oddSignatureOperator {A : Connection (𝓡 3) M G}
    {p : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] 𝔸)} :
    p ∈ (oddSignatureOperator A g o).domain ↔
      p.1 ∈ lieAlgebraForms (𝓡 3) M G 1 ∧ p.2 ∈ lieAlgebraForms (𝓡 3) M G 3 ∧
        Manifold.hodgeStar g o 2 p.1 ∈ lieAlgebraForms (𝓡 3) M G 2 ∧
        Manifold.hodgeStar g o 0 p.2 ∈ lieAlgebraForms (𝓡 3) M G 0 :=
  Connection.mem_domain_oddSignatureOperator

/-- The value of the operator on a pair `(a, b)` of its domain is
`(⋆d_A a - d_A ⋆b, d_A ⋆a)`. -/
theorem oddSignatureOperator_apply (A : Connection (𝓡 3) M G)
    (p : (oddSignatureOperator A g o).domain) :
    oddSignatureOperator A g o p =
      (Manifold.hodgeStar g o 1 (A.covariantExtDeriv p.1.1) -
          A.covariantExtDeriv (Manifold.hodgeStar g o 0 p.1.2),
        A.covariantExtDeriv (Manifold.hodgeStar g o 2 p.1.1)) :=
  rfl

/-- The domain of the operator does not depend on the connection. -/
theorem domain_oddSignatureOperator (A B : Connection (𝓡 3) M G) :
    (oddSignatureOperator A g o).domain = (oddSignatureOperator B g o).domain :=
  Connection.domain_oddSignatureOperator A B

/-- **Reversing the orientation changes the sign of the operator**: the Hodge star changes
sign. -/
theorem oddSignatureOperator_neg_orientation (A : Connection (𝓡 3) M G) :
    oddSignatureOperator A g (-o) = -oddSignatureOperator A g o :=
  IsSpectralFlow.oddSignatureOperator_neg_orientation A g o

/-- **Gauge invariance.** If `G` is a group and the connections `A` and `A'` are gauge
equivalent, their odd signature operators have the same number of eigenvalues in every set of
reals, counted with multiplicity. -/
theorem eigenCount_oddSignatureOperator_eq_of_gaugeEquivalent
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) {A A' : Connection (𝓡 3) M G}
    (h : GaugeEquivalent A A') (s : Set ℝ) :
    SpectralFlow.eigenCount (oddSignatureOperator A' g o) s =
      SpectralFlow.eigenCount (oddSignatureOperator A g o) s :=
  haveI : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  eigenCount_eq_of_gaugeEquivalent hG h s

end General

section Commutative

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Abelian groups.** For a group inside a commutative algebra the bracket vanishes, and the
operator is the same for all connections. -/
theorem oddSignatureOperator_eq_of_commutative (A B : Connection (𝓡 3) M G) :
    oddSignatureOperator A g o = oddSignatureOperator B g o :=
  IsSpectralFlow.oddSignatureOperator_eq_of_commutative A B

end Commutative

section FlatTorus

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸}

/-- On the flat three-torus the domain of the operator consists of all pairs of a smooth
one-form and a smooth three-form with values in the Lie algebra. -/
theorem mem_domain_oddSignatureOperator_flatTorus {A : Connection (𝓡 3) (FlatTorus 3) G}
    {p : ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)} :
    p ∈ (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain ↔
      p.1 ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G 1 ∧
        p.2 ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G 3 :=
  Connection.mem_domain_oddSignatureOperator_flatTorus

/-- The coefficient `aᵢ` of a one-form on the flat three-torus, as a function on `ℝ³`: the
value on the coordinate vector `eᵢ` of its pull-back to `ℝ³`. -/
noncomputable def oneFormCoefficient
    (a : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) (i : Fin 3)
    (y : EuclideanSpace ℝ (Fin 3)) : 𝔸 :=
  FlatTorus.pullback a y ![EuclideanSpace.single i 1]

/-- The coefficient of a three-form on the flat three-torus, as a function on `ℝ³`: the value on
`(e₀, e₁, e₂)` of its pull-back to `ℝ³`. -/
noncomputable def threeFormCoefficient
    (b : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)
    (y : EuclideanSpace ℝ (Fin 3)) : 𝔸 :=
  FlatTorus.pullback b y
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]

/-- The covariant partial derivative `∇ⱼ f = ∂ⱼ f + [A eⱼ, f]` at `z` of a function `f` on `ℝ³`
with values in the algebra, for a connection `A` on the flat three-torus. -/
noncomputable def covariantPartial (A : Connection (𝓡 3) (FlatTorus 3) G) (j : Fin 3)
    (f : EuclideanSpace ℝ (Fin 3) → 𝔸) (z : EuclideanSpace ℝ (Fin 3)) : 𝔸 :=
  fderiv ℝ f z (EuclideanSpace.single j 1) +
    commutator 𝔸 (A (FlatTorus.proj z) ![EuclideanSpace.single j 1]) (f z)

/-- **The one-form part is the covariant curl minus the covariant gradient.** On the flat
three-torus, in the coordinates of `ℝ³`, the coefficient of index `i` of the one-form part of
the value of the operator on `(a, b)` is `∇ᵢ₊₁ aᵢ₊₂ - ∇ᵢ₊₂ aᵢ₊₁ - ∇ᵢ b`, indices modulo
three. -/
theorem oddSignatureOperator_flatTorus_fst (A : Connection (𝓡 3) (FlatTorus 3) G)
    (p : (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain)
    (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    oneFormCoefficient
        (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3) p).1 i z =
      covariantPartial A (i + 1) (oneFormCoefficient p.1.1 (i + 2)) z -
        covariantPartial A (i + 2) (oneFormCoefficient p.1.1 (i + 1)) z -
        covariantPartial A i (threeFormCoefficient p.1.2) z :=
  IsSpectralFlow.oddSignatureOperator_flatTorus_fst A p z i

/-- **The three-form part is the covariant divergence.** On the flat three-torus, in the
coordinates of `ℝ³`, the coefficient of the three-form part of the value of the operator on
`(a, b)` is `∇₀ a₀ + ∇₁ a₁ + ∇₂ a₂`. -/
theorem oddSignatureOperator_flatTorus_snd (A : Connection (𝓡 3) (FlatTorus 3) G)
    (p : (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain)
    (z : EuclideanSpace ℝ (Fin 3)) :
    threeFormCoefficient
        (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3) p).2 z =
      ∑ i : Fin 3, covariantPartial A i (oneFormCoefficient p.1.1 i) z :=
  IsSpectralFlow.oddSignatureOperator_flatTorus_snd A p z

/-- **The bracket on constant coefficients.** The operator of the connection `X dx₀` on the
flat three-torus takes the pair with the constant coefficients `(c₀, c₁, c₂; e)` to the pair
with the constant coefficients `(-[X, e], -[X, c₂], [X, c₁]; [X, c₀])`. -/
theorem oddSignatureOperator_coordinateConnection_constantPair (X : 𝔸)
    (hX : X ∈ lieAlgebra G) {v : (Fin 3 → 𝔸) × 𝔸}
    (hv : constantPair v ∈ (oddSignatureOperator (coordinateConnection X hX)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain) :
    oddSignatureOperator (coordinateConnection X hX)
        (FlatTorus.metric 3) (FlatTorus.orientation 3) ⟨constantPair v, hv⟩ =
      constantPair (![-(commutator 𝔸 X v.2), -(commutator 𝔸 X (v.1 2)), commutator 𝔸 X (v.1 1)],
        commutator 𝔸 X (v.1 0)) :=
  IsSpectralFlow.oddSignatureOperator_coordinateConnection_constantPair X hX hv

/-- The pairs with constant coefficients in the Lie algebra lie in the domain of the operator
of every connection on the flat three-torus. -/
theorem constantPair_mem_domain_oddSignatureOperator (A : Connection (𝓡 3) (FlatTorus 3) G)
    {v : (Fin 3 → 𝔸) × 𝔸} (hc : ∀ i, v.1 i ∈ Submodule.span ℝ (lieAlgebra G))
    (he : v.2 ∈ Submodule.span ℝ (lieAlgebra G)) :
    constantPair v ∈
      (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain :=
  constantPair_mem_domain A hc he

/-- **The kernel on the flat three-torus.** The kernel of the operator of the trivial
connection on the flat three-torus has four times the dimension of the Lie algebra: one Lie
algebra for each of the harmonic one-forms `dx₀`, `dx₁`, `dx₂` and one for the volume form. -/
theorem finrank_eigenspace_zero_flatTorus :
    finrank ℝ (SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0) =
      4 * finrank ℝ (Submodule.span ℝ (lieAlgebra G)) :=
  Gauge.finrank_eigenspace_zero_flatTorus

/-- On the flat three-torus the operator of the trivial connection has no eigenvalue `μ` with
`0 < |μ| < 2π`. -/
theorem eigenspace_oddSignatureOperator_trivial_flatTorus_eq_bot {μ : ℝ} (hμ0 : μ ≠ 0)
    (hμ : |μ| < 2 * Real.pi) :
    SpectralFlow.eigenspace (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ = ⊥ :=
  Gauge.eigenspace_oddSignatureOperator_trivial_flatTorus_eq_bot hμ0 hμ

/-- **No harmonic one-form.** On the Hantzsche–Wendt manifold, a closed flat three-manifold
whose first Betti number is zero, the kernel of the operator of the trivial connection has the
dimension of the Lie algebra. -/
theorem finrank_eigenspace_zero_hantzscheWendt :
    finrank ℝ (SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation) 0) =
      finrank ℝ (Submodule.span ℝ (lieAlgebra G)) :=
  Gauge.finrank_eigenspace_zero_hantzscheWendt

end FlatTorus

section SU2

/-- **The trivial `SU(2)`-connection on the torus.** The operator of the trivial connection,
written as `0 · diag(i, -i) dx₀`, has twelve eigenvalues in `[0, 3]`, counted with multiplicity:
twelve times `0`, four times the dimension of `su(2)`. -/
theorem eigenCount_oddSignatureOperator_diag_zero :
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 3) = 12 :=
  eigenCount_diag_zero

/-- **A flat `SU(2)`-connection on the torus.** The operator of the connection
`diag(i, -i) dx₀` has eight eigenvalues in `[0, 3]`, counted with multiplicity: four times `0`
and four times `2`. -/
theorem eigenCount_oddSignatureOperator_diag_one :
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection ((1 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 1))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 3) = 8 :=
  eigenCount_diag_one

/-- The eigenvalue zero of the operator of the connection `diag(i, -i) dx₀` on the flat
three-torus has the multiplicity four: one for the three-forms and three for the one-forms with
constant coefficients along `diag(i, -i)`. -/
theorem eigenCount_zero_oddSignatureOperator_diag :
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 4 :=
  eigenCount_zero_diag

/-- **The kernel depends on the connection.** For the `SU(2)`-connection `A = diag(i, -i) dx₀`
on the flat three-torus the eigenvalue zero of the operator has the multiplicity four, and for
the trivial connection it has the multiplicity twelve: the bracket with `A` removes the
constant forms with coefficients outside the line of `diag(i, -i)`. -/
theorem exists_eigenCount_zero_oddSignatureOperator :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (w : EuclideanSpace ℝ (Fin 3)),
        A q ![w] = w 0 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      SpectralFlow.eigenCount (oddSignatureOperator A
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 4 ∧
      SpectralFlow.eigenCount (oddSignatureOperator
        (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 12 := by
  refine ⟨coordinateConnection _ diag_mem_lieAlgebra_specialUnitaryGroup,
    fun q w => coordinateConnection_apply _ _ q w, eigenCount_zero_diag, ?_⟩
  rw [eigenCount_singleton, finrank_eigenspace_zero_flatTorus,
    span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.finrank_su2]

/-- **An eigenvector for the eigenvalue two.** For the `SU(2)`-connection
`A = diag(i, -i) dx₀` on the flat three-torus there is a pair `(a, b)` in the domain, with the
one-form `a = E₂ dx₀` for `E₂ = [[0, i], [i, 0]]`, such that `⋆d_A a = 0`, `d_A ⋆b = -2 a` and
`d_A ⋆a = 2 b`, and the operator takes `(a, b)` to `2 (a, b)`.  The three-form is
`b = -E₁ dx₀ ∧ dx₁ ∧ dx₂` for `E₁ = [[0, 1], [-1, 0]]`: the brackets are
`[diag(i, -i), E₂] = -2 E₁` and `[diag(i, -i), E₁] = 2 E₂`. -/
theorem exists_oddSignatureOperator_eq_two_smul :
    ∃ (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (p : (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain),
      (∀ (q : FlatTorus 3) (w : EuclideanSpace ℝ (Fin 3)),
        A q ![w] = w 0 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∧
        p.1.1 q ![w] = w 0 • (!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      Manifold.hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 1
        (A.covariantExtDeriv p.1.1) = 0 ∧
      A.covariantExtDeriv
        (Manifold.hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 0 p.1.2) =
          (-2 : ℝ) • p.1.1 ∧
      A.covariantExtDeriv
        (Manifold.hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 2 p.1.1) =
          (2 : ℝ) • p.1.2 ∧
      oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3) p =
        (2 : ℝ) • p.1 := by
  have e0 : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) =
      SU2Rep.su2Mat 1 0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat]
  have e2 : (!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      SU2Rep.su2Mat 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat]
  have hmem : ∀ x y z : ℝ, SU2Rep.su2Mat x y z ∈
      Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := fun x y z => by
    rw [span_lieAlgebra_specialUnitaryGroup_two]
    exact SU2Rep.su2Mat_mem x y z
  -- the brackets with `diag(i, -i)`
  have hbr : ∀ x y z : ℝ, commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
      (SU2Rep.su2Mat x y z) = SU2Rep.su2Mat 0 (-2 * z) (2 * y) := fun x y z => by
    change !![Complex.I, 0; 0, -Complex.I] * SU2Rep.su2Mat x y z -
      SU2Rep.su2Mat x y z * !![Complex.I, 0; 0, -Complex.I] = _
    rw [e0, su2Mat_commutator]
    congr 1 <;> ring
  have hneg : ∀ x y z : ℝ, -SU2Rep.su2Mat x y z = SU2Rep.su2Mat (-x) (-y) (-z) :=
    fun x y z => by
      rw [← neg_one_smul ℝ (SU2Rep.su2Mat x y z), SU2Rep.smul_su2Mat]
      congr 1 <;> ring
  set A := coordinateConnection (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) _
    diag_mem_lieAlgebra_specialUnitaryGroup with hA
  set c : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![SU2Rep.su2Mat 0 0 1, 0, 0] with hc
  have hcmem : ∀ i, c i ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    fun i => by
      fin_cases i
      · exact hmem 0 0 1
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
  have hv : constantPair (c, SU2Rep.su2Mat 0 (-1) 0) ∈
      (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain :=
    constantPair_mem_domain A hcmem (hmem 0 (-1) 0)
  have hv0 : constantPair (c, (0 : Matrix (Fin 2) (Fin 2) ℂ)) ∈
      (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain :=
    constantPair_mem_domain A hcmem (Submodule.zero_mem _)
  -- the value of the operator on the pair, and on its one-form alone
  have hval : oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)
      ⟨constantPair (c, SU2Rep.su2Mat 0 (-1) 0), hv⟩ =
      (2 : ℝ) • constantPair (c, SU2Rep.su2Mat 0 (-1) 0) := by
    rw [oddSignatureOperator_coordinateConnection_constantPair, ← map_smul]
    congr 1
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;> simp [hc, hbr, SU2Rep.smul_su2Mat, hneg]
    · simp [hc, hbr, SU2Rep.smul_su2Mat]
  have hval0 : (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)
      ⟨constantPair (c, 0), hv0⟩).1 = 0 := by
    rw [oddSignatureOperator_coordinateConnection_constantPair]
    have h0 : (![-(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] 0),
        -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] (c 2)),
        commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] (c 1)] :
        Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      funext i
      fin_cases i <;> simp [hc]
    exact (congrArg constantOneForm h0).trans (congrArg Prod.fst (map_zero constantPair))
  have hd0 : A.covariantExtDeriv
      (0 : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
    (A.covariantExtDerivLinear 0).map_zero
  have hb0 : constantThreeForm (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
    congrArg Prod.snd (map_zero constantPair)
  have h1 : Manifold.hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 1
      (A.covariantExtDeriv (constantOneForm c)) = 0 := by
    have h := hval0
    rw [oddSignatureOperator_apply] at h
    change Manifold.hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 1
      (A.covariantExtDeriv (constantOneForm c)) - A.covariantExtDeriv
        (Manifold.hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 0
          (constantThreeForm 0)) = 0 at h
    rwa [hb0, map_zero, hd0, sub_zero] at h
  have h2 := congrArg Prod.fst hval
  have h3 := congrArg Prod.snd hval
  rw [oddSignatureOperator_apply] at h2 h3
  refine ⟨A, ⟨constantPair (c, SU2Rep.su2Mat 0 (-1) 0), hv⟩,
    fun q w => ⟨coordinateConnection_apply _ _ q w, ?_⟩, h1, ?_, h3, hval⟩
  · refine (constantOneForm_apply_vec c q w).trans ?_
    rw [Fin.sum_univ_three, e2]
    simp [hc]
  · change Manifold.hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 1
      (A.covariantExtDeriv (constantOneForm c)) - A.covariantExtDeriv
        (Manifold.hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 0
          (constantThreeForm (SU2Rep.su2Mat 0 (-1) 0))) = (2 : ℝ) • constantOneForm c at h2
    rw [h1, zero_sub] at h2
    exact (neg_eq_iff_eq_neg.mp h2).trans (neg_smul _ _).symm

/-- **Flow, multiplicity and class, and the reversed orientation.** There is an
`SU(2)`-connection `A` on the flat three-torus, with the coefficients `diag(i, -i) / 2`,
`[[0, 1], [-1, 0]] / 2` and `[[0, i], [i, 0]] / 2`, for which the operators along the path
`t ↦ t • A` have the spectral flow `-8` and zero is not an eigenvalue of the operator of `A`,
so that the spectral flow modulo eight of `A` is zero; for the reversed orientation, whose
operators are the negatives, it is four. -/
theorem exists_isSpectralFlow_oddSignatureOperator_chiral :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (j : Fin 3), A q ![EuclideanSpace.single j 1] =
        (1 / 2 : ℝ) • (![!![Complex.I, 0; 0, -Complex.I], !![0, 1; -1, 0],
          !![0, Complex.I; Complex.I, 0]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) j) ∧
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 (-8) ∧
      SpectralFlow.eigenCount (oddSignatureOperator A
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 0 ∧
      (∀ i : ZMod 8,
        IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3) A i ↔ i = 0) ∧
      ∀ i : ZMod 8,
        IsSpectralFlow (FlatTorus.metric 3) (-FlatTorus.orientation 3) A i ↔ i = 4 := by
  refine ⟨chiralConnection, fun q j => ?_, isSpectralFlow_oddSignatureOperator_chiral,
    eigenCount_zero_chiralConnection, isSpectralFlow_chiralConnection_iff,
    isSpectralFlow_chiralConnection_neg_orientation_iff⟩
  refine (chiralConnection_apply_single q j).trans ?_
  fin_cases j <;> ext k l <;> fin_cases k <;> fin_cases l <;>
    simp [chiralVector_apply, SU2Rep.su2Mat]

end SU2

end Gauge.OddSignatureOperatorSanity
