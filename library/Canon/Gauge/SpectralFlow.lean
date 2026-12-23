/-
The spectral flow of a connection on a three-manifold, modulo eight.
-/
import Canon.Analysis.SpectralFlow
import Canon.Gauge.TwistedCohomology
import Canon.Manifold.HodgeStar

/-!
# The spectral flow of a connection

Let `A` be a connection on the trivial principal `G`-bundle over an oriented three-manifold `M`,
with `G` a group of matrices (`Gauge.Connection`), and let `g` be a Riemannian metric on `M`.
On pairs `(a, b)` of a one-form `a` and a three-form `b` with values in the Lie algebra, the
operator `(a, b) ↦ (⋆d_A a - d_A ⋆b, d_A ⋆a)` is symmetric and elliptic.  The spectral flow of
these operators along a path of connections from the trivial connection to `A`, reduced modulo
eight, is the number `I_A` of the semiclassical approximation of the Chern–Simons path integral.
The connections form a real vector space with the trivial connection as origin, and the path
taken here is the straight one, `t ↦ t • A`.  An eigenvalue zero counts as non-negative at the
trivial connection and as negative at `A`.

## Main definitions

* `Gauge.IsSpectralFlow.oddSignatureOperator A g o`: the operator
  `(a, b) ↦ (⋆d_A a - d_A ⋆b, d_A ⋆a)` as a partially defined linear operator on pairs of forms.
* `Gauge.IsSpectralFlow g o A i`: the class `i` modulo eight is the spectral flow of the
  connection `A`, along the straight path from the trivial connection, for the metric `g`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The operator `(a, b) ↦ (⋆d_A a - d_A ⋆b, d_A ⋆a)` of a connection `A`, a Riemannian metric
`g` and an orientation `o` of `M`, where `⋆` is the Hodge star of `g` and `o` and `d_A` the
covariant exterior derivative.  It is a partially defined linear operator on pairs `(a, b)` of a
one-form `a` and a three-form `b` on `M` with values in `𝔸`; its domain consists of the pairs of
smooth forms with values in the Lie algebra of `G` whose Hodge duals `⋆a` and `⋆b` are smooth
forms with values in the Lie algebra as well. -/
def IsSpectralFlow.oddSignatureOperator (A : Connection I M G)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) :
    (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) ×
        ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] 𝔸)) →ₗ.[ℝ]
      (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) ×
        ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] 𝔸)) where
  domain :=
    ((lieAlgebraForms I M G 1).prod (lieAlgebraForms I M G 3)) ⊓
      ((lieAlgebraForms I M G 2).prod (lieAlgebraForms I M G 0)).comap
        ((Manifold.hodgeStar g o 2).prodMap (Manifold.hodgeStar g o 0))
  toFun :=
    { toFun := fun p =>
        (Manifold.hodgeStar g o 1 (A.covariantExtDeriv p.1.1) -
            A.covariantExtDeriv (Manifold.hodgeStar g o 0 p.1.2),
          A.covariantExtDeriv (Manifold.hodgeStar g o 2 p.1.1))
      map_add' := fun p q => by
        have h1 := (A.covariantExtDerivLinear 1).map_add ⟨p.1.1, p.2.1.1⟩ ⟨q.1.1, q.2.1.1⟩
        have h2 := (A.covariantExtDerivLinear 2).map_add ⟨_, p.2.2.1⟩ ⟨_, q.2.2.1⟩
        have h0 := (A.covariantExtDerivLinear 0).map_add ⟨_, p.2.2.2⟩ ⟨_, q.2.2.2⟩
        simp only [Connection.covariantExtDerivLinear, LinearMap.coe_mk, AddHom.coe_mk,
          AddMemClass.mk_add_mk, LinearMap.prodMap_apply] at h1 h2 h0
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add, h1, h2, h0,
          Prod.mk_add_mk]
        congr 1
        abel
      map_smul' := fun c p => by
        have h1 := (A.covariantExtDerivLinear 1).map_smul c ⟨p.1.1, p.2.1.1⟩
        have h2 := (A.covariantExtDerivLinear 2).map_smul c ⟨_, p.2.2.1⟩
        have h0 := (A.covariantExtDerivLinear 0).map_smul c ⟨_, p.2.2.2⟩
        simp only [Connection.covariantExtDerivLinear, LinearMap.coe_mk, AddHom.coe_mk,
          SetLike.mk_smul_mk, LinearMap.prodMap_apply] at h1 h2 h0
        simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, map_smul, h1, h2, h0,
          RingHom.id_apply, Prod.smul_mk, smul_sub] }

/-- Multiplication of a connection by a real number `t`: the form of `t • A` is `t` times the
form of `A`.  The Lie algebra is stable under real multiples, so `t • A` is a connection; `0 • A`
is the trivial connection and `1 • A` is `A`. -/
instance Connection.instSMulReal : SMul ℝ (Connection I M G) where
  smul t A :=
    { toFun := t • A.toFun
      smooth' := A.smooth'.const_smul t
      mem_lieAlgebra' := fun x v s => by
        have h := A.mem_lieAlgebra' x v (s * t)
        rwa [← smul_smul] at h }

/-- The class `i` modulo eight is the spectral flow of the connection `A` on `M`, for the
orientation `o` and the metric `g`: the net number of eigenvalues passing through zero along
the operators `(a, b) ↦ (⋆d_{tA} a - d_{tA} ⋆b, d_{tA} ⋆a)` of the connections `t • A`,
`0 ≤ t ≤ 1`, on pairs of a one-form and a three-form with values in the Lie algebra.

An eigenvalue zero counts as non-negative at the trivial connection and as negative at `A`:
`SpectralFlow.IsSpectralFlow` takes it as non-negative at both ends and gives an integer `n`;
`i` is the class of `n - h_A`, with `h_A` the multiplicity of zero at `A` (finite if the count
exists).  So the trivial connection has the class `-h_θ`.

The sources leave the rule open; their formula decides.  Its constant
`exp(-3πi (1 + b¹(M)) / 4)` (Ohtsuki p.102) is `exp(-2πi h_θ / 8)`, as `h_θ = 3 (1 + b¹(M))`
for `SU(2)`, so the term of `A` has the phase `exp(-2πi (2 I_A + h_A + h_θ) / 8)`.  This is `1`
at the trivial connection, as the positive invariant of the sphere needs, and reversing the
orientation negates the exponent, for this rule alone of the four.

See more: ohtsuki-problems-invariants p.103 ; freed-remarks-chern-simons p.24
Convention: straight path `t ↦ t • A`; metric a datum; Phillips' count; eigenvalue zero counts as non-negative at the trivial connection, negative at `A`; a class exists only if the kernel at `A` is finite-dimensional and the spectrum has gaps, as for compact `G` on a closed 3-manifold; else nothing is meant. -/
def IsSpectralFlow (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (A : Connection I M G) (i : ZMod 8) : Prop :=
  ∃ n : ℤ,
    SpectralFlow.IsSpectralFlow (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • A) g o)
      0 1 n ∧
    ((n - SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator A g o) {0} : ℤ) :
      ZMod 8) = i

end Gauge
