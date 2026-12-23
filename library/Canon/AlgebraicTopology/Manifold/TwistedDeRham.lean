import Canon.Lemmas.Manifold.OrientationTwistedDeRham.Chart

/-!
# The twisted de Rham complex of a real vector bundle

For a real vector bundle `V → M` of rank `r` over a smooth manifold, the orientation line bundle
`o(V)` is flat: the frames of two linear charts of `V` trivialise it with a transition function
that is a locally constant sign.  So forms on `M` with values in `o(V)` have an exterior
derivative, computed on the real form seen in any linear chart, and they make up a complex of
real vector spaces.

Everything about such forms comes from `Canon.Manifold.OrientationTwistedDeRham`, where the
cohomology of this complex is defined; this file names the terms of the complex and its
differential.

## Main definitions

* `twistedForms I F V k`: the term of the complex made of the forms of degree `k`.
* `twistedExtDeriv I F V k`: the differential, from forms of degree `k` to forms of degree
  `k + 1`.
-/

open Bundle Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- The term `Ω^{o(V)+q}(M)` of the twisted de Rham complex, indexed by the form degree
`k = r + q` for `r` the rank of `V`: the real vector space of smooth forms of degree `k` on `M`
with values in the orientation lines `o(V x)`, smoothness being read in the linear charts of `V`,
which exist around every point as `V` is a vector bundle of finite rank and in which `o(V)` is a
trivial line bundle.  These spaces are zero above the dimension of `M`.

See more: fht-consistent-orientation-moduli p.7
Convention: the index is the form degree `k = r + q`, so that `k = 0` is the term of degree `o(V) - r`; the bundle need only be continuous, since the sign transition functions of `o(V)` are locally constant; boundary and corners of `M` are allowed. -/
@[nolint unusedArguments]
def twistedForms [FiniteDimensional ℝ F] [VectorBundle ℝ F V] (k : ℕ) :
    Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) :=
  Manifold.smoothOrientationForms I F V k

variable [FiniteDimensional ℝ F] [VectorBundle ℝ F V]

/-- The differential of the twisted de Rham complex: the exterior derivative of forms with
values in the flat line bundle `o(V)`, a linear map from the smooth twisted forms of degree `k`
to those of degree `k + 1`.  In every linear chart of `V` it is the exterior derivative of the
real form seen there.

See more: fht-consistent-orientation-moduli p.7
Convention: the index is the form degree `k = r + q`; the exterior derivative has no factorial factors, as Mathlib's `extDeriv`. -/
def twistedExtDeriv (k : ℕ) : twistedForms I F V k →ₗ[ℝ] twistedForms I F V (k + 1) :=
  LinearMap.codRestrict (twistedForms I F V (k + 1))
    (Manifold.orientationExtDerivLinear I F V k) fun σ =>
      Manifold.IsSmoothOrientationForm.orientationExtDeriv I σ.2
