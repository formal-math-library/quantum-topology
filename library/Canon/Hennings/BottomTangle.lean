/-
The Hennings invariant computed from a surgery presentation by a bottom tangle.
-/
import Canon.Diagram.BottomClosure
import Canon.Hopf.Adjoint
import Canon.Hopf.Integral
import Canon.Hopf.UniversalInvariant
import Canon.Kirby.Surgery
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# The Hennings invariant on bottom tangles

For a finite-dimensional ribbon Hopf algebra `A` with ribbon element `v` and a left integral `λ`
on `A`, the Hennings invariant of the closed oriented 3-manifold obtained by surgery on the
3-sphere along a framed link is computed from a bottom tangle `T` whose closure is the link: it is
the universal invariant of `T`, with the framings put in, evaluated by `λ` in every tensor factor
and normalised by the signature data of the linking matrix.  The invariant is given as a relation
between a scalar and an oriented manifold: the scalar is the value of the formula on some such
presentation of the manifold.  That all presentations of a manifold have the same value, so that
the relation is the graph of a function, is Habiro's proposition.

## Main definitions

* `Hennings.zpowInverse v m`: the power `v ^ m` with an integer exponent.
* `Hennings.surgeryValue k R v lam w f`: the formula on one presentation, given by the sliced
  word `w` of a `0`-framed bottom tangle and the framings `f`.
* `Hennings.IsSurgeryForm k R v lam`: the hypotheses on the form.
* `Hennings.IsPresentation w f M o`: the closure of the word with the framings `f` presents the
  oriented manifold `(M, o)`.
* `Hennings.IsBottomTangleInvariant k R v lam M o x`: the scalar `x` is a value of the invariant
  of `(M, o)`.
-/

open scoped Manifold ContDiff
open TensorProduct

namespace Hennings

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The power `v ^ m` of an element of a ring with an integer exponent: `v ^ m` for `m ≥ 0` and
`(v⁻¹) ^ (-m)` for `m < 0`, where `v⁻¹` is `Ring.inverse v`. -/
noncomputable def zpowInverse (v : A) : ℤ → A
  | Int.ofNat a => v ^ a
  | Int.negSucc a => Ring.inverse v ^ (a + 1)

/-- The quotient of `(λ ⊗ ⋯ ⊗ λ)((v^(-f₁) ⊗ ⋯ ⊗ v^(-fₙ)) J_T)` by
`λ(v⁻¹)^σ₊ λ(v)^σ₋`, for a two-tensor `R`, an element `v` and a linear form `λ`: here `J_T` is
the universal invariant read off the word `w` and `σ₊`, `σ₋` are the indices of inertia of the
linking matrix of the word with `f` added on the diagonal.  Quotients are `Ring.inverse`. -/
noncomputable def surgeryValue (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k)
    (w : List (List Diagram.Elementary)) {n : ℕ} (f : Fin n → ℤ) : k :=
  Ring.inverse (lam (Ring.inverse v) ^
      ((Diagram.Sliced.bottomLinkingMatrix w n + Matrix.diagonal f).map
        (Int.cast : ℤ → ℝ)).posInertia) *
    Ring.inverse (lam v ^
      ((Diagram.Sliced.bottomLinkingMatrix w n + Matrix.diagonal f).map
        (Int.cast : ℤ → ℝ)).negInertia) *
    Hopf.piTensorForm k (fun _ : Fin n => lam)
      (PiTensorProduct.tprod k (fun i => zpowInverse v (-f i)) *
        Hopf.universalInvariant k R v w n)

/-- The hypotheses on a form `λ` under which the formula is taken for a ribbon Hopf algebra with
universal R-matrix `R` and ribbon element `v`: `λ` is a homomorphism from the adjoint module to the
trivial one and a left integral on `A`, and `λ(v)`, `λ(v⁻¹)` are invertible. -/
def IsSurgeryForm (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k) : Prop :=
  Hopf.IsRibbonElement k R v ∧ Hopf.IsAdInvariant k lam ∧ Hopf.IsLeftIntegralOn k lam ∧
    IsUnit (lam v) ∧ IsUnit (lam (Ring.inverse v))

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The sliced word `w` of a `0`-framed bottom tangle `T` with `n` components, together with
integers `f i`, is a presentation of the oriented manifold `(M, o)`: surgery on the 3-sphere along
the closure of `T`, the framing of the `i`-th component being `f i`, gives `(M, o)`.  Every framed
bottom tangle is a `0`-framed one with its framings put in. -/
def IsPresentation (w : List (List Diagram.Elementary)) {n : ℕ} (f : Fin n → ℤ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) : Prop :=
  (∀ i, Diagram.Sliced.bottomLinkingMatrix w n i i = 0) ∧
    ∃ K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      Diagram.Sliced.IsClosureLink w n K ∧
        Kirby.IsSurgery { toLink := K.toLink, framing := f } M o

/-- The scalar `x` is a value of the invariant `τ_{A,λ}` of the closed connected oriented
3-manifold `(M, o)`, for a ribbon Hopf algebra `A` with universal R-matrix `R` and ribbon element
`v` and a linear form `λ` that is a homomorphism from the adjoint module to the trivial one and a
left integral on `A`, with `λ(v)` and `λ(v⁻¹)` invertible: the manifold `(M, o)` is the result
`M_T` of surgery on the 3-sphere along the closure of a bottom tangle `T` such that

`x = (λ ⊗ ⋯ ⊗ λ)(J_T) / (λ(v⁻¹)^σ₊ λ(v)^σ₋)`,

where `σ₊` and `σ₋` are the numbers of positive and of negative eigenvalues of the linking matrix
of `T`.  That every closed connected oriented 3-manifold has exactly one value is Habiro's
proposition, which is not part of the definition.

See more: habiro-bottom-tangles p.83
See more: habiro-le-unified-simple-lie p.26
Convention: a relation, as independence of the tangle is the proposition; a framed bottom tangle is a diagram with blackboard framing 0 and its framings `fᵢ`, so `J_T` has `v^(-fᵢ)` in factor `i` and the linking matrix has `fᵢ` on the diagonal; outside the source's hypotheses, or off surgery, no value. -/
def IsBottomTangleInvariant (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (x : k) : Prop :=
  IsSurgeryForm k R v lam ∧
    ∃ (n : ℕ) (w : List (List Diagram.Elementary)) (f : Fin n → ℤ),
      IsPresentation w f M o ∧ surgeryValue k R v lam w f = x

end Invariant

end Hennings
