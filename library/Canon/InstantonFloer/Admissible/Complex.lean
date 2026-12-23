/-
The instanton homology with complex coefficients of a bundle with w₂ dual to a curve.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic
import Canon.InstantonFloer.Closed.Complex
import Canon.InstantonFloer.Admissible.CanonicalParity

/-!
# The instanton homology of an admissible bundle

The chains are the free module on the critical classes, and the differential counts the
trajectories of index one up to translation with their signs.  It squares to zero, and the homology
with complex coefficients is `I_*(M)_w`.

## Main definitions

* `InstantonFloer.Admissible.OrientationData.count`: the signed count of trajectories.
* `InstantonFloer.Admissible.OrientationData.differential`: the differential, over any ring.
* `InstantonFloer.Admissible.OrientationData.homology`: the homology `I_*(M)_w`.
* `InstantonFloer.Admissible.OrientationData.inducedMap`: the operator that a chain map induces.
* `InstantonFloer.Admissible.OrientationData.parityPart`: the even and the odd part.
-/

open scoped Manifold ContDiff
open Set Module
open InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}

/-- The linear map with the matrix `n`: the generator `x` goes to `∑ y, n x y • y`, to `0` where
this sum has infinitely many terms. -/
def operatorOfMatrix {R α : Type*} [CommRing R] (n : α → α → R) : (α →₀ R) →ₗ[R] (α →₀ R) :=
  Finsupp.linearCombination R fun x => ∑ᶠ y, Finsupp.single y (n x y)

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (D : V →ₗ[ℂ] V)

/-- The boundaries of an endomorphism among its cycles: the cycles that lie in its image. For an
endomorphism whose square is zero they are the cycles whose class in Mathlib's homology is zero
(`InstantonFloer.Admissible.boundariesIn_eq_ker`), and the quotient by them is this homology
(`InstantonFloer.Admissible.nonempty_cyclesModBoundaries_iso_homology`).

See more: standard textbooks
Convention: the endomorphism need not square to zero; then only the boundaries that are cycles count. -/
abbrev boundariesIn : Submodule ℂ (LinearMap.ker D) :=
  (LinearMap.range D).comap (LinearMap.ker D).subtype

/-- The cycles of an endomorphism modulo the boundaries among them. -/
abbrev CyclesModBoundaries : Type _ :=
  LinearMap.ker D ⧸ boundariesIn D

open Classical in
/-- The map that an endomorphism `T` induces on the cycles modulo the boundaries of `D` when it
keeps cycles and boundaries; `0` when it does not, a default that chain maps never meet. -/
def inducedEndomorphism (T : V →ₗ[ℂ] V) : CyclesModBoundaries D →ₗ[ℂ] CyclesModBoundaries D :=
  if h : ∃ hT : ∀ z ∈ LinearMap.ker D, T z ∈ LinearMap.ker D,
      boundariesIn D ≤ (boundariesIn D).comap (T.restrict hT) then
    Submodule.mapQ _ _ (T.restrict h.choose) h.choose_spec
  else 0

/-- The classes of the cycles that lie in the subspace `S`. -/
def classesIn (S : Submodule ℂ V) : Submodule ℂ (CyclesModBoundaries D) :=
  (S.comap (LinearMap.ker D).subtype).map (boundariesIn D).mkQ

end Algebra

namespace OrientationData

/-- The paths that arise from `B` by a translation of time. -/
def translationOrbit {X : Type*} (B : ℝ → X) : Set (ℝ → X) :=
  range fun c : ℝ => fun t => B (t + c)

/-- The signed number of the paths in `T` up to translation of time, where `s B σ` says that `B` has
the sign `σ`.  An orbit without exactly one sign common to its paths counts `0`, and a sum with
infinitely many terms is `0`. -/
def signedCount {X : Type*} (T : Set (ℝ → X)) (s : (ℝ → X) → ℤ → Prop) : ℤ :=
  Closed.signedSum (translationOrbit '' T) fun O σ => ∀ B ∈ O, s B σ

variable (d : OrientationData a)

/-- The number `n(x, y)`: the signed count of the trajectories of index one from `x` to `y` up to
translation, each oriented by its velocity. On a closed three-manifold it is a finite sum: there are
finitely many such trajectories up to translation, each has exactly one sign, and `n(x, y)` is the
sum of these signs (`InstantonFloer.Admissible.OrientationData.count_eq_sum_signs`).

See more: standard textbooks
Convention: for infinitely many trajectories, or one without a unique sign, the value is a default, which compactness and orientability exclude. -/
def count (x y : a.CriticalClass) : ℤ :=
  signedCount (d.trajectories x y 1) (d.IsTrajectorySign x y)

/-- The differential of the instanton complex with coefficients in `R`, on the free module on the
critical classes: `∂ x = ∑ y, n(x, y) y`. Its square is zero
(`InstantonFloer.Admissible.OrientationData.differential_comp_self`). The coefficient of `y` in
`∂ x` is the sum of the signs of the finitely many trajectories of index one from `x` to `y`, up to
translation (`InstantonFloer.Admissible.OrientationData.differential_single_eq_sum_signs`).

See more: kronheimer-mrowka-unknot-detector p.36 ; kronheimer-mrowka-knots-sutures-excision p.38 ; kronheimer-mrowka-knots-sutures-excision p.39 ; standard
Convention: over `ℤ` it is Floer's complex for the empty link, with the generator of each summand `ℤΛ(x)` that the orientation data choose; over `ℂ`, the default, it computes the homology; an infinite sum is zero, a default which compactness excludes. -/
def differential (R : Type := ℂ) [CommRing R] :
    (a.CriticalClass →₀ R) →ₗ[R] (a.CriticalClass →₀ R) :=
  operatorOfMatrix fun x y => (d.count x y : R)

/-- The instanton homology `I_*(M)_w` with complex coefficients: the cycles modulo the boundaries.
The differential squares to zero and other data give an isomorphic space
(`InstantonFloer.Admissible.OrientationData.differential_comp_self`,
`InstantonFloer.Admissible.OrientationData.exists_linearEquiv_homology`). Such data exist for every
admissible curve in a closed connected oriented three-manifold
(`InstantonFloer.Admissible.exists_orientationData`).

See more: kronheimer-mrowka-knots-sutures-excision p.38 ; kronheimer-mrowka-knots-sutures-excision p.39 ; standard
Convention: meant for a closed connected oriented 3-manifold and an admissible bundle, one with a closed surface on which `w` is odd; there the differential squares to zero, a theorem that is not built in, and another choice of data gives an isomorphic space. -/
abbrev homology : Type _ :=
  CyclesModBoundaries d.differential

/-- The operator on homology that the endomorphism `T` of the chains induces. -/
abbrev inducedMap (T : (a.CriticalClass →₀ ℂ) →ₗ[ℂ] (a.CriticalClass →₀ ℂ)) :
    d.homology →ₗ[ℂ] d.homology :=
  inducedEndomorphism _ T

/-- The even part, for `p = 0`, and the odd part, for `p = 1`, of the instanton homology: the
classes of the cycles on the generators of degree `p` in the canonical grading. The map of a
cobordism `W` with a unitary bundle takes the part of parity `p` to that of parity `p + ι(W)`, for
the number `ι(W)` of the source:
`FurtherProofs.InstantonKnot.Bordism.IsCompletion.exists_map_mem_parityPart`. A canonical grading
exists, and any one of them gives these parts
(`FurtherProofs.InstantonKnot.exists_isCanonicalParity`,
`FurtherProofs.InstantonKnot.parityPart_eq_degreePart`).

See more: kronheimer-mrowka-instanton-floer-homology p.8 ; kronheimer-mrowka-instanton-floer-homology p.2
Convention: there is exactly one canonical grading, a theorem that is not built in; without one both parts would be zero. -/
def parityPart (p : ZMod 2) : Submodule ℂ d.homology :=
  classesIn _
    (Finsupp.supported ℂ ℂ {x | ∃ ε, GaugeAnalysis.IsCanonicalParity d ε ∧ ε x = p})

end OrientationData

end InstantonFloer.Admissible
