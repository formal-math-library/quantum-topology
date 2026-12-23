/-
The Euler class of an oriented real vector bundle, in singular cohomology with integer
coefficients.
-/
import Canon.AlgebraicTopology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.BundleSection
import Canon.Lemmas.RelativeCohomology.OrientationLine

/-!
# The Euler class of an oriented real vector bundle

Let `E` be a real vector bundle of rank `n` over `B` with oriented fibres, `E₀` its deleted
space.  An orientation of an `n`-dimensional real vector space `V` determines a generator of
`H^n(V, V ∖ 0; ℤ)`: the pull-back, along a linear isomorphism `V → ℝ^n` that carries the orientation
to the standard one, of the generator of `H^n(ℝ^n, ℝ^n ∖ 0; ℤ)` with the value `1` on the cube
`[-1, 1]^n`.  The fundamental class, or Thom class, of the bundle is the class `u` of
`H^n(E, E₀; ℤ)` whose restriction to every fibre pair is the generator determined by the
orientation of the fibre, and the Euler class is the class of `H^n(B; ℤ)` that the projection pulls
back to the restriction of `u` to `E`.

That an oriented bundle has exactly one Thom class is a theorem, which is not proved here, so
the Euler class is given as a relation between the oriented bundle and a cohomology class.

The zero section as a continuous map, with the deformation of the total space onto it, is in
`Canon.Lemmas.RelativeCohomology.BundleSection`.

## Main definitions

* `AlgebraicTopology.relativeCohomology.IsOrientationGenerator`: the generators of
  `H^n(V, V ∖ 0; ℤ)` determined by an orientation of `V`.
* `Bundle.IsIntegralThomClass`: the Thom classes.
* `Bundle.IsIntegralEulerClass`: a class is the Euler class.
-/

universe v

open AlgebraicTopology

namespace AlgebraicTopology.relativeCohomology

/-- A class `c` of `H^n(V, V ∖ 0; ℤ)` is the **generator determined by the orientation** `o` of
the real vector space `V`: its value is `1` on a cube around the origin with the orientation `o`.
That is, `c` is the pull-back, along a linear isomorphism `φ : V → ℝ^n` that carries `o` to the
standard orientation of `ℝ^n`, the one of the standard basis, of the generator
`(-1)^(n(n+1)/2) e_n` of `H^n(ℝ^n, ℝ^n ∖ 0; ℤ)`: the canonical generator `e_n` takes the value
`(-1)^(n(n+1)/2)` on the cube `[-1, 1]^n`. -/
def IsOrientationGenerator {V : Type} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    (n : ℕ) (o : Orientation ℝ V (Fin n)) (c : relativeCohomology ℤ V ℤ ({0}ᶜ : Set V) n) :
    Prop :=
  ∃ φ : V ≃L[ℝ] (Fin n → ℝ),
    Orientation.map (Fin n) φ.toLinearEquiv o = (Pi.basisFun ℝ (Fin n)).orientation ∧
      c = map ℤ ℤ n (⟨φ, φ.continuous⟩ : C(V, Fin n → ℝ)) φ.mapsTo_compl_zero
        ((-1 : ℤ) ^ (n * (n + 1) / 2) • euclideanGenerator ℤ n)

end AlgebraicTopology.relativeCohomology

namespace Bundle

variable {B : Type} [TopologicalSpace B]

/-- A class `u` of `H^n(E, E₀; ℤ)` is a **fundamental class**, or **Thom class**, of the real
vector bundle `E` of rank `n` with the orientations `o b` of its fibres: for every point `b` of
the base, the restriction of `u` to the fibre pair `(E_b, E_b ∖ 0)` is the generator determined
by the orientation `o b`. -/
def IsIntegralThomClass (n : ℕ) (F : Type v) (E : B → Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E] (o : ∀ b, Orientation ℝ (E b) (Fin n))
    (u : relativeCohomology ℤ (TotalSpace F E) ℤ (deletedSpace F E) n) : Prop :=
  ∀ b : B, relativeCohomology.IsOrientationGenerator n (o b)
    (relativeCohomology.map ℤ ℤ n (fiberInclusion F E b) (mapsTo_fiberInclusion F E b) u)

/-- The class `e` of `H^n(B; ℤ)` is the **Euler class** `e(ξ)` of a real vector bundle `E` of
rank `n` over `B` with the orientations `o b` of its fibres, in singular cohomology with integer
coefficients.  The bundle has a fundamental (Thom) class `u` in `H^n(E, E₀; ℤ)`, a class whose
restriction to every fibre pair `(E_b, E_b ∖ 0)` is the generator determined by the orientation
of the fibre, and only one; and the projection `π : E → B` pulls `e` back to the restriction
`u|E` of `u` to `H^n(E; ℤ)`, its image under the map induced by the inclusion of the pair
`(E, ∅)` in `(E, E₀)`.  Here `E₀` is the deleted space, the complement of the zero section.

At most one class is the Euler class of the bundle with given orientations, since `π^*` is
injective, and the Euler class is the pull-back `s^* u` of the Thom class along the zero section
`s : B → E`.  That an oriented bundle has a Thom class, and only one, is a theorem, which is not
part of this definition.  The rank `n = 0`, outside the source's range `n > 0`, is allowed: the
bundle of rank `0` with the positive orientations has the unit class as Euler class.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.326.
See more: Randal-Williams, Characteristic classes and K-theory, §2.1; Cohen, Bundles, Manifolds, and
Homotopy, Definition 6.5; Freed, Bordism: old and new, Definition 8.45
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.204.
See more: Randal-Williams, Characteristic classes and K-theory, §2.1; Cohen, Bundles, Manifolds, and
Homotopy, Definition 6.5; Freed, Bordism: old and new, Definition 8.45
Convention: a relation, Thom classes not constructed; the fibre generator, `(-1)^(n(n+1)/2) φ^* e_n` for `φ` oriented onto `ℝ^n`, is the usual one, with the value `1` on a positive simplex or cube round `0` (`1` on the anticlockwise square); fibrewise orientations; `n = 0` valid. -/
def IsIntegralEulerClass (n : ℕ) (F : Type v) (E : B → Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E] (o : ∀ b, Orientation ℝ (E b) (Fin n))
    (e : relativeCohomology ℤ B ℤ ∅ n) : Prop :=
  ∃ u : relativeCohomology ℤ (TotalSpace F E) ℤ (deletedSpace F E) n,
    IsIntegralThomClass n F E o u ∧ (∀ v, IsIntegralThomClass n F E o v → v = u) ∧
      relativeCohomology.map ℤ ℤ n (projection F E) (Set.mapsTo_empty _ _) e =
        relativeCohomology.map ℤ ℤ n (ContinuousMap.id _) (Set.mapsTo_empty _ _) u

end Bundle
