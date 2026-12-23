/-
Tests for the state space of a closed oriented manifold in the gauge theory with finite gauge
group twisted by a cocycle, and for its hermitian form.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Canon.Bordism.Witnesses.Interval
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Bordism.PointFundamentalCycle
import Canon.Lemmas.FiniteGauge.AmplitudeDegree
import Canon.Lemmas.FiniteGauge.GaugeFixedPoint
import Canon.Lemmas.FiniteGauge.SurfaceStateSpace

/-!
# Tests for `FiniteGauge.StateSpace` and `StateSpace.IsInner`

The state space is defined for a finite group, a closed oriented manifold of every dimension
`d` and a cocycle of degree `d + 1`; it is a hermitian space.  The first sections hold in every
dimension; then come the point, and the surfaces.

* The laws of a state: it vanishes off the fundamental cycles, in particular on the chains that
  are not cycles; a gauge transformation multiplies it by the value of the prism cochain, a
  change of the cycle by the boundary of a chain by the value of the cochain of the path
  transport on the chain.  Its modulus is gauge invariant, it vanishes on a path transport that
  a gauge transformation fixes with a phase other than `1` (the line of such a bundle is zero),
  and it is fixed by its values on one fundamental cycle.
* The untwisted theory, in every dimension: for the trivial cocycle a state takes the same
  value on gauge equivalent path transports and on all fundamental cycles; every function of
  the path transports which is invariant under gauge transformations is the restriction of a
  state to the fundamental cycles, and no other function is; the hermitian form is the `L²`
  product of such functions for the measure `1 / #Aut`.
* The empty manifold: one path transport, one chain, and a state space of dimension one in
  every dimension and for every cocycle.
* The manifold with the opposite orientation: `(J f) τ y = conj (f τ (-y))` is a conjugate
  linear bijection onto its state space, which carries the hermitian form to its conjugate.
* The integral over bundles: on a simply connected space it is the value on the trivial path
  transport divided by the order of the group, so the volume of the space of bundles is
  `1 / |G|`; with the gauge fixed everywhere it is the sum over the path transports.
* The hermitian form: it exists on every closed oriented manifold and is fixed by the relation,
  conjugate symmetric, positive; the form of `ℂ` on the empty manifold, where the form with the
  conjugation on the second state fails; `conj (f τ y) * f' τ y / |G|` on a simply connected
  manifold.  On a path connected manifold it is `1 / |G|` times the sum over the homomorphisms
  from the fundamental group, and the sum over one homomorphism in each conjugacy class of the
  integrand divided by the order of the centraliser of its image: a class of bundles counts
  with the inverse of the number of its automorphisms, and the volume of the flat bundles is
  `#Hom(π₁(S), G) / |G|`.
* The hermitian space, in every dimension: its inner product is the form of
  `StateSpace.IsInner`, and the only one; it is definite, and the norm square of a state is the
  sum of `|f τ y|² / #Aut τ` over the classes of bundles, `|f τ y|² / |G|` on a simply
  connected manifold, where the inner product is also `1 / |G|` times the integral over the
  bundles with the gauge fixed at a point; the space has finite dimension, at most the number
  of the classes of bundles, and is complete.
* The untwisted theory on a connected manifold of any dimension, in terms of the fundamental
  group: a state is a function of the conjugacy class of the holonomy; the states are exactly
  the conjugation invariant functions of the homomorphisms from `π₁(S, x)` to `G`, and the
  dimension of the state space is the number of the conjugacy classes of homomorphisms.
* Dimension zero, the point: a cocycle of degree one is a homomorphism `α` to the circle, the
  point has one bundle, and the automorphism `g` acts on its line by `α g`.  For the trivial
  homomorphism the state space of the point is `ℂ` with the form `conj z * z' / |G|`; for a
  homomorphism that is not trivial, as the sign of the group of two elements, it is zero.
* The cochains: the cochain of a path transport and a cocycle is a singular cocycle; the prism
  cochain bounds its change under a gauge transformation, so the two laws of a state agree;
  the prism cochain in dimensions one and two, term by term.
* Simply connected manifolds: a state is fixed by its values on the trivial path transport,
  and the indicator function of the trivial path transport is not a state.  Stokes' theorem:
  if the cochain of a path transport is the coboundary of a singular cochain `β`, the values
  of a state on the fundamental cycles are one multiple of the values of `β`.
* Dimension two: the states of a surface are the functions with the explicit prism formula
  for three arguments.  The sphere `S²` has the state space `ℂ` for every `3`-cocycle, with the
  form `conj (f τ y) * f' τ y / |G|` at the trivial path transport, and its vacuum has the norm
  square `1 / |G|`.  The torus `ℝ² / ℤ²` has two linearly independent states for the trivial
  cocycle and a group with more than one element, `|A|²` states for a finite commutative group
  `A`, and eight states for the symmetric group on three letters, where the state `1` has the
  norm square `18 / 6 = 3`.
* The twist: where `α (g, g⁻¹, g) ≠ 1`, a simply connected surface has a state which is `1` at
  the trivial path transport and not `1` at a gauge transform of it; so for the cocycle
  `exp (i π a b c)` of the group `ℤ / 2`, on the sphere among others.
* Every closed oriented surface: the line of a bundle has dimension one when the automorphisms
  of the bundle act trivially on it; the state space of a disjoint union is the tensor product,
  with the product of the forms; orientation-preserving diffeomorphisms act by isometries; and
  the state space is the space of the invariant sections of
  `FiniteGauge.transgressionLineBundle` of a triangulation.
-/

namespace FiniteGauge

open AlgebraicTopology BordismB SingularSimplex CategoryTheory Simplicial Opposite
open MonoidalCategory groupCohomology
open scoped ComplexConjugate Manifold

variable {G : Type*} [Group G]

namespace StateSpace

section Laws

variable [Finite G]

variable {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S : ClosedOrientedManifold d}

/-- A state vanishes on the chains that are not fundamental cycles. -/
theorem apply_of_not_isFundamentalCycle (f : StateSpace α hα S) (τ : PathTransport S.carrier G)
    {y : singularChain S.carrier d} (hy : ¬ Manifold.IsFundamentalCycle S.orientation y) :
    f τ y = 0 :=
  f.2.1 τ y hy

/-- A state vanishes on the chains that are not cycles: a closed manifold has no boundary, so
its fundamental cycles are cycles. -/
theorem apply_eq_zero_of_boundary_ne_zero (f : StateSpace α hα S) (τ : PathTransport S.carrier G)
    {y : singularChain S.carrier d} (hy : singularChainBoundary S.carrier d y ≠ 0) : f τ y = 0 :=
  apply_of_not_isFundamentalCycle f τ fun h => hy h.boundary_eq_zero

/-- A state is multiplied by the value of the prism cochain under a gauge transformation. -/
theorem apply_gauge (f : StateSpace α hα S) (τ : PathTransport S.carrier G) (h : S.carrier → G)
    {y : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y) :
    f (τ.gauge h) y = (chainPhase (τ.prism α h) y : ℂ) * f τ y :=
  f.2.2.1 τ h y hy

/-- A state is multiplied by the value of the cochain of the path transport on a chain `a` of
dimension `d + 1` when the fundamental cycle changes by the boundary of `a`. -/
theorem apply_of_boundary_eq_sub (f : StateSpace α hα S) (τ : PathTransport S.carrier G)
    {y y' : singularChain S.carrier d} {a : singularChain S.carrier (d + 1)}
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (ha : singularChainBoundary S.carrier (d + 1) a = y' - y) :
    f τ y' = (chainPhase (τ.cochain α) a : ℂ) * f τ y := by
  have h := f.2.2.2 τ y a hy
  rwa [ha, add_sub_cancel] at h

/-- Two states with the same values are equal. -/
theorem ext {f g : StateSpace α hα S} (h : ∀ τ y, f τ y = g τ y) : f = g :=
  Subtype.ext (funext fun τ => funext fun y => h τ y)

/-- States are added pointwise. -/
theorem add_apply (f g : StateSpace α hα S) (τ : PathTransport S.carrier G)
    (y : singularChain S.carrier d) : (f + g) τ y = f τ y + g τ y :=
  rfl

/-- States are multiplied by complex numbers pointwise. -/
theorem smul_apply (c : ℂ) (f : StateSpace α hα S) (τ : PathTransport S.carrier G)
    (y : singularChain S.carrier d) : (c • f) τ y = c * f τ y :=
  rfl

/-- The zero state vanishes everywhere. -/
theorem zero_apply (τ : PathTransport S.carrier G) (y : singularChain S.carrier d) :
    (0 : StateSpace α hα S) τ y = 0 :=
  rfl

/-- The modulus of a state is invariant under gauge transformations: the phases have modulus
one, so the modulus is a function of the isomorphism class of the bundle. -/
theorem norm_apply_gauge (f : StateSpace α hα S) (τ : PathTransport S.carrier G)
    (h : S.carrier → G) (y : singularChain S.carrier d) : ‖f (τ.gauge h) y‖ = ‖f τ y‖ := by
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · rw [apply_gauge f τ h hy, norm_mul, Circle.norm_coe, one_mul]
  · rw [apply_of_not_isFundamentalCycle f _ hy, apply_of_not_isFundamentalCycle f _ hy]

/-- The line of a bundle may be zero: a state vanishes on a path transport that some gauge
transformation fixes with a phase different from `1`. -/
theorem apply_eq_zero_of_chainPhase_ne_one (f : StateSpace α hα S) {τ : PathTransport S.carrier G}
    {h : S.carrier → G} (hτ : τ.gauge h = τ) {y : singularChain S.carrier d}
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hne : chainPhase (τ.prism α h) y ≠ 1) : f τ y = 0 := by
  have h1 := apply_gauge f τ h hy
  rw [hτ] at h1
  by_contra h0
  have h2 : ((chainPhase (τ.prism α h) y : Circle) : ℂ) = 1 := by
    have h3 : ((chainPhase (τ.prism α h) y : Circle) : ℂ) * f τ y = 1 * f τ y := by
      rw [one_mul]
      exact h1.symm
    exact mul_right_cancel₀ h0 h3
  exact hne (Circle.ext (by rw [h2, Circle.coe_one]))

/-- A state is fixed by its values on one fundamental cycle: every closed oriented manifold
has fundamental cycles, and they differ by boundaries. -/
theorem eq_of_forall_apply_eq {y₀ : singularChain S.carrier d}
    (hy₀ : Manifold.IsFundamentalCycle S.orientation y₀) {f g : StateSpace α hα S}
    (h : ∀ τ, f τ y₀ = g τ y₀) : f = g := by
  refine ext fun τ y => ?_
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy₀ hy
    rw [apply_of_boundary_eq_sub f τ hy₀ ha, apply_of_boundary_eq_sub g τ hy₀ ha, h]
  · rw [apply_of_not_isFundamentalCycle f τ hy, apply_of_not_isFundamentalCycle g τ hy]

end Laws

section Untwisted

variable [Finite G]

variable {d : ℕ} {S : ClosedOrientedManifold d}

/-- **The untwisted theory**: a state of the theory with the trivial cocycle takes the same
value on gauge equivalent path transports, so it is a function of the isomorphism class of the
flat bundle. -/
theorem apply_gauge_of_one
    (f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S)
    (τ : PathTransport S.carrier G) (h : S.carrier → G) (y : singularChain S.carrier d) :
    f (τ.gauge h) y = f τ y := by
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · rw [apply_gauge f τ h hy, PathTransport.prism_one, chainPhase_zero_left, Circle.coe_one,
      one_mul]
  · rw [apply_of_not_isFundamentalCycle f _ hy, apply_of_not_isFundamentalCycle f _ hy]

/-- In the untwisted theory a state takes the same value on all fundamental cycles. -/
theorem apply_eq_apply_of_one
    (f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S)
    (τ : PathTransport S.carrier G) {y y' : singularChain S.carrier d}
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S.orientation y') : f τ y' = f τ y := by
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy hy'
  rw [apply_of_boundary_eq_sub f τ hy ha, PathTransport.cochain_one, chainPhase_zero_left,
    Circle.coe_one, one_mul]

/-- **The state space of the untwisted theory contains the functions of the flat bundles**:
every function of the path transports which is invariant under gauge transformations is the
restriction of a state to any fundamental cycle. -/
theorem exists_apply_eq_of_one (F : PathTransport S.carrier G → ℂ)
    (hF : ∀ (τ : PathTransport S.carrier G) (h : S.carrier → G), F (τ.gauge h) = F τ) :
    ∃ f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S,
      ∀ τ y, Manifold.IsFundamentalCycle S.orientation y → f τ y = F τ := by
  classical
  refine ⟨⟨fun τ y => if Manifold.IsFundamentalCycle S.orientation y then F τ else 0,
    fun τ y hy => if_neg hy, fun τ h y hy => ?_, fun τ y a hy => ?_⟩, fun τ y hy => if_pos hy⟩
  · simp only [if_pos hy]
    rw [PathTransport.prism_one, chainPhase_zero_left, Circle.coe_one, one_mul, hF]
  · simp only [if_pos hy, if_pos (hy.add_singularChainBoundary a rfl)]
    rw [PathTransport.cochain_one, chainPhase_zero_left, Circle.coe_one, one_mul]

/-- A function of the path transports which is not invariant under gauge transformations is
not the restriction of a state of the untwisted theory to a fundamental cycle. -/
theorem not_exists_apply_eq_of_one {F : PathTransport S.carrier G → ℂ}
    {τ : PathTransport S.carrier G} {h : S.carrier → G} (hF : F (τ.gauge h) ≠ F τ)
    {y : singularChain S.carrier d} :
    ¬ ∃ f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S,
      ∀ τ, f τ y = F τ := by
  rintro ⟨f, hf⟩
  exact hF (by rw [← hf, ← hf, apply_gauge_of_one])

/-- **The hermitian form of the untwisted theory is the `L²` product of the functions of the
flat bundles**, for the measure which gives a bundle the mass `1 / #Aut`: on two states whose
restrictions to a fundamental cycle are `F` and `F'` it is the integral of `conj F * F'`. -/
theorem IsInner.apply_of_one
    {B : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S →
      StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S → ℂ}
    (hB : IsInner B) {y : singularChain S.carrier d}
    (hy : Manifold.IsFundamentalCycle S.orientation y) {F F' : PathTransport S.carrier G → ℂ}
    {f f' : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S}
    (hf : ∀ τ, f τ y = F τ) (hf' : ∀ τ, f' τ y = F' τ) :
    B f f' = bundleIntegral ∅ Set.univ fun τ => conj (F τ) * F' τ := by
  rw [hB y hy f f']
  congr 1
  funext τ
  rw [hf, hf']

end Untwisted

section Empty

variable [Finite G]

variable {d : ℕ} (α : (Fin (d + 1) → G) → Circle)
  (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (S : ClosedOrientedManifold d)
  [IsEmpty S.carrier]

/-- A manifold without points has no singular simplices. -/
theorem isEmpty_simplex_of_isEmpty (n : ℕ) :
    IsEmpty ((TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋n⦌) :=
  ⟨fun s => isEmptyElim (toMap s (stdSimplex.vertex 0))⟩

variable {S} in
/-- The only singular chain of a manifold without points is the zero chain. -/
theorem eq_zero_of_isEmpty {n : ℕ} (y : singularChain S.carrier n) : y = 0 :=
  have := isEmpty_simplex_of_isEmpty S n
  Subsingleton.elim _ _

variable {S} in
/-- The zero chain is a fundamental cycle of a manifold without points. -/
theorem isFundamentalCycle_of_isEmpty (y : singularChain S.carrier d) :
    Manifold.IsFundamentalCycle S.orientation y := by
  refine ⟨finrank_euclideanSpace_fin, ?_, fun x => isEmptyElim x⟩
  rw [eq_zero_of_isEmpty y, map_zero]
  exact Submodule.zero_mem _

/-- The state space of a manifold without points contains the constant functions. -/
theorem exists_apply_eq_of_isEmpty (c : ℂ) : ∃ f : StateSpace α hα S, ∀ τ y, f τ y = c := by
  refine ⟨⟨fun _ _ => c, fun τ y hy => (hy (isFundamentalCycle_of_isEmpty y)).elim,
    fun τ h y _ => ?_, fun τ y a _ => ?_⟩, fun _ _ => rfl⟩
  · rw [eq_zero_of_isEmpty y, chainPhase_zero_right, Circle.coe_one, one_mul]
  · rw [eq_zero_of_isEmpty a, chainPhase_zero_right, Circle.coe_one, one_mul]

variable {α hα S} in
/-- A state of a manifold without points is a constant function: the manifold has one path
transport and one chain. -/
theorem apply_eq_apply_of_isEmpty (f : StateSpace α hα S) (τ τ' : PathTransport S.carrier G)
    (y y' : singularChain S.carrier d) : f τ y = f τ' y' := by
  have hτ : τ = τ' := PathTransport.ext' fun {x} => isEmptyElim x
  rw [hτ, eq_zero_of_isEmpty y, eq_zero_of_isEmpty y']

/-- The state space of a manifold without points has dimension one, in every dimension and for
every cocycle. -/
theorem finrank_of_isEmpty : Module.finrank ℂ (StateSpace α hα S) = 1 := by
  obtain ⟨f₁, hf₁⟩ := exists_apply_eq_of_isEmpty (G := G) α hα S 1
  refine finrank_eq_one f₁ (fun h => ?_) fun g => ?_
  · have := hf₁ (PathTransport.trivial _ G) 0
    rw [h, zero_apply] at this
    exact zero_ne_one this
  · refine ⟨g (PathTransport.trivial _ G) 0, ext fun τ y => ?_⟩
    rw [smul_apply, hf₁, mul_one]
    exact apply_eq_apply_of_isEmpty g _ _ _ _

/-- **The empty manifold has the state space `ℂ`**: the state space of the empty manifold, the
unit for disjoint unions, has dimension one. -/
theorem finrank_empty :
    Module.finrank ℂ (StateSpace α hα (ClosedOrientedManifold.empty d)) = 1 :=
  finrank_of_isEmpty α hα _

/-- The unit object of the bordism category, the empty manifold, has the state space `ℂ`. -/
theorem finrank_tensorUnit :
    Module.finrank ℂ (StateSpace α hα (𝟙_ (ClosedOrientedManifold d))) = 1 := by
  rw [ClosedOrientedManifold.tensorUnit_eq]
  exact finrank_empty α hα

end Empty

section Reverse

variable [Finite G]

variable {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S : ClosedOrientedManifold d}

variable (S) in
/-- The fundamental cycles of the manifold with the opposite orientation are the negatives of
the fundamental cycles of the manifold. -/
theorem isFundamentalCycle_reverse_iff (y : singularChain S.carrier d) :
    Manifold.IsFundamentalCycle S.reverse.orientation y ↔
      Manifold.IsFundamentalCycle S.orientation (-y) := by
  constructor
  · intro h
    have h1 : Manifold.IsFundamentalCycle (-(-S.orientation)) (-y) :=
      Manifold.IsFundamentalCycle.neg (o := -S.orientation) h
    rwa [Manifold.Orientation.neg_neg] at h1
  · intro h
    have h1 : Manifold.IsFundamentalCycle (-S.orientation) (- -y) := h.neg
    rwa [neg_neg] at h1

/-- The conjugate of a circle-valued phase on the negative of a chain is the phase itself. -/
theorem conj_chainPhase_neg {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : singularCochain X (Additive Circle) n) (z : singularChain X n) :
    conj (chainPhase φ (-z) : ℂ) = chainPhase φ z := by
  rw [chainPhase_neg_right, Circle.coe_inv_eq_conj, Complex.conj_conj]

/-- A state of the manifold with the opposite orientation vanishes on the chains whose
negatives are not fundamental cycles of the manifold. -/
theorem apply_reverse_of_not_isFundamentalCycle (g : StateSpace α hα S.reverse)
    (τ : PathTransport S.carrier G) {y : singularChain S.carrier d}
    (hy : ¬ Manifold.IsFundamentalCycle S.orientation (-y)) : g τ y = 0 :=
  g.2.1 τ y fun h => hy ((isFundamentalCycle_reverse_iff S y).1 h)

/-- The gauge law for a state of the manifold with the opposite orientation. -/
theorem apply_reverse_gauge (g : StateSpace α hα S.reverse) (τ : PathTransport S.carrier G)
    (h : S.carrier → G) {y : singularChain S.carrier d}
    (hy : Manifold.IsFundamentalCycle S.orientation (-y)) :
    g (τ.gauge h) y = (chainPhase (τ.prism α h) y : ℂ) * g τ y :=
  g.2.2.1 τ h y ((isFundamentalCycle_reverse_iff S y).2 hy)

/-- The boundary law for a state of the manifold with the opposite orientation. -/
theorem apply_reverse_of_boundary_eq_sub (g : StateSpace α hα S.reverse)
    (τ : PathTransport S.carrier G) {y y' : singularChain S.carrier d}
    {a : singularChain S.carrier (d + 1)}
    (hy : Manifold.IsFundamentalCycle S.orientation (-y))
    (ha : singularChainBoundary S.carrier (d + 1) a = y' - y) :
    g τ y' = (chainPhase (τ.cochain α) a : ℂ) * g τ y := by
  have h : g τ (HAdd.hAdd (β := singularChain S.carrier d) y
      (singularChainBoundary S.carrier (d + 1) a)) = (chainPhase (τ.cochain α) a : ℂ) * g τ y :=
    g.2.2.2 τ y a ((isFundamentalCycle_reverse_iff S y).2 hy)
  rwa [ha, add_sub_cancel] at h

/-- **Every state has a conjugate**, a state of the manifold with the opposite orientation, for
the same cocycle `α`: its value at `(τ, y)` is the conjugate of the value of the state at
`(τ, -y)`. -/
theorem exists_apply_eq_conj_neg (f : StateSpace α hα S) :
    ∃ g : StateSpace α hα S.reverse, ∀ (τ : PathTransport S.carrier G)
      (y : singularChain S.carrier d), g τ y = conj (f τ (-y)) := by
  have key : ∀ y : singularChain S.carrier d,
      Manifold.IsFundamentalCycle S.reverse.orientation y →
      Manifold.IsFundamentalCycle S.orientation (-y) := fun y =>
    (isFundamentalCycle_reverse_iff S y).1
  refine ⟨⟨fun (τ : PathTransport S.carrier G) (y : singularChain S.carrier d) =>
      conj (f τ (-y)),
    fun (τ : PathTransport S.carrier G) (y : singularChain S.carrier d) hy => ?_,
    fun (τ : PathTransport S.carrier G) (h : S.carrier → G)
      (y : singularChain S.carrier d) hy => ?_,
    fun (τ : PathTransport S.carrier G) (y : singularChain S.carrier d)
      (a : singularChain S.carrier (d + 1)) hy => ?_⟩, fun τ y => rfl⟩
  · change conj (f τ (-y)) = 0
    rw [apply_of_not_isFundamentalCycle f τ
      fun h => hy ((isFundamentalCycle_reverse_iff S y).2 h), map_zero]
  · change conj (f (τ.gauge h) (-y)) = (chainPhase (τ.prism α h) y : ℂ) * conj (f τ (-y))
    rw [apply_gauge f τ h (key y hy), map_mul, conj_chainPhase_neg]
  · change conj (f τ (-(HAdd.hAdd (β := singularChain S.carrier d) y
      (singularChainBoundary S.carrier (d + 1) a)))) =
      (chainPhase (τ.cochain α) a : ℂ) * conj (f τ (-y))
    have ha : singularChainBoundary S.carrier (d + 1) (-a) =
        -(HAdd.hAdd (β := singularChain S.carrier d) y
          (singularChainBoundary S.carrier (d + 1) a)) - -y := by
      rw [map_neg]
      abel
    rw [apply_of_boundary_eq_sub f τ (key y hy) ha, map_mul, conj_chainPhase_neg]

/-- **Every state of the manifold with the opposite orientation is a conjugate**: conjugation
is onto. -/
theorem exists_apply_reverse_eq_conj_neg (g : StateSpace α hα S.reverse) :
    ∃ f : StateSpace α hα S, ∀ (τ : PathTransport S.carrier G) (y : singularChain S.carrier d),
      g τ y = conj (f τ (-y)) := by
  have key : ∀ y : singularChain S.carrier d, Manifold.IsFundamentalCycle S.orientation y →
      Manifold.IsFundamentalCycle S.orientation (- -y) := fun y hy => by rwa [neg_neg]
  refine ⟨⟨fun τ y => conj (g τ (-y)), fun τ y hy => ?_, fun τ h y hy => ?_,
    fun τ y a hy => ?_⟩, fun τ y => ?_⟩
  · change conj (g τ (-y)) = 0
    rw [apply_reverse_of_not_isFundamentalCycle g τ (by rwa [neg_neg]), map_zero]
  · change conj (g (τ.gauge h) (-y)) = (chainPhase (τ.prism α h) y : ℂ) * conj (g τ (-y))
    rw [apply_reverse_gauge g τ h (key y hy), map_mul, conj_chainPhase_neg]
  · change conj (g τ (-(HAdd.hAdd (β := singularChain S.carrier d) y
      (singularChainBoundary S.carrier (d + 1) a)))) =
      (chainPhase (τ.cochain α) a : ℂ) * conj (g τ (-y))
    have ha : singularChainBoundary S.carrier (d + 1) (-a) =
        -(HAdd.hAdd (β := singularChain S.carrier d) y
          (singularChainBoundary S.carrier (d + 1) a)) - -y := by
      rw [map_neg]
      abel
    rw [apply_reverse_of_boundary_eq_sub g τ (key y hy) ha, map_mul, conj_chainPhase_neg]
  · change g τ y = conj (conj (g τ (- -y)))
    rw [neg_neg, Complex.conj_conj]

/-- **The state space of the manifold with the opposite orientation is the conjugate space**:
conjugation, `(J f) τ y = conj (f τ (-y))`, is a conjugate linear bijection between the state
spaces of a closed oriented manifold and of the manifold with the opposite orientation. -/
theorem exists_conj_linearEquiv :
    ∃ J : StateSpace α hα S ≃ₛₗ[starRingEnd ℂ] StateSpace α hα S.reverse,
      ∀ (f : StateSpace α hα S) (τ : PathTransport S.carrier G) (y : singularChain S.carrier d),
        J f τ y = conj (f τ (-y)) := by
  have hJ : ∀ f : StateSpace α hα S, ∀ (τ : PathTransport S.carrier G)
      (y : singularChain S.carrier d), (exists_apply_eq_conj_neg f).choose τ y =
        conj (f τ (-y)) := fun f => (exists_apply_eq_conj_neg f).choose_spec
  have hK : ∀ g : StateSpace α hα S.reverse, ∀ (τ : PathTransport S.carrier G)
      (y : singularChain S.carrier d), g τ y =
        conj ((exists_apply_reverse_eq_conj_neg g).choose τ (-y)) := fun g =>
    (exists_apply_reverse_eq_conj_neg g).choose_spec
  refine ⟨{ toFun := fun f => (exists_apply_eq_conj_neg f).choose
            map_add' := fun f f' => ext
              fun (τ : PathTransport S.carrier G) (y : singularChain S.carrier d) => ?_
            map_smul' := fun c f => ext
              fun (τ : PathTransport S.carrier G) (y : singularChain S.carrier d) => ?_
            invFun := fun g => (exists_apply_reverse_eq_conj_neg g).choose
            left_inv := fun f => ext fun τ y => ?_
            right_inv := fun g => ext
              fun (τ : PathTransport S.carrier G) (y : singularChain S.carrier d) => ?_ },
    fun f τ y => hJ f τ y⟩
  · change (exists_apply_eq_conj_neg (f + f')).choose τ y =
      (exists_apply_eq_conj_neg f).choose τ y + (exists_apply_eq_conj_neg f').choose τ y
    rw [hJ, hJ, hJ, add_apply, map_add]
  · change (exists_apply_eq_conj_neg (c • f)).choose τ y =
      conj c * (exists_apply_eq_conj_neg f).choose τ y
    rw [hJ, hJ, smul_apply, map_mul]
  · apply (starRingEnd ℂ).injective
    have h1 := hK (exists_apply_eq_conj_neg f).choose τ (-y)
    rw [neg_neg, hJ, neg_neg] at h1
    exact h1.symm
  · change (exists_apply_eq_conj_neg (exists_apply_reverse_eq_conj_neg g).choose).choose τ y =
      g τ y
    rw [hJ, ← hK]

/-- **Conjugation carries the hermitian form to its conjugate**: if `g`, `g'` are the
conjugates of the states `f`, `f'`, the form of the manifold with the opposite orientation on
`g`, `g'` is the form of the manifold on `f'`, `f`. -/
theorem IsInner.apply_conj {B : StateSpace α hα S → StateSpace α hα S → ℂ}
    {B' : StateSpace α hα S.reverse → StateSpace α hα S.reverse → ℂ} (hB : IsInner B)
    (hB' : IsInner B') {f f' : StateSpace α hα S} {g g' : StateSpace α hα S.reverse}
    (h : ∀ (τ : PathTransport S.carrier G) (y : singularChain S.carrier d),
      g τ y = conj (f τ (-y)))
    (h' : ∀ (τ : PathTransport S.carrier G) (y : singularChain S.carrier d),
      g' τ y = conj (f' τ (-y)))
    {y : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y) :
    B' g g' = B f' f := by
  have hy' : Manifold.IsFundamentalCycle S.reverse.orientation (-y) :=
    (isFundamentalCycle_reverse_iff S (-y)).2 (by rwa [neg_neg])
  have e : (fun τ : PathTransport S.carrier G => conj (g τ (-y)) * g' τ (-y)) =
      fun τ => conj (f' τ y) * f τ y := by
    funext τ
    rw [h τ (-y), h' τ (-y), neg_neg, Complex.conj_conj, mul_comm]
  exact (hB' (-y) hy' g g').trans ((congrArg (bundleIntegral ∅ Set.univ) e).trans
    (hB y hy f' f).symm)

end Reverse

end StateSpace

section Integral

variable {X : Type} [TopologicalSpace X]

/-- On a space without points there is one flat bundle, without automorphisms other than the
identity: the integral of a function over the bundles is its value. -/
theorem bundleIntegral_of_isEmpty [IsEmpty X] (F : PathTransport X G → ℂ)
    (τ : PathTransport X G) : bundleIntegral (∅ : Set X) Set.univ F = F τ :=
  bundleIntegral_empty_univ_of_isEmpty F τ

/-- **The path transports taken in the classes do not matter**: two families of path
transports that represent the classes give the same sum, for a function which takes the same
value on gauge equivalent path transports. -/
theorem finsum_rep_eq_finsum_rep (B : Set X) (C : Set (PathTransport X G))
    (F : PathTransport X G → ℂ)
    (hF : ∀ (ρ : PathTransport X G) (k : X → G), ρ ∈ C → ρ.gauge k ∈ C → (∀ x ∈ B, k x = 1) →
      F (ρ.gauge k) = F ρ)
    (r r' : Quotient (gaugeSetoid B C) → C) (hr : ∀ c, Quotient.mk (gaugeSetoid B C) (r c) = c)
    (hr' : ∀ c, Quotient.mk (gaugeSetoid B C) (r' c) = c) :
    (∑ᶠ c : Quotient (gaugeSetoid B C), F (r c).1 /
        (Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ (r c).1.gauge k = (r c).1} : ℂ)) =
      ∑ᶠ c : Quotient (gaugeSetoid B C), F (r' c).1 /
        (Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ (r' c).1.gauge k = (r' c).1} : ℂ) :=
  finsum_rep_div_card_eq B C F hF r r' hr hr'

/-- **On a simply connected space there is one flat bundle, with the group `G` of
automorphisms**: the integral over the bundles of a gauge invariant function is its value on
the trivial path transport divided by the order of `G`. -/
theorem bundleIntegral_of_simplyConnectedSpace [SimplyConnectedSpace X]
    (F : PathTransport X G → ℂ) (hF : ∀ (ρ : PathTransport X G) (k : X → G), F (ρ.gauge k) = F ρ) :
    bundleIntegral (∅ : Set X) Set.univ F =
      F (PathTransport.trivial X G) / (Nat.card G : ℂ) :=
  bundleIntegral_empty_univ_of_simplyConnectedSpace F hF

/-- **The volume of the space of flat bundles on a simply connected space is `1 / |G|`.** -/
theorem bundleIntegral_one_of_simplyConnectedSpace [SimplyConnectedSpace X] :
    bundleIntegral (G := G) (∅ : Set X) Set.univ (fun _ => 1) = (Nat.card G : ℂ)⁻¹ :=
  bundleIntegral_empty_univ_one_of_simplyConnectedSpace

/-- With the gauge fixed at all points every path transport is a class of its own, without
automorphisms other than the identity: the integral is the sum over the path transports. -/
theorem bundleIntegral_univ (C : Set (PathTransport X G)) (F : PathTransport X G → ℂ) :
    bundleIntegral (Set.univ : Set X) C F = ∑ᶠ ρ : C, F ρ.1 :=
  bundleIntegral_univ_eq_finsum C F

end Integral

namespace StateSpace

section Inner

variable [Finite G]

variable {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S : ClosedOrientedManifold d}

/-- The hermitian form is fixed as soon as the manifold has a fundamental cycle. -/
theorem IsInner.unique {B B' : StateSpace α hα S → StateSpace α hα S → ℂ} (hB : IsInner B)
    (hB' : IsInner B') {y : singularChain S.carrier d}
    (hy : Manifold.IsFundamentalCycle S.orientation y) : B = B' :=
  funext fun f => funext fun f' => (hB y hy f f').trans (hB' y hy f f').symm

/-- The integrand of the hermitian form is gauge invariant: the phases cancel. -/
theorem conj_apply_gauge_mul (f f' : StateSpace α hα S) (τ : PathTransport S.carrier G)
    (h : S.carrier → G) (y : singularChain S.carrier d) :
    conj (f (τ.gauge h) y) * f' (τ.gauge h) y = conj (f τ y) * f' τ y := by
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · rw [apply_gauge f τ h hy, apply_gauge f' τ h hy, map_mul]
    have h1 : conj (chainPhase (τ.prism α h) y : ℂ) * (chainPhase (τ.prism α h) y : ℂ) = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]
      norm_num
    linear_combination (conj (f τ y) * f' τ y) * h1
  · rw [apply_of_not_isFundamentalCycle f _ hy, apply_of_not_isFundamentalCycle f τ hy, map_zero,
      zero_mul, zero_mul]

/-- The integrand of the hermitian form is the same on all fundamental cycles: the phases of a
boundary cancel. -/
theorem conj_apply_mul_eq (f f' : StateSpace α hα S) (τ : PathTransport S.carrier G)
    {y y' : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S.orientation y') :
    conj (f τ y') * f' τ y' = conj (f τ y) * f' τ y := by
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy hy'
  rw [apply_of_boundary_eq_sub f τ hy ha, apply_of_boundary_eq_sub f' τ hy ha, map_mul]
  have h1 : conj (chainPhase (τ.cochain α) a : ℂ) * (chainPhase (τ.cochain α) a : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]
    norm_num
  linear_combination (conj (f τ y) * f' τ y) * h1

/-- **Every closed oriented manifold has exactly one hermitian form on its state space**, in
every dimension and for every cocycle. -/
theorem existsUnique_isInner (α : (Fin (d + 1) → G) → Circle)
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (S : ClosedOrientedManifold d) :
    ∃! B : StateSpace α hα S → StateSpace α hα S → ℂ, IsInner B := by
  obtain ⟨y₀, hy₀⟩ := S.exists_isFundamentalCycle
  refine ⟨fun f f' => bundleIntegral ∅ Set.univ fun τ => conj (f τ y₀) * f' τ y₀,
    fun y hy f f' => ?_, fun B hB => hB.unique (fun y hy f f' => ?_) hy₀⟩
  · exact congrArg (bundleIntegral ∅ Set.univ)
      (funext fun τ => (conj_apply_mul_eq f f' τ hy₀ hy).symm)
  · exact congrArg (bundleIntegral ∅ Set.univ)
      (funext fun τ => (conj_apply_mul_eq f f' τ hy₀ hy).symm)

/-- **The hermitian form is conjugate symmetric.** -/
theorem IsInner.conj_symm {B : StateSpace α hα S → StateSpace α hα S → ℂ} (hB : IsInner B)
    {y : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (f f' : StateSpace α hα S) : conj (B f f') = B f' f := by
  rw [hB y hy f f', hB y hy f' f]
  unfold bundleIntegral
  refine ((starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective (starRingEnd ℂ).injective
    _).trans (finsum_congr fun c => ?_)
  change conj (conj (f c.out.1 y) * f' c.out.1 y / _) = conj (f' c.out.1 y) * f c.out.1 y / _
  rw [map_div₀, map_mul, Complex.conj_conj, Complex.conj_natCast, mul_comm]

/-- **The hermitian form is positive**: `B f f` is a real number that is not negative. -/
theorem IsInner.nonneg {B : StateSpace α hα S → StateSpace α hα S → ℂ} (hB : IsInner B)
    {y : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (f : StateSpace α hα S) : ∃ r : ℝ, 0 ≤ r ∧ B f f = r := by
  refine ⟨∑ᶠ c : Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ),
    ‖f c.out.1 y‖ ^ 2 / (Nat.card {k : S.carrier → G //
      (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℝ),
    finsum_nonneg fun c => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [hB y hy f f]
  unfold bundleIntegral
  refine (finsum_congr fun c => ?_).trans
    (Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective _).symm
  change conj (f c.out.1 y) * f c.out.1 y / _ = ((‖f c.out.1 y‖ ^ 2 / _ : ℝ) : ℂ)
  rw [Complex.conj_mul']
  push_cast
  rfl

/-- **The hermitian form of a manifold without points is that of `ℂ`**:
`B f f' = conj (f τ 0) * f' τ 0`. -/
theorem IsInner.apply_of_isEmpty [IsEmpty S.carrier]
    {B : StateSpace α hα S → StateSpace α hα S → ℂ} (hB : IsInner B) (f f' : StateSpace α hα S)
    (τ : PathTransport S.carrier G) : B f f' = conj (f τ 0) * f' τ 0 := by
  rw [hB 0 (isFundamentalCycle_of_isEmpty 0) f f', bundleIntegral_of_isEmpty _ τ]

/-- A manifold without points has a hermitian form, the form `conj (f τ 0) * f' τ 0`. -/
theorem isInner_of_isEmpty [IsEmpty S.carrier] :
    IsInner fun f f' : StateSpace α hα S =>
      conj (f (PathTransport.trivial S.carrier G) 0) * f' (PathTransport.trivial S.carrier G) 0 :=
  fun y _ f f' => by
    rw [bundleIntegral_of_isEmpty _ (PathTransport.trivial S.carrier G), eq_zero_of_isEmpty y]

/-- The form with the conjugation on the second state is not the hermitian form of a manifold
without points: on the states with the values `i` and `1` it would be `i`, not `-i`. -/
theorem not_isInner_conj_right [IsEmpty S.carrier] :
    ¬ IsInner fun f f' : StateSpace α hα S =>
      f (PathTransport.trivial S.carrier G) 0 *
        conj (f' (PathTransport.trivial S.carrier G) 0) := by
  intro h
  obtain ⟨f, hf⟩ := exists_apply_eq_of_isEmpty α hα S Complex.I
  obtain ⟨f', hf'⟩ := exists_apply_eq_of_isEmpty α hα S 1
  have h1 := h.apply_of_isEmpty f f' (PathTransport.trivial S.carrier G)
  simp only [hf, hf', map_one, mul_one, Complex.conj_I] at h1
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h1
  simp at h2

/-- **The hermitian form of a simply connected manifold**: one bundle, with `|G|`
automorphisms, so `B f f' = conj (f τ y) * f' τ y / |G|` at the trivial path transport `τ`. -/
theorem IsInner.apply_of_simplyConnectedSpace [SimplyConnectedSpace S.carrier]
    {B : StateSpace α hα S → StateSpace α hα S → ℂ} (hB : IsInner B)
    {y : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (f f' : StateSpace α hα S) :
    B f f' = conj (f (PathTransport.trivial S.carrier G) y) *
      f' (PathTransport.trivial S.carrier G) y / (Nat.card G : ℂ) := by
  rw [hB y hy f f', bundleIntegral_of_simplyConnectedSpace _
    fun ρ k => conj_apply_gauge_mul f f' ρ k y]

/-- **Conjugation is an isometry onto the conjugate space**: a conjugate linear bijection `J`
with `(J f) τ y = conj (f τ (-y))` satisfies `B' (J f) (J g) = conj (B f g)` for the hermitian
forms of the manifold and of the manifold with the opposite orientation. -/
theorem IsInner.apply_conj_linearEquiv {B : StateSpace α hα S → StateSpace α hα S → ℂ}
    {B' : StateSpace α hα S.reverse → StateSpace α hα S.reverse → ℂ} (hB : IsInner B)
    (hB' : IsInner B') {J : StateSpace α hα S ≃ₛₗ[starRingEnd ℂ] StateSpace α hα S.reverse}
    (hJ : ∀ (f : StateSpace α hα S) (τ : PathTransport S.carrier G)
      (y : singularChain S.carrier d), J f τ y = conj (f τ (-y)))
    {y : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (f g : StateSpace α hα S) : B' (J f) (J g) = conj (B f g) := by
  rw [hB.apply_conj hB' (hJ f) (hJ g) hy, hB.conj_symm hy]

/-- **The hermitian form as a sum over the homomorphisms of the fundamental group.**  On a path
connected manifold, for a finite group, `B f f' = |G|⁻¹ * ∑ conj (f (τ γ) y) * f' (τ γ) y`, the
sum over all homomorphisms `γ` from the fundamental group to `G`, where `τ γ` is a path
transport with the holonomy `γ`.  A class of bundles with holonomy `γ` has as many homomorphisms
as `γ` has conjugates, `|G| / #Z` for the centraliser `Z` of the image of `γ`, so it counts with
the mass `1 / #Z`, the inverse of the number of its automorphisms, and not with `1 / |G|`. -/
theorem IsInner.apply_eq_finsum_holonomy [PathConnectedSpace S.carrier] (x : S.carrier)
    [Finite (FundamentalGroup S.carrier x →* G)]
    {B : StateSpace α hα S → StateSpace α hα S → ℂ} (hB : IsInner B)
    {y : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (τ : (FundamentalGroup S.carrier x →* G) → PathTransport S.carrier G)
    (hτ : ∀ γ, (τ γ).holonomyHom x = γ) (f f' : StateSpace α hα S) :
    B f f' = (Nat.card G : ℂ)⁻¹ *
      ∑ᶠ γ : FundamentalGroup S.carrier x →* G, conj (f (τ γ) y) * f' (τ γ) y := by
  rw [hB y hy f f']
  exact bundleIntegral_univ_eq_finsum_holonomy x _
    (fun ρ k => conj_apply_gauge_mul f f' ρ k y) τ hτ

end Inner

section Hermitian

variable [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S : ClosedOrientedManifold d}

open scoped InnerProductSpace

/-- **The inner product of the state space is its hermitian form**: on every fundamental cycle
`y` of the manifold, `⟪f, f'⟫ = ∑ conj (f τ y) * f' τ y / #Aut τ`.  So the fundamental cycle on
which the inner product is written does not matter. -/
theorem isInner_inner : IsInner fun f f' : StateSpace α hα S => ⟪f, f'⟫_ℂ := fun _ hy f f' =>
  congrArg (bundleIntegral ∅ Set.univ)
    (funext fun τ => conj_apply_mul_eq f f' τ hy (isFundamentalCycle_stateCycle S))

/-- The inner product of two states, on any fundamental cycle. -/
theorem inner_eq_bundleIntegral {y : singularChain S.carrier d}
    (hy : Manifold.IsFundamentalCycle S.orientation y) (f f' : StateSpace α hα S) :
    ⟪f, f'⟫_ℂ = bundleIntegral ∅ Set.univ fun τ => conj (f τ y) * f' τ y :=
  isInner_inner y hy f f'

/-- A form is the hermitian form of the state space exactly when it is the inner product. -/
theorem isInner_iff_eq_inner (B : StateSpace α hα S → StateSpace α hα S → ℂ) :
    IsInner B ↔ B = fun f f' => ⟪f, f'⟫_ℂ :=
  ⟨fun hB => hB.unique isInner_inner (isFundamentalCycle_stateCycle S),
    fun h => h ▸ isInner_inner⟩

/-- **The hermitian form is definite**, in every dimension: a state `f` with `B f f = 0` is
zero. -/
theorem IsInner.eq_zero_of_apply_self_eq_zero {B : StateSpace α hα S → StateSpace α hα S → ℂ}
    (hB : IsInner B) {f : StateSpace α hα S} (hf : B f f = 0) : f = 0 := by
  rw [(isInner_iff_eq_inner B).1 hB] at hf
  exact inner_self_eq_zero.1 hf

/-- **The norm of a state**: `‖f‖ ^ 2 = ∑ ‖f τ y‖ ^ 2 / #Aut τ`, the sum over the classes of the
path transports under gauge transformations, on any fundamental cycle `y`. -/
theorem norm_sq_eq_finsum {y : singularChain S.carrier d}
    (hy : Manifold.IsFundamentalCycle S.orientation y) (f : StateSpace α hα S) :
    ‖f‖ ^ 2 = ∑ᶠ c : Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ),
      ‖f c.out.1 y‖ ^ 2 / (Nat.card {k : S.carrier → G //
        (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℝ) := by
  have h := inner_eq_bundleIntegral hy f f
  rw [inner_self_eq_norm_sq_to_K] at h
  unfold bundleIntegral at h
  have e : (∑ᶠ c : Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ),
      conj (f c.out.1 y) * f c.out.1 y / (Nat.card {k : S.carrier → G //
        (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℂ)) =
      ((∑ᶠ c : Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ),
        ‖f c.out.1 y‖ ^ 2 / (Nat.card {k : S.carrier → G //
          (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℝ) : ℝ) : ℂ) := by
    refine (finsum_congr fun c => ?_).trans
      (Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective _).symm
    change conj (f c.out.1 y) * f c.out.1 y / _ = ((‖f c.out.1 y‖ ^ 2 / _ : ℝ) : ℂ)
    rw [Complex.conj_mul']
    push_cast
    rfl
  rw [e] at h
  exact Complex.ofReal_injective (by rw [← h, Complex.ofReal_pow]; rfl)

/-- **The norm of a state of a simply connected manifold**: one bundle, with `|G|`
automorphisms, so `‖f‖ ^ 2 = ‖f τ y‖ ^ 2 / |G|` at the trivial path transport `τ`. -/
theorem norm_sq_of_simplyConnectedSpace [SimplyConnectedSpace S.carrier]
    {y : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (f : StateSpace α hα S) :
    ‖f‖ ^ 2 = ‖f (PathTransport.trivial S.carrier G) y‖ ^ 2 / (Nat.card G : ℝ) := by
  have h := isInner_inner.apply_of_simplyConnectedSpace hy f f
  rw [inner_self_eq_norm_sq_to_K, Complex.conj_mul'] at h
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_natCast, ← h]
  rfl

/-- **Fixing the gauge at a point.**  On a simply connected manifold the inner product is the
integral over the flat bundles with the gauge fixed at a point `x`, divided by the order of the
group: with a point chosen in its fibre over `x` alone, the one bundle has no automorphism
other than the identity, and the group acts simply transitively on these choices. -/
theorem inner_eq_bundleIntegral_singleton [SimplyConnectedSpace S.carrier] (x : S.carrier)
    {y : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (f f' : StateSpace α hα S) :
    ⟪f, f'⟫_ℂ =
      (Nat.card G : ℂ)⁻¹ * bundleIntegral {x} Set.univ fun τ => conj (f τ y) * f' τ y := by
  rw [bundleIntegral_singleton_univ_of_simplyConnectedSpace x _
    fun ρ k => conj_apply_gauge_mul f f' ρ k y,
    isInner_inner.apply_of_simplyConnectedSpace hy f f', div_eq_inv_mul]

/-- **The state space has finite dimension**, in every dimension: a state is fixed by its
values on one path transport of each of the finitely many classes of flat bundles, so the
dimension is at most the number of these classes. -/
theorem finrank_le_natCard_classes (α : (Fin (d + 1) → G) → Circle)
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (S : ClosedOrientedManifold d) :
    FiniteDimensional ℂ (StateSpace α hα S) ∧
      Module.finrank ℂ (StateSpace α hα S) ≤
        Nat.card (Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ)) := by
  have := finite_quotient_gaugeSetoid_closedOrientedManifold (G := G) S
  have := Fintype.ofFinite (Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ))
  let ev : StateSpace α hα S →ₗ[ℂ]
      Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ) → ℂ :=
    { toFun := fun f c => f c.out.1 (stateCycle S)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev := (injective_iff_map_eq_zero ev).2 fun f hf =>
    eq_zero_of_forall_out_apply_eq_zero (isFundamentalCycle_stateCycle S) fun c => congrFun hf c
  refine ⟨FiniteDimensional.of_injective ev hev, ?_⟩
  rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card ℂ]
  exact LinearMap.finrank_le_finrank_of_injective hev

/-- **The state space is a Hilbert space**: it is complete. -/
theorem completeSpace (α : (Fin (d + 1) → G) → Circle)
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (S : ClosedOrientedManifold d) :
    CompleteSpace (StateSpace α hα S) :=
  have := (finrank_le_natCard_classes α hα S).1
  FiniteDimensional.complete ℂ _

end Hermitian

section Holonomy

variable [Finite G]

variable {d : ℕ} {S : ClosedOrientedManifold d}

omit [Finite G] in
/-- The holonomy of a gauge transform, as a homomorphism: the holonomy followed by the inner
automorphism of the inverse of the value of the gauge transformation at the base point. -/
theorem holonomyHom_gauge_eq_conj_comp (τ : PathTransport S.carrier G) (k : S.carrier → G)
    (x : S.carrier) :
    (τ.gauge k).holonomyHom x = (MulAut.conj (k x)⁻¹).toMonoidHom.comp (τ.holonomyHom x) := by
  refine MonoidHom.ext fun c => ?_
  rw [PathTransport.holonomyHom_gauge]
  change _ = (k x)⁻¹ * τ.holonomyHom x c * ((k x)⁻¹)⁻¹
  rw [inv_inv]

/-- **In the untwisted theory a state is a function of the conjugacy class of the holonomy**:
on a connected manifold it takes the same value on two path transports whose holonomies at a
point are conjugate, on any two fundamental cycles. -/
theorem apply_eq_apply_of_holonomyHom_eq_conj_of_one [PathConnectedSpace S.carrier]
    (f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S)
    (x : S.carrier) {τ τ' : PathTransport S.carrier G} {g : G}
    (h : τ'.holonomyHom x = (MulAut.conj g).toMonoidHom.comp (τ.holonomyHom x))
    {y y' : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S.orientation y') : f τ' y' = f τ y := by
  have h1 : τ'.holonomyHom x = (τ.gauge fun _ => g⁻¹).holonomyHom x := by
    rw [holonomyHom_gauge_eq_conj_comp, inv_inv, h]
  obtain ⟨k, hk⟩ := exists_eq_gauge_of_holonomyHom_eq (τ.gauge fun _ => g⁻¹) τ' x h1
  rw [apply_eq_apply_of_one f τ' hy hy', hk, apply_gauge_of_one, apply_gauge_of_one]

/-- **The states of the untwisted theory on a connected manifold are the conjugation invariant
functions of the homomorphisms of the fundamental group.**  For a base point `x` and a function
`F` of the homomorphisms from `π₁(S, x)` to `G` which is invariant under conjugation by the
elements of `G`, there is exactly one state whose value at a path transport, on every
fundamental cycle, is the value of `F` at its holonomy. -/
theorem existsUnique_apply_eq_holonomyHom_of_one [PathConnectedSpace S.carrier] (x : S.carrier)
    (F : (FundamentalGroup S.carrier x →* G) → ℂ)
    (hF : ∀ (g : G) (γ : FundamentalGroup S.carrier x →* G),
      F ((MulAut.conj g).toMonoidHom.comp γ) = F γ) :
    ∃! f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S,
      ∀ τ y, Manifold.IsFundamentalCycle S.orientation y → f τ y = F (τ.holonomyHom x) := by
  obtain ⟨f, hf⟩ := exists_apply_eq_of_one (S := S) (fun τ => F (τ.holonomyHom x))
    fun τ k => by rw [holonomyHom_gauge_eq_conj_comp, hF]
  obtain ⟨y₀, hy₀⟩ := S.exists_isFundamentalCycle
  exact ⟨f, hf, fun f' hf' => eq_of_forall_apply_eq hy₀ fun τ => by
    rw [hf' τ y₀ hy₀, hf τ y₀ hy₀]⟩

/-- **Every state of the untwisted theory on a connected manifold is a conjugation invariant
function of the holonomy**: its value at a path transport, on every fundamental cycle, is the
value at the holonomy of a function of the homomorphisms from `π₁(S, x)` to `G` which is
invariant under conjugation. -/
theorem exists_apply_eq_holonomyHom_of_one [PathConnectedSpace S.carrier] (x : S.carrier)
    (f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S) :
    ∃ F : (FundamentalGroup S.carrier x →* G) → ℂ,
      (∀ (g : G) (γ : FundamentalGroup S.carrier x →* G),
        F ((MulAut.conj g).toMonoidHom.comp γ) = F γ) ∧
      ∀ τ y, Manifold.IsFundamentalCycle S.orientation y → f τ y = F (τ.holonomyHom x) := by
  obtain ⟨y₀, hy₀⟩ := S.exists_isFundamentalCycle
  choose T hT using fun γ : FundamentalGroup S.carrier x →* G =>
    PathTransport.exists_holonomyHom_eq (G := G) x γ
  refine ⟨fun γ => f (T γ) y₀, fun g γ => ?_, fun τ y hy => ?_⟩
  · exact apply_eq_apply_of_holonomyHom_eq_conj_of_one f x (by rw [hT, hT]) hy₀ hy₀
  · refine (apply_eq_apply_of_holonomyHom_eq_conj_of_one f x (g := 1) ?_ hy hy₀).symm
    rw [hT]
    refine MonoidHom.ext fun c => ?_
    change _ = 1 * τ.holonomyHom x c * 1⁻¹
    rw [one_mul, inv_one, mul_one]

/-- A function of the homomorphisms of the fundamental group which is not invariant under
conjugation is not the function of the holonomy of a state of the untwisted theory. -/
theorem not_exists_apply_eq_holonomyHom_of_one [PathConnectedSpace S.carrier] (x : S.carrier)
    {F : (FundamentalGroup S.carrier x →* G) → ℂ} {g : G}
    {γ : FundamentalGroup S.carrier x →* G}
    (hF : F ((MulAut.conj g).toMonoidHom.comp γ) ≠ F γ) :
    ¬ ∃ f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S,
      ∀ τ y, Manifold.IsFundamentalCycle S.orientation y → f τ y = F (τ.holonomyHom x) := by
  rintro ⟨f, hf⟩
  obtain ⟨y₀, hy₀⟩ := S.exists_isFundamentalCycle
  obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq (G := G) x γ
  obtain ⟨τ', hτ'⟩ := PathTransport.exists_holonomyHom_eq (G := G) x
    ((MulAut.conj g).toMonoidHom.comp γ)
  refine hF ?_
  rw [← hτ', ← hf τ' y₀ hy₀, ← hτ, ← hf τ y₀ hy₀]
  exact apply_eq_apply_of_holonomyHom_eq_conj_of_one f x (by rw [hτ', hτ]) hy₀ hy₀

/-- **The state space of the untwisted theory on a connected manifold is the space of the
functions of the conjugacy classes of homomorphisms of the fundamental group**, the functions
on the classes of flat bundles.  If a set `R` of homomorphisms from `π₁(S, x)` to `G` contains
exactly one conjugate of every homomorphism, the values of the states at path transports with
holonomies in `R` identify the state space with the functions on `R`. -/
theorem exists_linearEquiv_fun_of_one [PathConnectedSpace S.carrier] (x : S.carrier)
    (R : Set (FundamentalGroup S.carrier x →* G))
    (hR : ∀ γ : FundamentalGroup S.carrier x →* G,
      ∃! r, r ∈ R ∧ ∃ g : G, r = (MulAut.conj g).toMonoidHom.comp γ) :
    ∃ e : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S ≃ₗ[ℂ]
        (R → ℂ),
      ∀ (f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S)
        (r : R) (τ : PathTransport S.carrier G) (y : singularChain S.carrier d),
        Manifold.IsFundamentalCycle S.orientation y → τ.holonomyHom x = r → e f r = f τ y := by
  obtain ⟨y₀, hy₀⟩ := S.exists_isFundamentalCycle
  choose T hT using fun γ : FundamentalGroup S.carrier x →* G =>
    PathTransport.exists_holonomyHom_eq (G := G) x γ
  let L : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S →ₗ[ℂ]
      (R → ℂ) :=
    { toFun := fun f r => f (T r.1) y₀
      map_add' := fun f f' => funext fun r => add_apply f f' _ _
      map_smul' := fun c f => funext fun r => smul_apply c f _ _ }
  have hconj : ∀ (g g' : G) (γ : FundamentalGroup S.carrier x →* G),
      (MulAut.conj g').toMonoidHom.comp ((MulAut.conj g).toMonoidHom.comp γ) =
        (MulAut.conj (g' * g)).toMonoidHom.comp γ := fun g g' γ =>
    MonoidHom.ext fun c => by
      change g' * (g * γ c * g⁻¹) * g'⁻¹ = g' * g * γ c * (g' * g)⁻¹
      group
  have hone : ∀ γ : FundamentalGroup S.carrier x →* G,
      γ = (MulAut.conj (1 : G)).toMonoidHom.comp γ := fun γ =>
    MonoidHom.ext fun c => by
      change γ c = 1 * γ c * 1⁻¹
      rw [one_mul, inv_one, mul_one]
  have hinj : Function.Injective L := by
    intro f f' h
    refine eq_of_forall_apply_eq hy₀ fun τ => ?_
    obtain ⟨r, ⟨hr, g, hg⟩, -⟩ := hR (τ.holonomyHom x)
    have e1 := apply_eq_apply_of_holonomyHom_eq_conj_of_one f x (τ := τ) (τ' := T r) (g := g)
      (by rw [hT, hg]) hy₀ hy₀
    have e2 := apply_eq_apply_of_holonomyHom_eq_conj_of_one f' x (τ := τ) (τ' := T r) (g := g)
      (by rw [hT, hg]) hy₀ hy₀
    rw [← e1, ← e2]
    exact congrFun h ⟨r, hr⟩
  have hsurj : Function.Surjective L := by
    intro u
    have hrep : ∀ (g : G) (γ : FundamentalGroup S.carrier x →* G),
        (hR ((MulAut.conj g).toMonoidHom.comp γ)).choose = (hR γ).choose := fun g γ => by
      obtain ⟨hmem, g', hg'⟩ := (hR ((MulAut.conj g).toMonoidHom.comp γ)).choose_spec.1
      exact (hR γ).choose_spec.2 _ ⟨hmem, g' * g, hg'.trans (hconj g g' γ)⟩
    obtain ⟨f, hf, -⟩ := existsUnique_apply_eq_holonomyHom_of_one (S := S) x
      (fun γ => u ⟨(hR γ).choose, (hR γ).choose_spec.1.1⟩)
      fun g γ => congrArg u (Subtype.ext (hrep g γ))
    refine ⟨f, funext fun r => ?_⟩
    change f (T r.1) y₀ = u r
    rw [hf _ _ hy₀, hT]
    exact congrArg u (Subtype.ext ((hR r.1).choose_spec.2 r.1 ⟨r.2, 1, hone r.1⟩).symm)
  refine ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, fun f r τ y hy hτ => ?_⟩
  change f (T r.1) y₀ = f τ y
  refine (apply_eq_apply_of_holonomyHom_eq_conj_of_one f x (τ := T r.1) (τ' := τ) (g := 1) ?_
    hy₀ hy).symm
  rw [hτ, hT]
  exact hone r.1

/-- **The number of states of the untwisted theory on a connected manifold** is the number of
the conjugacy classes of homomorphisms of the fundamental group, the number of the classes of
flat bundles: the dimension of the state space is the number of elements of a finite set of
homomorphisms from `π₁(S, x)` to `G` which contains exactly one conjugate of every
homomorphism. -/
theorem finrank_of_one_eq_card [PathConnectedSpace S.carrier] (x : S.carrier)
    (R : Set (FundamentalGroup S.carrier x →* G)) [Finite R]
    (hR : ∀ γ : FundamentalGroup S.carrier x →* G,
      ∃! r, r ∈ R ∧ ∃ g : G, r = (MulAut.conj g).toMonoidHom.comp γ) :
    Module.finrank ℂ
        (StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S) =
      Nat.card R := by
  obtain ⟨e, -⟩ := exists_linearEquiv_fun_of_one (S := S) x R hR
  have := Fintype.ofFinite R
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **The volume of the flat bundles on a connected manifold** is `#Hom(π₁(S), G) / |G|`: in
the untwisted theory this is the norm square of a state which is `1` on every bundle.  (If every
class of bundles counted `1 / |G|` it would be the number of the classes divided by `|G|`, which
is smaller as soon as a homomorphism has a conjugate other than itself.) -/
theorem IsInner.apply_self_of_one_eq_card_div [PathConnectedSpace S.carrier]
    (x : S.carrier) [Finite (FundamentalGroup S.carrier x →* G)]
    {B : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S →
      StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S → ℂ}
    (hB : IsInner B) {y : singularChain S.carrier d}
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    {f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S}
    (hf : ∀ τ, f τ y = 1) :
    B f f = (Nat.card (FundamentalGroup S.carrier x →* G) : ℂ) / (Nat.card G : ℂ) := by
  choose τ hτ using fun γ : FundamentalGroup S.carrier x →* G =>
    PathTransport.exists_holonomyHom_eq (G := G) x γ
  rw [hB.apply_eq_finsum_holonomy x hy τ hτ f f]
  have h : ∀ γ : FundamentalGroup S.carrier x →* G, conj (f (τ γ) y) * f (τ γ) y = 1 := fun γ => by
    rw [hf, map_one, one_mul]
  rw [finsum_congr h]
  have := Fintype.ofFinite (FundamentalGroup S.carrier x →* G)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_one, div_eq_inv_mul]

/-- **The hermitian form as a sum over the classes of flat bundles, each with the mass
`1 / #Aut`**, for every cocycle: on a connected manifold, for a set `R` of homomorphisms from
the fundamental group to the finite group `G` which contains exactly one conjugate of every
homomorphism, and a path transport `τ r` with the holonomy `r`,
`B f f' = ∑ r ∈ R, conj (f (τ r) y) * f' (τ r) y / #Z(r)`, where `Z(r)` is the centraliser of
the image of `r`, the group of the automorphisms of the bundle with holonomy `r`. -/
theorem IsInner.apply_eq_finsum_div_card_centralizer {α : (Fin (d + 1) → G) → Circle}
    {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} [PathConnectedSpace S.carrier]
    (x : S.carrier) [Finite (FundamentalGroup S.carrier x →* G)]
    {B : StateSpace α hα S → StateSpace α hα S → ℂ} (hB : IsInner B)
    {y : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (R : Set (FundamentalGroup S.carrier x →* G))
    (hR : ∀ γ : FundamentalGroup S.carrier x →* G,
      ∃! r, r ∈ R ∧ ∃ g : G, r = (MulAut.conj g).toMonoidHom.comp γ)
    (τ : (FundamentalGroup S.carrier x →* G) → PathTransport S.carrier G)
    (hτ : ∀ γ, (τ γ).holonomyHom x = γ) (f f' : StateSpace α hα S) :
    B f f' = ∑ᶠ r ∈ R, conj (f (τ r) y) * f' (τ r) y /
      (Nat.card (Subgroup.centralizer (Set.range r)) : ℂ) := by
  rw [hB.apply_eq_finsum_holonomy x hy τ hτ f f',
    MonoidHom.finsum_mem_div_card_centralizer ℂ
      (fun γ : FundamentalGroup S.carrier x →* G => conj (f (τ γ) y) * f' (τ γ) y) ?_ R hR,
    div_eq_inv_mul]
  intro g β
  have h1 : (τ ((MulAut.conj g).toMonoidHom.comp β)).holonomyHom x =
      ((τ β).gauge fun _ => g⁻¹).holonomyHom x := by
    rw [holonomyHom_gauge_eq_conj_comp, inv_inv, hτ, hτ]
  obtain ⟨k, hk⟩ := exists_eq_gauge_of_holonomyHom_eq ((τ β).gauge fun _ => g⁻¹) _ x h1
  change conj (f (τ ((MulAut.conj g).toMonoidHom.comp β)) y) *
    f' (τ ((MulAut.conj g).toMonoidHom.comp β)) y = conj (f (τ β) y) * f' (τ β) y
  rw [hk, conj_apply_gauge_mul, conj_apply_gauge_mul]

end Holonomy

section Point

variable [Finite G]

variable {α : (Fin 1 → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

omit [Finite G] in
/-- In dimension zero the prism cochain of a gauge transformation `h` has, at a point, the
value of the cochain at the value of `h`: a cocycle of degree one, a homomorphism to the
circle, gives every automorphism of a bundle over a point its value. -/
theorem prism_zero_apply {X : Type} [TopologicalSpace X] (τ : PathTransport X G)
    (α : (Fin 1 → G) → Circle) (h : X → G) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    τ.prism α h s = Additive.ofMul (α fun _ => h (toMap s (stdSimplex.vertex 0))) := by
  rw [PathTransport.prism, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  congr 2
  funext k
  obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
  rfl

omit [Finite G] in
/-- The positive point has one path transport. -/
theorem eq_trivial_of_point (τ : PathTransport point.carrier G) :
    τ = PathTransport.trivial point.carrier G := by
  have : Unique point.carrier := inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨h, rfl⟩ := τ.exists_eq_trivial_gauge
  rw [show h = fun _ => h default from funext fun p => congrArg h (Subsingleton.elim _ _)]
  exact PathTransport.trivial_gauge_const _

omit [Finite G] in
/-- **The line of the point**: on a fundamental cycle of the positive point, the phase of the
gauge transformation with the value `g` is the value of the homomorphism `α` at `g`. -/
theorem chainPhase_prism_point (τ : PathTransport point.carrier G) (g : G)
    {y : singularChain point.carrier 0} (hy : Manifold.IsFundamentalCycle point.orientation y) :
    chainPhase (τ.prism α fun _ => g) y = α fun _ => g := by
  have h0 : τ.prism α (fun _ => g) = fun _ => Additive.ofMul (α fun _ => g) :=
    funext fun s => prism_zero_apply τ α _ s
  have h1 : ∀ z : singularChain point.carrier 0,
      Finsupp.linearCombination ℤ
          (fun _ : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ =>
            Additive.ofMul (α fun _ => g)) z =
        Finsupp.linearCombination ℤ
          (fun _ : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ => (1 : ℤ)) z •
            Additive.ofMul (α fun _ => g) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', add_smul]
    | single s a => simp
  rw [chainPhase, h0, h1, linearCombination_one_of_isFundamentalCycle_point hy, one_smul]
  rfl

/-- A state of the positive point is fixed by every phase `α g`: all gauge transformations are
automorphisms of the one bundle. -/
theorem apply_point_eq_mul (f : StateSpace α hα point) (τ : PathTransport point.carrier G)
    (g : G) {y : singularChain point.carrier 0}
    (hy : Manifold.IsFundamentalCycle point.orientation y) :
    f τ y = ((α fun _ => g : Circle) : ℂ) * f τ y := by
  have h := apply_gauge f τ (fun _ => g) hy
  rwa [chainPhase_prism_point τ g hy, eq_trivial_of_point (τ.gauge fun _ => g),
    ← eq_trivial_of_point τ] at h

/-- **The twisted theory in dimension zero has no states on the point**: if the homomorphism
`α` from the group to the circle is not trivial, the line of the one bundle over the point is
zero and the state space vanishes. -/
theorem eq_zero_of_point_of_ne_one {g : G} (hg : α (fun _ => g) ≠ 1)
    (f : StateSpace α hα point) : f = 0 := by
  refine ext fun τ y => ?_
  by_cases hy : Manifold.IsFundamentalCycle point.orientation y
  · by_contra h0
    have h1 : ((α fun _ => g : Circle) : ℂ) * f τ y = 1 * f τ y := by
      rw [one_mul]
      exact (apply_point_eq_mul f τ g hy).symm
    have h2 : ((α fun _ => g : Circle) : ℂ) = 1 := mul_right_cancel₀ h0 h1
    exact hg (Circle.ext (by rw [h2, Circle.coe_one]))
  · rw [apply_of_not_isFundamentalCycle f τ hy, zero_apply]

/-- The state space of the positive point vanishes for a homomorphism to the circle that is
not trivial. -/
theorem finrank_point_of_ne_one {g : G} (hg : α (fun _ => g) ≠ 1) :
    Module.finrank ℂ (StateSpace α hα point) = 0 := by
  have : Subsingleton (StateSpace α hα point) :=
    ⟨fun f f' => (eq_zero_of_point_of_ne_one hg f).trans (eq_zero_of_point_of_ne_one hg f').symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- The sign of a unit of the integers, as a function on `1`-tuples, is a cocycle of degree
one with values in the circle. -/
theorem isMulCocycleOf_sign :
    IsMulCocycleOf (1 : ℤˣ →* MulAut Circle)
      fun g : Fin 1 → ℤˣ => if g 0 = 1 then (1 : Circle) else -1 := by
  refine (isMulCocycleOf_one_degree_one_iff fun u : ℤˣ => if u = 1 then (1 : Circle) else -1).2
    fun a b => ?_
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp

/-- **A twisted point without states**: for the group of two elements and the sign, the state
space of the positive point is zero. -/
theorem finrank_point_sign :
    Module.finrank ℂ (StateSpace (fun g : Fin 1 → ℤˣ => if g 0 = 1 then (1 : Circle) else -1)
      isMulCocycleOf_sign point) = 0 := by
  refine finrank_point_of_ne_one (g := -1) fun h => ?_
  rw [if_neg (by decide)] at h
  have h1 := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_neg, Circle.coe_one] at h1
  norm_num at h1

/-- **The hermitian form of the point**: one bundle, with `|G|` automorphisms, so
`B f f' = conj (f τ y) * f' τ y / |G|`. -/
theorem IsInner.apply_point {B : StateSpace α hα point → StateSpace α hα point → ℂ}
    (hB : IsInner B) {y : singularChain point.carrier 0}
    (hy : Manifold.IsFundamentalCycle point.orientation y) (f f' : StateSpace α hα point)
    (τ : PathTransport point.carrier G) :
    B f f' = conj (f τ y) * f' τ y / (Nat.card G : ℂ) := by
  have : SimplyConnectedSpace point.carrier :=
    inferInstanceAs (SimplyConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  rw [hB.apply_of_simplyConnectedSpace hy, eq_trivial_of_point τ]

/-- **The untwisted theory in dimension zero: the state space of the point is the line `ℂ`
with the form `conj z * z' / |G|`.**  The state space has dimension one, and it has a state
with the value `1` on the fundamental cycles, of norm square `1 / |G|`. -/
theorem finrank_point_of_one :
    Module.finrank ℂ
        (StateSpace (1 : (Fin 1 → G) → Circle) (isMulCocycleOf_one 1 1) point) = 1 ∧
      ∃ f : StateSpace (1 : (Fin 1 → G) → Circle) (isMulCocycleOf_one 1 1) point,
        (∀ τ y, Manifold.IsFundamentalCycle point.orientation y → f τ y = 1) ∧
        ∀ B : StateSpace (1 : (Fin 1 → G) → Circle) (isMulCocycleOf_one 1 1) point →
          StateSpace (1 : (Fin 1 → G) → Circle) (isMulCocycleOf_one 1 1) point → ℂ,
          IsInner B → B f f = (Nat.card G : ℂ)⁻¹ := by
  obtain ⟨f, hf⟩ := exists_apply_eq_of_one (G := G) (S := point) (fun _ => 1) fun _ _ => rfl
  obtain ⟨y₀, hy₀⟩ := point.exists_isFundamentalCycle
  refine ⟨finrank_eq_one f (fun h => ?_) fun g => ?_, f, hf, fun B hB => ?_⟩
  · have h1 := hf (PathTransport.trivial _ G) y₀ hy₀
    rw [h, zero_apply] at h1
    exact zero_ne_one h1
  · refine ⟨g (PathTransport.trivial _ G) y₀, eq_of_forall_apply_eq hy₀ fun τ => ?_⟩
    rw [smul_apply, hf τ y₀ hy₀, mul_one, eq_trivial_of_point τ]
  · rw [hB.apply_point hy₀ f f (PathTransport.trivial _ G), hf _ y₀ hy₀, map_one, one_mul,
      one_div]

end Point

end StateSpace

section Cochains

variable {X : Type} [TopologicalSpace X] (τ : PathTransport X G)

/-- The value of a circle-valued cochain on one simplex with the coefficient `a` is the value
on the simplex to the power `a`. -/
theorem chainPhase_single {n : ℕ} (φ : singularCochain X (Additive Circle) n)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (a : ℤ) :
    chainPhase φ (Finsupp.single s a) = Additive.toMul (φ s) ^ a := by
  rw [chainPhase, Finsupp.linearCombination_single, toMul_zsmul]

/-- The value of a circle-valued cochain on a sum of chains is the product of the values. -/
theorem chainPhase_add {n : ℕ} (φ : singularCochain X (Additive Circle) n)
    (z z' : singularChain X n) : chainPhase φ (z + z') = chainPhase φ z * chainPhase φ z' :=
  chainPhase_add_right φ z z'

/-- **The cochain of a path transport** and a function `α` of `n` group elements: its value on
a singular `n`-simplex is `α` of the transports along the edges `01`, `12`, …, `(n - 1) n`. -/
theorem cochain_apply_eq {n : ℕ} (α : (Fin n → G) → Circle)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    τ.cochain α s = Additive.ofMul (α fun i => τ.edgeValue s i.castSucc i.succ) :=
  rfl

/-- **The cochain of a path transport and a cocycle is a singular cocycle**: the pull-back of
a cocycle of the group along the classifying map of the bundle is closed. -/
theorem singularCoboundary_cochain_eq_zero {n : ℕ} {α : (Fin n → G) → Circle}
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    singularCoboundary ℤ X (Additive Circle) n (τ.cochain α) = 0 :=
  mem_singularCocycles_iff.1 (τ.cochain_mem_singularCocycles hα)

/-- **The prism cochain bounds the change of the cochain under a gauge transformation**: for a
cocycle `α` of degree `n + 1`, the cochains of the path transport `τ` and of its gauge
transform by `h` differ by the coboundary of the prism cochain. -/
theorem cochain_gauge_eq_add_singularCoboundary {n : ℕ} {α : (Fin (n + 1) → G) → Circle}
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (h : X → G) :
    (τ.gauge h).cochain α =
      τ.cochain α + singularCoboundary ℤ X (Additive Circle) n (τ.prism α h) :=
  τ.cochain_gauge hα h

/-- **The two laws of a state agree**: for a cocycle `α`, the phase of a chain `a` for the gauge
transform of a path transport is its phase for the path transport times the phase of the gauge
transformation on the boundary of `a`. -/
theorem chainPhase_cochain_gauge {n : ℕ} {α : (Fin (n + 1) → G) → Circle}
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (h : X → G)
    (a : singularChain X (n + 1)) :
    chainPhase ((τ.gauge h).cochain α) a =
      chainPhase (τ.cochain α) a *
        chainPhase (τ.prism α h) (singularChainBoundary X (n + 1) a) := by
  rw [τ.cochain_gauge hα h, chainPhase_add_left, chainPhase_singularCoboundary]

/-- The prism cochain in dimension one: on a singular edge with the transport `g` and the
values `h₀`, `h₁` of the gauge transformation at its end points it is
`α (h₀, h₀⁻¹ g h₁) - α (g, h₁)`, written additively. -/
theorem prism_one_apply (α : (Fin 2 → G) → Circle) (h : X → G)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    τ.prism α h s =
      Additive.ofMul (α ![h (toMap s (stdSimplex.vertex 0)),
        (h (toMap s (stdSimplex.vertex 0)))⁻¹ * τ.edgeValue s 0 1 *
          h (toMap s (stdSimplex.vertex 1))]) -
        Additive.ofMul (α ![τ.edgeValue s 0 1, h (toMap s (stdSimplex.vertex 1))]) := by
  have e0 : τ.prismLabel h s 0 = ![h (toMap s (stdSimplex.vertex 0)),
      (h (toMap s (stdSimplex.vertex 0)))⁻¹ * τ.edgeValue s 0 1 *
        h (toMap s (stdSimplex.vertex 1))] :=
    funext fun k => by fin_cases k <;> rfl
  have e1 : τ.prismLabel h s 1 = ![τ.edgeValue s 0 1, h (toMap s (stdSimplex.vertex 1))] :=
    funext fun k => by fin_cases k <;> rfl
  rw [PathTransport.prism, Fin.sum_univ_two, e0, e1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  abel

/-- **The prism cochain in dimension two**: on a singular triangle with the transports `a`, `b`
along its edges `01`, `12` and the values `h₀`, `h₁`, `h₂` of the gauge transformation at its
vertices it is `α (h₀, h₀⁻¹ a h₁, h₁⁻¹ b h₂) - α (a, h₁, h₁⁻¹ b h₂) + α (a, b, h₂)`, written
additively: the three tetrahedra of the prism over the triangle. -/
theorem prism_two_apply (α : (Fin 3 → G) → Circle) (h : X → G)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    τ.prism α h s =
      Additive.ofMul (α ![h (toMap s (stdSimplex.vertex 0)),
          (h (toMap s (stdSimplex.vertex 0)))⁻¹ * τ.edgeValue s 0 1 *
            h (toMap s (stdSimplex.vertex 1)),
          (h (toMap s (stdSimplex.vertex 1)))⁻¹ * τ.edgeValue s 1 2 *
            h (toMap s (stdSimplex.vertex 2))]) -
        Additive.ofMul (α ![τ.edgeValue s 0 1, h (toMap s (stdSimplex.vertex 1)),
          (h (toMap s (stdSimplex.vertex 1)))⁻¹ * τ.edgeValue s 1 2 *
            h (toMap s (stdSimplex.vertex 2))]) +
        Additive.ofMul (α ![τ.edgeValue s 0 1, τ.edgeValue s 1 2,
          h (toMap s (stdSimplex.vertex 2))]) := by
  rw [PathTransport.prism_three]
  rfl

/-- The prism cochain of the trivial gauge transformation of the trivial path transport, for a
function `α` of three group elements, has on every triangle the value `α (1, 1, 1)`: it does
not vanish for a cocycle that is not normalised, and its value on a cycle is still `1`. -/
theorem prism_two_trivial_one_apply (α : (Fin 3 → G) → Circle)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    (PathTransport.trivial X G).prism α (fun _ => 1) s = Additive.ofMul (α ![1, 1, 1]) := by
  rw [prism_two_apply]
  simp only [PathTransport.edgeValue, PathTransport.trivial_toFun, inv_one, mul_one]
  abel

end Cochains

namespace StateSpace

section SimplyConnected

variable [Finite G]

variable {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S : ClosedOrientedManifold d}

/-- **On a simply connected manifold a state is fixed by its values on the trivial path
transport**: every path transport of the manifold is a gauge transform of the trivial one. -/
theorem apply_eq_of_simplyConnectedSpace [SimplyConnectedSpace S.carrier]
    (f g : StateSpace α hα S)
    (hfg : ∀ y, f (PathTransport.trivial S.carrier G) y = g (PathTransport.trivial S.carrier G) y) :
    f = g := by
  refine ext fun τ y => ?_
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · obtain ⟨h, rfl⟩ := τ.exists_eq_trivial_gauge
    rw [apply_gauge f _ h hy, apply_gauge g _ h hy, hfg]
  · rw [apply_of_not_isFundamentalCycle f _ hy, apply_of_not_isFundamentalCycle g _ hy]

/-- The indicator function of the trivial path transport is not a state of a simply connected
manifold with two points, for a group with two elements: a state which is `1` at the trivial
path transport does not vanish at its gauge transforms, and some of them are not trivial. -/
theorem not_apply_eq_indicator_trivial [SimplyConnectedSpace S.carrier] [Nontrivial S.carrier]
    [Nontrivial G] (y : singularChain S.carrier d) :
    ¬ ∃ f : StateSpace α hα S, f (PathTransport.trivial S.carrier G) y = 1 ∧
      ∀ τ, τ ≠ PathTransport.trivial S.carrier G → f τ y = 0 := by
  classical
  rintro ⟨f, hf1, hf0⟩
  obtain ⟨q₀, q₁, hq⟩ := exists_pair_ne S.carrier
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hne : (PathTransport.trivial S.carrier G).gauge (fun x => if x = q₁ then g else 1) ≠
      PathTransport.trivial S.carrier G := by
    intro e
    obtain ⟨c, hc⟩ := (PathTransport.trivial_gauge_eq_self_iff _).1 e
    have h0 := congrFun hc q₀
    have h1 := congrFun hc q₁
    simp only [if_neg hq, if_true] at h0 h1
    exact hg (h1.trans h0.symm)
  have h2 := norm_apply_gauge f (PathTransport.trivial S.carrier G)
    (fun x => if x = q₁ then g else 1) y
  rw [hf0 _ hne, hf1, norm_zero, norm_one] at h2
  exact zero_ne_one h2

/-- **Stokes' theorem II: a primitive of the cocycle of a bundle trivialises its line.**  If
the cochain `τ^*α` of the path transport `τ` is the coboundary of a singular `d`-cochain `β`,
then the value of a state at `τ` on a fundamental cycle, divided by the value of `β` on the
cycle, is the same number for all fundamental cycles: the line of `τ` consists of the multiples
of `y ↦ ⟨β, y⟩`. -/
theorem apply_div_chainPhase_eq_of_coboundary (f : StateSpace α hα S)
    (τ : PathTransport S.carrier G) {β : singularCochain S.carrier (Additive Circle) d}
    (hβ : singularCoboundary ℤ S.carrier (Additive Circle) d β = τ.cochain α)
    {y y' : singularChain S.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S.orientation y') :
    f τ y' / (chainPhase β y' : ℂ) = f τ y / (chainPhase β y : ℂ) := by
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy hy'
  have h1 : (chainPhase β y : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h2 : (chainPhase β y' : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h3 : chainPhase (τ.cochain α) a = chainPhase β y' / chainPhase β y := by
    rw [← hβ, chainPhase_singularCoboundary, ha, chainPhase_sub_right]
  rw [apply_of_boundary_eq_sub f τ hy ha, h3, Circle.coe_div]
  field_simp

end SimplyConnected

section Surfaces

variable [Finite G]

open scoped TensorProduct ContDiff

variable {α : (Fin 3 → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

omit [Finite G] in
/-- **In dimension two the states are those of the explicit prism formula**: a function of a
path transport and a `2`-chain is a state of a closed oriented surface exactly when it
vanishes off the fundamental cycles, is multiplied under a gauge transformation `h` by the
product over the triangles of the cycle of
`α (h₀, h₀⁻¹ a h₁, h₁⁻¹ b h₂) * α (a, h₁, h₁⁻¹ b h₂)⁻¹ * α (a, b, h₂)`, and is multiplied by
the product of `α` of the transports along the edges `01`, `12`, `23` of the tetrahedra of `a`
when the boundary of `a` is added to the cycle. -/
theorem mem_stateSubmodule_two_iff (S : ClosedOrientedManifold 2)
    (f : PathTransport S.carrier G → singularChain S.carrier 2 → ℂ) :
    f ∈ stateSubmodule α S ↔
      (∀ τ y, ¬ Manifold.IsFundamentalCycle S.orientation y → f τ y = 0) ∧
      (∀ τ (h : S.carrier → G) y, Manifold.IsFundamentalCycle S.orientation y →
        f (τ.gauge h) y = (chainPhase (τ.prism₃ (fun a b c => α ![a, b, c]) h) y : ℂ) * f τ y) ∧
      ∀ τ y (a : singularChain S.carrier 3), Manifold.IsFundamentalCycle S.orientation y →
        f τ (y + singularChainBoundary S.carrier 3 a) =
          (chainPhase (τ.cochain₃ fun a b c => α ![a, b, c]) a : ℂ) * f τ y := by
  rw [stateSubmodule_eq_three]
  rfl

/-- **A simply connected surface has a state with the value `1` on the trivial bundle**, for
every `3`-cocycle: on the gauge transform of the trivial path transport by `h` it takes the
value of the prism cochain of `h` on the fundamental cycle. -/
theorem exists_apply_trivial_gauge_eq (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (S : ClosedOrientedManifold 2) [SimplyConnectedSpace S.carrier] :
    ∃ f : StateSpace α hα S, ∀ (h : S.carrier → G) (y : singularChain S.carrier 2),
      Manifold.IsFundamentalCycle S.orientation y →
      f ((PathTransport.trivial S.carrier G).gauge h) y =
        chainPhase ((PathTransport.trivial S.carrier G).prism α h) y := by
  obtain ⟨f, hf⟩ := StateSpace₃.exists_apply_trivial_gauge_eq hα.isMulCocycle₃B S
  refine ⟨(equivThree hα S).symm f, fun h y hy => ?_⟩
  rw [equivThree_symm_apply, hf h y hy, PathTransport.prism_three]

/-- **The sphere `S²` has the state space `ℂ`**, for every group and every `3`-cocycle. -/
theorem finrank_unitSphere : Module.finrank ℂ (StateSpace α hα (unitSphere 2)) = 1 :=
  (equivThree hα (unitSphere 2)).finrank_eq.trans StateSpace₃.finrank_sphere

/-- **The hermitian form of the sphere `S²`**: the form `conj (f τ y) * f' τ y / |G|`, at the
trivial path transport `τ` and the boundary `y` of the tetrahedron, is its hermitian form. -/
theorem isInner_unitSphere :
    IsInner fun f f' : StateSpace α hα (unitSphere 2) =>
      conj (f (PathTransport.trivial (unitSphere 2).carrier G)
          (Manifold.sphereTriangulationOrientation 2).singularChain) *
        f' (PathTransport.trivial (unitSphere 2).carrier G)
          (Manifold.sphereTriangulationOrientation 2).singularChain / (Nat.card G : ℂ) :=
  isInner_of_isInner_three (hα := hα) (S := unitSphere 2) StateSpace₃.isInner_sphere

/-- **The vacuum of the sphere `S²`**: for every `3`-cocycle there is a state with the value
`1` at the trivial path transport and the boundary of the tetrahedron, and its norm square is
`1 / |G|`. -/
theorem exists_apply_trivial_eq_one_unitSphere :
    ∃ f : StateSpace α hα (unitSphere 2),
      f (PathTransport.trivial (unitSphere 2).carrier G)
        (Manifold.sphereTriangulationOrientation 2).singularChain = 1 ∧
      ∀ B : StateSpace α hα (unitSphere 2) → StateSpace α hα (unitSphere 2) → ℂ, IsInner B →
        B f f = (Nat.card G : ℂ)⁻¹ := by
  obtain ⟨f, hf, hB⟩ := StateSpace₃.exists_apply_trivial_eq_one_sphere
    (hα := hα.isMulCocycle₃B)
  refine ⟨(equivThree hα (unitSphere 2)).symm f, hf, fun B hB' => ?_⟩
  exact hB _ ((isInner_iff_isInner_three B).1 hB')

/-- **The torus `ℝ² / ℤ²` has more than one state**: for the trivial cocycle and a group with
more than one element, the constant `1` and the indicator function of the trivial bundle are
two linearly independent states. -/
theorem exists_linearIndependent_flatTorus [Nontrivial G] :
    ∃ f f' : StateSpace (1 : (Fin 3 → G) → Circle) (isMulCocycleOf_one 1 3) flatTorus,
      (∀ τ, f τ Manifold.FlatTorus.fundamentalCycle = 1) ∧
      (∀ h : flatTorus.carrier → G,
        f' ((PathTransport.trivial _ G).gauge h) Manifold.FlatTorus.fundamentalCycle = 1) ∧
      (∀ τ : PathTransport flatTorus.carrier G,
        (∀ h : flatTorus.carrier → G, τ ≠ (PathTransport.trivial _ G).gauge h) →
          f' τ Manifold.FlatTorus.fundamentalCycle = 0) ∧
      LinearIndependent ℂ ![f, f'] := by
  obtain ⟨f, f', h1, h2, h3, h4⟩ := StateSpace₃.exists_linearIndependent_flatTorus (G := G)
  refine ⟨(equivThree (isMulCocycleOf_one 1 3) flatTorus).symm f,
    (equivThree (isMulCocycleOf_one 1 3) flatTorus).symm f', h1, h2, h3, ?_⟩
  have e : ![(equivThree (isMulCocycleOf_one 1 3) flatTorus).symm f,
      (equivThree (isMulCocycleOf_one 1 3) flatTorus).symm f'] =
      (equivThree (isMulCocycleOf_one 1 3) flatTorus).symm ∘ ![f, f'] :=
    funext fun i => by fin_cases i <;> rfl
  rw [e]
  exact h4.map' (equivThree (isMulCocycleOf_one 1 3) flatTorus).symm.toLinearMap
    (LinearEquiv.ker _)

/-- **The torus has `|A|²` states** in the untwisted theory of a finite commutative group `A`:
one for each pair of elements, the holonomies along the two sides of the square. -/
theorem finrank_flatTorus_of_one_of_commGroup (A : Type*) [CommGroup A] [Finite A] :
    Module.finrank ℂ (StateSpace (1 : (Fin 3 → A) → Circle) (isMulCocycleOf_one 1 3) flatTorus) =
      Nat.card A ^ 2 :=
  (equivThree (isMulCocycleOf_one 1 3) flatTorus).finrank_eq.trans
    (StateSpace₃.finrank_flatTorus_of_one_of_commGroup A)

/-- **The torus has eight states** in the untwisted theory of the symmetric group on three
letters: one for each class of commuting pairs under simultaneous conjugation. -/
theorem finrank_flatTorus_of_one_perm_three :
    Module.finrank ℂ (StateSpace (1 : (Fin 3 → Equiv.Perm (Fin 3)) → Circle)
      (isMulCocycleOf_one 1 3) flatTorus) = 8 :=
  (equivThree (isMulCocycleOf_one 1 3) flatTorus).finrank_eq.trans
    StateSpace₃.finrank_flatTorus_of_one_perm_three

/-- **The volume of the flat bundles on the torus for the symmetric group on three letters is
`3`**: the state `1` has the norm square `18 / 6`, eighteen commuting pairs in eight classes
which count `1 / 6`, `1 / 2` or `1 / 3` (not `8 / 6`). -/
theorem IsInner.apply_self_flatTorus_perm_three
    {B : StateSpace (1 : (Fin 3 → Equiv.Perm (Fin 3)) → Circle) (isMulCocycleOf_one 1 3)
        flatTorus →
      StateSpace (1 : (Fin 3 → Equiv.Perm (Fin 3)) → Circle) (isMulCocycleOf_one 1 3)
        flatTorus → ℂ}
    (hB : IsInner B)
    {f : StateSpace (1 : (Fin 3 → Equiv.Perm (Fin 3)) → Circle) (isMulCocycleOf_one 1 3)
      flatTorus}
    (hf : ∀ τ, f τ Manifold.FlatTorus.fundamentalCycle = 1) : B f f = 3 := by
  have h := StateSpace₃.IsInner.apply_self_flatTorus_perm_three
    ((isInner_iff_isInner_three B).1 hB)
    (f := equivThree (isMulCocycleOf_one 1 3) flatTorus f) hf
  rwa [LinearEquiv.symm_apply_apply] at h

end Surfaces

section Twist

variable [Finite G]

/-- The function `(a, b, c) ↦ exp (i π a b c)` of triples of elements of `ℤ / 2`, with the
representatives `0` and `1`, is a cocycle of degree three with values in the circle: it is
`-1` at the triple of the generator and `1` elsewhere. -/
theorem isMulCocycleOf_exp_pi_mul_val :
    IsMulCocycleOf (1 : Multiplicative (ZMod 2) →* MulAut Circle)
      fun g : Fin 3 → Multiplicative (ZMod 2) =>
        Circle.exp (Real.pi * (((Multiplicative.toAdd (g 0)).val *
          (Multiplicative.toAdd (g 1)).val * (Multiplicative.toAdd (g 2)).val : ℕ) : ℝ)) :=
  StateSpace₃.isMulCocycle₃_exp_pi_mul_val.isMulCocycleOf

/-- **The twist is seen by the states**: where `α (g, g⁻¹, g) ≠ 1`, a simply connected surface
with two points has a state which is `1` at the trivial path transport and not `1` at a gauge
transform of it, on one fundamental cycle.  So the states of a twisted theory are not
functions of the isomorphism class of the bundle. -/
theorem exists_apply_gauge_ne_one_of_apply_inv_ne_one {α : (Fin 3 → G) → Circle}
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {g : G} (hg : α ![g, g⁻¹, g] ≠ 1)
    (S : ClosedOrientedManifold 2) [SimplyConnectedSpace S.carrier] [Nontrivial S.carrier]
    {y : singularChain S.carrier 2} (hy : Manifold.IsFundamentalCycle S.orientation y) :
    ∃ (f : StateSpace α hα S) (y' : singularChain S.carrier 2) (h : S.carrier → G),
      Manifold.IsFundamentalCycle S.orientation y' ∧
        f (PathTransport.trivial S.carrier G) y' = 1 ∧
        f ((PathTransport.trivial S.carrier G).gauge h) y' ≠ 1 := by
  obtain ⟨f, y', h, hy', h1, h2⟩ :=
    StateSpace₃.exists_apply_gauge_ne_one_of_apply_inv_ne_one hα.isMulCocycle₃B hg S hy
  exact ⟨(equivThree hα S).symm f, y', h, hy', h1, h2⟩

/-- **A twisted state on a simply connected surface for the group `ℤ / 2`**, with the cocycle
that is `-1` at the triple of the generator: a state which is `1` at the trivial path transport
and not `1` at a gauge transform of it. -/
theorem exists_apply_gauge_ne_one_zmod_two (S : ClosedOrientedManifold 2)
    [SimplyConnectedSpace S.carrier] [Nontrivial S.carrier] {y : singularChain S.carrier 2}
    (hy : Manifold.IsFundamentalCycle S.orientation y) :
    ∃ (f : StateSpace (fun g : Fin 3 → Multiplicative (ZMod 2) =>
          Circle.exp (Real.pi * (((Multiplicative.toAdd (g 0)).val *
            (Multiplicative.toAdd (g 1)).val * (Multiplicative.toAdd (g 2)).val : ℕ) : ℝ)))
        isMulCocycleOf_exp_pi_mul_val S)
      (y' : singularChain S.carrier 2) (h : S.carrier → Multiplicative (ZMod 2)),
      Manifold.IsFundamentalCycle S.orientation y' ∧
        f (PathTransport.trivial S.carrier (Multiplicative (ZMod 2))) y' = 1 ∧
        f ((PathTransport.trivial S.carrier (Multiplicative (ZMod 2))).gauge h) y' ≠ 1 := by
  obtain ⟨f, y', h, hy', h1, h2⟩ := StateSpace₃.exists_apply_gauge_ne_one_zmod_two S hy
  exact ⟨(equivThree isMulCocycleOf_exp_pi_mul_val S).symm f, y', h, hy', h1, h2⟩

/-- **The sphere `S²` has a twisted state** for the group `ℤ / 2` and the cocycle that is `-1`
at the triple of the generator: a state which is `1` at the trivial path transport and not
`1` at a gauge transform of it, on one fundamental cycle. -/
theorem exists_apply_gauge_ne_one_zmod_two_unitSphere :
    ∃ (f : StateSpace (fun g : Fin 3 → Multiplicative (ZMod 2) =>
          Circle.exp (Real.pi * (((Multiplicative.toAdd (g 0)).val *
            (Multiplicative.toAdd (g 1)).val * (Multiplicative.toAdd (g 2)).val : ℕ) : ℝ)))
        isMulCocycleOf_exp_pi_mul_val (unitSphere 2))
      (y' : singularChain (unitSphere 2).carrier 2)
      (h : (unitSphere 2).carrier → Multiplicative (ZMod 2)),
      Manifold.IsFundamentalCycle (unitSphere 2).orientation y' ∧
        f (PathTransport.trivial (unitSphere 2).carrier (Multiplicative (ZMod 2))) y' = 1 ∧
        f ((PathTransport.trivial (unitSphere 2).carrier (Multiplicative (ZMod 2))).gauge h) y'
          ≠ 1 := by
  obtain ⟨f, y', h, hy', h1, h2⟩ := StateSpace₃.exists_apply_gauge_ne_one_zmod_two_sphere
  exact ⟨(equivThree isMulCocycleOf_exp_pi_mul_val (unitSphere 2)).symm f, y', h, hy', h1, h2⟩

end Twist

section EverySurface

variable [Finite G]

open scoped TensorProduct ContDiff

variable {α : (Fin 3 → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **The line of a bundle whose automorphisms act trivially is not zero.**  Let the gauge
transformations that fix the path transport `τ₀` on a closed oriented surface have the phase
`1` on a fundamental cycle `y₀`.  Then, for every `3`-cocycle, there is a state with the value
`1` at `τ₀` and `y₀`: at the gauge transform of `τ₀` by `k` its value on `y₀` is the value of
the prism cochain of `k`, and it vanishes on the path transports that are not gauge transforms
of `τ₀`.  With `apply_eq_zero_of_chainPhase_ne_one`: the line of a bundle has dimension one if
the automorphisms of the bundle act trivially on it, and is zero otherwise. -/
theorem exists_apply_gauge_eq_chainPhase (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    {S : ClosedOrientedManifold 2} {τ₀ : PathTransport S.carrier G}
    {y₀ : singularChain S.carrier 2} (hy₀ : Manifold.IsFundamentalCycle S.orientation y₀)
    (hstab : ∀ k : S.carrier → G, τ₀.gauge k = τ₀ → chainPhase (τ₀.prism α k) y₀ = 1) :
    ∃ f : StateSpace α hα S, f τ₀ y₀ = 1 ∧
      (∀ k : S.carrier → G, f (τ₀.gauge k) y₀ = chainPhase (τ₀.prism α k) y₀) ∧
      ∀ τ, (¬ ∃ k : S.carrier → G, τ = τ₀.gauge k) → ∀ y, f τ y = 0 := by
  obtain ⟨f, h1, h2, h3⟩ := StateSpace₃.exists_apply_gauge_eq_chainPhase hα.isMulCocycle₃B hy₀
    fun k hk => by rw [← PathTransport.prism_three]; exact hstab k hk
  refine ⟨(equivThree hα S).symm f, h1, fun k => ?_, h3⟩
  rw [equivThree_symm_apply, h2 k, PathTransport.prism_three]

/-- **The state space of a disjoint union of surfaces is the tensor product**, as a space with
a hermitian form: there is a linear equivalence from the tensor product of the state spaces of
`S₁` and `S₂` to the state space of their disjoint union which sends `f₁ ⊗ f₂` to the state
whose value at a bundle and a sum of cycles of the two surfaces is the product of the values of
`f₁` and `f₂` at the restrictions, and the form of the union on such states is the product of
the forms. -/
theorem exists_tensor_linearEquiv_isInner (S₁ S₂ : ClosedOrientedManifold 2) :
    ∃ e : StateSpace α hα S₁ ⊗[ℂ] StateSpace α hα S₂ ≃ₗ[ℂ] StateSpace α hα (S₁.sum S₂),
      (∀ (f₁ : StateSpace α hα S₁) (f₂ : StateSpace α hα S₂)
        (τ : PathTransport (S₁.sum S₂).carrier G) (y₁ : singularChain S₁.carrier 2)
        (y₂ : singularChain S₂.carrier 2),
        e (f₁ ⊗ₜ[ℂ] f₂) τ
            (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁ +
              singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))
                y₂) =
          f₁ (τ.comap (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier))) y₁ *
            f₂ (τ.comap (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))) y₂) ∧
      ∀ (B₁ : StateSpace α hα S₁ → StateSpace α hα S₁ → ℂ)
        (B₂ : StateSpace α hα S₂ → StateSpace α hα S₂ → ℂ)
        (B : StateSpace α hα (S₁.sum S₂) → StateSpace α hα (S₁.sum S₂) → ℂ),
        IsInner B₁ → IsInner B₂ → IsInner B →
          ∀ (u₁ v₁ : StateSpace α hα S₁) (u₂ v₂ : StateSpace α hα S₂),
            B (e (u₁ ⊗ₜ[ℂ] u₂)) (e (v₁ ⊗ₜ[ℂ] v₂)) = B₁ u₁ v₁ * B₂ u₂ v₂ := by
  obtain ⟨e, he, hB⟩ := StateSpace₃.exists_tensor_linearEquiv_isInner
    (hα := hα.isMulCocycle₃B) S₁ S₂
  refine ⟨((TensorProduct.congr (equivThree hα S₁) (equivThree hα S₂)).trans e).trans
    (equivThree hα (S₁.sum S₂)).symm, fun f₁ f₂ τ y₁ y₂ => ?_,
    fun B₁ B₂ B hB₁ hB₂ hB' u₁ v₁ u₂ v₂ => ?_⟩
  · exact he (equivThree hα S₁ f₁) (equivThree hα S₂ f₂) τ y₁ y₂
  · have h := hB _ _ _ ((isInner_iff_isInner_three B₁).1 hB₁)
      ((isInner_iff_isInner_three B₂).1 hB₂) ((isInner_iff_isInner_three B).1 hB')
      (equivThree hα S₁ u₁) (equivThree hα S₁ v₁) (equivThree hα S₂ u₂) (equivThree hα S₂ v₂)
    simp only [LinearEquiv.symm_apply_apply] at h
    exact h

/-- **The dimension of the state space of a disjoint union of surfaces is the product of the
dimensions.** -/
theorem finrank_sum (S₁ S₂ : ClosedOrientedManifold 2) :
    Module.finrank ℂ (StateSpace α hα (S₁.sum S₂)) =
      Module.finrank ℂ (StateSpace α hα S₁) * Module.finrank ℂ (StateSpace α hα S₂) := by
  rw [(equivThree hα (S₁.sum S₂)).finrank_eq, (equivThree hα S₁).finrank_eq,
    (equivThree hα S₂).finrank_eq]
  exact StateSpace₃.finrank_sum S₁ S₂

/-- Two spheres have a state space of dimension one. -/
theorem finrank_unitSphere_sum_unitSphere :
    Module.finrank ℂ (StateSpace α hα ((unitSphere 2).sum (unitSphere 2))) = 1 := by
  rw [finrank_sum, finrank_unitSphere, mul_one]

/-- **Orientation-preserving diffeomorphisms act on the state spaces by isometries**: a
diffeomorphism `f` from `S` to `S'` which preserves the orientations gives a linear equivalence
of the state spaces, the pull-back of the bundles and the push-forward of the cycles, and it
carries the hermitian form of `S` to that of `S'`. -/
theorem exists_linearEquiv_of_diffeomorph_isInner {S S' : ClosedOrientedManifold 2}
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) :
    ∃ e : StateSpace α hα S ≃ₗ[ℂ] StateSpace α hα S',
      (∀ (φ : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
        (y' : singularChain S'.carrier 2),
        e φ τ' y' = φ (τ'.comap ⟨f, f.continuous⟩)
          (singularChainPush 2 ⟨f.symm, f.symm.continuous⟩ y')) ∧
      ∀ (B : StateSpace α hα S → StateSpace α hα S → ℂ)
        (B' : StateSpace α hα S' → StateSpace α hα S' → ℂ),
        IsInner B → IsInner B' → ∀ φ ψ : StateSpace α hα S, B' (e φ) (e ψ) = B φ ψ := by
  obtain ⟨e, he, hB⟩ := StateSpace₃.exists_linearEquiv_of_diffeomorph_isInner
    (hα := hα.isMulCocycle₃B) f hf
  refine ⟨((equivThree hα S).trans e).trans (equivThree hα S').symm, fun φ τ' y' => ?_,
    fun B B' hB₁ hB₂ φ ψ => ?_⟩
  · exact he (equivThree hα S φ) τ' y'
  · have h := hB _ _ ((isInner_iff_isInner_three B).1 hB₁)
      ((isInner_iff_isInner_three B').1 hB₂) (equivThree hα S φ) (equivThree hα S ψ)
    simp only [LinearEquiv.symm_apply_apply] at h
    exact h

/-- **The state space is the space of the invariant sections of the transgression line
bundle**: for an oriented triangulation of a closed oriented surface whose chain is a
fundamental cycle, the restriction of the states to the path transports of the principal
bundles and to that chain is a linear equivalence of the state space with the space of the
invariant sections of `FiniteGauge.transgressionLineBundle`, the state space of the
triangulated surface. -/
theorem exists_linearEquiv_sections {S : ClosedOrientedManifold 2} {T : TriangulationB S.carrier}
    (o : T.Orientation 2) (ho : Manifold.IsFundamentalCycle S.orientation o.singularChain) :
    ∃ Φ : StateSpace α hα S ≃ₗ[ℂ] ModuleCat.sectionsSubmodule
        (transgressionLineBundle (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B o ⋙
          forget₂ HermitianSpace (ModuleCat ℂ)),
      ∀ (f : StateSpace α hα S) (P : PrincipalBundleB G S.carrier) (pts : ∀ x, P.proj ⁻¹' {x}),
        ((Φ f).1 P : P.transgressionLine (fun a b c => α ![a, b, c]) o).1 pts =
          f (P.toPathTransport pts) o.singularChain := by
  obtain ⟨Φ, hΦ⟩ := StateSpace₃.exists_linearEquiv_sections (hα := hα.isMulCocycle₃B) o ho
  exact ⟨(equivThree hα S).trans Φ, fun f P pts => hΦ (equivThree hα S f) P pts⟩

end EverySurface

section Boundary

variable [Finite G]

variable {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **The path integral over a manifold with boundary is a state of the boundary**, in every
dimension: let `W` be a compact oriented manifold of dimension `d + 1` with boundary `S`, a
bordism to `S` from a manifold without points.  Then there is a state of `S` whose value at a
path transport `τ` on `S` and a fundamental cycle `y` of `S` is the integral, over the flat
bundles on `W` with the restriction `τ` to the boundary, of the action: the value of the
pulled back cocycle on a fundamental cycle `w` of `W` with boundary `y`, whichever `w` is
taken. -/
theorem exists_apply_eq_bundleIntegral_of_bordism {S₀ S : ClosedOrientedManifold d}
    [IsEmpty S₀.carrier] (W : BordismB S₀ S) :
    ∃ f : StateSpace α hα S, ∀ (τ : PathTransport S.carrier G)
      (w : singularChain W.carrier (d + 1)) (y : singularChain S.carrier d),
      Manifold.IsFundamentalCycle W.orientation w → Manifold.IsFundamentalCycle S.orientation y →
      singularChainBoundary W.carrier (d + 1) w = singularChainPush d W.outEnd y →
      f τ y = bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ} fun ρ =>
        (chainPhase (ρ.cochain α) w : ℂ) := by
  obtain ⟨Φ, hΦ⟩ := exists_isAmplitude_bordism (α := α) (hα := hα) W
  obtain ⟨f₁, hf₁⟩ := exists_apply_eq_of_isEmpty (G := G) α hα S₀ 1
  refine ⟨Φ f₁, fun τ w y hw hy hbd => ?_⟩
  rw [hΦ f₁ τ w 0 y hw (isFundamentalCycle_of_isEmpty 0) hy (by rw [hbd, map_zero, sub_zero])]
  simp only [hf₁, mul_one]

end Boundary

section Diffeomorphism

variable [Finite G]

open scoped ContDiff

variable {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **Orientation-preserving diffeomorphisms act on the state spaces by isometries, in every
dimension**: a diffeomorphism `f` from `S` to `S'` which preserves the orientations gives a
linear equivalence of the state spaces, the pull-back of the bundles and the push-forward of
the cycles, and it carries the hermitian form of `S` to that of `S'`. -/
theorem exists_linearEquiv_of_diffeomorph {S S' : ClosedOrientedManifold d}
    (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) :
    ∃ e : StateSpace α hα S ≃ₗ[ℂ] StateSpace α hα S',
      (∀ (φ : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
        (y' : singularChain S'.carrier d),
        e φ τ' y' = φ (τ'.comap ⟨f, f.continuous⟩)
          (singularChainPush d ⟨f.symm, f.symm.continuous⟩ y')) ∧
      ∀ (B : StateSpace α hα S → StateSpace α hα S → ℂ)
        (B' : StateSpace α hα S' → StateSpace α hα S' → ℂ),
        IsInner B → IsInner B' → ∀ φ ψ : StateSpace α hα S, B' (e φ) (e ψ) = B φ ψ := by
  -- two inverse maps that carry fundamental cycles to fundamental cycles transport the states
  have key : ∀ {S S' : ClosedOrientedManifold d} (u : C(S.carrier, S'.carrier))
      (v : C(S'.carrier, S.carrier)), u.comp v = ContinuousMap.id S'.carrier →
      (∀ y, Manifold.IsFundamentalCycle S.orientation y →
        Manifold.IsFundamentalCycle S'.orientation (singularChainPush d u y)) →
      (∀ y', Manifold.IsFundamentalCycle S'.orientation y' →
        Manifold.IsFundamentalCycle S.orientation (singularChainPush d v y')) →
      ∀ φ : StateSpace α hα S,
        (fun (τ' : PathTransport S'.carrier G) (y' : singularChain S'.carrier d) =>
          φ (τ'.comap u) (singularChainPush d v y')) ∈ stateSubmodule α S' := by
    intro S S' u v huv hu hv φ
    have huv' : ∀ (n : ℕ) (c : singularChain S'.carrier n),
        singularChainPush n u (singularChainPush n v c) = c := fun n c => by
      rw [← singularChainPush_comp, huv, singularChainPush_id]
    refine ⟨fun τ' y' hy' => apply_of_not_isFundamentalCycle φ _ fun h => hy' ?_,
      fun τ' h y' hy' => ?_, fun τ' y' a' hy' => ?_⟩
    · have h' := hu _ h
      rwa [huv'] at h'
    · have e : (τ'.comap u).prism α (h ∘ u) = (τ'.prism α h) ∘ singularSimplexMap d u :=
        funext fun σ => PathTransport.prism_comap τ' u α (h ∘ u) h σ fun _ => rfl
      change φ ((τ'.comap u).gauge (h ∘ u)) (singularChainPush d v y') = _
      rw [apply_gauge φ _ _ (hv y' hy'), e, ← chainPhase_singularChainPush, huv']
    · have e : (τ'.comap u).cochain α = (τ'.cochain α) ∘ singularSimplexMap (d + 1) u := rfl
      have e' : singularChainBoundary S.carrier (d + 1) (singularChainPush (d + 1) v a') =
          singularChainPush d v (HAdd.hAdd (β := singularChain S'.carrier d) y'
            (singularChainBoundary S'.carrier (d + 1) a')) - singularChainPush d v y' := by
        rw [singularChainBoundary_singularChainPush (d + 1) v a']
        exact (eq_sub_of_add_eq' (map_add (singularChainPush d v) y' _).symm)
      change φ (τ'.comap u) (singularChainPush d v (HAdd.hAdd (β := singularChain S'.carrier d) y'
        (singularChainBoundary S'.carrier (d + 1) a'))) = _
      rw [apply_of_boundary_eq_sub φ _ (hv y' hy') e', e, ← chainPhase_singularChainPush, huv']
  let u : C(S.carrier, S'.carrier) := ⟨f, f.continuous⟩
  let v : C(S'.carrier, S.carrier) := ⟨f.symm, f.symm.continuous⟩
  have huv : u.comp v = ContinuousMap.id S'.carrier := ContinuousMap.ext f.apply_symm_apply
  have hvu : v.comp u = ContinuousMap.id S.carrier := ContinuousMap.ext f.symm_apply_apply
  have hf' : S'.orientation.Preserves S.orientation f.symm :=
    hf.of_inverse f.apply_symm_apply (f.mdifferentiable (by simp))
      (f.symm.mdifferentiable (by simp))
  have hu : ∀ y, Manifold.IsFundamentalCycle S.orientation y →
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush d u y) :=
    fun _ hy => hy.push_diffeomorph f hf
  have hv : ∀ y', Manifold.IsFundamentalCycle S'.orientation y' →
      Manifold.IsFundamentalCycle S.orientation (singularChainPush d v y') :=
    fun _ hy' => hy'.push_diffeomorph f.symm hf'
  let e : StateSpace α hα S ≃ₗ[ℂ] StateSpace α hα S' :=
    { toFun := fun φ => ⟨_, key u v huv hu hv φ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ψ => ⟨_, key v u hvu hv hu ψ⟩
      left_inv := fun φ => ext fun τ y => by
        change φ ((τ.comap v).comap u) (singularChainPush d v (singularChainPush d u y)) = φ τ y
        rw [PathTransport.comap_comap, hvu, PathTransport.comap_id, ← singularChainPush_comp,
          hvu, singularChainPush_id]
      right_inv := fun ψ => ext fun τ' y' => by
        change ψ ((τ'.comap u).comap v) (singularChainPush d u (singularChainPush d v y')) =
          ψ τ' y'
        rw [PathTransport.comap_comap, huv, PathTransport.comap_id, ← singularChainPush_comp,
          huv, singularChainPush_id] }
  have he : ∀ (φ : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
      (y' : singularChain S'.carrier d),
      e φ τ' y' = φ (τ'.comap u) (singularChainPush d v y') := fun _ _ _ => rfl
  refine ⟨e, he, fun B B' hB hB' φ ψ => ?_⟩
  obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
  have hback : singularChainPush d v (singularChainPush d u y) = y := by
    rw [← singularChainPush_comp, hvu, singularChainPush_id]
  have hfun : (fun τ' : PathTransport S'.carrier G =>
        conj (e φ τ' (singularChainPush d u y)) * e ψ τ' (singularChainPush d u y)) =
      fun τ' => conj (φ (τ'.comap u) y) * ψ (τ'.comap u) y :=
    funext fun τ' => by rw [he, he, hback]
  rw [hB' _ (hu y hy), hB y hy, hfun]
  exact bundleIntegral_comap_homeomorph (G := G) f.symm.toHomeomorph (∅ : Set S.carrier)
    Set.univ (fun τ => conj (φ τ y) * ψ τ y) fun ρ k _ _ _ => conj_apply_gauge_mul φ ψ ρ k y

end Diffeomorphism

end StateSpace

end FiniteGauge
