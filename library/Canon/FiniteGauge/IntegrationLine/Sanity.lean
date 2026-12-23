/-
Tests for the integration line of a cocycle over a surface with parametrised boundary.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Reverse
import Canon.Bordism.Witnesses.Interval
import Canon.FiniteGauge.IntegrationLine
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.Bordism.FundamentalChainAdd
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.CircleLoop
import Canon.Lemmas.FiniteGauge.ConstantSimplexPhase
import Canon.Lemmas.FiniteGauge.IntegrationLine
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Tests for the integration line of a cocycle

The space of the invariant sections and its hermitian form, for a bordism of any dimension and
any fundamental cycles of its ends (`FiniteGauge.cycleIntegrationLine`):

* It is a line, for every bordism, all fundamental cycles of its ends and every cocycle: it has
  dimension one, and the evaluation at a fundamental chain is a bijection onto the complex
  numbers.
* The category of the fundamental chains is connected, the sum of a fundamental chain and a
  boundary is a fundamental chain, and the functor of a cocycle has no holonomy: a cycle acts
  on the values by `1`.
* The inner product is `conj (l y) * l' y` at every fundamental chain `y`, and the norm of an
  element is the modulus of its values.
* Values: for the trivial cocycle the elements are the constant functions; the line of a
  coboundary `δβ` contains the function `y ↦ ⟨β, y⟩`, of norm one; on the interval, for the
  coboundary of the constant cochain with the value `i`, every element is multiplied by `i`
  when the constant `2`-simplex is added to the fundamental chain, so that the constant
  function `1` is not an element.
* Examples: the annulus `[0, 1] × S¹` with the cycle of the boundary of the triangle on its two
  boundary circles; the pull-back of a group cocycle along a choice of points of a principal
  bundle over a bordism.

The circle, the parametrisations and the integration line of a surface with parametrised
boundary (`FiniteGauge.parametrizedIntegrationLine`):

* The loop `s` of the circle `ℝ / ℤ` closes up, it is a cycle, and it represents the fundamental
  class of the circle with its standard orientation: read in the torus of dimension one it is
  the unit segment, the cube of dimension one.
* Parametrisations: the identity of the circle, with the sign `1`; the identity as a
  parametrisation of the circle with the reversed orientation, with the sign `-1`.  The signs
  cannot be exchanged: with the other sign the loop does not represent the fundamental class.
  In general the signs are not a free datum: the signs of a parametrisation are the only ones
  with which the loops of its circles represent the fundamental class.
  On the circle with its standard orientation a circle parametrised by the identity has the
  sign `1`.
  The reflection `x ↦ -x` of the circle with its standard orientation reverses the orientation:
  it is a parametrisation with the sign `-1`, and not with the sign `1`.
  Every point of a parametrised manifold lies on exactly one of the circles.  The same circles
  parametrise the manifold with the opposite orientation, with the opposite signs.  A
  diffeomorphism that preserves the orientations carries parametrisations to parametrisations
  with the same signs, and the cycle of the one manifold to the cycle of the other.
* The cycle of the boundary of a surface with parametrised boundary: the boundary of every
  object is the sum of the loops of the outgoing circles minus the sum of the loops of the
  incoming circles, each with the sign of its parametrisation.
* The integration line is a line: it has dimension one, and the evaluation at an object is a
  bijection onto the complex numbers.  The category of the objects is connected, the functor has
  no holonomy, the norm of an element is the modulus of its values, for the trivial cocycle the
  elements are the constant functions, and the line of a coboundary is trivialised.
* The dependence on the cocycle: for the coboundary of a cochain with the value `i` on one
  constant simplex, the elements are multiplied by `-i` along a simplex with that face.
* Examples of the source's kind: the annulus `[0, 1] × S¹` with the identity parametrisations
  of its two boundary circles, and the annulus over the reversed circle.
-/

namespace FiniteGauge.IntegrationLineSanity

universe v

open AlgebraicTopology ComplexConjugate groupCohomology BordismB

section General

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {y₀ : FundamentalCycle M}
  {y₁ : FundamentalCycle N} {α : singularCochain W.carrier (Additive Circle) (m + 2)}
  {hα : singularCoboundary ℤ W.carrier (Additive Circle) (m + 2) α = 0}

/-- Property. The integration line is a line, in every dimension: it has dimension one for
every bordism, all fundamental cycles of its ends and every cocycle. -/
theorem finrank_integrationLine (W : BordismB M N) (y₀ : FundamentalCycle M)
    (y₁ : FundamentalCycle N) (α : singularCochain W.carrier (Additive Circle) (m + 2))
    (hα : singularCoboundary ℤ W.carrier (Additive Circle) (m + 2) α = 0) :
    Module.finrank ℂ (cycleIntegrationLine W y₀ y₁ α hα) = 1 :=
  cycleIntegrationLine.finrank_eq_one W y₀ y₁ hα

/-- Property. Evaluation at a fundamental chain is a bijection of the line onto the complex
numbers: every number is the value of exactly one element. -/
theorem existsUnique_integrationLine_apply_eq (y : W.FundamentalChain y₀ y₁) (z : ℂ) :
    ∃! l : cycleIntegrationLine W y₀ y₁ α hα, l y = z := by
  obtain ⟨l, hl⟩ := cycleIntegrationLine.exists_apply_eq_of (α := α) (hα := hα) y z
  refine ⟨l, hl, fun l' hl' => ?_⟩
  have h0 : l' - l = 0 :=
    cycleIntegrationLine.eq_zero_of_apply_eq_zero (l' - l) y (by
      change l' y - l y = 0
      rw [hl, hl', sub_self])
  exact sub_eq_zero.1 h0

/-- Property. The objects are closed under the morphisms: the sum of a fundamental chain `y`
and the boundary of any chain `a` is a fundamental chain, and an element of the line takes at
`y + ∂a` its value at `y` times the value of the cocycle on `a`. -/
theorem integrationLine_apply_addBoundary (l : cycleIntegrationLine W y₀ y₁ α hα)
    (y : W.FundamentalChain y₀ y₁) (a : singularChain W.carrier (m + 2)) :
    (y.addBoundary a).chain = HAdd.hAdd (β := singularChain W.carrier (m + 1)) y.chain
        (singularChainBoundary W.carrier (m + 2) a) ∧
      l (y.addBoundary a) = (chainPhase α a : ℂ) * l y :=
  ⟨rfl, cycleIntegrationLine.apply_eq l (y.chainBetweenAddBoundary a)⟩

/-- Property. The category of the fundamental chains is connected: any two fundamental chains
differ by the boundary of a chain. -/
theorem exists_fundamentalChain_chain_eq_add_boundary (y y' : W.FundamentalChain y₀ y₁)
    (l : cycleIntegrationLine W y₀ y₁ α hα) :
    ∃ a : singularChain W.carrier (m + 2),
      y'.chain = HAdd.hAdd (β := singularChain W.carrier (m + 1)) y.chain
          (singularChainBoundary W.carrier (m + 2) a) ∧
        l y' = (chainPhase α a : ℂ) * l y := by
  obtain ⟨a⟩ := y.nonempty_chainBetween y'
  exact ⟨a.chain, by rw [a.boundary_eq]; exact (add_sub_cancel _ _).symm,
    cycleIntegrationLine.apply_eq l a⟩

/-- Property. The functor of a cocycle has no holonomy: a cycle `a`, an automorphism of every
fundamental chain, acts on the values of the elements of the line by `1`. -/
theorem integrationLine_chainPhase_mul_apply_of_boundary_eq_zero
    (l : cycleIntegrationLine W y₀ y₁ α hα) (y : W.FundamentalChain y₀ y₁)
    {a : singularChain W.carrier (m + 2)}
    (ha : singularChainBoundary W.carrier (m + 2) a = 0) :
    (chainPhase α a : ℂ) * l y = l y := by
  rw [chainPhase_eq_one_of_boundary_eq_zero hα ha, Circle.coe_one, one_mul]

/-- Property. The inner product is `conj (l y) * l' y`, at every fundamental chain `y`. -/
theorem inner_integrationLine (l l' : cycleIntegrationLine W y₀ y₁ α hα)
    (y : W.FundamentalChain y₀ y₁) : inner ℂ l l' = conj (l y) * l' y :=
  cycleIntegrationLine.inner_eq l l' y

/-- Property. The norm of an element of the line is the modulus of its value at any
fundamental chain. -/
theorem norm_integrationLine (l : cycleIntegrationLine W y₀ y₁ α hα)
    (y : W.FundamentalChain y₀ y₁) : ‖l‖ = ‖l y‖ :=
  cycleIntegrationLine.norm_eq l y

/-- Property. The inner product is conjugate linear in its first argument. -/
theorem inner_integrationLine_smul_left (c : ℂ) (l l' : cycleIntegrationLine W y₀ y₁ α hα) :
    inner ℂ (c • l) l' = conj c * inner ℂ l l' :=
  inner_smul_left l l' c

end General

section Values

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {y₀ : FundamentalCycle M}
  {y₁ : FundamentalCycle N}

/-- Value. For the trivial cocycle the elements of the line are constant functions of the
fundamental chain. -/
theorem integrationLine_zero_apply
    (l : cycleIntegrationLine W y₀ y₁ 0 (map_zero _)) (y y' : W.FundamentalChain y₀ y₁) :
    l y' = l y := by
  obtain ⟨a⟩ := y.nonempty_chainBetween y'
  rw [cycleIntegrationLine.apply_eq l a, chainPhase_zero_left, Circle.coe_one, one_mul]

/-- Value. For the trivial cocycle every constant function is an element of the line. -/
theorem exists_integrationLine_zero_apply_eq (z : ℂ) :
    ∃ l : cycleIntegrationLine W y₀ y₁ 0 (map_zero _), ∀ y : W.FundamentalChain y₀ y₁, l y = z :=
  ⟨cycleIntegrationLine.mk (fun _ => z) fun _ _ a => by
    rw [chainPhase_zero_left, Circle.coe_one, one_mul], fun _ => rfl⟩

/-- Value. The line of a coboundary is trivialised: for a cochain `β`, the function
`y ↦ ⟨β, y⟩` is an element of the integration line of `δβ`, of norm one. -/
theorem exists_integrationLine_coboundary_apply_eq
    (β : singularCochain W.carrier (Additive Circle) (m + 1)) :
    ∃ l : cycleIntegrationLine W y₀ y₁ (singularCoboundary ℤ W.carrier (Additive Circle) (m + 1) β)
        (singularCoboundary_sq_apply ℤ W.carrier (Additive Circle) (m + 1) β),
      ‖l‖ = 1 ∧ ∀ y : W.FundamentalChain y₀ y₁, l y = (chainPhase β y.chain : ℂ) :=
  ⟨cycleIntegrationLine.ofCochain W y₀ y₁ β, cycleIntegrationLine.norm_ofCochain β, fun _ => rfl⟩

end Values

section Interval

variable {y₀ y₁ : FundamentalCycle point}

/-- Value. On the interval, for the coboundary of the constant cochain with the value `i`,
every element of the line is multiplied by `i` when the constant `2`-simplex at a point is
added to the fundamental chain: the boundary of the constant `2`-simplex is the constant
`1`-simplex. -/
theorem integrationLine_interval_apply_addBoundary
    (l : cycleIntegrationLine interval y₀ y₁
      (singularCoboundary ℤ interval.carrier (Additive Circle) (0 + 1)
        fun _ => Additive.ofMul circleI)
      (singularCoboundary_sq_apply ℤ interval.carrier (Additive Circle) (0 + 1) _))
    (y : interval.FundamentalChain y₀ y₁) (p : interval.carrier) :
    l (y.addBoundary (Finsupp.single (constSimplex p 2) 1)) = Complex.I * l y := by
  rw [cycleIntegrationLine.apply_eq l (y.chainBetweenAddBoundary _),
    FundamentalChain.chainBetweenAddBoundary_chain, chainPhase_singularCoboundary,
    singularChainBoundary_single_constSimplex_two, chainPhase_const_single]
  rfl

/-- Non-example. On the interval, for the coboundary of the constant cochain with the value
`i`, the constant function `1` is not an element of the line. -/
theorem not_exists_integrationLine_interval_apply_eq_one :
    ¬ ∃ l : cycleIntegrationLine interval y₀ y₁
        (singularCoboundary ℤ interval.carrier (Additive Circle) (0 + 1)
          fun _ => Additive.ofMul circleI)
        (singularCoboundary_sq_apply ℤ interval.carrier (Additive Circle) (0 + 1) _),
      ∀ y : interval.FundamentalChain y₀ y₁, l y = 1 := by
  rintro ⟨l, hl⟩
  obtain ⟨y⟩ := FundamentalChain.instNonempty interval y₀ y₁
  have h := integrationLine_interval_apply_addBoundary l y
    (interval.outEnd (0 : EuclideanSpace ℝ (Fin 0)))
  rw [hl, hl, mul_one] at h
  have h2 := congrArg Complex.re h
  simp at h2

end Interval

section Examples

/-- Example. The annulus `[0, 1] × S¹`, a compact oriented surface with two boundary circles,
with the cycle of the boundary of the triangle on each of them: the integration line of every
cocycle of degree three is a line. -/
theorem finrank_integrationLine_annulus
    (α : singularCochain (cylinder (unitSphere 1)).carrier (Additive Circle) (1 + 2))
    (hα : singularCoboundary ℤ (cylinder (unitSphere 1)).carrier (Additive Circle) (1 + 2) α =
      0) :
    Module.finrank ℂ (cycleIntegrationLine (cylinder (unitSphere 1))
      ⟨_, Manifold.isFundamentalCycle_sphereTriangulation 1⟩
      ⟨_, Manifold.isFundamentalCycle_sphereTriangulation 1⟩ α hα) = 1 :=
  cycleIntegrationLine.finrank_eq_one _ _ _ hα

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {y₀ : FundamentalCycle M}
  {y₁ : FundamentalCycle N} {Γ : Type v} [Group Γ]

/-- Example. The pull-back of a group cocycle along a choice of a point in every fibre of a
principal bundle over a bordism is a singular cocycle of the bordism, and its integration line
is a line: the line in which the exponentiated action of the bundle takes its value. -/
theorem exists_finrank_integrationLine_transportCochain (P : PrincipalBundleB Γ W.carrier)
    (S : ∀ x, P.proj ⁻¹' {x}) {ω : (Fin (m + 2) → Γ) → Circle}
    (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) :
    ∃ h : singularCoboundary ℤ W.carrier (Additive Circle) (m + 2) (P.transportCochain S ω) = 0,
      Module.finrank ℂ (cycleIntegrationLine W y₀ y₁ (P.transportCochain S ω) h) = 1 :=
  ⟨LinearMap.mem_ker.1 (P.transportCochain_mem_singularCocycles S hω),
    cycleIntegrationLine.finrank_eq_one _ _ _ _⟩

end Examples

open Manifold CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff

section Circle

/-- Value. The loop `s` starts at the class of `0` and ends at the class of `1`, the point at
which it started. -/
theorem circleLoopSimplex_apply_vertex :
    circleLoopSimplex (stdSimplex.vertex 0) = ((0 : ℝ) : UnitAddCircle) ∧
      circleLoopSimplex (stdSimplex.vertex 1) = ((1 : ℝ) : UnitAddCircle) ∧
      circleLoopSimplex (stdSimplex.vertex 1) = circleLoopSimplex (stdSimplex.vertex 0) := by
  have h0 : circleLoopSimplex (stdSimplex.vertex 0) = ((0 : ℝ) : UnitAddCircle) := by
    change (((stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1 : ℝ) : UnitAddCircle) = _
    simp
  have h1 : circleLoopSimplex (stdSimplex.vertex 1) = ((1 : ℝ) : UnitAddCircle) := by
    change (((stdSimplex.vertex (S := ℝ) (1 : Fin 2)).1 1 : ℝ) : UnitAddCircle) = _
    simp
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1, AddCircle.coe_period, AddCircle.coe_zero]

/-- Value. The loop `s` runs in the direction of the increasing parameter: at the point of the
segment with the barycentric coordinates `(3 / 4, 1 / 4)` it is at the class of `1 / 4`. -/
theorem circleLoopSimplex_apply_quarter (t : stdSimplex ℝ (Fin 2)) (ht : t.1 1 = 1 / 4) :
    circleLoopSimplex t = ((1 / 4 : ℝ) : UnitAddCircle) :=
  congrArg (fun r : ℝ => (r : UnitAddCircle)) ht

/-- Value. For a single circle the chain of the loops is the loop of the circle carried by the
map, with the sign as its coefficient. -/
theorem loopChain_unit {X : Type} [TopologicalSpace X] (f : C(UnitAddCircle, X)) (ε : ℤˣ) :
    loopChain (fun _ : Unit => f) (fun _ => ε) =
      Finsupp.single (SingularSimplex.ofMap (f.comp circleLoopSimplex)) (ε : ℤ) := by
  rw [loopChain, Finset.univ_unique, Finset.sum_singleton, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- Value. Read in the torus of dimension one, the loop `s` of the circle is the unit segment,
from `0` to `1`: the cube of dimension one. -/
theorem loopChain_ofCircle :
    loopChain (fun _ : Unit => FlatTorus.ofCircle) (fun _ => 1) = FlatTorus.cubeCycle 1 := by
  rw [loopChain_unit, Units.val_one]
  exact FlatTorus.cubeCycle_one_eq_single.symm

/-- With the sign `-1` the loop of the circle, read in the torus of dimension one, is minus the
unit segment. -/
theorem loopChain_ofCircle_neg :
    loopChain (fun _ : Unit => FlatTorus.ofCircle) (fun _ => -1) = -FlatTorus.cubeCycle 1 := by
  rw [← loopChain_ofCircle, loopChain_unit, loopChain_unit, Units.val_neg, Units.val_one,
    Finsupp.single_neg]

/-- Property. The loop `s` represents the fundamental class of the circle: in the torus of
dimension one it is a fundamental cycle for the standard orientation. -/
theorem isFundamentalCycle_loopChain_ofCircle :
    IsFundamentalCycle (FlatTorus.orientation 1)
      (loopChain (fun _ : Unit => FlatTorus.ofCircle) fun _ => 1) := by
  rw [loopChain_ofCircle]
  exact FlatTorus.isFundamentalCycle_cubeCycle 0

/-- Property. The boundary of the loop `s` vanishes: it is a cycle of the circle. -/
theorem singularChainBoundary_loopChain_ofCircle :
    singularChainBoundary (FlatTorus 1) 1
      (loopChain (fun _ : Unit => FlatTorus.ofCircle) fun _ => 1) = 0 := by
  rw [loopChain_ofCircle]
  exact FlatTorus.singularChainBoundary_cubeCycle 0

/-- Property. Taken with the sign `-1`, the loop represents the fundamental class of the circle
with the reversed orientation: this is the case of a parametrisation that reverses the
orientation. -/
theorem isFundamentalCycle_neg_loopChain_ofCircle_neg :
    IsFundamentalCycle (-FlatTorus.orientation 1)
      (loopChain (fun _ : Unit => FlatTorus.ofCircle) fun _ => -1) := by
  rw [loopChain_ofCircle_neg]
  exact (FlatTorus.isFundamentalCycle_cubeCycle 0).neg

/-- Non-example. Taken with the sign `-1`, the loop does not represent the fundamental class of
the circle with its standard orientation: the identity of the circle does not have the sign
`-1`. -/
theorem not_isFundamentalCycle_loopChain_ofCircle_neg :
    ¬ IsFundamentalCycle (FlatTorus.orientation 1)
      (loopChain (fun _ : Unit => FlatTorus.ofCircle) fun _ => -1) := by
  rw [loopChain_ofCircle_neg]
  intro h
  have h' := h.neg
  rw [neg_neg] at h'
  exact (FlatTorus.isFundamentalCycle_cubeCycle 0).not_neg_orientation
    (x := (0 : FlatTorus 1)) BoundarylessManifold.isInteriorPoint h'

/-- Non-example. Taken with the sign `1`, the loop does not represent the fundamental class of
the circle with the reversed orientation: there the identity does not have the sign `1`. -/
theorem not_isFundamentalCycle_neg_loopChain_ofCircle :
    ¬ IsFundamentalCycle (-FlatTorus.orientation 1)
      (loopChain (fun _ : Unit => FlatTorus.ofCircle) fun _ => 1) := by
  rw [loopChain_ofCircle]
  exact (FlatTorus.isFundamentalCycle_cubeCycle 0).not_neg_orientation
    (x := (0 : FlatTorus 1)) BoundarylessManifold.isInteriorPoint

end Circle

section Parametrisations

/-- The circle `ℝ / ℤ` with the reversed orientation. -/
noncomputable def reversedCircle : ClosedOrientedManifold 1 :=
  ⟨FlatTorus 1, -FlatTorus.orientation 1⟩

/-- Example. The identity parametrisation of the circle: one component, the identity map, which
preserves the orientation, with the sign `1`. -/
noncomputable def flatCircleParametrization : flatCircle.CircleParametrization where
  ι := Unit
  toHomeomorph := FlatTorus.sigmaCircleHomeomorph
  sign _ := 1
  isFundamentalCycle := isFundamentalCycle_loopChain_ofCircle

/-- Example. The identity map as a parametrisation of the circle with the reversed orientation:
it reverses the orientation, and its sign is `-1`. -/
noncomputable def reversedCircleParametrization : reversedCircle.CircleParametrization where
  ι := Unit
  toHomeomorph := FlatTorus.sigmaCircleHomeomorph
  sign _ := -1
  isFundamentalCycle := isFundamentalCycle_neg_loopChain_ofCircle_neg

variable {M : ClosedOrientedManifold 1}

/-- Property. Every point of a parametrised manifold lies on exactly one of the circles. -/
theorem existsUnique_mem_range (P : M.CircleParametrization) (x : M.carrier) :
    ∃! i, x ∈ Set.range (P.map i) := by
  refine ⟨(P.toHomeomorph.symm x).1, ⟨(P.toHomeomorph.symm x).2, ?_⟩, ?_⟩
  · exact P.toHomeomorph.apply_symm_apply x
  · rintro j ⟨q, rfl⟩
    change j = (P.toHomeomorph.symm (P.toHomeomorph ⟨j, q⟩)).1
    rw [P.toHomeomorph.symm_apply_apply]

/-- Property. Every parametrisation is a homeomorphism of the circle onto its image, a closed
subset of the manifold. -/
theorem isClosedEmbedding_map (P : M.CircleParametrization) (i : P.ι) :
    Topology.IsClosedEmbedding (P.map i) :=
  (P.map i).continuous.isClosedEmbedding
    (P.toHomeomorph.injective.comp sigma_mk_injective)

/-- Property. The cycle of a parametrisation is the sum of the loops with their signs, carried
along any map: for a map `f` to a space `X` it gives the chain of the loops of the maps
`f ∘ φ i`. -/
theorem cycle_push (P : M.CircleParametrization) {X : Type} [TopologicalSpace X]
    (f : C(M.carrier, X)) :
    P.cycle.push f = loopChain (fun i => f.comp (P.map i)) P.sign := by
  change Finsupp.mapDomain _ (loopChain P.map P.sign) = _
  rw [loopChain, loopChain, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
  rfl

end Parametrisations

section SignUnique

variable {M : ClosedOrientedManifold 1}

/-- Property. The signs are not a free datum: the signs of a parametrisation are the only ones
with which the loops of its circles represent the fundamental class of the manifold. -/
theorem sign_unique (P : M.CircleParametrization) (ε : P.ι → ℤˣ)
    (h : IsFundamentalCycle M.orientation (loopChain P.map ε)) : ε = P.sign := by
  classical
  have hz : IsFundamentalCycle M.orientation (loopChain P.map P.sign) := P.isFundamentalCycle
  funext i
  by_contra hi
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 + 1 := by simp
  have hx : (𝓡 1).IsInteriorPoint (P.map i 0) := BoundarylessManifold.isInteriorPoint
  -- off the circle `i` the loops miss the point
  have hrest : ∀ δ : P.ι → ℤˣ, HomologousRel {P.map i 0}ᶜ (loopChain P.map δ)
      (((δ i : ℤˣ) : ℤ) • Finsupp.single
        (SingularSimplex.ofMap ((P.map i).comp circleLoopSimplex)) (1 : ℤ)) := by
    intro δ
    refine (HomologousRel.of_sub (HomologousRel.of_mem ?_)).symm
    rw [loopChain, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_sub_cancel_left]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (single_mem_singularChainsIn_of_forall_mem _ (fun t hjt => ?_) 1)
    rw [SingularSimplex.toMap_ofMap] at hjt
    have h1 : (⟨j, circleLoopSimplex t⟩ : Σ _ : P.ι, UnitAddCircle) = ⟨i, 0⟩ :=
      P.toHomeomorph.injective hjt
    exact (Finset.mem_erase.1 hj).1 (congrArg Sigma.fst h1)
  have hl := (isFundamentalCycle_iff.1 hz).2.2 _ hx
  have hloc := hl.of_homologousRel (hrest P.sign)
  obtain ⟨w, u, hu, hw⟩ := ((hrest P.sign).symm.trans
    (IsLocalCycleAt.homologousRel hn hx hl ((isFundamentalCycle_iff.1 h).2.2 _ hx))).trans
      (hrest ε)
  have hneg : ((ε i : ℤˣ) : ℤ) = -((P.sign i : ℤˣ) : ℤ) := by
    rw [Int.units_ne_iff_eq_neg.1 hi, Units.val_neg]
  refine IsLocalCycleAt.zsmul_not_homologousRel_zero hn hx hloc (N := 2) (by norm_num)
    ⟨w, u, hu, ?_⟩
  rw [hw, hneg]
  module

end SignUnique

section Reflection

/-- The reflection `x ↦ -x` of the circle `ℝ / ℤ`, read in the torus of dimension one. -/
noncomputable def reflection : C(UnitAddCircle, FlatTorus 1) :=
  FlatTorus.ofCircle.comp ⟨fun x => -x, continuous_neg⟩

/-- The singular simplex of dimension two of the circle which sends the point with the
barycentric coordinates `(t₀, t₁, t₂)` to the class of `t₁`. -/
noncomputable def foldSimplex : C(stdSimplex ℝ (Fin 3), FlatTorus 1) :=
  FlatTorus.ofCircle.comp ⟨fun t => ((t.1 1 : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply 1).comp continuous_subtype_val)⟩

/-- The face of the folded simplex opposite to the vertex `0` is the loop of the reflection. -/
theorem δ_zero_foldSimplex :
    (TopCat.toSSet.obj (TopCat.of (FlatTorus 1))).δ 0 (SingularSimplex.ofMap foldSimplex) =
      SingularSimplex.ofMap (reflection.comp circleLoopSimplex) := by
  rw [SingularSimplex.δ_ofMap]
  congr 1
  ext s
  change FlatTorus.ofCircle (((stdSimplex.map (Fin.succAbove (0 : Fin 3)) s).1 1 : ℝ) :
    UnitAddCircle) = FlatTorus.ofCircle (-((s.1 1 : ℝ) : UnitAddCircle))
  congr 1
  have h1 : (stdSimplex.map (Fin.succAbove (0 : Fin 3)) s).1 1 = s.1 0 := by
    change (stdSimplex.map (Fin.succAbove (0 : Fin 3)) s : Fin 3 → ℝ) 1 = s.1 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hf : (Finset.univ.filter fun k : Fin 2 => Fin.succAbove (0 : Fin 3) k = 1) = {0} := by
      decide
    rw [hf, Finset.sum_singleton]
    rfl
  have h2 : s.1 0 = 1 - s.1 1 := by
    have := s.2.2
    rw [Fin.sum_univ_two] at this
    linarith
  rw [h1, h2, AddCircle.coe_sub, AddCircle.coe_period, zero_sub]

/-- The face of the folded simplex opposite to the vertex `1` is constant. -/
theorem δ_one_foldSimplex :
    (TopCat.toSSet.obj (TopCat.of (FlatTorus 1))).δ 1 (SingularSimplex.ofMap foldSimplex) =
      constSimplex (FlatTorus.ofCircle 0) 1 := by
  rw [SingularSimplex.δ_ofMap, constSimplex]
  congr 1
  ext s
  change FlatTorus.ofCircle (((stdSimplex.map (Fin.succAbove (1 : Fin 3)) s).1 1 : ℝ) :
    UnitAddCircle) = FlatTorus.ofCircle 0
  congr 1
  have h1 : (stdSimplex.map (Fin.succAbove (1 : Fin 3)) s).1 1 = 0 := by
    change (stdSimplex.map (Fin.succAbove (1 : Fin 3)) s : Fin 3 → ℝ) 1 = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    exact absurd (Finset.mem_filter.1 hk).2 (Fin.succAbove_ne 1 k)
  rw [h1, AddCircle.coe_zero]

/-- The face of the folded simplex opposite to the vertex `2` is the loop of the circle. -/
theorem δ_two_foldSimplex :
    (TopCat.toSSet.obj (TopCat.of (FlatTorus 1))).δ 2 (SingularSimplex.ofMap foldSimplex) =
      SingularSimplex.ofMap (FlatTorus.ofCircle.comp circleLoopSimplex) := by
  rw [SingularSimplex.δ_ofMap]
  congr 1
  ext s
  change FlatTorus.ofCircle (((stdSimplex.map (Fin.succAbove (2 : Fin 3)) s).1 1 : ℝ) :
    UnitAddCircle) = FlatTorus.ofCircle ((s.1 1 : ℝ) : UnitAddCircle)
  congr 2
  change (stdSimplex.map (Fin.succAbove (2 : Fin 3)) s : Fin 3 → ℝ) 1 = s.1 1
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have hf : (Finset.univ.filter fun k : Fin 2 => Fin.succAbove (2 : Fin 3) k = 1) = {1} := by
    decide
  rw [hf, Finset.sum_singleton]
  rfl

/-- The boundary of the folded simplex: the loop of the reflection, minus the constant loop at
the class of `0`, plus the loop of the circle. -/
theorem singularChainBoundary_single_foldSimplex :
    singularChainBoundary (FlatTorus 1) 2 (Finsupp.single (SingularSimplex.ofMap foldSimplex) 1) =
      Finsupp.single (SingularSimplex.ofMap (reflection.comp circleLoopSimplex)) 1 -
        Finsupp.single (constSimplex (FlatTorus.ofCircle 0) 1) 1 +
          Finsupp.single (SingularSimplex.ofMap (FlatTorus.ofCircle.comp circleLoopSimplex)) 1 := by
  rw [singularChainBoundary_single_eq_sum_single, Fin.sum_univ_three, δ_zero_foldSimplex,
    δ_one_foldSimplex, δ_two_foldSimplex]
  simp [sub_eq_add_neg]

/-- Property. The reflection of the circle reverses the orientation: taken with the sign `-1`,
its loop represents the fundamental class of the circle with its standard orientation. -/
theorem isFundamentalCycle_loopChain_reflection :
    IsFundamentalCycle (FlatTorus.orientation 1)
      (loopChain (fun _ : Unit => reflection) fun _ => -1) := by
  have h := isFundamentalCycle_loopChain_ofCircle.add_boundary (n := 0)
    (-(Finsupp.single (constSimplex (FlatTorus.ofCircle 0) 2) 1 +
      Finsupp.single (SingularSimplex.ofMap foldSimplex) 1)) rfl
  rw [map_neg, map_add, singularChainBoundary_single_constSimplex_two,
    singularChainBoundary_single_foldSimplex, loopChain_unit, Units.val_one] at h
  rw [loopChain_unit, Units.val_neg, Units.val_one, Finsupp.single_neg]
  convert h using 1
  abel

/-- Non-example. Taken with the sign `1`, the loop of the reflection does not represent the
fundamental class of the circle with its standard orientation: the reflection does not preserve
the orientation. -/
theorem not_isFundamentalCycle_loopChain_reflection :
    ¬ IsFundamentalCycle (FlatTorus.orientation 1)
      (loopChain (fun _ : Unit => reflection) fun _ => 1) := by
  intro h
  have h' := h.neg
  have h2 : -loopChain (fun _ : Unit => reflection) (fun _ => 1) =
      loopChain (fun _ : Unit => reflection) fun _ => -1 := by
    rw [loopChain_unit, loopChain_unit, Units.val_neg, Units.val_one, Finsupp.single_neg]
  rw [h2] at h'
  exact isFundamentalCycle_loopChain_reflection.not_neg_orientation
    (x := (0 : FlatTorus 1)) BoundarylessManifold.isInteriorPoint h'

/-- The reflection of the circle as a homeomorphism from the disjoint union of one circle. -/
noncomputable def sigmaReflectionHomeomorph : (Σ _ : Unit, UnitAddCircle) ≃ₜ FlatTorus 1 where
  toFun p := reflection p.2
  invFun q := ⟨(), -q 0⟩
  left_inv p := by
    change (⟨(), - -p.2⟩ : Σ _ : Unit, UnitAddCircle) = p
    rw [neg_neg]
  right_inv q := by
    funext i
    rw [Subsingleton.elim i 0]
    change - -q 0 = q 0
    rw [neg_neg]
  continuous_toFun := continuous_sigma fun _ => reflection.continuous
  continuous_invFun := continuous_sigmaMk.comp (continuous_apply 0).neg

/-- Example. A parametrisation that reverses the orientation: the reflection of the circle with
its standard orientation, with the sign `-1`. -/
noncomputable def reflectedCircleParametrization : flatCircle.CircleParametrization where
  ι := Unit
  toHomeomorph := sigmaReflectionHomeomorph
  sign _ := -1
  isFundamentalCycle := isFundamentalCycle_loopChain_reflection

end Reflection

section Reverse

variable {M : ClosedOrientedManifold 1}

/-- Value. With all the signs changed, the chain of the loops is minus the chain of the
loops. -/
theorem loopChain_neg {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (φ : ι → C(UnitAddCircle, X)) (ε : ι → ℤˣ) :
    loopChain φ (fun i => -ε i) = -loopChain φ ε := by
  rw [loopChain, loopChain, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_neg, neg_smul]

/-- Example. The circles of a parametrised manifold parametrise the manifold with the opposite
orientation as well, with the opposite signs: a parametrisation that preserved the orientation
now reverses it. -/
noncomputable def reverseParametrization (P : M.CircleParametrization) :
    M.reverse.CircleParametrization where
  ι := P.ι
  toHomeomorph := P.toHomeomorph
  sign i := -P.sign i
  isFundamentalCycle := by
    have h := P.isFundamentalCycle.neg
    rw [← loopChain_neg] at h
    exact h

/-- Value. The cycle of the manifold with the opposite orientation is minus the cycle of the
manifold. -/
theorem reverseParametrization_cycle (P : M.CircleParametrization) :
    (reverseParametrization P).cycle.chain = -P.cycle.chain :=
  loopChain_neg P.map P.sign

end Reverse

section Transport

variable {M M' : ClosedOrientedManifold 1}

/-- Value. A continuous map `f` carries the chain of the loops of the maps `φ i` to the chain of
the loops of the maps `f ∘ φ i`, with the same signs. -/
theorem singularChainPush_loopChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type} [Fintype ι] (f : C(X, Y)) (φ : ι → C(UnitAddCircle, X)) (ε : ι → ℤˣ) :
    singularChainPush 1 f (loopChain φ ε) = loopChain (fun i => f.comp (φ i)) ε := by
  rw [loopChain, loopChain, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, singularChainPush_single]
  rfl

/-- Example. Transport: a diffeomorphism `ψ` that preserves the orientations carries the
parametrisations `φ i` of the one manifold to the parametrisations `ψ ∘ φ i` of the other, with
the same signs. -/
noncomputable def transportParametrization (P : M.CircleParametrization)
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier) (hψ : M.orientation.Preserves M'.orientation ψ) :
    M'.CircleParametrization where
  ι := P.ι
  toHomeomorph := P.toHomeomorph.trans ψ.toHomeomorph
  sign := P.sign
  isFundamentalCycle := by
    have h := P.isFundamentalCycle.push_diffeomorph ψ hψ
    rw [singularChainPush_loopChain] at h
    exact h

/-- Property. A diffeomorphism that preserves the orientations and commutes with the
parametrisations carries the cycle of the one manifold to the cycle of the other. -/
theorem transportParametrization_cycle (P : M.CircleParametrization)
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier) (hψ : M.orientation.Preserves M'.orientation ψ) :
    (transportParametrization P ψ hψ).cycle.chain =
      singularChainPush 1 ⟨ψ, ψ.continuous⟩ P.cycle.chain := by
  change loopChain (transportParametrization P ψ hψ).map P.sign =
    singularChainPush 1 ⟨ψ, ψ.continuous⟩ (loopChain P.map P.sign)
  rw [singularChainPush_loopChain]
  rfl

end Transport

section Surface

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {P₀ : M.CircleParametrization}
  {P₁ : N.CircleParametrization} {α : singularCochain W.carrier (Additive Circle) 3}
  {hα : singularCoboundary ℤ W.carrier (Additive Circle) 3 α = 0}

/-- Value. The cycle of the boundary: the boundary of every object is the sum of the loops of
the circles of the outgoing end, minus the sum of the loops of the circles of the incoming end,
each with the sign of its parametrisation.  So the loop of a boundary circle enters with the
sign `1` exactly when its parametrisation preserves the orientation of the boundary, which on
the incoming end is the reversed one. -/
theorem singularChainBoundary_chain (y : W.FundamentalChain P₀.cycle P₁.cycle) :
    singularChainBoundary W.carrier 2 y.chain =
      loopChain (fun j => W.outEnd.comp (P₁.map j)) P₁.sign -
        loopChain (fun i => W.inEnd.comp (P₀.map i)) P₀.sign := by
  rw [← cycle_push, ← cycle_push]
  exact y.boundary_eq

/-- Property. There is an object: a chain which represents the fundamental class of the surface
relative to its boundary and whose boundary is the cycle of the parametrisations. -/
theorem nonempty_fundamentalChain (W : BordismB M N) (P₀ : M.CircleParametrization)
    (P₁ : N.CircleParametrization) : Nonempty (W.FundamentalChain P₀.cycle P₁.cycle) :=
  inferInstance

/-- Value. The line is the integration line of the bordism for the two cycles which the
parametrisations give on its ends. -/
theorem parametrizedIntegrationLine_eq (W : BordismB M N) (P₀ : M.CircleParametrization)
    (P₁ : N.CircleParametrization) (α : singularCochain W.carrier (Additive Circle) 3)
    (hα : singularCoboundary ℤ W.carrier (Additive Circle) 3 α = 0) :
    parametrizedIntegrationLine W P₀ P₁ α hα = cycleIntegrationLine W P₀.cycle P₁.cycle α hα :=
  rfl

/-- Property. The integration line is a line: it has dimension one, for every surface, all
parametrisations of its boundary and every cocycle. -/
theorem finrank_parametrizedIntegrationLine (W : BordismB M N) (P₀ : M.CircleParametrization)
    (P₁ : N.CircleParametrization) (α : singularCochain W.carrier (Additive Circle) 3)
    (hα : singularCoboundary ℤ W.carrier (Additive Circle) 3 α = 0) :
    Module.finrank ℂ (parametrizedIntegrationLine W P₀ P₁ α hα) = 1 :=
  cycleIntegrationLine.finrank_eq_one W P₀.cycle P₁.cycle hα

/-- Property. Evaluation at an object is a bijection of the line onto the complex numbers:
every number is the value of exactly one element. -/
theorem existsUnique_parametrizedIntegrationLine_apply_eq
    (y : W.FundamentalChain P₀.cycle P₁.cycle) (z : ℂ) :
    ∃! l : parametrizedIntegrationLine W P₀ P₁ α hα, l y = z := by
  obtain ⟨l, hl⟩ : ∃ l : parametrizedIntegrationLine W P₀ P₁ α hα, l y = z :=
    cycleIntegrationLine.exists_apply_eq_of (α := α) (hα := hα) y z
  refine ⟨l, hl, fun l' hl' => ?_⟩
  have h0 : l' - l = 0 :=
    cycleIntegrationLine.eq_zero_of_apply_eq_zero (l' - l) y (by
      change l' y - l y = 0
      rw [hl, hl', sub_self])
  exact sub_eq_zero.1 h0

/-- Property. The invariance of the sections: an element of the line takes at the object
`y + ∂a` its value at `y` times the value of the cocycle on the chain `a`. -/
theorem parametrizedIntegrationLine_apply_addBoundary
    (l : parametrizedIntegrationLine W P₀ P₁ α hα) (y : W.FundamentalChain P₀.cycle P₁.cycle)
    (a : singularChain W.carrier 3) :
    l (y.addBoundary a) = (chainPhase α a : ℂ) * l y :=
  cycleIntegrationLine.apply_eq l (y.chainBetweenAddBoundary a)

/-- Property. The category of the objects is connected: any two objects differ by the boundary
of a chain, along which the values of an element of the line are related. -/
theorem exists_chain_eq_add_boundary (y y' : W.FundamentalChain P₀.cycle P₁.cycle)
    (l : parametrizedIntegrationLine W P₀ P₁ α hα) :
    ∃ a : singularChain W.carrier 3,
      y'.chain = HAdd.hAdd (β := singularChain W.carrier 2) y.chain
          (singularChainBoundary W.carrier 3 a) ∧
        l y' = (chainPhase α a : ℂ) * l y := by
  obtain ⟨a⟩ := y.nonempty_chainBetween y'
  exact ⟨a.chain, by rw [a.boundary_eq]; exact (add_sub_cancel _ _).symm,
    cycleIntegrationLine.apply_eq l a⟩

/-- Property. The functor of the cocycle has no holonomy: a cycle `a`, an automorphism of every
object, acts on the values of the elements of the line by `1`. -/
theorem chainPhase_mul_apply_of_boundary_eq_zero (l : parametrizedIntegrationLine W P₀ P₁ α hα)
    (y : W.FundamentalChain P₀.cycle P₁.cycle) {a : singularChain W.carrier 3}
    (ha : singularChainBoundary W.carrier 3 a = 0) : (chainPhase α a : ℂ) * l y = l y := by
  rw [chainPhase_eq_one_of_boundary_eq_zero hα ha, Circle.coe_one, one_mul]

/-- Property. The inner product is `conj (l y) * l' y` at every object `y`, and the norm of an
element of the line is the modulus of its value at any object. -/
theorem inner_parametrizedIntegrationLine (l l' : parametrizedIntegrationLine W P₀ P₁ α hα)
    (y : W.FundamentalChain P₀.cycle P₁.cycle) :
    inner ℂ l l' = conj (l y) * l' y ∧ ‖l‖ = ‖l y‖ :=
  ⟨cycleIntegrationLine.inner_eq l l' y, cycleIntegrationLine.norm_eq l y⟩

/-- Value. For the trivial cocycle the elements of the line are the constant functions of the
objects. -/
theorem parametrizedIntegrationLine_zero_apply
    (l : parametrizedIntegrationLine W P₀ P₁ 0 (map_zero _))
    (y y' : W.FundamentalChain P₀.cycle P₁.cycle) : l y' = l y := by
  obtain ⟨a⟩ := y.nonempty_chainBetween y'
  have h : l y' = (chainPhase (0 : singularCochain W.carrier (Additive Circle) 3) a.chain : ℂ) *
      l y := cycleIntegrationLine.apply_eq l a
  rw [h, chainPhase_zero_left, Circle.coe_one, one_mul]

/-- Value. The line of a coboundary is trivialised: for a cochain `β` of degree two, the
function `y ↦ ⟨β, y⟩` is an element of the integration line of `δβ`, of norm one. -/
theorem exists_parametrizedIntegrationLine_coboundary_apply_eq
    (β : singularCochain W.carrier (Additive Circle) 2) :
    ∃ l : parametrizedIntegrationLine W P₀ P₁
        (singularCoboundary ℤ W.carrier (Additive Circle) 2 β)
        (singularCoboundary_sq_apply ℤ W.carrier (Additive Circle) 2 β),
      ‖l‖ = 1 ∧ ∀ y : W.FundamentalChain P₀.cycle P₁.cycle, l y = (chainPhase β y.chain : ℂ) :=
  ⟨cycleIntegrationLine.ofCochain W P₀.cycle P₁.cycle β, cycleIntegrationLine.norm_ofCochain β,
    fun _ => rfl⟩

open Classical in
/-- Value. The dependence on the cocycle: let `β` be the cochain of degree two with the value
`i` on the constant simplex at a point `p` and the trivial value on every other simplex, and
let `a` be a singular simplex of dimension three whose last face is the constant simplex at
`p`, while its other faces are not.  Then every element of the line of the coboundary `δβ` is
multiplied by `-i` when the boundary of `a` is added to the object. -/
theorem parametrizedIntegrationLine_coboundary_apply_addBoundary (p : W.carrier)
    (a : (TopCat.toSSet.obj (TopCat.of W.carrier)) _⦋3⦌)
    (h3 : (TopCat.toSSet.obj (TopCat.of W.carrier)).δ 3 a = constSimplex p 2)
    (h : ∀ i : Fin 4, i ≠ 3 →
      (TopCat.toSSet.obj (TopCat.of W.carrier)).δ i a ≠ constSimplex p 2)
    (l : parametrizedIntegrationLine W P₀ P₁
      (singularCoboundary ℤ W.carrier (Additive Circle) 2
        fun σ => if σ = constSimplex p 2 then Additive.ofMul circleI else 0)
      (singularCoboundary_sq_apply ℤ W.carrier (Additive Circle) 2 _))
    (y : W.FundamentalChain P₀.cycle P₁.cycle) :
    l (y.addBoundary (Finsupp.single a 1)) = -Complex.I * l y := by
  rw [parametrizedIntegrationLine_apply_addBoundary]
  congr 1
  unfold chainPhase
  rw [Finsupp.linearCombination_single, one_smul, singularCoboundary_apply_eq_sum,
    Fin.sum_univ_four, if_neg (h 0 (by decide)), if_neg (h 1 (by decide)),
    if_neg (h 2 (by decide)), if_pos h3]
  simp only [smul_zero, zero_add]
  change ((Additive.toMul (((-1 : ℤ) ^ 3) • Additive.ofMul circleI) : Circle) : ℂ) = -Complex.I
  have h1 : ((-1 : ℤ) ^ 3) • Additive.ofMul circleI = Additive.ofMul circleI⁻¹ := by
    rw [show ((-1 : ℤ) ^ 3) = -1 by norm_num, neg_one_zsmul]
    rfl
  rw [h1, toMul_ofMul, Circle.coe_inv]
  change (Complex.I)⁻¹ = _
  rw [Complex.inv_I]

end Surface

section SurfaceExamples

/-- Example. The annulus `[0, 1] × S¹`, a compact oriented surface with two boundary circles,
each parametrised by the identity of the circle `ℝ / ℤ`: the integration line of every cocycle
of degree three is a line, and the cycle of the boundary is the loop of the outgoing circle
minus the loop of the incoming circle, whose parametrisation reverses the orientation of the
boundary. -/
theorem annulus (α : singularCochain (cylinder flatCircle).carrier (Additive Circle) 3)
    (hα : singularCoboundary ℤ (cylinder flatCircle).carrier (Additive Circle) 3 α = 0) :
    Module.finrank ℂ (parametrizedIntegrationLine (cylinder flatCircle)
        flatCircleParametrization flatCircleParametrization α hα) = 1 ∧
      ∀ y : (cylinder flatCircle).FundamentalChain flatCircleParametrization.cycle
          flatCircleParametrization.cycle,
        singularChainBoundary (cylinder flatCircle).carrier 2 y.chain =
          Finsupp.single (SingularSimplex.ofMap
            (((cylinder flatCircle).outEnd.comp FlatTorus.ofCircle).comp circleLoopSimplex)) 1 -
          Finsupp.single (SingularSimplex.ofMap
            (((cylinder flatCircle).inEnd.comp FlatTorus.ofCircle).comp circleLoopSimplex)) 1 := by
  refine ⟨cycleIntegrationLine.finrank_eq_one _ _ _ hα, fun y => ?_⟩
  rw [singularChainBoundary_chain y]
  exact congrArg₂ (· - ·)
    (loopChain_unit ((cylinder flatCircle).outEnd.comp FlatTorus.ofCircle) 1)
    (loopChain_unit ((cylinder flatCircle).inEnd.comp FlatTorus.ofCircle) 1)

/-- Example. The annulus over the circle with the reversed orientation, its two boundary
circles parametrised by the identity, which reverses the orientation: the loop of the outgoing
circle enters the cycle of the boundary with the sign `-1` and the loop of the incoming circle
with the sign `1`. -/
theorem reversedAnnulus
    (y : (cylinder reversedCircle).FundamentalChain reversedCircleParametrization.cycle
      reversedCircleParametrization.cycle) :
    singularChainBoundary (cylinder reversedCircle).carrier 2 y.chain =
      Finsupp.single (SingularSimplex.ofMap
        (((cylinder reversedCircle).inEnd.comp FlatTorus.ofCircle).comp circleLoopSimplex)) 1 -
      Finsupp.single (SingularSimplex.ofMap
        (((cylinder reversedCircle).outEnd.comp FlatTorus.ofCircle).comp circleLoopSimplex)) 1 := by
  rw [singularChainBoundary_chain y]
  refine (congrArg₂ (· - ·)
    (loopChain_unit ((cylinder reversedCircle).outEnd.comp FlatTorus.ofCircle) (-1))
    (loopChain_unit ((cylinder reversedCircle).inEnd.comp FlatTorus.ofCircle) (-1))).trans ?_
  rw [Units.val_neg, Units.val_one, Finsupp.single_neg, Finsupp.single_neg]
  abel

open Classical in
/-- Example. On the annulus, for the coboundary of the cochain with the value `i` on the
constant simplex at a point of the outgoing circle, every element of the line is multiplied by
`-i` when the boundary of the simplex which runs half way around that circle is added to the
object. -/
theorem annulus_apply_addBoundary
    (l : parametrizedIntegrationLine (cylinder flatCircle) flatCircleParametrization
      flatCircleParametrization
      (singularCoboundary ℤ (cylinder flatCircle).carrier (Additive Circle) 2
        fun σ => if σ = constSimplex (flatCircleHalfPath 0) 2 then Additive.ofMul circleI else 0)
      (singularCoboundary_sq_apply ℤ (cylinder flatCircle).carrier (Additive Circle) 2 _))
    (y : (cylinder flatCircle).FundamentalChain flatCircleParametrization.cycle
      flatCircleParametrization.cycle) :
    l (y.addBoundary (Finsupp.single (SingularSimplex.pathSimplex flatCircleHalfPath) 1)) =
      -Complex.I * l y :=
  parametrizedIntegrationLine_coboundary_apply_addBoundary (flatCircleHalfPath 0)
    (SingularSimplex.pathSimplex flatCircleHalfPath)
    (SingularSimplex.δ_pathSimplex_three flatCircleHalfPath)
    (SingularSimplex.δ_pathSimplex_ne flatCircleHalfPath flatCircleHalfPath_one_ne) l y

open Classical in
/-- Non-example. On the annulus, for that coboundary, the constant function `1` of the objects
is not an element of the line. -/
theorem not_exists_annulus_apply_eq_one :
    ¬ ∃ l : parametrizedIntegrationLine (cylinder flatCircle) flatCircleParametrization
        flatCircleParametrization
        (singularCoboundary ℤ (cylinder flatCircle).carrier (Additive Circle) 2
          fun σ => if σ = constSimplex (flatCircleHalfPath 0) 2 then Additive.ofMul circleI
            else 0)
        (singularCoboundary_sq_apply ℤ (cylinder flatCircle).carrier (Additive Circle) 2 _),
      ∀ y : (cylinder flatCircle).FundamentalChain flatCircleParametrization.cycle
        flatCircleParametrization.cycle, l y = 1 := by
  rintro ⟨l, hl⟩
  obtain ⟨y⟩ := nonempty_fundamentalChain (cylinder flatCircle) flatCircleParametrization
    flatCircleParametrization
  have h := annulus_apply_addBoundary l y
  rw [hl, hl, mul_one] at h
  have h2 := congrArg Complex.re h
  simp at h2

end SurfaceExamples

section Identity

/-- Value. On the circle `ℝ / ℤ` with its standard orientation, a circle of a parametrisation
whose map is the identity has the sign `1`: the loop `s` runs in the direction of the
orientation. -/
theorem sign_eq_one_of_map_eq_ofCircle (P : flatCircle.CircleParametrization) (i : P.ι)
    (hi : ∀ x, P.map i x = FlatTorus.ofCircle x) : P.sign i = 1 := by
  have huniq : ∀ j : P.ι, j = i := fun j => by
    have hy : FlatTorus.ofCircle ((P.map j 0) 0) = P.map j 0 := by
      funext k
      rw [Subsingleton.elim k 0]
      rfl
    have h1 : P.toHomeomorph ⟨j, 0⟩ = P.toHomeomorph ⟨i, (P.map j 0) 0⟩ :=
      hy.symm.trans (hi _).symm
    exact congrArg Sigma.fst (P.toHomeomorph.injective h1)
  have h : IsFundamentalCycle flatCircle.orientation (loopChain P.map fun _ => 1) := by
    have h1 : loopChain P.map (fun _ => 1) = FlatTorus.cubeCycle 1 := by
      rw [loopChain, Finset.sum_eq_single i (fun j _ hj => absurd (huniq j) hj)
        (fun h => absurd (Finset.mem_univ i) h), Units.val_one, one_smul,
        show P.map i = FlatTorus.ofCircle from ContinuousMap.ext hi]
      exact FlatTorus.cubeCycle_one_eq_single.symm
    rw [h1]
    exact FlatTorus.isFundamentalCycle_cubeCycle 0
  exact (congrFun (sign_unique P _ h) i).symm

end Identity

end FiniteGauge.IntegrationLineSanity
