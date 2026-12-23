/-
The integration line of a singular cocycle over a compact oriented surface with parametrised
boundary.
-/
import Canon.Bordism.FundamentalChain
import Canon.FiniteGauge.HermitianSpace
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The integration line of a cocycle over a surface with parametrised boundary

Freed and Quinn attach a hermitian line `I_{Y,α}` to a singular cocycle `α` of degree three on a
compact oriented surface `Y` whose boundary circles are parametrised.  The standard circle is
`[0, 1] / (0 ∼ 1)` and `s` is its loop, the singular simplex of the quotient map.  The
parametrisations carry `s` to the boundary circles, with the sign `-1` on a circle whose
parametrisation reverses the orientation, and the sum is a cycle `z` of the boundary that
represents its fundamental class.  The chains `y` of `Y` that represent the fundamental class
relative to the boundary and have `∂y = z` are the objects of a category, a morphism from `y`
to `y'` being a chain `a` of dimension three with `y' = y + ∂a`, and `α` gives a functor to the
complex lines: every object goes to `ℂ` and `a` to the multiplication by `e^{2πi α(a)}`.  The
line consists of the invariant sections of this functor.

Here the surface is a bordism `W` between closed oriented manifolds of dimension one, whose
boundary is the incoming end with the reversed orientation together with the outgoing end, and
the cocycle has values in the circle group.  The space of the invariant sections and its
hermitian form are defined for a bordism of any dimension and any fundamental cycles `y₀`, `y₁`
of its two ends, with `z = y₁ - y₀` and the fundamental chains of `W`
(`BordismB.FundamentalChain`) as objects; the integration line is the case of the two cycles
that the parametrisations give.

## Main definitions

* `FiniteGauge.chainLine W y₀ y₁ α`: the space of the invariant sections.
* `FiniteGauge.chainLineCore W y₀ y₁ α`: its hermitian form.
* `FiniteGauge.cycleIntegrationLine W y₀ y₁ α hα`: the hermitian line of the cocycle `α` for
  the cycles `y₀`, `y₁` of the ends.
* `FiniteGauge.circleLoopSimplex`: the loop `s` of the circle `ℝ / ℤ`.
* `BordismB.ClosedOrientedManifold.CircleParametrization M`: the parametrisations of the
  components of a closed oriented manifold `M` of dimension one by circles.
* `BordismB.ClosedOrientedManifold.CircleParametrization.map`: the parametrisation `φ i`.
* `BordismB.ClosedOrientedManifold.CircleParametrization.cycle`: the fundamental cycle `∑ ± φ_i s`.
* `FiniteGauge.parametrizedIntegrationLine W P₀ P₁ α hα`: the integration line of the cocycle `α`
  over the surface `W` with the parametrisations `P₀`, `P₁` of its ends.
-/

open AlgebraicTopology CategoryTheory ComplexConjugate Simplicial Opposite

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A bordism has a fundamental chain between any fundamental cycles of its two ends. -/
instance FundamentalChain.instNonempty (W : BordismB M N) (y₀ : FundamentalCycle M)
    (y₁ : FundamentalCycle N) : Nonempty (W.FundamentalChain y₀ y₁) := by
  obtain ⟨w, hw, hb⟩ :=
    W.exists_isFundamentalCycle_boundary_eq y₀.isFundamentalCycle y₁.isFundamentalCycle
  exact ⟨⟨⟨w, hb⟩, hw⟩⟩

/-- Two fundamental chains of a bordism between the same fundamental cycles of its ends are
joined by a chain: they differ by a boundary. -/
theorem FundamentalChain.nonempty_chainBetween {W : BordismB M N} {y₀ : FundamentalCycle M}
    {y₁ : FundamentalCycle N} (z z' : W.FundamentalChain y₀ y₁) :
    Nonempty (ChainBetween z.chain z'.chain) := by
  obtain ⟨b, hb⟩ := W.exists_boundary_eq_sub z.isFundamentalCycle z'.isFundamentalCycle
    (z.boundary_eq.trans z'.boundary_eq.symm)
  exact ⟨⟨b, hb⟩⟩

end BordismB

namespace FiniteGauge

open BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The space of the complex functions `l` on the fundamental chains of the bordism `W` from
`M` to `N`, between the fundamental cycles `y₀` of `M` and `y₁` of `N`, such that

`l y' = ⟨α, a⟩ * l y` for all fundamental chains `y`, `y'` and every chain `a` from `y` to `y'`,

that is, every singular chain `a` of `W` with `∂a = y' - y`.  Here `α` is a singular cochain of
`W` with values in the circle group and `⟨α, a⟩` is the product of the values of `α` on the
simplices of `a`, with the coefficients as exponents. -/
def chainLine (W : BordismB M N) (y₀ : FundamentalCycle M) (y₁ : FundamentalCycle N)
    (α : singularCochain W.carrier (Additive Circle) (m + 2)) :
    Submodule ℂ (W.FundamentalChain y₀ y₁ → ℂ) where
  carrier := {l | ∀ (y y' : W.FundamentalChain y₀ y₁) (a : ChainBetween y.chain y'.chain),
    l y' = (chainPhase α a.chain : ℂ) * l y}
  add_mem' := fun {l l'} hl hl' y y' a => by
    simp only [Pi.add_apply, hl y y' a, hl' y y' a, mul_add]
  zero_mem' := fun y y' a => by
    simp only [Pi.zero_apply, mul_zero]
  smul_mem' := fun c l hl y y' a => by
    simp only [Pi.smul_apply, smul_eq_mul, hl y y' a, mul_left_comm]

/-- An element of the space `chainLine W y₀ y₁ α` that vanishes at one fundamental chain is
zero: any two fundamental chains are joined by a chain. -/
theorem chainLine.eq_zero_of_apply_eq_zero {W : BordismB M N} {y₀ : FundamentalCycle M}
    {y₁ : FundamentalCycle N} {α : singularCochain W.carrier (Additive Circle) (m + 2)}
    (l : chainLine W y₀ y₁ α) (y : W.FundamentalChain y₀ y₁) (h : l.1 y = 0) : l = 0 := by
  refine Subtype.ext (funext fun y' => ?_)
  obtain ⟨a⟩ := y.nonempty_chainBetween y'
  have h' := l.2 y y' a
  simp only [h, mul_zero] at h'
  exact h'

/-- The hermitian form of the space `chainLine W y₀ y₁ α`: `⟨l, l'⟩ = conj (l y) * l' y`, for
a fundamental chain `y`.  It does not depend on `y`, the factors by which the values change
being of modulus one. -/
@[instance_reducible]
def chainLineCore (W : BordismB M N) (y₀ : FundamentalCycle M) (y₁ : FundamentalCycle N)
    (α : singularCochain W.carrier (Additive Circle) (m + 2)) :
    InnerProductSpace.Core ℂ (chainLine W y₀ y₁ α) where
  inner l l' := conj (l.1 (Classical.arbitrary (W.FundamentalChain y₀ y₁))) *
    l'.1 (Classical.arbitrary (W.FundamentalChain y₀ y₁))
  conj_inner_symm l l' := by
    simp [mul_comm]
  re_inner_nonneg l := by
    change 0 ≤ (conj (l.1 _) * l.1 _).re
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  add_left l l' l'' := by
    change conj (l.1 _ + l'.1 _) * _ = _
    rw [map_add, add_mul]
  smul_left l l' c := by
    change conj (c * l.1 _) * _ = _
    rw [map_mul, mul_assoc]
  definite l h := by
    refine chainLine.eq_zero_of_apply_eq_zero l (Classical.arbitrary _) ?_
    have h' : conj (l.1 (Classical.arbitrary (W.FundamentalChain y₀ y₁))) *
        l.1 (Classical.arbitrary (W.FundamentalChain y₀ y₁)) = 0 := h
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at h'
    exact h'

/-- The integration line of a singular cocycle `α` with values in the circle group over a
compact oriented manifold with boundary, for given cycles of its two ends that represent their
fundamental classes: a hermitian vector space, of dimension one.

The manifold is a bordism `W`, of dimension `m + 1`, from `M` to `N`; the cycle of the boundary
is `z = y₁ - y₀` for fundamental cycles `y₀` of the incoming end `M` and `y₁` of the outgoing
end `N`, carried into `W`; and `α` is a singular cochain of `W` of degree `m + 2` with `δα = 0`.
The objects `y` are the chains of `W` that represent the fundamental class of `W` relative to
its boundary and have the boundary `z` (`BordismB.FundamentalChain`), and a morphism from `y`
to `y'` is a singular chain `a` of `W` with `y' = y + ∂a` (`AlgebraicTopology.ChainBetween`).
The elements of the line are the invariant sections of the functor that sends every object to
`ℂ` and a morphism `a` to the multiplication by `⟨α, a⟩`: the complex functions `l` of the
objects with

`l y' = ⟨α, a⟩ * l y` for every morphism `a` from `y` to `y'`,

where `⟨α, a⟩` is the product of the values of `α` on the simplices of `a`, with the
coefficients as exponents.  The inner product is `⟨l, l'⟩ = conj (l y) * l' y`, the same for
all `y`, so that the norm of `l` is `|l y|`.  For a surface whose boundary circles are
parametrised, with the cycles that the parametrisations give, this is the integration line
`FiniteGauge.parametrizedIntegrationLine` of Freed and Quinn. -/
def cycleIntegrationLine (W : BordismB M N) (y₀ : FundamentalCycle M) (y₁ : FundamentalCycle N)
    (α : singularCochain W.carrier (Additive Circle) (m + 2))
    (_hα : singularCoboundary ℤ W.carrier (Additive Circle) (m + 2) α = 0) : HermitianSpace :=
  @HermitianSpace.mk (chainLine W y₀ y₁ α) (chainLineCore W y₀ y₁ α).toNormedAddCommGroup
    (InnerProductSpace.ofCore (chainLineCore W y₀ y₁ α).toCore)

/-- An element of the integration line is a function of the fundamental chains. -/
instance cycleIntegrationLine.instCoeFun {W : BordismB M N} {y₀ : FundamentalCycle M}
    {y₁ : FundamentalCycle N} {α : singularCochain W.carrier (Additive Circle) (m + 2)}
    {hα : singularCoboundary ℤ W.carrier (Additive Circle) (m + 2) α = 0} :
    CoeFun (cycleIntegrationLine W y₀ y₁ α hα) fun _ => W.FundamentalChain y₀ y₁ → ℂ :=
  ⟨fun l => Subtype.val (p := fun t => t ∈ chainLine W y₀ y₁ α) l⟩

/-- The loop `s` of the standard circle `ℝ / ℤ`, the segment `[0, 1]` with its end points
identified: the map from the standard simplex of dimension one which sends the point with
barycentric coordinates `(t₀, t₁)` to the class of `t₁`.  It runs once around the circle, from
the class of `0` at the vertex `0` to the class of `1`, the same point, at the vertex `1`. -/
def circleLoopSimplex : C(stdSimplex ℝ (Fin 2), UnitAddCircle) :=
  ⟨fun t => ((t.1 1 : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply 1).comp continuous_subtype_val)⟩

/-- The singular chain `∑ i, ε i • (φ i ∘ s)` of a space `X`, for maps `φ i` from the circle to
`X` and signs `ε i`: each singular simplex `φ i ∘ s` is the loop `s` of the circle carried to `X`
by `φ i`, and it is counted with the sign `ε i`. -/
def loopChain {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (φ : ι → C(UnitAddCircle, X)) (ε : ι → ℤˣ) : singularChain X 1 :=
  ∑ i, ((ε i : ℤˣ) : ℤ) • Finsupp.single (SingularSimplex.ofMap ((φ i).comp circleLoopSimplex)) 1

end FiniteGauge

namespace BordismB.ClosedOrientedManifold

/-- **Parametrisations by circles** of the closed oriented manifold `M` of dimension one, the
boundary of a surface or one of its ends: a homeomorphism onto `M` of the disjoint union of
finitely many copies of the circle `ℝ / ℤ`, so that every component of `M` is the image of one
circle, together with a sign for every circle.  With `φ i` the restriction of the homeomorphism
to the circle `i`, the sign of `φ i` is `1` if `φ i` preserves the orientation and `-1` if it
reverses it: the chain `∑ i, sign i • (φ i ∘ s)`, where `s` is the loop of the circle, is a
cycle that represents the fundamental class of `M`.  This is the cycle that the
parametrisations give from the loops `s` and `-s`.

See more: freed-quinn-finite-gauge-group p.41
Convention: `M` is the boundary of the surface, or one end of it; the circle is `ℝ / ℤ`; the parametrisations are given together, as a homeomorphism from a disjoint union of circles; the sign is `1` for a map that preserves orientation, by the law that the signed loops form a fundamental cycle. -/
structure CircleParametrization (M : ClosedOrientedManifold 1) where
  /-- The set that indexes the circles. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The parametrisations, as a homeomorphism from the disjoint union of the circles. -/
  toHomeomorph : (Σ _ : ι, UnitAddCircle) ≃ₜ M.carrier
  /-- The sign of `φ i`: `1` if it preserves the orientation, `-1` if it reverses it. -/
  sign : ι → ℤˣ
  /-- With these signs the loops represent the fundamental class. -/
  isFundamentalCycle : Manifold.IsFundamentalCycle M.orientation
    (FiniteGauge.loopChain
      (fun i => ⟨fun x => toHomeomorph ⟨i, x⟩, toHomeomorph.continuous.comp continuous_sigmaMk⟩)
      sign)

namespace CircleParametrization

variable {M : ClosedOrientedManifold 1} (P : M.CircleParametrization)

instance instFintype : Fintype P.ι :=
  P.fintype

/-- The parametrisation `φ i` of a component: the restriction of the homeomorphism to the
circle `i`. -/
def map (i : P.ι) : C(UnitAddCircle, M.carrier) :=
  ⟨fun x => P.toHomeomorph ⟨i, x⟩, P.toHomeomorph.continuous.comp continuous_sigmaMk⟩

/-- The fundamental cycle `∑ i, sign i • (φ i ∘ s)` of a closed oriented manifold of dimension
one whose components are parametrised by circles: the sum of the loops of the parametrisations,
each with the sign of its parametrisation. -/
def cycle : FundamentalCycle M :=
  ⟨FiniteGauge.loopChain P.map P.sign, P.isFundamentalCycle⟩

end CircleParametrization

end BordismB.ClosedOrientedManifold

namespace FiniteGauge

open BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The **integration line `I_{Y,α}`** of a singular cocycle `α` of degree three, with values in
the circle group, over a compact oriented surface `Y` with parametrised boundary: a hermitian
vector space, of dimension one.

The surface is a bordism `W` from `M` to `N`, closed oriented manifolds of dimension one; its
boundary is `M` with the reversed orientation together with `N`.  Every component of `M` and
of `N` carries a parametrisation `φ` by the circle `ℝ / ℤ`, with the sign `1` if `φ` preserves
the orientation of `M` or `N` and `-1` if it reverses it (`P₀` for `M`, `P₁` for `N`).  With `s`
the loop of the circle, the cycle of the boundary is

`z = ∑ sign φ • (φ ∘ s)` over the circles of `N` minus `∑ sign φ • (φ ∘ s)` over those of `M`,

carried into `W`: the loop of every boundary circle, with the sign `1` if its parametrisation
preserves the orientation of the boundary of `W` and `-1` if not.  The objects are the singular
chains `y` of `W` of dimension two that represent the fundamental class of `W` relative to its
boundary and have `∂y = z`, a morphism from `y` to `y'` is a chain `a` of dimension three with
`y' = y + ∂a`, and the elements of the line are the invariant sections: the complex functions
`l` of the objects with

`l y' = ⟨α, a⟩ * l y` for every morphism `a` from `y` to `y'`,

where `⟨α, a⟩` is the product of the values of `α` on the simplices of `a`, with the
coefficients as exponents.  The inner product is `⟨l, l'⟩ = conj (l y) * l' y`, the same for
all `y`, so that the norm of `l` is `|l y|`.

See more: freed-quinn-finite-gauge-group p.41
See more: freed-quinn-finite-gauge-group p.40
Convention: the surface is a bordism, its boundary the incoming end reversed and the outgoing end; the circle is `ℝ / ℤ`; a sign is `1` when the parametrisation preserves orientation, which is said by asking that the signed loops form a fundamental cycle; `⟨α, a⟩` is `e^{2πi α(a)}`. -/
def parametrizedIntegrationLine (W : BordismB M N) (P₀ : M.CircleParametrization)
    (P₁ : N.CircleParametrization) (α : singularCochain W.carrier (Additive Circle) 3)
    (hα : singularCoboundary ℤ W.carrier (Additive Circle) 3 α = 0) : HermitianSpace :=
  cycleIntegrationLine W P₀.cycle P₁.cycle α hα

/-- The value of an element of the integration line at an object: at a chain that represents
the fundamental class of the surface and has the cycle of the parametrisations as boundary. -/
def parametrizedIntegrationLine.eval {W : BordismB M N} {P₀ : M.CircleParametrization}
    {P₁ : N.CircleParametrization} {α : singularCochain W.carrier (Additive Circle) 3}
    {hα : singularCoboundary ℤ W.carrier (Additive Circle) 3 α = 0}
    (l : parametrizedIntegrationLine W P₀ P₁ α hα) (y : W.FundamentalChain P₀.cycle P₁.cycle) :
    ℂ :=
  l.1 y

/-- An element of the integration line is a function of the objects. -/
instance parametrizedIntegrationLine.instCoeFun {W : BordismB M N} {P₀ : M.CircleParametrization}
    {P₁ : N.CircleParametrization} {α : singularCochain W.carrier (Additive Circle) 3}
    {hα : singularCoboundary ℤ W.carrier (Additive Circle) 3 α = 0} :
    CoeFun (parametrizedIntegrationLine W P₀ P₁ α hα)
      fun _ => W.FundamentalChain P₀.cycle P₁.cycle → ℂ :=
  ⟨parametrizedIntegrationLine.eval⟩

end FiniteGauge
