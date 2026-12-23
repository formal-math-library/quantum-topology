/-
The hermitian line of a principal bundle over a closed oriented manifold, for a group cocycle.
-/
import Canon.Bordism.FundamentalCycle
import Canon.FiniteGauge.StateSpace
import Canon.FiniteGauge.Transgression
import Canon.Lemmas.FiniteGauge.CharClass

/-!
# The hermitian line of a principal bundle for a group cocycle

Let `Γ` be a group, `d` a natural number and `α` a `(d + 1)`-cocycle of `Γ` with values in the
circle group.  Freed and Quinn attach to every principal `Γ`-bundle `Q` over a closed oriented
manifold `Y` of dimension `d` a hermitian line `L_Q`: the invariant sections, over the groupoid
of the classifying maps of `Q` and the classes of their homotopies, of the integration lines of
the pull-backs of the cocycle, a homotopy acting by the exponential of the integral of the
cocycle over the cylinder.  The integration line of a singular `(d + 1)`-cocycle `c` of `Y`
consists of the complex functions `s` of the singular cycles that represent the fundamental
class of `Y` with `s (y + ∂a) = exp (2πi c(a)) * s y` for every singular `(d + 1)`-chain `a`.

This file gives the construction in the simplicial model of the classifying space, the nerve of
`Γ`, whose cochains are the functions of tuples of group elements.  A classifying map of `Q` is
a choice `S` of a point in every fibre of `Q`; the pull-back of `α` along it is the singular
cochain whose value on a simplex is `α` of the transports of `Q` along the edges `01`, `12`, …,
`d (d + 1)`; and the integral of `α` over the homotopy between two choices `S` and `S'`, on a
cycle `y`, is the value on `y` of the prism cochain.  So an element of `L_Q` is a function `l`
of a choice `S` and of a fundamental cycle `y` with

* `l S (y + ∂a) = ⟨S^*α, a⟩ * l S y`, and
* `l S' y = ⟨θ(S, S'), y⟩ * l S y`.

## Main definitions

* `FiniteGauge.PrincipalBundleB.cycleLine α Q`: the space of these functions.
* `FiniteGauge.PrincipalBundleB.cycleLineCore α Q`: its hermitian form.
* `FiniteGauge.nerveBundleLine α hα Q`: the hermitian line of a group cocycle `α` in this model.

The line `L_Q` of a universal bundle and of a singular cocycle of its base, in the form of the
source, is `FiniteGauge.metrizedLine` of `Canon.FiniteGauge.MetrizedLine`.
-/

universe v

open AlgebraicTopology ComplexConjugate

noncomputable section

namespace FiniteGauge

open BordismB

variable {Γ : Type v} [Group Γ] {d : ℕ}

namespace PrincipalBundleB

/-- The space of the complex functions `l` of a choice `S` of a point in every fibre of the
principal bundle `Q` over the closed oriented manifold `Y` of dimension `d` and of a
fundamental cycle `y` of `Y`, such that, for a function `α` of `d + 1` group elements with
values in the circle,

* `l S y' = ⟨S^*α, a⟩ * l S y` for all fundamental cycles `y`, `y'` and every singular
  `(d + 1)`-chain `a` with `y' = y + ∂a`, where `S^*α` is the singular `(d + 1)`-cochain whose
  value on a simplex is `α` of the transports of `Q` along the edges `01`, `12`, …, `d (d + 1)`
  relative to `S`; and
* `l S' y = ⟨θ(S, S'), y⟩ * l S y` for all choices `S`, `S'`, where `θ(S, S')` is the prism
  cochain of `α` for the transport of `Q` relative to `S` and the group elements by which `S'`
  differs from `S`.

Here `⟨φ, z⟩` is the product of the values of a cochain `φ` on the simplices of a chain `z`,
with the coefficients as exponents. -/
def cycleLine (α : (Fin (d + 1) → Γ) → Circle) {Y : ClosedOrientedManifold d}
    (Q : PrincipalBundleB Γ Y.carrier) :
    Submodule ℂ ((∀ x, Q.proj ⁻¹' {x}) → FundamentalCycle Y → ℂ) where
  carrier := {l |
    (∀ (S : ∀ x, Q.proj ⁻¹' {x}) (y y' : FundamentalCycle Y)
        (a : singularChain Y.carrier (d + 1)),
        y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
            (singularChainBoundary Y.carrier (d + 1) a) →
          l S y' = (chainPhase (Q.transportCochain S α) a : ℂ) * l S y) ∧
      ∀ (S S' : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y),
        l S' y =
          (chainPhase ((Q.toPathTransport S).prism α (Q.gaugeDiff S S')) y.chain : ℂ) * l S y}
  add_mem' := fun hl hl' =>
    ⟨fun S y y' a h => (congrArg₂ (· + ·) (hl.1 S y y' a h) (hl'.1 S y y' a h)).trans
      (mul_add _ _ _).symm,
    fun S S' y => (congrArg₂ (· + ·) (hl.2 S S' y) (hl'.2 S S' y)).trans (mul_add _ _ _).symm⟩
  zero_mem' := ⟨fun _ _ _ _ _ => (mul_zero _).symm, fun _ _ _ => (mul_zero _).symm⟩
  smul_mem' := fun c _ hl =>
    ⟨fun S y y' a h => (congrArg (c * ·) (hl.1 S y y' a h)).trans (mul_left_comm _ _ _),
    fun S S' y => (congrArg (c * ·) (hl.2 S S' y)).trans (mul_left_comm _ _ _)⟩

/-- The value of an element of the space `cycleLine α Q` at a choice of points and a
fundamental cycle is its value at any other choice and any other fundamental cycle, times a
complex number of modulus one: two fundamental cycles of a closed oriented manifold differ by a
boundary. -/
theorem exists_cycleLine_apply_eq (α : (Fin (d + 1) → Γ) → Circle) {Y : ClosedOrientedManifold d}
    (Q : PrincipalBundleB Γ Y.carrier) (S₀ S : ∀ x, Q.proj ⁻¹' {x}) (y₀ y : FundamentalCycle Y) :
    ∃ c : Circle, ∀ l : Q.cycleLine α, l.1 S y = (c : ℂ) * l.1 S₀ y₀ := by
  obtain ⟨a, ha⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub y₀.isFundamentalCycle
    y.isFundamentalCycle
  refine ⟨chainPhase (Q.transportCochain S α) a *
    chainPhase ((Q.toPathTransport S₀).prism α (Q.gaugeDiff S₀ S)) y₀.chain, fun l => ?_⟩
  have ha' : y.chain = HAdd.hAdd (β := singularChain Y.carrier d) y₀.chain
      (singularChainBoundary Y.carrier (d + 1) a) := by
    rw [ha]
    exact (add_sub_cancel _ _).symm
  rw [l.2.1 S y₀ y a ha', l.2.2 S₀ S y₀, Circle.coe_mul, mul_assoc]

/-- The hermitian form of the space `cycleLine α Q`: `⟨l, l'⟩ = conj (l S y) * l' S y`, for a
choice `S` of a point in every fibre of `Q` and a fundamental cycle `y`.  It does not depend on
`S` and `y`, the factors by which the values change being of modulus one. -/
@[instance_reducible]
def cycleLineCore (α : (Fin (d + 1) → Γ) → Circle) {Y : ClosedOrientedManifold d}
    (Q : PrincipalBundleB Γ Y.carrier) : InnerProductSpace.Core ℂ (Q.cycleLine α) where
  inner l l' :=
    conj (l.1 (Classical.choice Q.nonempty_points)
        ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩) *
      l'.1 (Classical.choice Q.nonempty_points) ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩
  conj_inner_symm l l' := by
    simp [mul_comm]
  re_inner_nonneg l := by
    change 0 ≤ (conj (l.1 _ _) * l.1 _ _).re
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  add_left l l' l'' := by
    change conj (l.1 _ _ + l'.1 _ _) * _ = _
    rw [map_add, add_mul]
  smul_left l l' c := by
    change conj (c * l.1 _ _) * _ = _
    rw [map_mul, mul_assoc]
  definite l h := by
    have h0 : l.1 (Classical.choice Q.nonempty_points)
        ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ = 0 := by
      have h' : conj (l.1 (Classical.choice Q.nonempty_points)
            ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩) *
          l.1 (Classical.choice Q.nonempty_points)
            ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ = 0 := h
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at h'
      exact h'
    refine Subtype.ext (funext fun S => funext fun y => ?_)
    obtain ⟨c, hc⟩ := Q.exists_cycleLine_apply_eq α (Classical.choice Q.nonempty_points) S
      ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ y
    rw [hc l, h0, mul_zero]
    rfl

end PrincipalBundleB

/-- The hermitian line of a principal `Γ`-bundle `Q` over a closed oriented manifold `Y` of
dimension `d`, for a `(d + 1)`-cocycle `α` of the group `Γ` with values in the circle group, in
the simplicial model of the classifying space, the nerve of `Γ`: a hermitian vector space, of
dimension one.  In this model a classifying map of `Q` is a choice `S` of a point in every fibre
of `Q`, and the line consists of the complex functions `l` of a choice `S` and of a fundamental
cycle `y` of `Y`, a singular `d`-cycle that represents the fundamental class, such that

* `l S y' = ⟨S^*α, a⟩ * l S y` for every singular `(d + 1)`-chain `a` with `y' = y + ∂a`: for a
  fixed `S` these functions of `y` form the integration line of the pull-back `S^*α` of the
  cocycle, the singular `(d + 1)`-cocycle of `Y` whose value on a simplex is `α` of the
  transports of `Q` along the edges `01`, `12`, …, `d (d + 1)` of the simplex relative to `S`;
* `l S' y = ⟨θ(S, S'), y⟩ * l S y` for all `S`, `S'`: the functions are the invariant sections
  of these lines over the classifying maps, the phase being the integral of `α` over the
  homotopy from `S` to `S'`: `θ(S, S')` is the prism cochain, whose value on a singular
  `d`-simplex is the product over `i = 0, …, d`, with the exponents `(-1) ^ i`, of
  `α (g₁, …, gᵢ, hᵢ, g'ᵢ₊₁, …, g'_d)`, where `g₁, …, g_d` are the transports along the edges
  `01`, …, `(d - 1) d` relative to `S`, `g'₁, …, g'_d` those relative to `S'`, and `S'` is `S`
  moved by `hᵢ` over the vertex `i`.

Here `⟨φ, z⟩` is the product of the values of a cochain `φ` on the simplices of a chain `z`,
with the coefficients as exponents.  The inner product is `⟨l, l'⟩ = conj (l S y) * l' S y`,
the same for all `S` and `y`.

The line of a universal bundle and of a singular cocycle of its base is
`FiniteGauge.metrizedLine`.

See more: freed-quinn-finite-gauge-group p.6
Convention: `BΓ` is the nerve of `Γ`, so a cocycle is a function of tuples of group elements, a classifying map a choice of a point in every fibre and a homotopy phase the prism cochain, as in the standard simplicial model; `Γ` may be infinite; the inner product is conjugate linear in its first argument. -/
def nerveBundleLine (α : (Fin (d + 1) → Γ) → Circle)
    (_hα : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) α)
    {Y : ClosedOrientedManifold d} (Q : PrincipalBundleB Γ Y.carrier) : HermitianSpace.{v} :=
  @HermitianSpace.mk (Q.cycleLine α) (Q.cycleLineCore α).toNormedAddCommGroup
    (InnerProductSpace.ofCore (Q.cycleLineCore α).toCore)

/-- An element of the line of a bundle is a function of a choice of a point in every fibre and
of a fundamental cycle. -/
instance nerveBundleLine.instCoeFun {α : (Fin (d + 1) → Γ) → Circle}
    {hα : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) α}
    {Y : ClosedOrientedManifold d} {Q : PrincipalBundleB Γ Y.carrier} :
    CoeFun (nerveBundleLine α hα Q) fun _ => (∀ x, Q.proj ⁻¹' {x}) → FundamentalCycle Y → ℂ :=
  ⟨fun l => Subtype.val (p := fun t => t ∈ Q.cycleLine α) l⟩

end FiniteGauge
