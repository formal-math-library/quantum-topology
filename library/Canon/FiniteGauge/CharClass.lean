/-
The characteristic class of a principal bundle with discrete group attached to a group cocycle,
and the classical action of the gauge theory twisted by the cocycle.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.FiniteGauge.PrincipalBundle
import Canon.GroupCohomology.Cocycle
import Canon.GroupCohomology.Cocycle3
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.Covering.TransportCochain
import Canon.Triangulation.FundamentalClass
import Mathlib.Analysis.Complex.Circle

/-!
# The characteristic class of a principal bundle for a group cocycle, and the action

Let `P` be a principal bundle over `X` with discrete group `Γ` and let `ω` be a cocycle of
degree `n` of `Γ` with values in a commutative group `A` with constant coefficients (the circle
group, for Dijkgraaf–Witten theory).  The pull-back `P^*ω` of `ω` along a classifying map of `P`
is a class in the `n`-th singular cohomology of `X` with coefficients in `A`.  It is given here
by a singular cocycle, in the simplicial model of the classifying space (the nerve of `Γ`, whose
`n`-cochains are the functions of `n` group elements): after a point is chosen in every fibre
of `P`, each path in `X` has a transport in `Γ`, and the cocycle takes on a singular `n`-simplex
the value of `ω` on the transports along its edges `01`, `12`, …, `(n-1)n`.  The action of the
gauge theory twisted by `ω` is the value of this class on the fundamental class of a closed
oriented `n`-manifold, which is given here by an oriented triangulation; the dimension `n` is
the source's `d + 1`, for every `d ≥ 0`, and `n = 0` is allowed as well.

## Main definitions

* `FiniteGauge.PrincipalBundleB.transport P S γ`: the transport of `P` along the path `γ`,
  relative to the choice `S` of a point in every fibre.
* `FiniteGauge.PrincipalBundleB.transportCochain P S ω`: the singular `n`-cochain above.
* `FiniteGauge.PrincipalBundleB.charCochain P S ω`: the same `3`-cochain for a function `ω` of
  three arguments.
* `FiniteGauge.PrincipalBundleB.charClass P ω`: the cohomology class `P^*ω`.
* `FiniteGauge.PrincipalBundleB.charNumber P ω μ`: the value `⟨P^*ω, μ⟩` of the class on a
  homology class `μ`, an element of the circle.
* `FiniteGauge.PrincipalBundleB.action P ω hω o`: the action `⟨P^*ω, [X]⟩` of `P`, for a cocycle
  `ω`, on the space `X` with an oriented triangulation, whose fundamental class is `[X]`.
-/

universe u v w

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {A : Type w}

/-- The transport of the principal bundle `P` along the path `γ` from `x` to `y`, relative to a
choice `S` of a point in every fibre: the element `g` of `Γ` such that the lift of `γ` that
starts at the chosen point over `x` ends at the point `e` with `e · g = S y`.  It is
multiplicative under concatenation of paths, in the order in which the paths are run through. -/
noncomputable def transport (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) {x y : X}
    (γ : Path x y) : Γ :=
  (MulOpposite.unop (P.isQuotientCoveringMap.fiberEquivGroup (S y)
    (P.isQuotientCoveringMap.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (S x))))⁻¹

/-- The singular `3`-cochain of the principal bundle `P`, a choice `S` of a point in every fibre
and a function `ω` of three elements of the group: its value on a singular `3`-simplex is `ω` of
the transports of `P` along the edges of the simplex from vertex `0` to vertex `1`, from `1` to
`2` and from `2` to `3`.  The coefficient group `A` is written additively. -/
noncomputable def charCochain (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (ω : Γ → Γ → Γ → A) : AlgebraicTopology.singularCochain X (Additive A) 3 :=
  fun s => Additive.ofMul (ω (P.transport S (SingularSimplex.vertexPath s 0 1))
    (P.transport S (SingularSimplex.vertexPath s 1 2))
    (P.transport S (SingularSimplex.vertexPath s 2 3)))

/-- The singular `n`-cochain of the principal bundle `P`, a choice `S` of a point in every fibre
and a function `ω` of `n` elements of the group: its value on a singular `n`-simplex is `ω` of
the transports of `P` along the edges of the simplex from its vertex `i` to its vertex `i + 1`,
for `i = 0, …, n - 1`.  The coefficient group `A` is written additively.  In the simplicial
model of the classifying space of `Γ`, the nerve, whose `n`-simplices are the `n`-tuples of
group elements, this is the pull-back of the cochain `ω` along the classifying map that the
chosen points determine. -/
noncomputable def transportCochain (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) {n : ℕ}
    (ω : (Fin n → Γ) → A) : AlgebraicTopology.singularCochain X (Additive A) n :=
  fun s => Additive.ofMul
    (ω fun i => P.transport S (SingularSimplex.vertexPath s i.castSucc i.succ))

open Classical in
/-- The characteristic class `P^*ω` of a principal bundle `P` over `X` with discrete group `Γ`,
for a cocycle `ω` of degree `n` of `Γ` with values in a commutative group `A` (multiplicative,
constant coefficients): the class, in the `n`-th singular cohomology of `X` with coefficients
in `A` written additively, of the singular cocycle whose value on a singular `n`-simplex is `ω`
of the transports of `P` along the edges `01`, `12`, …, `(n-1)n` of the simplex, relative to a
choice of a point in every fibre of `P`.  No choice is made: the class is the one that these
cocycles have for all choices of the points.  For a function `ω` that is no cocycle the cochains
may fail to be cocycles or to have the same class, and the class is `0` unless the cocycles
among them have exactly one class. -/
noncomputable def charClass [CommGroup A] (P : PrincipalBundleB Γ X) {n : ℕ}
    (ω : (Fin n → Γ) → A) : AlgebraicTopology.singularCohomologyB ℤ X (Additive A) n :=
  if h : ∃! c : AlgebraicTopology.singularCohomologyB ℤ X (Additive A) n,
      ∃ (S : ∀ x, P.proj ⁻¹' {x})
        (hS : P.transportCochain S ω ∈ AlgebraicTopology.singularCocyclesB ℤ X (Additive A) n),
        c = Submodule.Quotient.mk ⟨P.transportCochain S ω, hS⟩ then
    h.choose
  else 0

/-- The value `⟨P^*ω, μ⟩` of the characteristic class of the principal bundle `P`, for a function
`ω` of `n` group elements with values in the circle group, on a class `μ` in `H_n(X; ℤ)`: the
Kronecker pairing of the two classes, read in the circle group. -/
noncomputable def charNumber (P : PrincipalBundleB Γ X) {n : ℕ} (ω : (Fin n → Γ) → Circle)
    (μ : AlgebraicTopology.singularHomology ℤ n X) : Circle :=
  Additive.toMul
    (AlgebraicTopology.singularCohomologyB.kronecker ℤ X (Additive Circle) n (P.charClass ω) μ)

/-- The exponentiated action `e^{2πi S_X(P)}` of a principal `Γ`-bundle `P` over a closed
oriented manifold `X` of dimension `n = d + 1`, for a cocycle `ω` of degree `n` of `Γ` with
values in the circle group (constant coefficients): the value `⟨P^*ω, [X]⟩`, under the Kronecker
pairing, of the characteristic class `P^*ω` in `H^n(X; U(1))` on the fundamental class of `X`.
The oriented manifold is given as a space `X` with a triangulation `T` and an orientation `o`
of `T`, the signs of the `n`-simplices, and its fundamental class is `T.fundamentalClass o`.
The class `P^*ω` is defined without a classifying space: it is the class of the singular
cocycle whose value on a singular `n`-simplex is `ω` of the transports of `P` along the edges
`01`, `12`, …, `(n-1)n` of the simplex, for any choice of a point in every fibre of `P`; in the
simplicial model of the classifying space, the nerve of `Γ`, this cocycle is the pull-back of
`ω` along the classifying map that the chosen points determine.  The cocycle equation of `ω`
enters no formula: it makes these cochains cocycles with one class, for all choices.

See more: freed-quinn-finite-gauge-group p.5
See more: freed-quinn-finite-gauge-group p.5
See more: freed-quinn-finite-gauge-group p.6
Convention: the value is `e^{2πi S}` in the circle, for every `n = d + 1`; the closed oriented manifold is a space with an oriented triangulation, which gives `[X]`; the classifying map is simplicial, to the nerve of `Γ`; `P^*ω = 0` if the cochains of `ω` define no single class, never for a cocycle. -/
noncomputable def action (P : PrincipalBundleB Γ X) {n : ℕ} (ω : (Fin n → Γ) → Circle)
    (_hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) {T : TriangulationB X}
    (o : T.Orientation n) : Circle :=
  P.charNumber ω (T.fundamentalClass o)

end PrincipalBundleB

end FiniteGauge
