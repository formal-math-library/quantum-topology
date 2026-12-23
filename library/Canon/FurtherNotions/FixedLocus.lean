/-
Integrals over the loci of torus-fixed stable maps.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HodgeClasses
import Canon.Lemmas.FurtherTheory.DeligneMumford.Data
import Canon.FurtherNotions.CoverClass

/-!
# Integrals over the fixed loci of stable maps

Let a torus act on a smooth variety `X` with isolated fixed points.  A stable map `f : C → X` is
fixed, up to isomorphism, if some curves in `C` are contracted to fixed points and every other
component covers an invariant curve, with branching over fixed points only.  The second kind does
not move in families.  So the fixed maps of one shape form a product of moduli spaces of stable
curves, one for each contracted curve with its nodes and marked points, up to a finite group.

At a fixed map the virtual normal bundle is the moving part of
`H⁰(C, f^*T) - H¹(C, f^*T) + Def C - Aut C`, where `T` is the tangent bundle of `X`.

The *vertices* of a fixed map are the connected components of the preimage of the fixed points:
contracted curves, and points of the other components.  For a vertex we write
* `g` for its genus, `0` for a point,
* `w` for the weights of the tangent space of `X` at its image,
* `z` for the weights of the tangent lines of the components that are not contracted and meet it,
* `a` for the exponents of the cotangent line classes at the marked points that lie on it.

The *covers* of a fixed map are the components that are not contracted.  For a cover we write
* `ends` for the vertices at its two ends, each with the number of the direction in which the
  invariant line leaves the fixed point there,
* `l` for the degrees on the line of the line bundles into which `T` splits, in the order of the
  weights at the end `false`,
* `d` for its degree.

## Main definitions

* `FurtherNotions.FixedLocus.integral`: the integral over a fixed locus.
-/

noncomputable section

open Finset FurtherTheory GromovWitten StableNodalCurve StableMappingClass.Moduli
open StableMappingClass.Recon

namespace FurtherNotions

/-- The cotangent line class `ψ_i` in the ring of the even classes. -/
def cotangentClass {g n : ℕ} (i : Fin n) : evenRing (Moduli g n) :=
  ⟨DeligneMumford.psi i,
    isEvenClass_of_isPureDegree even_two (DeligneMumford.exists_of_two_eq_psi i)⟩

/-- The Chern classes of the Hodge bundle are even, and there is one system of them. -/
theorem existsUnique_hodgeClasses (g n : ℕ) : ∃! c : ℕ → evenRing (Moduli g n),
    IsHodgeClasses fun j => (c j : ComplexCohomology (Moduli g n)) :=
  ⟨hodgeClass g n, isHodgeClasses_hodgeClass g n,
    fun _ hc => funext fun j => Subtype.ext (eq_hodgeClass_of_isHodgeClasses hc j)⟩

/-- The Euler class `∑ (-1)^j λ_j w^(g-j)` of the dual of the Hodge bundle, on whose fibres the
torus acts with the weight `w`. -/
def dualHodgeClass (g n : ℕ) (w : ℂ) : evenRing (Moduli g n) :=
  ∑ j ∈ range (g + 1), ((-1) ^ j * w ^ (g - j)) • (existsUnique_hodgeClasses g n).choose j

namespace FixedLocus

/-- The number of marked points of the stable curves that the space of a vertex with `k` flags and
`n` marked points classifies.  A vertex that is a point has the one-point space `M̄_{0,3}`. -/
def numPoints (g k n : ℕ) : ℕ :=
  if g = 0 ∧ k ≠ 0 then max 3 (k + n) else k + n

variable {r : ℕ} (g : ℕ) (w : Fin r → ℂ) (z : List ℂ) (a : List ℕ)

/-- The classes on the space of a vertex. -/
abbrev vertexRing : Subalgebra ℂ (ComplexCohomology (Moduli g (numPoints g z.length a.length))) :=
  evenRing (Moduli g (numPoints g z.length a.length))

/-- The cotangent line class of a contracted curve at its `j`-th special point: first come the
nodes, then the marked points. -/
def psi (j : ℕ) : vertexRing g z a :=
  if h : j < numPoints g z.length a.length then cotangentClass ⟨j, h⟩ else 0

/-- The part of a vertex in the Euler class of `H¹(f^*T) - H⁰(f^*T)`.  A contracted curve gives the
dual of its Hodge bundle tensored with the tangent space, less this space, and every node the
tangent space. -/
def mapClass : vertexRing g z a :=
  algebraMap ℂ _ ((∏ t, w t) ^ (z.length - 1 : ℤ)) * ∏ t, dualHodgeClass _ _ (w t)

/-- The part of a vertex in the Euler class of the moving part of `Aut C - Def C`.  A node is
smoothed in the tensor product of its two tangent lines.  At a point that is neither a node nor
marked a component has a moving infinitesimal automorphism, with the weight of its tangent line. -/
def curveClass : vertexRing g z a :=
  if 2 < 2 * g + z.length + a.length then
    ∏ j : Fin z.length, Ring.inverse (algebraMap ℂ _ z[j] - psi g z a j)
  else algebraMap ℂ _ <|
    if z.length + a.length = 1 then z.sum else if z.length = 1 then 1 else z.sum⁻¹

/-- The cotangent line class of `C` at the `j`-th marked point of the vertex.  If this lies on a
component that is not contracted, the class is minus the weight of the tangent line there. -/
def markClass (j : ℕ) : vertexRing g z a :=
  if 2 < 2 * g + z.length + a.length then psi g z a (z.length + j)
  else algebraMap ℂ _ (-z.sum)

/-- The part of a vertex in the integrand. -/
def vertexClass : vertexRing g z a :=
  mapClass g w z a * curveClass g z a * ∏ j : Fin a.length, markClass g z a j ^ a[j]

/-- The weights of the tangent lines at a vertex of the components that are not contracted: first
come the given weights `x` of the discs, if the curves have a boundary, then those of the covers. -/
def branches {K : Type*} [Field K] {V E r : ℕ} (w : Fin V → Fin r → K)
    (ends : Fin E → Bool → Fin V × Fin r) (d : Fin E → ℕ) (x : Fin V → List K) (i : Fin V) :
    List K :=
  x i ++ (((List.finRange E).flatMap fun e => [(e, false), (e, true)]).filter fun h =>
    (ends h.1 h.2).1 = i).map fun h => w i (ends h.1 h.2).2 / d h.1

/-- The **integral over a fixed locus** in the space of stable maps to `X`, with the vertices
`Fin V` and the covers `Fin E`: the integral of the given powers of the cotangent line classes at
the marked points against the inverse of the Euler class of the virtual normal bundle.  The locus is
the product of the moduli spaces of the contracted curves up to the automorphisms of the covers.  In
a fixed map of a bordered curve discs are joined to the closed curve, with the weights `x`, and this
is the part of the closed curve and of the nodes.  For the resolved conifold the integrand is the
quotient of the Euler classes of the bundles with the fibres `H¹(C, f^*T)`, `Aut C`, `H⁰(C, f^*T)`
and `Def C` over the fixed maps: `GromovWitten.FixedMaps.integral_eq_graphClass`.

See more: faber-pandharipande-hodge-integrals-gromov p.10
See more: lllz-mathematical-theory-topological p.50
See more: Graber–Pandharipande, Localization of virtual classes (1999), §4
Convention: one summand of p.10's formula, for any `X` with isolated fixed points; the integrand is a product of cotangent line classes; symmetries of the shape are not divided out; as on p.10 a vertex that is a point has the space of one point; weights are values at a parameter where no denominator is `0`. -/
def integral {V E r : ℕ} (g : Fin V → ℕ) (w : Fin V → Fin r → ℂ)
    (ends : Fin E → Bool → Fin V × Fin r) (l : Fin E → Fin r → ℤ) (d : Fin E → ℕ)
    (a : Fin V → List ℕ) (x : Fin V → List ℂ := fun _ => []) : ℂ :=
  let z := branches w ends d x
  (∏ e, coverClass (w (ends e false).1 (ends e false).2) (w (ends e false).1) (l e) (d e)) *
    DeligneMumford.productIntegral g (fun i => numPoints (g i) (z i).length (a i).length)
      (∏ i, evenPullback ⟨fun y => y i, continuous_apply i⟩ (vertexClass (g i) (w i) (z i) (a i)) :
        evenRing (∀ i, Moduli (g i) (numPoints (g i) (z i).length (a i).length))).1 / ∏ e, (d e : ℂ)

end FixedLocus

end FurtherNotions
