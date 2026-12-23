/-
The skein-valued count of bare curves with boundary on a brane.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Homfly.FramedAnnulus.SkeinCount.Completion
import Canon.Homfly.FramedAnnulus.SkeinCount.CurveClass
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Mathlib.Order.Filter.Germ.Basic

/-!
# The skein-valued count of bare curves

The bare curves that solve a regular perturbation are counted by their boundaries in the skein of
the brane.  So the count is a function of the perturbation.  A count without mention of the
perturbation is a constant function.

## Main definitions

* `SkeinCount.HasWeight`: the weight of a regular solution of a perturbation.
* `SkeinCount.HasTerm`: the contribution of a regular solution.
* `SkeinCount.IsRegular`: the regular perturbations, for which curves are counted.
* `SkeinCount.IsMaslovZero`: Lagrangians of Maslov class zero in Calabi–Yau threefolds.
* `SkeinCount.IsCount`: the skein-valued count, a function of the perturbation.
-/

open AlgebraicTopology Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  (B : Brane J i 𝔰) {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- The set `O` of bare maps is **open** among the nearly holomorphic ones: those that tend to a
member of `O` lie in `O` from some point on. -/
def IsOpenSet (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) {L : Set X}
    (O : Set (BareMap L)) : Prop :=
  ∀ v ∈ O, ∀ P, ∀ᶠ q in v.approach P, q.1.IsNearlyHolomorphic σ J → q.1 ∈ O

section Solution

variable (Λ : Perturbation σ J (range i)) (u : BareMap (range i))

/-- The **moduli space** of the perturbation for the class `A` in `H₂(X, L)`: the bare maps of this
class that solve some branch. -/
def moduli (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) :
    Set (BareMap (range i)) :=
  {u | (∃ k, u.IsHolomorphic (Λ.branch u k)) ∧ HasClass (range i) u.toFun A}

variable (𝔰) in
/-- The bare map `u` is a regular solution of the perturbation and has **the weight** `w`: the sum
of its signs for the branches that it solves, divided by the number of all branches.

On the components of `X` that `u` meets, each branch `k` that it solves is an almost complex
structure `J' k` of `X`, and it stays so on an open set of bare maps round `u`, up to the order of
the branches.  For `J' k` the curve `u` is cut out transversally, with a sign.  When the
perturbation is one almost complex structure of `X`, the weight is the sign.

See more: ekholm-shende-skeins-branes p.37
See more: ekholm-shende-skeins-branes p.24
See more: ekholm-shende-skeins-branes p.26
Convention: rational weights are left open on p. 24: each of the `N` branches counts `1 / N`, as for multisections (p. 26), with the sign of p. 37. Near a solution each branch that it solves is one almost complex structure of `X`, with which the curve is cut out transversally; branches are matched up to order. -/
def HasWeight (w : ℚ) : Prop :=
  (∃ k, u.IsHolomorphic (Λ.branch u k)) ∧
    ∃ (J' : Fin Λ.number → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      (ε : Fin Λ.number → ℤˣ),
      (∀ k, u.IsHolomorphic (Λ.branch u k) →
        (∀ p, ∀ x ∈ connectedComponent (u.toFun p), Λ.branch u k p x = J' k x) ∧
          HasSign (J' k) u.toFun i 𝔰 (ε k)) ∧
      (∃ O, IsOpenSet σ J O ∧ u ∈ O ∧ ∀ v ∈ O, ∃ π : Equiv.Perm (Fin Λ.number),
        ∀ k, u.IsHolomorphic (Λ.branch u k) →
          ∀ p, ∀ x ∈ connectedComponent (v.toFun p), Λ.branch v (π k) p x = J' k x) ∧
      w = (∑ᶠ (k) (_ : u.IsHolomorphic (Λ.branch u k)), (ε k : ℤ) : ℤ) / Λ.number

/-- The bare map `u` is an embedding and a regular point of the moduli space of its class,
transverse to the brane, and it **contributes** `x = w(u) z^(-χ(u)) a^(u · C) ⟨∂u⟩` to the
skein-valued count, where `w(u)` is its weight, `χ(u)` the Euler characteristic of its domain,
`u · C` its linking number with the brane and `∂u` its boundary, framed by the vector field of the
brane.

See more: ekholm-shende-skeins-branes p.14
Convention: `L` is one connected thickened planar surface, so there is one framing variable `a`; the solution `u` is a point of the moduli space of its own class in `H₂(X, L)`. The sum over this space is taken in `IsCount`. -/
def HasTerm (hJ : IsAlmostComplexStructure J) (x : CountSkein F) : Prop :=
  (∃ A, u ∈ moduli Λ A) ∧ Function.Injective u.toFun ∧ B.chain.IsTransverse u.toFun ∧
    ∃ (w : ℚ) (D : Homfly.ClosedLink F), HasWeight 𝔰 Λ u w ∧ IsBoundaryLink i B.field u.toFun D ∧
      x = HahnSeries.single (-eulerCharacteristic u.carrier) (LaurentPolynomial.C w *
        LaurentPolynomial.T (B.chain.linkingNumber hJ u.toFun)) • linkClass D

/-- The finite list `u` has exactly one member from each class of isomorphic bare maps in `S`. -/
def IsListOf (S : Set (BareMap (range i))) {m : ℕ} (u : Fin m → BareMap (range i)) : Prop :=
  (∀ k, u k ∈ S) ∧ ∀ v ∈ S, ∃! k, v.IsIsomorphic (u k)

/-- The **solutions** of the perturbation in `S` with Euler characteristic at least `n`. -/
def solutions (S : Set (BareMap (range i))) (n : ℤ) : Set (BareMap (range i)) :=
  {u ∈ S | (∃ A, u ∈ moduli Λ A) ∧ n ≤ eulerCharacteristic u.carrier}

/-- The perturbation is **regular** for the bare maps in `S` with Euler characteristic at least `n`:
up to isomorphism it has finitely many solutions of this kind, and each of them has a contribution.

So each of these solutions is embedded and cut out transversally, with a weight.  Its interior misses
the brane and is transverse to the four-chain, and its boundary is a framed link. -/
def IsRegular (hJ : IsAlmostComplexStructure J) (S : Set (BareMap (range i))) (n : ℤ) : Prop :=
  (∃ (m : ℕ) (u : Fin m → BareMap (range i)), IsListOf (solutions Λ S n) u) ∧
    ∀ u ∈ solutions Λ S n, ∃ y, HasTerm B Λ u hJ y

end Solution

/-- The bare maps **of the class** `d` in `H₂(X, L)`. -/
def ofClass {L : Set X} (d : relativeHomology ℤ (univ : Set X) L (subset_univ _) 2) :
    Set (BareMap L) :=
  {u | HasClass L u.toFun d}

/-- The **small perturbations** of `J`, as a filter. -/
def smallPerturbations (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (L : Set X) :
    Filter (Perturbation σ J L) :=
  ⨅ ε : Ioi (0 : ℝ), 𝓟 {Λ | Λ.IsSmall ε}

/-- A **complex volume form** of `X`, which makes it a Calabi–Yau threefold: a smooth form `Ω` of
type `(3, 0)` for `J`, without zeros. -/
def IsVolumeForm (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ) : Prop :=
  (∀ a : Fin 3 → ∀ x : X, TangentSpace 𝓘(ℝ, E) x,
    (∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, a k x⟩ : TangentBundle 𝓘(ℝ, E) X)) →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun x => Ω x fun k => a k x) ∧
  (∀ x v, Ω x (Function.update v 0 (J x (v 0))) = Complex.I * Ω x v) ∧ ∀ x, Ω x ≠ 0

/-- The map `i` is a **Lagrangian of Maslov class zero** in a Calabi–Yau threefold: `σ` tames `J`,
there is a complex volume form of `X`, and its phase on the tangent spaces of the Lagrangian is a
continuous function `θ` with real values, up to multiples of `π`. -/
def IsMaslovZero (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : thickening F → X) :
    Prop :=
  σ.IsTamed J ∧ σ.IsLagrangianEmbedding (𝓡 3) i ∧ ∃ Ω, IsVolumeForm J Ω ∧
    ∃ θ : thickening F → ℝ, Continuous θ ∧ ∀ m, ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
      (Complex.exp (-θ m * Complex.I) *
        Ω (i m) fun k => mfderiv (𝓡 3) 𝓘(ℝ, E) i m (v k)).im = 0

variable (σ) in
/-- Let `L` be a Lagrangian of Maslov class zero in the Calabi–Yau threefold `X`, with the brane
`B`, and let `S` be the set of the bare maps of a class `d` in `H₂(X, L)`, or a part of it.  **The
skein-valued count** of the bare curves in `S` is the function `Z` of the perturbation with
`Z(Λ) = ∑ w(u) z ^ (-χ(u)) a ^ (u · C) ⟨∂u⟩` for regular `Λ`.  Here the sum is over the solutions
`u` of `Λ` in `S`, up to isomorphism.

The sum is a series in `z`.  For each `n`, the perturbation is regular for the maps of the class
with Euler characteristic at least `n`, and all others contribute multiples of `z ^ (1 - n)`.  There
are such perturbations of `J` as small as wished.  Large ones are left out, so `Z` is a germ.  An
element of the completed skein in its place stands for the constant function: then it is the count
for all small regular perturbations.

See more: ekholm-shende-skeins-branes p.14
See more: ekholm-shende-skeins-branes p.40
See more: ekholm-shende-skeins-branes p.15
Convention: `Z(λ)` is fixed for small regular `λ` only; how small may depend on the power of `z` (p. 26). That an adequate scheme is given (p. 40) means that some regular `λ` are as small as wished. `S` may be a part of the class (p. 43). `L` is one thickened planar surface. -/
def IsCount (hJ : IsAlmostComplexStructure J) (S : Set (BareMap (range i)))
    (Z : (smallPerturbations σ J (range i)).Germ (CompletedSkein F)) : Prop :=
  IsMaslovZero σ J i ∧ ∃ (d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)
      (f : Perturbation σ J (range i) → CompletedSkein F), S ⊆ ofClass d ∧ Z = f ∧ ∀ n : ℤ,
    (∃ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass d) n) ∧
      ∀ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass d) n →
        ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (y : Fin m → CountSkein F),
          IsListOf (solutions Λ S n) u ∧ (∀ k, HasTerm B Λ (u k) hJ (y k)) ∧
            (f Λ).1 (1 - n) = (∑ k, y k : CountSkein F)

end SkeinCount
