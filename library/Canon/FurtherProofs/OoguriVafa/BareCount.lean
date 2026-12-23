/-
The skein-valued count of the bare curves of a class with boundary on a Lagrangian.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count

/-!
# The skein-valued count of the bare curves of a class

The bare curves of a class in `H₂(X, L)` that solve a generic perturbation are counted by their
boundaries in the skein of the Lagrangian `L`.  Closed components count, too.

## Main definitions

* `FurtherProofs.OoguriVafa.genericPerturbations`: the perturbations for which curves are counted.
* `FurtherProofs.OoguriVafa.HasBareWeight`: the weight of a curve.
* `FurtherProofs.OoguriVafa.IsBareCount`: the count.
-/

open AlgebraicTopology Set SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- **The sign of the closed components** of a bare map: the product of `(-1) ^ (g - 1)` over the
components of its domain without boundary, where `g` is the genus.  A sphere has the sign `-1`. -/
def genusSign {X : Type} [TopologicalSpace X] {L : Set X} (u : BareMap L) : ℤˣ :=
  (-1) ^ (eulerCharacteristic
    {p : u.carrier | Disjoint (connectedComponent p) ((𝓡∂ 2).boundary u.carrier)} / 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)}

/-- The bare map `u` is a regular solution of the perturbation `Λ` and has **the weight** `w` in the
count of bare curves: its weight `SkeinCount.HasWeight`, a signed share of the branches, times the
sign of its closed components.

See more: ekholm-shende-skeins-branes p.24
See more: ekholm-shende-skeins-branes p.25
See more: ekholm-shende-skeins-branes p.42
Convention: p. 24 asks for weights that agree where curves are glued at `L` (p. 25). With the relation on p. 42 this forces our sign: a closed component of genus `g` has `(-1) ^ (g - 1)` times the complex orientation, as in Gromov-Witten theory. All others have the orientation of p. 37. -/
def HasBareWeight (𝔰 : Manifold.SpinStructureB _ p₀) {σ : SymplecticForm 𝓘(ℝ, E) X}
    (Λ : Perturbation σ J (range i)) (u : BareMap (range i)) (w : ℚ) : Prop :=
  ∃ v, HasWeight 𝔰 Λ u v ∧ w = (genusSign u : ℤ) * v

variable {𝔰 : Manifold.SpinStructureB _ p₀} (B : Brane J i 𝔰)

/-- **The generic perturbations** of `J` smaller than `ε`, for the curves of the class `A` in
`H₂(X, L)` with Euler characteristic at least `n`: each solution of this kind is regular, embedded
and transverse to the brane, so that it has a weight and its boundary is a framed link.

See more: ekholm-shende-skeins-branes p.37
See more: ekholm-shende-skeins-branes p.26
Convention: a curve with a term has a sign: it is immersed, cut out transversely and oriented; being injective, it is embedded. p. 37 perturbs `J`; multiple covers need the perturbations of p. 26, here smaller than `ε`, which keeps a tame `J` tame. A scheme may be a limit over types (p. 26): one `n` at a time. -/
def genericPerturbations (σ : SymplecticForm 𝓘(ℝ, E) X) (hJ : IsAlmostComplexStructure J)
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) (n : ℤ) (ε : ℝ) :
    Set (Perturbation σ J (range i)) :=
  {Λ | Λ.IsSmall ε ∧ IsRegular B Λ hJ {u | HasClass (range i) u.toFun A} n}

/-- **The contribution** `w z ^ (-χ(u)) a ^ (u · C) ⟨D⟩` of a bare map `u` with the weight `w` and
the framed boundary link `D`. -/
def bareTerm (hJ : IsAlmostComplexStructure J) (w : ℚ) (u : BareMap (range i))
    (D : Homfly.ClosedLink F) : CountSkein F :=
  (HahnSeries.single (-eulerCharacteristic u.carrier) (LaurentPolynomial.C w *
    LaurentPolynomial.T (B.chain.linkingNumber hJ u.toFun)) : Scalars) • linkClass D

variable {B} {σ : SymplecticForm 𝓘(ℝ, E) X} {hJ : IsAlmostComplexStructure J}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {n : ℤ} {ε : ℝ}

/-- The element `x` of the completed skein of the Lagrangian `L` is, modulo `z ^ (1 - n)`, **the
skein-valued count** `⟪L⟫_{X, A, Λ}` of the bare curves of the class `A` in `H₂(X, L)` for the
generic perturbation `Λ`: the sum of `w(u) z ^ (-χ(u)) a ^ (u · C) ⟨∂u⟩` over the solutions `u` of
this class, up to isomorphism.

The count is a series in `z`, given coefficient by coefficient: no solution has the Euler
characteristic `N` or more, and finitely many have one that is at least `n`.  So `x` is the whole
series if this holds for all `n`.  The form `σ` is meant to tame `J`.

See more: ekholm-shende-skeins-branes p.14
See more: ekholm-shende-skeins-branes p.40
See more: ekholm-shende-skeins-branes p.42
Convention: the count is read modulo `z ^ (1 - n)`, from the curves with `n ≤ χ(u) < N` (p. 40), as `Λ` may depend on `n` (p. 26); all `n` together give the series. In `w(u)` a closed component of genus `g` has our sign `(-1) ^ (g - 1)`, which pp. 25 and 42 force. `L` is a thickened surface: one variable `a`. -/
def IsBareCount (Λ : genericPerturbations B σ hJ A n ε) (N : ℤ) (x : CompletedSkein F) : Prop :=
  let M : Set (BareMap (range i)) :=
    {u | (∃ k, u.IsHolomorphic (Λ.1.branch u k)) ∧ HasClass (range i) u.toFun A}
  let S : Set (CountSkein F) := {y | ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (w : Fin m → ℚ)
    (D : Fin m → Homfly.ClosedLink F), IsListOf {u ∈ M | n ≤ eulerCharacteristic u.carrier} u ∧
      (∀ k, HasBareWeight 𝔰 Λ.1 (u k) (w k) ∧ IsBoundaryLink i B.field (u k).toFun (D k)) ∧
      y = ∑ k, bareTerm B hJ (w k) (u k) (D k)}
  (∀ u ∈ M, eulerCharacteristic u.carrier < N) ∧ S.Nonempty ∧ ∀ y ∈ S, x.1 (1 - n) = y

end FurtherProofs.OoguriVafa
