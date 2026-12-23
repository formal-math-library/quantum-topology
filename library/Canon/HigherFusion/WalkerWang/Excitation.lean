/-
Excitations of the Walker–Wang model near the boundary of the half space.
-/
import Canon.HigherFusion.WalkerWang.HalfSpace
import Canon.Quantum.Lattice.QuasiLocal
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Boundary excitations

States of the quasi-local algebra of the Walker–Wang model on the half space, given by embeddings
`ι` of the algebras of finite volumes. A cell belongs to a set of lattice points when the point at
which it is based does: the point of a node, the least end of a cubic edge, the least corner of a
square.

Locality has a scale `ℓ`, at least the range of the terms: excitations are compared with the ground
state by the operators of balls of radius `ℓ` that avoid their regions, and the regions are more
than `2 * ℓ` apart, so no such ball encloses one. An operator on a ring round a region could measure
its charge.

## Main definitions

* `HigherFusion.WalkerWang.TermIndex` and `HigherFusion.WalkerWang.hamiltonianTerms`: the terms
  of the Hamiltonian.
* `HigherFusion.WalkerWang.IsViolatedIn`: a term in a region is violated.
* `HigherFusion.WalkerWang.IsFrustrationFree`: the ground states.
* `HigherFusion.WalkerWang.IsExcitation`: states that differ from a ground state in finitely many
  regions only.
* `HigherFusion.WalkerWang.energy`: their energy.
* `HigherFusion.WalkerWang.CarriesTo`: an operator near a region carries one state to another, as
  seen near that region.
* `HigherFusion.WalkerWang.IsElementaryPair`: two excitations of simple type near the boundary.
* `HigherFusion.WalkerWang.IsStringState`: the states made by a string operator along a path.
* `HigherFusion.WalkerWang.IsDeconfined`: the type is found at arbitrarily distant ends of
  strings, with bounded energy.
-/

open Quantum.Lattice

namespace HigherFusion.WalkerWang

/-- The point at which a site is based. -/
def basePoint : Site → Point
  | Sum.inl (Sum.inl e) => e.1
  | Sum.inl (Sum.inr e) => e.1
  | Sum.inr x => x.1

/-- The `r`-neighbourhood of a set of lattice points: the points within distance `r` of it in each
coordinate.

See more: standard notion (the closed neighbourhood of a subset of the lattice in the maximum metric)
Convention: distances are taken in the maximum of the three coordinate differences; the neighbourhood stays inside the half space. -/
def nbhd (R : Set Point) (r : ℕ) : Set Point :=
  {q | ∃ p ∈ R, |q.1 - p.1| ≤ r ∧ |q.2.1 - p.2.1| ≤ r ∧ |(q.2.2 : ℤ) - p.2.2| ≤ r}

/-- A box of lattice points standing on the boundary plane, of side at least `L` in each
direction: the regions near the boundary.

See more: kbs-three-dimensional-topological p.35
Convention: a region is near the boundary when it is a box with its foot in the boundary plane; its sides, the height too, are bounded below by L. -/
def IsSurfaceBox (L : ℕ) (R : Finset Point) : Prop :=
  ∃ (a b : ℤ × ℤ) (h : ℕ), L ≤ h ∧ a.1 + L ≤ b.1 ∧ a.2 + L ≤ b.2 ∧
    R = Finset.Icc (a.1, a.2, 0) (b.1, b.2, h)

/-- Translation of the half space along its boundary plane. -/
def translate (v : ℤ × ℤ) (p : Point) : Point :=
  (p.1 + v.1, p.2.1 + v.2, p.2.2)

theorem translate_injective (v : ℤ × ℤ) : Function.Injective (translate v) := fun p q h => by
  simp only [translate, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

/-- A path of neighbouring lattice points of the half space. -/
def IsPath (γ : List Point) : Prop :=
  γ ≠ [] ∧
    γ.IsChain fun p q => |p.1 - q.1| + |p.2.1 - q.2.1| + |(p.2.2 : ℤ) - q.2.2| = 1

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice) (T : FusionTheory M)
  (B : T.Braiding) {A : Type*} [CStarAlgebra A]
  (ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A)

/-- An element of the algebra is an operator of a finite volume based in the set `K`. -/
def IsSupportedIn (K : Set Point) (a : A) : Prop :=
  ∃ X : Finset Site, (∀ s ∈ X, basePoint s ∈ K) ∧ a ∈ Set.range (ι X)

/-- A term of the Hamiltonian: one for each node, the vertex term, and one for each plaquette.

See more: kbs-three-dimensional-topological p.30
Convention: the sum -∑_v P_v - ∑_p P_p is indexed by the trivalent vertices of the resolved lattice and by the squares of the cubic lattice, those in the boundary plane included. -/
abbrev TermIndex : Type := Node ⊕ Plaquette

/-- The point at which a term is based: that of its node or the least corner of its plaquette. -/
def termPoint : TermIndex → Point :=
  Sum.elim (fun x => x.1) fun P => P.1

variable {ι} (hι : IsQuasiLocalAlgebra (localDim T) ι)

/-- The terms of the Walker–Wang Hamiltonian `H = -∑_v A_v - ∑_p B_p` in the quasi-local
algebra, one for each node and one for each plaquette, those in the boundary plane included.

See more: kbs-three-dimensional-topological p.30 ; kbs-three-dimensional-topological p.20
Convention: the half space is infinite, so H is minus the formal sum of this family of its terms, indexed by nodes and plaquettes, in the quasi-local algebra; the smooth boundary keeps every vertex and plaquette of the boundary plane and no string ends there. -/
noncomputable def hamiltonianTerms (_hι : IsQuasiLocalAlgebra (localDim T) ι) : TermIndex → A :=
  Sum.elim (fun x => ι _ (vertexTerm S T x)) fun P => ι _ (plaquetteTerm S T B P)

/-- A ground state of the Walker–Wang model on the half space: a state `ω` with value one on
every vertex term and on every plaquette term, those in the boundary plane included.

See more: kbs-three-dimensional-topological p.30 ; kbs-three-dimensional-topological p.34
Convention: P_v = P_p = 1, which defines the ground states in the source, is read in infinite volume as expectation one in a state of the quasi-local algebra, for a projection the same as fixing the vector of the state; other ground states of the dynamics are not meant. -/
def IsFrustrationFree (ω : A →ₗ[ℂ] ℂ) : Prop :=
  CStarAlgebra.IsState ω ∧ ∀ k, ω (hamiltonianTerms S T B hι k) = 1

/-- Some term based in the region `R` is violated in the state `ψ`: its value is less than one.

See more: kbs-three-dimensional-topological p.35 ; kbs-three-dimensional-topological p.34
Convention: a defect at a spot is a vertex or plaquette term based there, a node at its vertex and a square at its least corner, with expectation below one; for an eigenstate of the terms, value zero. -/
def IsViolatedIn (R : Finset Point) (ψ : A →ₗ[ℂ] ℂ) : Prop :=
  ∃ k, termPoint k ∈ R ∧ (ψ (hamiltonianTerms S T B hι k)).re < 1

/-- A state that carries excitations, at the locality scale `ℓ`, in the finitely many regions `Rs`
over the ground state `ω`: any two regions are further apart than `2 * ℓ`, and no operator of a
ball of radius `ℓ` that meets none of the regions tells the state from `ω`. The charge in a region
is left free, the trivial one included.

See more: kbs-three-dimensional-topological p.34 ; kbs-three-dimensional-topological p.35
See more: kitaev-anyons p.19
See more: kitaev-anyons p.35
See more: kitaev-anyons p.68
Convention: balls and distances are those of the maximum metric, balls cut off by the boundary plane; regions are finite point sets; ℓ is at least 2, the range of a term, as the scale is large compared with it; no term need be violated. -/
structure IsExcitation (ℓ : ℕ) (ω ψ : A →ₗ[ℂ] ℂ) (Rs : Finset (Finset Point)) : Prop where
  vacuum : IsFrustrationFree S T B hι ω
  isState : CStarAlgebra.IsState ψ
  range_le : 2 ≤ ℓ
  separated : ∀ R ∈ Rs, ∀ R' ∈ Rs, R ≠ R' → Disjoint (nbhd R (2 * ℓ)) (R' : Set Point)
  agrees : ∀ x : Point, (∀ R ∈ Rs, Disjoint (nbhd {x} ℓ) (R : Set Point)) →
    ∀ a, IsSupportedIn T ι (nbhd {x} ℓ) a → ψ a = ω a

/-- The energy of a state over the ground states: the sum over all nodes and plaquettes of the
values at `1 - A_v` and at `1 - B_p`, the amounts by which the terms fall short of one.

See more: kbs-three-dimensional-topological p.35 ; kbs-three-dimensional-topological p.30
Convention: measured from the ground states, each term counting ψ(1 - term) ≥ 0, so for an eigenstate of all terms the number of those violated; the sum may be infinite; off states, a default, real parts are clamped at zero. -/
noncomputable def energy (ψ : A →ₗ[ℂ] ℂ) : ENNReal :=
  ∑' k, ENNReal.ofReal (ψ (1 - hamiltonianTerms S T B hι k)).re

/-- The state made from `ψ` by the operator `a`: `x ↦ ψ (a* x a) / ψ (a* a)`, which is the vector
state of `aΩ` normalised when `ψ` is that of `Ω`.

See more: standard notion (Bagarello–Trapani–Triolo, Representable states on quasi-local quasi ∗-algebras,
arXiv:1012.1421, §III) ; kbs-three-dimensional-topological p.35
Convention: it is the zero functional where ψ (a* a) = 0; uses ask ψ (a* a) ≠ 0. -/
noncomputable def transform (ψ : A →ₗ[ℂ] ℂ) (a : A) : A →ₗ[ℂ] ℂ :=
  (ψ (star a * a))⁻¹ • ψ.comp ((LinearMap.mulLeft ℂ (star a)).comp (LinearMap.mulRight ℂ a))

/-- The particle that the state `ψ` has at the region `R` differs from that of `ψ'` by a local
operator: for some `r` an operator supported within `r` of `R`, well away from the other regions
`avoid`, makes from `ψ` a state that looks like `ψ'` on every neighbourhood of `R` that keeps
clear of them. Two particles differ so exactly when they are of one type.

See more: kbs-three-dimensional-topological p.34
See more: lkw-classification-3-1d p.5
Convention: "differ by local operators" is read as a step from ψ to ψ', the way back existing for simple types; local is within a quarter of the distance to the other particles; the states are compared near R, clear of those particles, which may differ between them; users ask that ψ, ψ' be states. -/
def CarriesTo (_hι : IsQuasiLocalAlgebra (localDim T) ι) (R : Finset Point)
    (avoid : Finset (Finset Point)) (ψ ψ' : A →ₗ[ℂ] ℂ) : Prop :=
  ∃ (r : ℕ) (a : A), IsSupportedIn T ι (nbhd R r) a ∧
    (∀ R' ∈ avoid, Disjoint (nbhd R (4 * r + 8)) (R' : Set Point)) ∧ ψ (star a * a) ≠ 0 ∧
    ∀ r' : ℕ, (∀ R' ∈ avoid, Disjoint (nbhd R (r' + 4)) (R' : Set Point)) →
      ∀ x, IsSupportedIn T ι (nbhd R r') x → ψ' x = transform ψ a x

/-- The excitation `ψ` cannot be split further at the region `R`, with partner at `R'`: whatever
an operator near `R` makes of it is carried back to it by an operator near `R`. A sum of types,
or an entangled state of the two ends, is not of this kind. The operator acts within an eighth of
the distance to the partner, so that the one undoing it has room within a quarter. -/
def IsUnsplittable (R R' : Finset Point) (ψ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ (r : ℕ) (a : A), IsSupportedIn T ι (nbhd R r) a →
    Disjoint (nbhd R (8 * r + 64)) (R' : Set Point) → ψ (star a * a) ≠ 0 →
      CarriesTo T hι R {R'} (transform ψ a) ψ

/-- Two particles of simple type near the boundary plane: a state with excitations over `ω`, at
the scale `ℓ`, in two boxes standing on the plane, of side at least `L` and further apart than
`L + 128`, neither of which can be split further by small local perturbations near it. The trivial
type is a simple type too.

See more: kbs-three-dimensional-topological p.34 ; kbs-three-dimensional-topological p.35 ; lkw-classification-3-1d p.5
Convention: simple is read on states: whatever an operator within an eighth of the distance makes of ψ at one box, an operator within a quarter carries back, so no sum of types and no entangled ends; two particles, in boxes on the boundary of side ≥ L, more than L + 128 apart. -/
structure IsElementaryPair (ℓ L : ℕ) (R R' : Finset Point) (ω ψ : A →ₗ[ℂ] ℂ) : Prop where
  box : IsSurfaceBox L R
  box' : IsSurfaceBox L R'
  apart : Disjoint (nbhd R (L + 128)) (R' : Set Point)
  isExcitation : IsExcitation S T B hι ℓ ω ψ {R, R'}
  unsplittable : IsUnsplittable T hι R R' ψ
  unsplittable' : IsUnsplittable T hι R' R ψ

/-- The state `ψ` is made from `ω` by a string operator `W` along the lattice path `γ` from `R`
to `R'`: `W` is supported within `w` of the path, commutes with the Hamiltonian except at the
endpoints, that is with every term based further than `w` from the two end regions, and leaves
excitations at the scale `ℓ` in these two regions only.

See more: kbs-three-dimensional-topological p.35
See more: kbs-three-dimensional-topological p.19
Convention: a string operator is any operator with these properties; its label is not part of it but the type found at its ends; the path may run anywhere in the half space, as the boundary is not singled out; an endpoint is a finite region with the margin w. -/
structure IsStringState (ℓ w : ℕ) (γ : List Point) (R R' : Finset Point) (ω ψ : A →ₗ[ℂ] ℂ)
    (W : A) : Prop where
  path : IsPath γ ∧ (∃ p ∈ γ.head?, p ∈ R) ∧ (∃ p ∈ γ.getLast?, p ∈ R') ∧
    IsSupportedIn T ι (nbhd {p | p ∈ γ} w) W
  commutes : ∀ k, termPoint k ∉ nbhd R w → termPoint k ∉ nbhd R' w →
    Commute W (hamiltonianTerms S T B hι k)
  ne_zero : ω (star W * W) ≠ 0
  eq_transform : ψ = transform ω W
  isExcitation : IsExcitation S T B hι ℓ ω ψ {R, R'}

/-- The type that `ψ` has at `R`, with partner at `R'`, is deconfined: it is found at the end of
string operators that commute with the Hamiltonian except at their endpoints. With one width and
one bound on the energy, for every `L` a string from `R` makes a particle of this type and a
partner at distance at least `L`, in a translate of `R` along the boundary plane.

See more: kbs-three-dimensional-topological p.35 ; kbs-three-dimensional-topological p.34
See more: kbs-three-dimensional-topological p.19
Convention: being deconfined is a property of the type, read off ψ by CarriesTo at R; for a mixture: some part is deconfined; the strings may run through the bulk or along the surface; as the partner is a translate of R, no energy cost along the string makes the energy bounded independently of L. -/
def IsDeconfined (ℓ : ℕ) (R R' : Finset Point) (ω ψ : A →ₗ[ℂ] ℂ) : Prop :=
  ∃ (w : ℕ) (e : NNReal), ∀ L : ℕ, ∃ (R'' : Finset Point) (γ : List Point) (W : A),
    let ψ' := transform ω W
    Disjoint (nbhd R L) (R'' : Set Point) ∧ (∃ v : ℤ × ℤ, R'' = R.image (translate v)) ∧
      IsStringState S T B hι ℓ w γ R R'' ω ψ' W ∧
      energy S T B hι ψ' ≤ e ∧ CarriesTo T hι R {R', R''} ψ ψ'

end HigherFusion.WalkerWang
