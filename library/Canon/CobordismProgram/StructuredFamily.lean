import Canon.Bordism.Higher.Structured

/-!
# Smooth families of manifolds with a tangential structure in euclidean space

The cobordism category of Galatius, Madsen, Tillmann and Weiss, and the spaces of manifolds by
which its classifying space is computed, are made of smooth families of manifolds with a
tangential structure: submanifolds of `ℝ^∞ × ℝ^k × |Δ^l|_e` that lie over an open set `Ω` of
`ℝ^k × |Δ^l|_e`, submerse onto the extended simplex and are proper over `Ω`, with a bundle map
from their vertical tangent bundle to a vector bundle `E`. As for the structured bordisms of
`Canon.Bordism.Higher.Structured`, a family is recorded inside `ℝ^∞` by the graph of its bundle
map, so that the union of two families is the union of their graphs.

## Main definitions

* `CobordismProgram.IsBundleMap F M f`: `f` is a bundle map from the vertical tangent bundle of
  `M` to the bundle `E`.
* `CobordismProgram.IsStructuredFamily F E d Ω G`: the set `G` is the graph of a smooth family
  over `Ω` of `d`-manifolds with an `E`-structure, in finitely many coordinates near each
  parameter.
-/

namespace CobordismProgram

open Bundle HigherBord

variable {r k l : ℕ}

/-- The set `M ⊆ ℝ^r × ℝ^k × |Δ^l|_e` is a smooth family, parametrised by the extended simplex,
of submanifolds of dimension `d` of `ℝ^r × ℝ^k` lying over the set `Ω` of `ℝ^k × |Δ^l|_e`: it is
compact over each compact subset of `Ω`, that is, proper over `Ω`, and it is a submanifold of
dimension `d + l` that submerses onto the extended simplex. For `k = 1`, `r = d - 1 + n` and `Ω`
everything these are the elements of the source's `D_d(X; n)` at the extended simplex `X`; with
`Ω` the slab between two functions of the parameter they are the manifolds of its `C_d^⋔`
without their condition at the two ends.

See more: gmtw-homotopy-type-cobordism p.14
Convention: parameter manifolds are the extended simplices, at which the source forms representing spaces; as a generalisation, k heights and any set Ω of heights and parameters (open in the uses) replace one height and all of ℝ × X. -/
structure IsFamily (d : ℕ) (Ω : Set ((Fin k → ℝ) × ExtSimplex l)) (M : Set (Total r k l)) :
    Prop where
  /-- The family lies over `Ω`. -/
  mem_domain : ∀ x ∈ M, x.2 ∈ Ω
  /-- The projection to `Ω` is proper. -/
  isCompact_inter : ∀ K ⊆ Ω, IsCompact K → IsCompact (M ∩ Prod.snd ⁻¹' K)
  /-- The family submerses onto the extended simplex. -/
  submersion : ∀ x ∈ M, IsSubmersiveOnAt (d + l) (Total.toAmbient '' M) (simplexProj r k l)
    (simplexDirection l) x.toAmbient

variable {X : Type} {F : Type} {E : X → Type}

/-- The graph in `ℝ^∞` of a map `f` from the vertical tangent bundle of `M` to the total space
of `E`: the triples of a point of `M`, a vertical vector at it and the value of `f`. -/
def bundleGraph {M : Set (Total r k l)} (f : verticalBundle M → TotalSpace F E) :
    Set (GraphInf F E k l) :=
  Set.range fun q : verticalBundle M =>
    ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), f q)

variable (F) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- The map `f` from the total space of the vertical tangent bundle of the family `M` to the
total space of the bundle `E` is a **bundle map**: it is continuous, and on the vertical tangent
space at each point it is a linear isomorphism onto one fibre of `E`.

See more: gmtw-homotopy-type-cobordism p.19
Convention: the source has bundle maps between vector bundles in general; here the source bundle is the vertical tangent bundle of a family in euclidean space, with its topology as a subspace. -/
def IsBundleMap (M : Set (Total r k l)) (f : verticalBundle M → TotalSpace F E) : Prop :=
  Continuous f ∧ ∀ x : M, ∃ (b : X) (L : verticalSpace M x.1 ≃ₗ[ℝ] E b),
    ∀ v : verticalSpace M x.1, f ⟨(x.1, v.1), x.2, v.2⟩ = TotalSpace.mk' F b (L v)

variable (E)

/-- The set `G` is (the graph of) a **smooth family over the extended simplex of manifolds of
dimension `d` with an `E`-structure**, lying in `ℝ^∞ × ℝ^k` over the set `Ω`: over an open
neighbourhood `U` of each parameter its part is, for some `r`, the graph of a bundle map to `E`
from the vertical tangent bundle of a smooth family in `ℝ^r × ℝ^k` over the part of `Ω` above
`U`, extended by zero to `ℝ^∞`. So the number of coordinates used is bounded over each compact
set of parameters, and need not be bounded on the whole extended simplex. For `l = 0` and `Ω`
everything this is a submanifold of dimension `d` of some `ℝ^r × ℝ^k`, proper over `ℝ^k`, with a
bundle map from its tangent bundle to `E`.

For `E = θ*γ_d` the source's structures are the lifts of the Gauss map through the fibration `θ`.
They are the bundle maps that send each vector to itself; when `θ` is the identity each family has
exactly one. The bundle maps from the tangent bundle of a manifold to `γ_d` form a contractible
space, so the inclusion of the families with lifts into the families with bundle maps is a weak
homotopy equivalence of simplicial sets (`StrictLifts.isWeakEquivalence_ι`), and the category built
from families with bundle maps presents `Cob_θ(d)` only up to homotopy.

See more: gmtw-homotopy-type-cobordism p.20
See more: gmtw-homotopy-type-cobordism p.22
See more: gmtw-homotopy-type-cobordism p.14
Convention: parameters are extended simplices; a structure is a bundle map to E, the form of p.20 up to homotopy, strict lifts being those keeping each vector: their spaces are homotopy equivalent, and the category presents Cob_θ(d) only up to homotopy; E is any family of vector spaces, θ*U_d in the source. -/
def IsStructuredFamily (d : ℕ) (Ω : Set ((Fin k → ℝ) × ExtSimplex l))
    (G : Set (GraphInf F E k l)) : Prop :=
  ∀ s : ExtSimplex l, ∃ U : Set (ExtSimplex l), IsOpen U ∧ s ∈ U ∧
    ∃ (r : ℕ) (M : Set (Total r k l)) (f : verticalBundle M → TotalSpace F E),
      IsFamily d (Ω ∩ Prod.snd ⁻¹' U) M ∧ IsBundleMap F M f ∧
        bundleGraph f = G ∩ {z | z.1.1.2.2 ∈ U}

end CobordismProgram
