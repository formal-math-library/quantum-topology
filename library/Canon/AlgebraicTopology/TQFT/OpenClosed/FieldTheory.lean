/-
Open-closed topological field theories in two dimensions: graded state spaces, the products of
enumerated open-closed surfaces, and the four axioms.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.Basic
import Canon.AlgebraicTopology.TQFT.OpenClosed.DecoratedSurface
import Canon.LinearAlgebra.SuperVectorSpace.Decomposition
import Canon.Skein.Stated
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Open-closed topological field theories

An open-closed topological field theory in two dimensions has a `ℤ/2`-graded space of bulk
states, the states of the closed string, and a `ℤ/2`-graded space of boundary states for every
ordered pair of boundary sectors, the states of the open string that runs from the first sector
to the second.  To an open-closed surface whose incoming string boundaries and whose outgoing
string boundaries are enumerated it gives a linear map, the associated product, from the tensor
product of the state spaces of the incoming string boundaries to that of the outgoing ones.
The products obey four axioms: degree, sewing, permutation symmetry and normalization.

## Main definition

* `OpenClosedTopologicalFieldTheory L`: an open-closed topological field theory with boundary
  sectors labelled by `L`.

## Implementation notes

Surfaces are the `OpenClosedBorderedSurface`s.  An enumeration of the string boundaries is a
pair of lists of pieces, and the sectors of the listed pieces are recorded as two lists `a` and
`b` of type `Option (L × L)`: `none` for a closed string, `some (a, b)` for an open string from
`a` to `b`.  The sewing category is not built.  Its morphisms are the enumerated surfaces up to
`OpenClosedTopologicalFieldTheory.IsEquivalent`, its composition is the relation
`OpenClosedTopologicalFieldTheory.IsSewing`, its identities are the disjoint unions of cylinders
and half-strips (`OpenClosedTopologicalFieldTheory.IsIdentity`), and a functor to linear maps is
a family of products which is the same on equivalent surfaces, carries sewing to composition
and gives the identity on the identities.
-/

open Set TensorProduct
open scoped Manifold ContDiff

universe u v w x

namespace OpenClosedTopologicalFieldTheory

variable {L : Type w}

section Surfaces

/-- The piece runs along the boundary of the oriented surface in the direction of the boundary
orientation (`ε = true`) or in the opposite direction (`ε = false`).  A circle says so by its
mark.  A segment from `x` to `y` is the image of the edge segment from `(0, 0)` to `(0, -1)` of
the half-plane `{x₀ ≥ 0}` under an orientation-preserving chart `ψ` of the surface at its
boundary (`Skein.IsOrientedHalfDisc`); the boundary of the half-plane is oriented in the
direction of decreasing `x₁`, so `ψ (0, 0) = x` and `ψ (0, -1) = y` when the segment runs along
the boundary orientation, and `ψ (0, 0) = y` and `ψ (0, -1) = x` when it runs against it. -/
def HasDirection {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
    [IsManifold (𝓡∂ 2) ∞ W] (o : Manifold.Orientation (𝓡∂ 2) W) (ε : Bool) :
    OpenClosedBorderedSurface.Piece W → Prop
  | (_, .inl δ) => δ = ε
  | (I, .inr (x, y)) => ∃ ψ : EuclideanHalfSpace 2 → W, Skein.IsOrientedHalfDisc o ψ ∧
      range (fun t : unitInterval => ψ ⟨!₂[0, -(t : ℝ)], by simp⟩) = I ∧
        ψ ⟨!₂[0, 0], by simp⟩ = (if ε then x else y) ∧
          ψ ⟨!₂[0, -1], by simp⟩ = if ε then y else x

/-- The piece `k` of the surface `S` is a string boundary with the sector `s`, incoming for
`ε = true` and outgoing for `ε = false`.  It is incoming when its own orientation is the one
which the surface gives to its boundary, and outgoing when it is the opposite one.  The sector
is `none` for a closed string boundary, a circle, and `some (a, b)` for an open string boundary
which runs from a boundary-sector curve labelled `a` to one labelled `b`. -/
def IsString (S : OpenClosedBorderedSurface.{u} L) (ε : Bool) (s : Option (L × L))
    (k : Fin S.n) : Prop :=
  S.label k = none ∧ HasDirection S.orientation ε (S.piece k) ∧
    match s with
    | none => (S.piece k).ends = ∅
    | some (a, b) => S.IsOpenStringBoundary k a b

/-- An enumeration of the string boundaries of the surface `S`: the list `inc` names each
incoming string boundary once, the list `out` names each outgoing string boundary once, and the
lists `a` and `b` give the sectors of the string boundaries named by `inc` and by `out`. -/
def IsEnumeration (S : OpenClosedBorderedSurface.{u} L) {m n : ℕ} (a : Fin m → Option (L × L))
    (b : Fin n → Option (L × L)) (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n) : Prop :=
  Function.Injective inc ∧ Function.Injective out ∧ (∀ i, IsString S true (a i) (inc i)) ∧
    (∀ j, IsString S false (b j) (out j)) ∧ (∀ k s, IsString S true s k → k ∈ range inc) ∧
      ∀ k s, IsString S false s k → k ∈ range out

/-- Two surfaces with enumerated string boundaries are the same: an orientation-preserving
diffeomorphism carries the first surface onto the second, matches the pieces of the boundary
with their orientations and their labels, and carries each enumerated string boundary of the
first surface to the string boundary with the same place in the enumeration of the second. -/
def IsEquivalent (S S' : OpenClosedBorderedSurface.{u} L) {m n : ℕ} (inc : Fin m → Fin S.n)
    (out : Fin n → Fin S.n) (inc' : Fin m → Fin S'.n) (out' : Fin n → Fin S'.n) : Prop :=
  ∃ f : S.W ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.W, S.orientation.Preserves S'.orientation f ∧
    ∃ σ : Fin S.n ≃ Fin S'.n,
      (∀ i, (S.piece i).map f = S'.piece (σ i) ∧ S.label i = S'.label (σ i)) ∧
        (∀ i, σ (inc i) = inc' i) ∧ ∀ j, σ (out j) = out' j

/-- The surface `S` is the surface `S₂` sewn onto the surface `S₁`: the `k`-th outgoing string
boundary of `S₁` is sewn to the `k`-th incoming string boundary of `S₂`, for every `k`.

The two surfaces lie in `S` by continuous injective maps `j₁` and `j₂`, which preserve the
orientation at every point off the boundary.  Together they cover `S`, and they meet exactly
along the sewn string boundaries.  The `k`-th outgoing string boundary of `S₁` and the `k`-th
incoming string boundary of `S₂` have the same image, and for two segments the first end goes
to the first end and the second end to the second end, so that the orientations of the two sewn
boundaries agree.  The incoming string boundaries of `S` are those of `S₁` and the outgoing ones
are those of `S₂`, in the same order, and each boundary-sector curve of `S₁` or of `S₂` goes
into a boundary-sector curve of `S` with the same label. -/
def IsSewing (S₁ S₂ S : OpenClosedBorderedSurface.{u} L) {m n p : ℕ} (inc₁ : Fin m → Fin S₁.n)
    (out₁ : Fin n → Fin S₁.n) (inc₂ : Fin n → Fin S₂.n) (out₂ : Fin p → Fin S₂.n)
    (inc : Fin m → Fin S.n) (out : Fin p → Fin S.n) : Prop :=
  ∃ (j₁ : S₁.W → S.W) (j₂ : S₂.W → S.W), Continuous j₁ ∧ Function.Injective j₁ ∧
    Continuous j₂ ∧ Function.Injective j₂ ∧
    (∀ x, x ∉ (𝓡∂ 2).boundary S₁.W → S₁.orientation.PreservesAt S.orientation j₁ x) ∧
    (∀ x, x ∉ (𝓡∂ 2).boundary S₂.W → S₂.orientation.PreservesAt S.orientation j₂ x) ∧
    range j₁ ∪ range j₂ = univ ∧
    range j₁ ∩ range j₂ = ⋃ k, j₁ '' (S₁.piece (out₁ k)).carrier ∧
    (∀ k, j₁ '' (S₁.piece (out₁ k)).carrier = j₂ '' (S₂.piece (inc₂ k)).carrier ∧
      ∀ I₁ x₁ y₁ I₂ x₂ y₂, S₁.piece (out₁ k) = (I₁, Sum.inr (x₁, y₁)) →
        S₂.piece (inc₂ k) = (I₂, Sum.inr (x₂, y₂)) → j₁ x₁ = j₂ x₂ ∧ j₁ y₁ = j₂ y₂) ∧
    (∀ i, S.piece (inc i) = (S₁.piece (inc₁ i)).map j₁) ∧
    (∀ l, S.piece (out l) = (S₂.piece (out₂ l)).map j₂) ∧
    (∀ i c, S₁.label i = some c →
      ∃ k, S.label k = some c ∧ j₁ '' (S₁.piece i).carrier ⊆ (S.piece k).carrier) ∧
    ∀ i c, S₂.label i = some c →
      ∃ k, S.label k = some c ∧ j₂ '' (S₂.piece i).carrier ⊆ (S.piece k).carrier

/-- The surface `S` with its enumeration is an identity of the sewing category: `S` is a
disjoint union of cylinders and half-strips, one for each place of the enumeration.  The `i`-th
of them holds the `i`-th incoming and the `i`-th outgoing string boundary; it is a cylinder
`circle × [0, 1]` when the sector `a i` is that of a closed string, and a half-strip, the disc
`[0, 1] × [0, 1]`, when it is that of an open string. -/
def IsIdentity (S : OpenClosedBorderedSurface.{u} L) {m : ℕ} (a : Fin m → Option (L × L))
    (inc out : Fin m → Fin S.n) : Prop :=
  ∃ U : Fin m → Set S.W, (∀ i, IsClopen (U i)) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
    ⋃ i, U i = univ ∧
    ∀ i, (S.piece (inc i)).carrier ⊆ U i ∧ (S.piece (out i)).carrier ⊆ U i ∧
      match a i with
      | none => Nonempty (U i ≃ₜ Circle × unitInterval)
      | some _ => Nonempty (U i ≃ₜ unitInterval × unitInterval)

end Surfaces

section Graded

/-- The projection of a graded space onto its part of degree `e` along its other part. -/
noncomputable def parityProj {V : Type v} [AddCommGroup V] [Module ℂ V]
    (G : SuperVectorSpace ℂ V) (e : ZMod 2) : V →ₗ[ℂ] V :=
  if e = 0 then (G.part 0).projection (G.part 1) G.isCompl
  else (G.part 1).projection (G.part 0) G.isCompl.symm

variable {ι : Type*} [Fintype ι] {V : ι → Type v} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)]

/-- The part of degree `e` of a tensor product of graded spaces: the span of the tensors
`x₁ ⊗ ⋯ ⊗ xₙ` of homogeneous vectors whose degrees add up to `e`. -/
def tensorPart (G : ∀ i, SuperVectorSpace ℂ (V i)) (e : ZMod 2) :
    Submodule ℂ (⨂[ℂ] i, V i) :=
  Submodule.span ℂ {t | ∃ (d : ι → ZMod 2) (x : ∀ i, V i),
    (∀ i, x i ∈ (G i).part (d i)) ∧ ∑ i, d i = e ∧ t = ⨂ₜ[ℂ] i, x i}

/-- The linear map `f` between tensor products of graded spaces has the degree `δ`: it carries
the part of degree `e` into the part of degree `e + δ`, for both degrees `e`. -/
def HasDegree {κ : Type*} [Fintype κ] {V' : κ → Type v} [∀ j, AddCommGroup (V' j)]
    [∀ j, Module ℂ (V' j)] (G : ∀ i, SuperVectorSpace ℂ (V i))
    (G' : ∀ j, SuperVectorSpace ℂ (V' j)) (f : (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] j, V' j)
    (δ : ZMod 2) : Prop :=
  ∀ e, ∀ t ∈ tensorPart G e, f t ∈ tensorPart G' (e + δ)

/-- The graded permutation of the factors of a tensor product of graded spaces: the new factor
`i` is the old factor `σ i`, and on homogeneous vectors
`x₁ ⊗ ⋯ ⊗ xₙ ↦ ± x_{σ 1} ⊗ ⋯ ⊗ x_{σ n}` with the Koszul sign `OpenClosedTFT.koszulSign`, which
is `-1` for each pair of odd vectors whose order is reversed. -/
noncomputable def gradedReindex {n : ℕ} {V : Fin n → Type v} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (G : ∀ i, SuperVectorSpace ℂ (V i)) (σ : Equiv.Perm (Fin n)) :
    (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] i, V (σ i) :=
  ∑ d : Fin n → ZMod 2, OpenClosedTFT.koszulSign σ d •
    ((PiTensorProduct.reindex ℂ V σ.symm).toLinearMap ∘ₗ
      PiTensorProduct.map fun i => parityProj (G i) (d i))

end Graded

end OpenClosedTopologicalFieldTheory

namespace ComplementaryLemmas.OpenClosedTFT

open OpenClosedTopologicalFieldTheory

variable {L : Type w}

/-- The surface `S` is the disjoint union of the surfaces `S₁` and `S₂`: the two lie in `S` as
complementary parts, with the orientation, the boundary-sector curves and the labels of `S`, and
the string boundaries of `S₁` are listed before those of `S₂`. -/
def IsDisjointUnion (S₁ S₂ S : OpenClosedBorderedSurface.{u} L) {m₁ n₁ m₂ n₂ : ℕ}
    (inc₁ : Fin m₁ → Fin S₁.n) (out₁ : Fin n₁ → Fin S₁.n) (inc₂ : Fin m₂ → Fin S₂.n)
    (out₂ : Fin n₂ → Fin S₂.n) (inc : Fin (m₁ + m₂) → Fin S.n)
    (out : Fin (n₁ + n₂) → Fin S.n) : Prop :=
  ∃ (j₁ : S₁.W → S.W) (j₂ : S₂.W → S.W), Continuous j₁ ∧ Function.Injective j₁ ∧
    Continuous j₂ ∧ Function.Injective j₂ ∧
    (∀ x, x ∉ (𝓡∂ 2).boundary S₁.W → S₁.orientation.PreservesAt S.orientation j₁ x) ∧
    (∀ x, x ∉ (𝓡∂ 2).boundary S₂.W → S₂.orientation.PreservesAt S.orientation j₂ x) ∧
    IsCompl (range j₁) (range j₂) ∧
    (∀ i, S.piece (inc i) = Fin.append (fun l => (S₁.piece (inc₁ l)).map j₁)
      (fun l => (S₂.piece (inc₂ l)).map j₂) i) ∧
    (∀ i, S.piece (out i) = Fin.append (fun l => (S₁.piece (out₁ l)).map j₁)
      (fun l => (S₂.piece (out₂ l)).map j₂) i) ∧
    (∀ k c, S₁.label k = some c →
      ∃ k', S.label k' = some c ∧ (S.piece k').carrier = j₁ '' (S₁.piece k).carrier) ∧
    ∀ k c, S₂.label k = some c →
      ∃ k', S.label k' = some c ∧ (S.piece k').carrier = j₂ '' (S₂.piece k).carrier

/-- The surface `S` is planar, and its open string boundaries and its boundary-sector curves all
lie on the boundary circle of the piece `k`.  When `k` is a closed string boundary, `S` is a
sphere whose boundary circles are closed string boundaries. -/
def IsTreeLevel (S : OpenClosedBorderedSurface.{u} L) (k : Fin S.n) : Prop :=
  (∃ f : S.W → ℂ, Continuous f ∧ Function.Injective f) ∧
    ∀ k', (S.label k' = none ∧ (S.piece k').ends = ∅) ∨
      ∃ C ⊆ (𝓡∂ 2).boundary S.W, IsPreconnected C ∧ (S.piece k).carrier ⊆ C ∧
        (S.piece k').carrier ⊆ C

section Signs

variable {H : Option (L × L) → Type u} [∀ s, AddCommGroup (H s)] [∀ s, Module ℂ (H s)]

/-- The tensor product of the state spaces of one list of sectors and that of a second list is
the tensor product of the state spaces of the joined list. -/
noncomputable def joinTensors (H : Option (L × L) → Type u) [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)] {m n : ℕ} (a : Fin m → Option (L × L)) (b : Fin n → Option (L × L)) :
    (⨂[ℂ] i, H (a i)) ⊗[ℂ] (⨂[ℂ] j, H (b j)) →ₗ[ℂ]
      ⨂[ℂ] i, H (Sum.elim a b (finSumFinEquiv.symm i)) :=
  (PiTensorProduct.reindex ℂ (fun i => H (Sum.elim a b i)) finSumFinEquiv).toLinearMap ∘ₗ
    (PiTensorProduct.tmulEquivDep ℂ fun i => H (Sum.elim a b i)).toLinearMap

/-- The linear map which multiplies a tensor of degree `e` by the sign `(-1)^(δ e)`: the identity
for `δ = 0`, the parity for `δ = 1`. -/
noncomputable def signOperator {ι : Type*} [Fintype ι] {V : ι → Type v}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (G : ∀ i, SuperVectorSpace ℂ (V i))
    (δ : ZMod 2) : (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] i, V i :=
  PiTensorProduct.map fun i => parityProj (G i) 0 + (-1 : ℂ) ^ δ.val • parityProj (G i) 1

variable (G : ∀ s, SuperVectorSpace ℂ (H s))
  (Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    (S : OpenClosedBorderedSurface.{u} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
    IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j)))

/-- Among the topological metrics of the family of products `Φ`, the products with two inputs
and no output, there is one that is not even. -/
def HasOddMetric : Prop :=
  ∃ (a : Fin 2 → Option (L × L)) (b : Fin 0 → Option (L × L))
    (S : OpenClosedBorderedSurface.{u} L) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n)
    (h : IsEnumeration S a b inc out),
    ¬ HasDegree (fun i => G (a i)) (fun j => G (b j)) (Φ S h) 0

/-- The two linear maps are the same product: they are equal, or they are opposite and the
family of products `Φ` has an odd topological metric, so that a product is determined up to its
sign only. -/
def IsSameProduct {M : Type v} {N : Type x} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (f g : M →ₗ[ℂ] N) : Prop :=
  f = g ∨ HasOddMetric G Φ ∧ f = -g

end Signs

end ComplementaryLemmas.OpenClosedTFT

open ComplementaryLemmas.OpenClosedTFT OpenClosedTopologicalFieldTheory in
/-- An **open-closed topological field theory** in two dimensions, on oriented surfaces, with
boundary sectors labelled by `L`.

The data are the `ℤ/2`-graded space `H none` of bulk states, for every ordered pair `(a, b)` of
labels the `ℤ/2`-graded space `H (some (a, b))` of boundary states, and for every open-closed
surface `S` with enumerated incoming and outgoing string boundaries the associated product
`Φ S`, a linear map from the tensor product of the state spaces of the incoming string
boundaries to the tensor product of the state spaces of the outgoing ones.  The state space of
a closed string boundary is `H none`, that of an open string boundary from `a` to `b` is
`H (some (a, b))`.

The products depend only on the surface up to orientation-preserving diffeomorphisms that match
the boundary data and the enumerations (`Φ_congr`), a disjoint union of surfaces goes to the
tensor product (`union`), and they obey four axioms.

1. Degree.  The product of a connected surface with exactly one output has degree zero
   (`degree_one`), and a product with exactly two inputs and no output, a topological metric,
   has some degree (`degree_metric`).
2. Sewing.  When `S` is `S₂` sewn onto `S₁`, the product of `S` is the product of `S₂` composed
   with the product of `S₁` (`sewing`).  Only a closed string boundary is sewn to a closed one
   and an open one to an open one with the same labels at its ends, and their orientations
   agree.
3. Permutation symmetry.  Listing the incoming string boundaries in another order changes the
   product by the graded permutation of the tensor factors (`perm_in`), and likewise for the
   outgoing ones (`perm_out`).  This is asked for every permutation of the closed string
   boundaries, and for the cyclic permutations of the open string boundaries when no open
   string boundary is at the other end of the surface (`Equiv.Perm.IsStringAdmissible`).
4. Normalization.  The cylinder, with one incoming and one outgoing closed string boundary,
   and the half-strip, a disc with one incoming and one outgoing open string boundary, give
   the identity of their state spaces.  So does every disjoint union of cylinders and
   half-strips whose `i`-th part holds the `i`-th incoming and the `i`-th outgoing string
   boundary (`normalization`): these surfaces are the identities of the sewing category.

**Odd metrics.**  The degree of a topological metric depends on the model: the boundary metrics of
the B-model of a Calabi-Yau threefold are odd.  Two odd products exchange their places with a sign,
so that the theory determines the product of a surface up to its sign only, and the product of a
disc with a closed and an open string boundary is odd with either of them as output, if it is even
with the other one.  So, when some topological metric is not even, the products are given with a
chosen sign, the laws on disjoint unions, sewing and permutations are asked up to sign
(`ComplementaryLemmas.OpenClosedTFT.IsSameProduct`), and degree zero is asked of the products with one
output on spheres and on discs, the latter with an open output
(`ComplementaryLemmas.OpenClosedTFT.IsTreeLevel`): among them are the bulk and the boundary product, the
map from bulk to boundary states and the vacua.  When all metrics are even, the laws hold exactly as
they are stated.

See more: standard textbooks
See more: lazaroiu-open-closed-tft-2d p.7
See more: lazaroiu-open-closed-tft-2d p.8
See more: lazaroiu-open-closed-tft-2d p.9
Convention: complex state spaces; a functor is given by its values on surfaces with enumerated string boundaries; disjoint unions go to graded tensor products; degree zero is asked of connected surfaces; with an odd metric unions, sewing, permutations hold up to sign, degree zero on spheres, discs. -/
structure OpenClosedTopologicalFieldTheory (L : Type w) where
  /-- The state spaces: bulk states for `none`, boundary states of the open string from `a` to
  `b` for `some (a, b)`. -/
  H : Option (L × L) → Type u
  [addCommGroup : ∀ s, AddCommGroup (H s)]
  [module : ∀ s, Module ℂ (H s)]
  /-- The `ℤ/2`-grading of each state space. -/
  grading : ∀ s, SuperVectorSpace ℂ (H s)
  /-- The associated product of a surface with enumerated string boundaries. -/
  Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    (S : OpenClosedBorderedSurface.{u} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
    IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))
  /-- Equivalent surfaces have the same product. -/
  Φ_congr {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    {S S' : OpenClosedBorderedSurface.{u} L} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    {inc' : Fin m → Fin S'.n} {out' : Fin n → Fin S'.n} (h : IsEnumeration S a b inc out)
    (h' : IsEnumeration S' a b inc' out') (he : IsEquivalent S S' inc out inc' out') :
    Φ S h = Φ S' h'
  /-- The product of a disjoint union is the tensor product of the products, in the graded sense:
  the product of the second surface has a degree `δ`, and moving it past a state of degree `e`
  gives the sign `(-1)^(δ e)`. -/
  union {m₁ n₁ m₂ n₂ : ℕ} {a₁ : Fin m₁ → Option (L × L)} {b₁ : Fin n₁ → Option (L × L)}
    {a₂ : Fin m₂ → Option (L × L)} {b₂ : Fin n₂ → Option (L × L)}
    {S₁ S₂ S : OpenClosedBorderedSurface.{u} L} {inc₁ : Fin m₁ → Fin S₁.n}
    {out₁ : Fin n₁ → Fin S₁.n} {inc₂ : Fin m₂ → Fin S₂.n} {out₂ : Fin n₂ → Fin S₂.n}
    {inc : Fin (m₁ + m₂) → Fin S.n} {out : Fin (n₁ + n₂) → Fin S.n}
    (h₁ : IsEnumeration S₁ a₁ b₁ inc₁ out₁) (h₂ : IsEnumeration S₂ a₂ b₂ inc₂ out₂)
    (h : IsEnumeration S (fun i => Sum.elim a₁ a₂ (finSumFinEquiv.symm i))
      (fun j => Sum.elim b₁ b₂ (finSumFinEquiv.symm j)) inc out)
    (hS : IsDisjointUnion S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) :
    ∃ δ, HasDegree (fun i => grading (a₂ i)) (fun j => grading (b₂ j)) (Φ S₂ h₂) δ ∧
      IsSameProduct grading Φ (Φ S h ∘ₗ joinTensors H a₁ a₂)
        (joinTensors H b₁ b₂ ∘ₗ
          TensorProduct.map (Φ S₁ h₁ ∘ₗ signOperator (fun i => grading (a₁ i)) δ) (Φ S₂ h₂))
  /-- Degree: the product of a connected surface with exactly one output has degree zero; when
  some metric is odd, this is asked of spheres and discs only. -/
  degree_one {m : ℕ} {a : Fin m → Option (L × L)} {b : Fin 1 → Option (L × L)}
    {S : OpenClosedBorderedSurface.{u} L} {inc : Fin m → Fin S.n} {out : Fin 1 → Fin S.n}
    (h : IsEnumeration S a b inc out) (hS : ConnectedSpace S.W)
    (ht : HasOddMetric grading Φ → IsTreeLevel S (out 0)) :
    HasDegree (fun i => grading (a i)) (fun j => grading (b j)) (Φ S h) 0
  /-- Degree: a product with exactly two inputs and no output has some degree. -/
  degree_metric {a : Fin 2 → Option (L × L)} {b : Fin 0 → Option (L × L)}
    {S : OpenClosedBorderedSurface.{u} L} {inc : Fin 2 → Fin S.n} {out : Fin 0 → Fin S.n}
    (h : IsEnumeration S a b inc out) :
    ∃ δ, HasDegree (fun i => grading (a i)) (fun j => grading (b j)) (Φ S h) δ
  /-- Sewing: the product of a sewn surface is the composite of the products. -/
  sewing {m n p : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    {c : Fin p → Option (L × L)} {S₁ S₂ S : OpenClosedBorderedSurface.{u} L}
    {inc₁ : Fin m → Fin S₁.n} {out₁ : Fin n → Fin S₁.n} {inc₂ : Fin n → Fin S₂.n}
    {out₂ : Fin p → Fin S₂.n} {inc : Fin m → Fin S.n} {out : Fin p → Fin S.n}
    (h₁ : IsEnumeration S₁ a b inc₁ out₁) (h₂ : IsEnumeration S₂ b c inc₂ out₂)
    (h : IsEnumeration S a c inc out) (hs : IsSewing S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) :
    IsSameProduct grading Φ (Φ S h) (Φ S₂ h₂ ∘ₗ Φ S₁ h₁)
  /-- Permutation symmetry for the incoming string boundaries. -/
  perm_in {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    {S : OpenClosedBorderedSurface.{u} L} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    (σ : Equiv.Perm (Fin m)) (h : IsEnumeration S a b inc out)
    (h' : IsEnumeration S (fun i => a (σ i)) b (fun i => inc (σ i)) out)
    (hσ : σ.IsStringAdmissible (fun i => (a i).isSome) (∀ j, b j = none)) :
    IsSameProduct grading Φ (Φ S h' ∘ₗ gradedReindex (fun i => grading (a i)) σ) (Φ S h)
  /-- Permutation symmetry for the outgoing string boundaries. -/
  perm_out {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    {S : OpenClosedBorderedSurface.{u} L} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    (τ : Equiv.Perm (Fin n)) (h : IsEnumeration S a b inc out)
    (h' : IsEnumeration S a (fun j => b (τ j)) inc fun j => out (τ j))
    (hτ : τ.IsStringAdmissible (fun j => (b j).isSome) (∀ i, a i = none)) :
    IsSameProduct grading Φ (Φ S h') (gradedReindex (fun j => grading (b j)) τ ∘ₗ Φ S h)
  /-- Normalization: the identities of the sewing category, among them the cylinder and the
  half-strip, give the identity. -/
  normalization {m : ℕ} {a : Fin m → Option (L × L)} {S : OpenClosedBorderedSurface.{u} L}
    {inc out : Fin m → Fin S.n} (h : IsEnumeration S a a inc out)
    (hS : IsIdentity S a inc out) : Φ S h = LinearMap.id

namespace OpenClosedTopologicalFieldTheory

variable {L : Type w} (T : OpenClosedTopologicalFieldTheory.{u} L)

instance (s : Option (L × L)) : AddCommGroup (T.H s) := T.addCommGroup s

instance (s : Option (L × L)) : Module ℂ (T.H s) := T.module s

end OpenClosedTopologicalFieldTheory
