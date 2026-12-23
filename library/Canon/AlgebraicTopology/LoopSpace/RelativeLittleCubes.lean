import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.CompactlyCoherentSpace

/-!
# The relative little cubes construction

Let `J = (0, 1)` and `n ≥ 1`.  A little `n`-cube is a map `x ↦ (a₁ x₁ + b₁, …, aₙ xₙ + bₙ)` with
all `aᵢ > 0` that sends the open cube `Jⁿ` into itself.  For a based space `X`, the space `CₙX`
is made of the finite families of little `n`-cubes with pairwise disjoint images, each cube
carrying a label in `X`; a cube labelled by the base point may be deleted, and the order of the
cubes does not matter.  For a subset `A` of `X`, the subspace `Eₙ(X, A)` of `CₙX` consists of
the classes of the families in which no other cube meets the region to the right, in the first
coordinate, of a cube whose label is outside `A`.

## Main definitions

* `RelLittleCubes.Cube n`: the space of the little `n`-cubes, recorded by their coefficients.
* `RelLittleCubes.Config n j`: the space of the `j`-tuples of little `n`-cubes with pairwise
  disjoint images.
* `RelLittleCubes.FreeSpace n x₀`: the space `CₙX` of a space `X` with the base point `x₀`.
* `RelLittleCubes.carrier n x₀ A`: the set of the points of `Eₙ(X, A)` in `CₙX`.
* `RelLittleCubes n x₀ A`: the space `Eₙ(X, A)`, with the subspace topology of `CₙX`.
-/

open scoped CompactCoherentification

universe u

namespace RelLittleCubes

/-- The open unit cube `Jⁿ = (0, 1)ⁿ` in `ℝⁿ`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ => Set.Ioo 0 1

/-- The map `x ↦ (a₁ x₁ + b₁, …, aₙ xₙ + bₙ)` of `ℝⁿ` with the coefficients `c = (a, b)`. -/
def affineMap {n : ℕ} (c : (Fin n → ℝ) × (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => c.1 i * x i + c.2 i

/-- The space of the little `n`-cubes.  A little cube is recorded by the coefficients `(a, b)` of
its map `x ↦ (a₁ x₁ + b₁, …, aₙ xₙ + bₙ)`: all `aᵢ` are positive and the map sends the open unit
cube into itself.  The space is a subspace of `ℝⁿ × ℝⁿ`. -/
def Cube (n : ℕ) : Type :=
  {c : (Fin n → ℝ) × (Fin n → ℝ) //
    (∀ i, 0 < c.1 i) ∧ Set.MapsTo (affineMap c) (unitCube n) (unitCube n)}

instance (n : ℕ) : TopologicalSpace (Cube n) :=
  instTopologicalSpaceSubtype

namespace Cube

variable {n : ℕ}

/-- The map `x ↦ (a₁ x₁ + b₁, …, aₙ xₙ + bₙ)` of the little cube with the coefficients
`(a, b)`. -/
def toFun (c : Cube n) : (Fin n → ℝ) → Fin n → ℝ :=
  affineMap c.1

/-- The image `c(Jⁿ)` of the open unit cube under a little cube `c`. -/
def image (c : Cube n) : Set (Fin n → ℝ) :=
  c.toFun '' unitCube n

/-- The region to the right of a little cube in the first coordinate.  Write the little
`n`-cube `c`, `n ≥ 1`, as `c' × c''`, where `c'` is the map of the first coordinate and `c''`
the map of the other `n - 1` coordinates.  The region is `(c'(0), 1) × c''(Jⁿ⁻¹)`: the points
whose first coordinate lies strictly between `c'(0)` and `1` and whose other coordinates are
those of a point of `c(Jⁿ)`. -/
def shadow [NeZero n] (c : Cube n) : Set (Fin n → ℝ) :=
  {y | y 0 ∈ Set.Ioo (c.toFun 0 0) 1 ∧ ∃ z ∈ c.image, ∀ i, i ≠ 0 → y i = z i}

end Cube

/-- The space of the `j`-tuples `⟨c₁, …, cⱼ⟩` of little `n`-cubes whose images are pairwise
disjoint, a subspace of the `j`-fold product of the space of little cubes. -/
def Config (n j : ℕ) : Type :=
  {c : Fin j → Cube n // Pairwise fun r s => Disjoint (c r).image (c s).image}

instance (n j : ℕ) : TopologicalSpace (Config n j) :=
  instTopologicalSpaceSubtype

/-- The cubes of a tuple `c` with the indices `f 1, …, f k`, for an injective map `f`. -/
def Config.comp {n j k : ℕ} (c : Config n j) (f : Fin k → Fin j) (hf : Function.Injective f) :
    Config n k :=
  ⟨c.1 ∘ f, c.2.comp_of_injective hf⟩

/-- The relation that generates the equivalence relation of `CₙX` on the pairs `(c, y)` of a
tuple `c` of `j` little cubes and a tuple `y` of `j` labels in `X`, over all `j`.  A pair with a
label `yᵢ` equal to the base point `x₀` is related to the pair without the `i`-th cube and the
`i`-th label, and a pair is related to the pairs obtained by permuting the cubes and the labels
in the same way. -/
def FreeSpace.Rel (n : ℕ) {X : Type*} (x₀ : X) (p q : Σ j, Config n j × (Fin j → X)) : Prop :=
  (∃ (j : ℕ) (c : Config n (j + 1)) (y : Fin (j + 1) → X) (i : Fin (j + 1)), y i = x₀ ∧
      p = ⟨j + 1, c, y⟩ ∧
      q = ⟨j, c.comp i.succAbove Fin.succAbove_right_injective, y ∘ i.succAbove⟩) ∨
    ∃ (j : ℕ) (c : Config n j) (y : Fin j → X) (σ : Equiv.Perm (Fin j)),
      p = ⟨j, c.comp σ σ.injective, y ∘ σ⟩ ∧ q = ⟨j, c, y⟩

/-- The set `CₙX` of a set `X` with the base point `x₀`: the quotient of the disjoint union,
over `j ≥ 0`, of the sets of the pairs `(⟨c₁, …, cⱼ⟩, (y₁, …, yⱼ))` of a tuple of little `n`-cubes
with pairwise disjoint images and a tuple of points of `X`, by the equivalence relation generated
by deleting a cube whose label is the base point and by permuting the cubes with their labels. -/
def FreeSpace (n : ℕ) {X : Type*} (x₀ : X) : Type _ :=
  Quot (FreeSpace.Rel n x₀)

namespace FreeSpace

variable {n : ℕ} {X : Type*}

/-- The class `[c, y]` in `CₙX` of a tuple `c` of little cubes and a tuple `y` of labels. -/
def mk {j : ℕ} (x₀ : X) (c : Config n j) (y : Fin j → X) : FreeSpace n x₀ :=
  Quot.mk _ ⟨j, c, y⟩

/-- The topology of `CₙX`: the quotient topology of the disjoint union, over `j ≥ 0`, of the
products `𝒞ₙ(j) × Xʲ`, each with the compactly generated topology of the product, which is
the compact coherentification of the product topology. -/
noncomputable instance instTopologicalSpace (x₀ : X) [TopologicalSpace X] :
    TopologicalSpace (FreeSpace n x₀) :=
  .coinduced (fun p : Σ j, 𝐤(Config n j × (Fin j → X)) =>
      mk x₀ ((CompactCoherentification.mk _).symm p.2).1
        ((CompactCoherentification.mk _).symm p.2).2)
    inferInstance

/-- The base point of `CₙX`, the class of the empty tuple. -/
def base (n : ℕ) (x₀ : X) : FreeSpace n x₀ :=
  mk x₀ ⟨Fin.elim0, fun r => r.elim0⟩ Fin.elim0

/-- The `k`-th stage `FₖCₙX` of the filtration of `CₙX`: the classes of the pairs of at most `k`
cubes and labels. -/
def filtration (n : ℕ) (x₀ : X) (k : ℕ) : Set (FreeSpace n x₀) :=
  {z | ∃ (j : ℕ) (c : Config n j) (y : Fin j → X), j ≤ k ∧ mk x₀ c y = z}

/-- The map `Cₙf : CₙX → CₙX'` of a based map `f : X → X'`, which applies `f` to the labels:
`[c, y] ↦ [c, f ∘ y]`. -/
def map {X' : Type*} {x₀ : X} {x₀' : X'} (f : X → X') (hf : f x₀ = x₀') :
    FreeSpace n x₀ → FreeSpace n x₀' :=
  Quot.map (fun p => ⟨p.1, p.2.1, f ∘ p.2.2⟩) (by
    rintro _ _ (⟨j, c, y, i, hi, rfl, rfl⟩ | ⟨j, c, y, σ, rfl, rfl⟩)
    · exact Or.inl ⟨j, c, f ∘ y, i, by simp only [Function.comp_apply, hi, hf], rfl, rfl⟩
    · exact Or.inr ⟨j, c, f ∘ y, σ, rfl, rfl⟩)

end FreeSpace

/-- The set of the points of `Eₙ(X, A)` in `CₙX`, for `n ≥ 1`, a set `X` with the base point
`x₀` and a subset `A` of `X`.  Write a little `n`-cube `c` as `c' × c''`, where `c'` is the map
of the first coordinate and `c''` the map of the other coordinates.  A pair
`(⟨c₁, …, cⱼ⟩, (y₁, …, yⱼ))` is admitted when, for every `r` with `yᵣ ∉ A` and every `s ≠ r`,
the region `(cᵣ'(0), 1) × cᵣ''(Jⁿ⁻¹)` is disjoint from the image `cₛ(Jⁿ)`.  The set consists of
the classes in `CₙX` of the admitted pairs, over all `j ≥ 0`. -/
def carrier (n : ℕ) [NeZero n] {X : Type*} (x₀ : X) (A : Set X) : Set (FreeSpace n x₀) :=
  {z | ∃ (j : ℕ) (c : Config n j) (y : Fin j → X), FreeSpace.mk x₀ c y = z ∧
    ∀ r s, s ≠ r → y r ∉ A → Disjoint (c.1 r).shadow (c.1 s).image}

end RelLittleCubes

/-- The space `Eₙ(X, A)` of the relative little cubes construction, for `n ≥ 1`, a space `X`
with the base point `x₀` and a subset `A` of `X`.  Its points are the classes in `CₙX` of the
admitted pairs of a tuple `⟨c₁, …, cⱼ⟩` of little `n`-cubes and a tuple `(y₁, …, yⱼ)` of labels,
over all `j ≥ 0`: the pairs in which, for every `r` with `yᵣ ∉ A` and every `s ≠ r`, the region
`(cᵣ'(0), 1) × cᵣ''(Jⁿ⁻¹)` to the right of the cube `cᵣ = cᵣ' × cᵣ''` is disjoint from the image
`cₛ(Jⁿ)`.  It carries the subspace topology of `CₙX`.  The source takes `A` closed in `X` and
containing the base point.

See more: may-geometry-iterated-loop-spaces p.32; may-geometry-iterated-loop-spaces p.32
Convention: the cubes are recorded by the coefficients (a, b) of their maps; A is any subset of X; the products 𝒞ₙ(j) × Xʲ that define the topology of CₙX carry the compactly generated topology, as all products do in the source. -/
noncomputable def RelLittleCubes (n : ℕ) [NeZero n] {X : Type u} [TopologicalSpace X] (x₀ : X)
    (A : Set X) : TopCat.{u} :=
  TopCat.of (RelLittleCubes.carrier n x₀ A)
