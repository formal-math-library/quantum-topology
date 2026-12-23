import Canon.Geometry.Manifold.Instances.Grassmannian
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Instances.Matrix

open Matrix

/-- The special orthogonal group `SO(n)` (Mathlib's `Matrix.specialOrthogonalGroup`, with the
subspace topology of the `n × n` real matrices) is a topological group: the product and the
inverse `A⁻¹ = Aᵀ` are continuous. This is the group structure of `SO(n)` the product on
`[X, SO(n)]` comes from.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §3.1, Remark 3.1; Friedl,
Algebraic topology I-VI, Lemma 121.4.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
instance Matrix.specialOrthogonalGroup.instIsTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (specialOrthogonalGroup (Fin n) ℝ) where
  continuous_mul := continuous_induced_rng.2
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 (continuous_star.comp continuous_subtype_val)

namespace ContinuousMap

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]

/-- The relation of being homotopic (freely, with no basepoint condition) on `C(X, Y)`,
as a setoid.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Friedl, Algebraic topology I - VI, Lemma 121.4; Lackenby, Topology and Groups.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
def homotopicSetoid : Setoid C(X, Y) :=
  ⟨Homotopic, Homotopic.equivalence⟩

/-- The set `[X, Y]` of homotopy classes of maps `X → Y`. Homotopies are free: no basepoint is
fixed, as in the usual `[X, SO(n)]`. `[∅, Y]` is a point, and `[X, ∅] = ∅` for `X ≠ ∅`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §3.1, Remark 3.1; Friedl,
Algebraic topology I-VI, Lemma 121.4.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
abbrev HomotopyClasses : Type _ :=
  Quotient (homotopicSetoid X Y)

variable (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- For a topological group `G`, homotopy is a congruence on the group `C(X, G)` of maps under the
pointwise product `(f g)(x) = f(x) g(x)`: if `F : f₀ ≃ f₁` and `H : g₀ ≃ g₁` are homotopies then
`(t, x) ↦ F(t, x) H(t, x)` is a homotopy `f₀ g₀ ≃ f₁ g₁`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Friedl, Algebraic topology I - VI, Lemma 121.4; Lackenby, Topology and Groups.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
def homotopicCon : Con C(X, G) where
  toSetoid := homotopicSetoid X G
  mul' := by
    rintro f₀ f₁ g₀ g₁ ⟨F⟩ ⟨H⟩
    exact ⟨{ toFun := fun p => F p * H p
             continuous_toFun := F.continuous.mul H.continuous
             map_zero_left := fun x => by simp only [Homotopy.apply_zero, mul_apply]
             map_one_left := fun x => by simp only [Homotopy.apply_one, mul_apply] }⟩

/-- The group `[X, G]` for a topological group `G` — for example `G = SO(n)` or `G = U(n)`
(`Matrix.specialOrthogonalGroup (Fin n) ℝ`, `Matrix.unitaryGroup (Fin n) ℂ`). The product of the
classes of `f, g : X → G` is the class of `x ↦ f(x) g(x)`, the unit is the class of the constant
map at `1`, and the inverse is the class of `x ↦ f(x)⁻¹`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §3.1, Remark 3.1; Friedl,
Algebraic topology I-VI, Lemma 121.4.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
instance HomotopyClasses.instGroup : Group (HomotopyClasses X G) :=
  inferInstanceAs (Group (homotopicCon X G).Quotient)

end ContinuousMap

variable (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (n : ℕ)

/-- The *Stiefel manifold* `V_n(E)` of orthonormal `n`-frames in the inner-product space `E`:
the `n`-tuples `(v₁, …, vₙ)` with `⟪vᵢ, vⱼ⟫ = δᵢⱼ`, with the subspace topology of `Eⁿ` (equal to
that of `(S(E))ⁿ`, the product of unit spheres). The classical `V_n(ℝᵏ)` (Milnor–Stasheff's
`V'_n(ℝ^{n+k})`, `V_{k,n}` in Hatcher's *Algebraic topology* §3.D) is `𝕜 = ℝ`,
`E = EuclideanSpace ℝ (Fin k)`; `𝕜 = ℂ` gives the complex Stiefel manifolds. `V_0(E)` is a point
(the empty frame) and `V_n(E) = ∅` when `n > dim E`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §3.1; Ch. 3 paragraph
'Complex Stiefel and Grassmann manifolds'; Ranicki, Algebraic and Geometric Surgery, Definition
5.24; Cohen, Bundles, Manifolds, and Homotopy.
See more: Miller, Lectures on Algebraic Topology, Lecture 1, list of examples; Example 42.3; Cohen,
Bundles, Manifolds, and Homotopy; Ranicki, Algebraic and Geometric Surgery, Definition 5.24.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.48(1).
See more: May, A Concise Course in Algebraic Topology, Chapter 23, §1; Miller, Lectures on Algebraic
Topology, Example 42.3; Bauer, Characteristic classes in topology, geometry, and algebra.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 188).
See more: Miller, Lectures on Algebraic Topology, Example 42.3; Lecture 1, list of examples; Bauer,
Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Manifolds, and Homotopy.
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §3.1.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
abbrev OrthonormalStiefelManifold : Type _ :=
  {v : Fin n → E // Orthonormal 𝕜 v}

variable {𝕜 E n} in
/-- The inclusion `V_n(E) ⊆ V'_n(E)` of orthonormal `n`-frames into all `n`-frames (linearly
independent `n`-tuples): an orthonormal family is linearly independent.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §3.1; Ch. 3 paragraph
'Complex Stiefel and Grassmann manifolds'; Ranicki, Algebraic and Geometric Surgery, Definition
5.24; Cohen, Bundles, Manifolds, and Homotopy.
See more: Miller, Lectures on Algebraic Topology, Lecture 1, list of examples; Example 42.3; Cohen,
Bundles, Manifolds, and Homotopy; Ranicki, Algebraic and Geometric Surgery, Definition 5.24.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.48(1).
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Friedl, Algebraic topology
I-VI; May, A Concise Course in Algebraic Topology, Chapter 23, §1.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 188).
See more: Miller, Lectures on Algebraic Topology, Example 42.3; Lecture 1, list of examples; Bauer,
Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Manifolds, and Homotopy.
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §3.1.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
def OrthonormalStiefelManifold.toStiefelManifold (v : OrthonormalStiefelManifold 𝕜 E n) :
    StiefelManifold 𝕜 E n :=
  ⟨v.1, v.2.linearIndependent⟩
