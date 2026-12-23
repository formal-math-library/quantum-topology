import Canon.Topology.CWComplex.Classical.Relative
import Canon.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Covering.Basic

universe u v

open Set Metric

namespace Topology

namespace RelCWComplex

variable {X : Type u} [TopologicalSpace X]

/-- The *dimension* of a relative CW complex `(C, D)`: the highest dimension of a cell attached in
building `C` from `D`, the supremum in `ℕ∞` of the `n` with `cell C n` nonempty. It is `⊤` when the
cell dimensions are unbounded and `0` when no cells are attached.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, relative CW complexes
(relative combinatorial dimension).
Catalogue: ht-def-dimension-of-a-cw-complex. -/
noncomputable def relDimension (C : Set X) {D : Set X} [RelCWComplex C D] : ℕ∞ :=
  ⨆ (n : ℕ) (_ : Nonempty (cell C n)), (n : ℕ∞)

namespace Subcomplex

variable [CWSpace X]

/-- An *elementary collapse* `K ↘e L` of subcomplexes `L ≤ K` of a CW complex: `K = L ∪ eⁿ ∪ eⁿ⁺¹`
for two cells `eⁿ`, `eⁿ⁺¹` not in `L`, and some characteristic map `φ : Dⁿ⁺¹ → X` of `eⁿ⁺¹`
restricts on the top face `D₊ ≅ Dⁿ` to a characteristic map of `eⁿ` and carries the rest `D₋` of
the boundary into `L`. Then `K` is the mapping cylinder of `φ|D₋ : D₋ → L`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.2.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §119.6, first Definition; Mnev, Lecture
notes on torsions, arXiv:1406.3705, Definition 4.16; Lück, A Basic Introduction to Surgery Theory.
Catalogue: ht-def-elementary-collapse. -/
def IsElementaryCollapse (K L : Subcomplex (univ : Set X)) : Prop :=
  L ≤ K ∧ ∃ (n : ℕ) (i : cell (univ : Set X) n) (j : cell (univ : Set X) (n + 1)),
    {c : Σ m, cell (univ : Set X) m | c.2 ∈ K.I c.1 ∧ c.2 ∉ L.I c.1} = {⟨n, i⟩, ⟨n + 1, j⟩} ∧
    ∃ φ : (Fin (n + 1) → ℝ) → X, ContinuousOn φ (closedBall 0 1) ∧
      InjOn φ (ball 0 1) ∧ φ '' ball 0 1 = openCell (n + 1) j ∧
      MapsTo φ (sphere 0 1) (skeletonLT (univ : Set X) (n + 1)) ∧
      InjOn (fun y : Fin n → ℝ ↦ φ (Fin.snoc y 1)) (ball 0 1) ∧
      (fun y : Fin n → ℝ ↦ φ (Fin.snoc y 1)) '' ball 0 1 = openCell n i ∧
      MapsTo (fun y : Fin n → ℝ ↦ φ (Fin.snoc y 1)) (sphere 0 1) (skeletonLT (univ : Set X) n) ∧
      MapsTo φ {x ∈ closedBall 0 1 | (Fin.init x : Fin n → ℝ) ∈ sphere 0 1 ∨ x (Fin.last n) = -1}
        (L : Set X)

/-- A *collapse* `K ↘ L` (equivalently, an *expansion* `L ↗ K`): a chain of subcomplexes
`K = K₀ ⊃ K₁ ⊃ ⋯ ⊃ Kₙ = L` with `Kᵢ ↘e Kᵢ₊₁` for each `i`; `n = 0` is allowed, so `K ↘ K`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.3.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705.
Catalogue: ht-def-collapse-simple-homotopy-theory. -/
def Collapses (K L : Subcomplex (univ : Set X)) : Prop :=
  Relation.ReflTransGen IsElementaryCollapse K L

/-- An *expansion* `L ↗ K`: `K` collapses to `L` (`Collapses K L`).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.3.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705.
Catalogue: ht-def-collapse-simple-homotopy-theory. -/
abbrev Expands (L K : Subcomplex (univ : Set X)) : Prop :=
  Collapses K L

end Subcomplex

end RelCWComplex

open RelCWComplex

/-- The *elementary composites* of Davis–Kirk between finite CW complexes: the closure under
composition of cellular homeomorphisms (skeleta correspond in both directions), inclusions
`ι : X → Y` of elementary expansions (`ι` a cellular embedding onto a subcomplex `E` with
`Y ↘e E`), and collapses `r : X → Y` (a left inverse of such an inclusion `Y → X`, homotopic to the
deformation retraction of the collapse). The identity is a cellular homeomorphism.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 348.
See more: Lück, A Basic Introduction to Surgery Theory, Definition 2.17; Mnev, Lecture notes on
torsions, arXiv:1406.3705, Definition 4.16.
Catalogue: ht-def-simple-homotopy-equivalence. -/
inductive _root_.ContinuousMap.IsSimpleComposite : ∀ {X Y : Type u} [TopologicalSpace X]
    [FiniteCWSpace X] [TopologicalSpace Y] [FiniteCWSpace Y], C(X, Y) → Prop
  | homeomorph {X Y : Type u} [TopologicalSpace X] [FiniteCWSpace X] [TopologicalSpace Y]
      [FiniteCWSpace Y] (h : X ≃ₜ Y)
      (cellular : ∀ (n : ℕ) (x : X),
        x ∈ skeleton (univ : Set X) n ↔ h x ∈ skeleton (univ : Set Y) n) :
      IsSimpleComposite (h : C(X, Y))
  | expansion {X Y : Type u} [TopologicalSpace X] [FiniteCWSpace X] [TopologicalSpace Y]
      [FiniteCWSpace Y] (E : Subcomplex (univ : Set Y))
      (collapse : Subcomplex.IsElementaryCollapse (skeletonLT (univ : Set Y) ⊤) E)
      (ι : C(X, Y)) (isEmbedding : IsEmbedding ι) (range_eq : range ι = E)
      (cellular : ∀ (n : ℕ) (x : X),
        x ∈ skeleton (univ : Set X) n ↔ ι x ∈ skeleton (univ : Set Y) n) :
      IsSimpleComposite ι
  | collapse {X Y : Type u} [TopologicalSpace X] [FiniteCWSpace X] [TopologicalSpace Y]
      [FiniteCWSpace Y] (E : Subcomplex (univ : Set X))
      (collapse : Subcomplex.IsElementaryCollapse (skeletonLT (univ : Set X) ⊤) E)
      (ι : C(Y, X)) (isEmbedding : IsEmbedding ι) (range_eq : range ι = E)
      (cellular : ∀ (n : ℕ) (y : Y),
        y ∈ skeleton (univ : Set Y) n ↔ ι y ∈ skeleton (univ : Set X) n)
      (r : C(X, Y)) (left_inv : ∀ y, r (ι y) = y) :
      IsSimpleComposite r
  | comp {X Y Z : Type u} [TopologicalSpace X] [FiniteCWSpace X] [TopologicalSpace Y]
      [FiniteCWSpace Y] [TopologicalSpace Z] [FiniteCWSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
      IsSimpleComposite f → IsSimpleComposite g → IsSimpleComposite (g.comp f)

/-- A map `f : K → L` of finite CW complexes is a simple homotopy equivalence if it is homotopic
to a composite `K = K₀ → K₁ → ⋯ → Kₙ = L` of inclusions of elementary expansions, deformation
retractions of elementary collapses and cellular homeomorphisms.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 348.
See more: Lück, A Basic Introduction to Surgery Theory, Definition 2.17; Mnev, Lecture notes on
torsions, arXiv:1406.3705, Definition 4.16.
Catalogue: ht-def-simple-homotopy-equivalence. -/
def _root_.ContinuousMap.IsSimpleHomotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [FiniteCWSpace X] [TopologicalSpace Y] [FiniteCWSpace Y] (f : C(X, Y)) : Prop :=
  ∃ g : C(X, Y), g.IsSimpleComposite ∧ f.Homotopic g

/-- An *infinite CW pair* over the finite CW pair `(K, L)`: a covering space `p : K̃ → K`; the pair
is `(K̃, L̃)` with `L̃ = p⁻¹(L)` (`CoveringCWPair.sub`). `K̃` carries the lifted cell structure.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §11.1.
See more: Friedl, Algebraic topology I-VI, Proposition 36.37; Lackenby, Topology and Groups.
Catalogue: ht-def-infinite-cw-pair-as-a-cover-of-a-finite-cw-pair. -/
structure CoveringCWPair (K : Type u) [TopologicalSpace K] [FiniteCWSpace K]
    (L : Subcomplex (univ : Set K)) where
  /-- The total space `K̃` of the cover. -/
  total : Type v
  /-- The topology of `K̃`. -/
  [topologicalSpace : TopologicalSpace total]
  /-- The covering projection `p : K̃ → K`. -/
  proj : C(total, K)
  /-- `p` is a covering map. -/
  isCoveringMap : IsCoveringMap proj

attribute [instance] CoveringCWPair.topologicalSpace

/-- The subspace `L̃ = p⁻¹(L)` of the infinite CW pair `(K̃, L̃)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §11.1.
See more: Friedl, Algebraic topology I-VI, Proposition 36.37; Lackenby, Topology and Groups.
Catalogue: ht-def-infinite-cw-pair-as-a-cover-of-a-finite-cw-pair. -/
def CoveringCWPair.sub {K : Type u} [TopologicalSpace K] [FiniteCWSpace K]
    {L : Subcomplex (univ : Set K)} (P : CoveringCWPair.{u, v} K L) : Set P.total :=
  P.proj ⁻¹' (L : Set K)

end Topology
