/-
The level of a pair of ladders of cuts.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Basic
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopMap
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.LowDimensionalTopology.Tower.CutLadder
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex
import Canon.Manifold3.Irreducible
import Canon.Manifold3.SphereRecognition

/-!
# Levels of a ladder

A level has a target given by a list of tetrahedra and, on either side, a triangulated piece of
space with a map by walks to the target that is an equivalence of edge path groupoids and
approximates a bounded homeomorphism of the frontier onto the boundary of the target.  Its height
counts the stages of the chains of cuts of the target and whether its boundary is still
compressible.

## Main definitions

* `LowDimensionalTopology.Tower.listFace`: three labels in one tetrahedron.
* `LowDimensionalTopology.Tower.IsPulledPiece`: one side of a level.
* `LowDimensionalTopology.Tower.HasStagesLE`, `LowDimensionalTopology.Tower.HasLevelHeight`: the height.
* `LowDimensionalTopology.Tower.IsLevel`: the level.
-/

open Set Function NormalSurfaces Manifold3 Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The three labels lie in one tetrahedron of the list. -/
def listFace (d : ℕ × List (List ℕ)) (a b c : Fin (d.1 + 1)) : Prop :=
  ∃ l ∈ d.2, (a : ℕ) ∈ l ∧ (b : ℕ) ∈ l ∧ (c : ℕ) ∈ l

/-- Three labels with weight at one point of the space are a face. -/
theorem listFace_of_ne_zero {d : ℕ × List (List ℕ)} {u : Fin (d.1 + 1) → ℝ}
    (hu : u ∈ tetrahedraSpace d) {i j k : Fin (d.1 + 1)} (hi : u i ≠ 0) (hj : u j ≠ 0)
    (hk : u k ≠ 0) : listFace d i j k := by
  simp only [tetrahedraSpace, mem_iUnion, AbstractSimplicialComplex.closedFace] at hu
  obtain ⟨m, hm, -, h⟩ := hu
  exact ⟨m, hm, not_not.1 fun h' => hi (h i (by simpa using h')),
    not_not.1 fun h' => hj (h j (by simpa using h')),
    not_not.1 fun h' => hk (h k (by simpa using h'))⟩

/-- A closed path of labels contracts. -/
def IsNullPath (d : ℕ × List (List ℕ)) (w : List (Fin (d.1 + 1))) : Prop :=
  ∃ a, w.head? = some a ∧ ∃ n, MovesWithin (listFace d) n w [a]

/-- One side of a level: `X` is the linear image of the space of a list `d` of at most `s`
tetrahedra, `g` carries its frontier one to one onto the boundary of the target, and a map `f, π`
by walks approximates `g` on the frontier and is an equivalence of edge path groupoids. -/
structure IsPulledPiece (s : ℕ) (dY : ℕ × List (List ℕ)) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ) (d : ℕ × List (List ℕ))
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : Fin (d.1 + 1) → Fin (dY.1 + 1))
    (π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))) : Prop where
  isList : IsTetrahedronList d
  card_tetraList_le : (tetraList d).length ≤ s
  card_label_le : d.1 ≤ s
  injOn : InjOn P (tetrahedraSpace d)
  image_eq : P '' tetrahedraSpace d = X
  frontier_faces : ∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d,
    (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X
  isPolyhedronWith : IsPolyhedronWith s X
  subset_closure_interior : X ⊆ closure (interior X)
  isManifold : TopManifold.IsTopologicalManifold 3 X
  isIrreducible : Manifold3.IsIrreducible X
  pieces : HasPiecesOn s g (frontier X)
  /-- The map of the frontier is linear in the weights on every simplex. -/
  linear_frontier : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
    g (P u) = ∑ i, u i • g (P (Pi.single i 1))
  continuousOn : ContinuousOn g (frontier X)
  bijOn : BijOn g (frontier X) (edgeSet (tetrahedraSpace dY))
  isWalkMap : IsWalkMap (listFace d) (listFace dY) s s f π
  /-- The image of a vertex of a frontier simplex is a vertex of the carrier. -/
  approximates : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∀ i, u i ≠ 0 → g (P u) (f i) ≠ 0
  /-- On the frontier the walks are single edges. -/
  walk_frontier : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∀ a b, u a ≠ 0 → u b ≠ 0 → a ≠ b →
    π a b = [f a, f b]
  /-- A loop with null image is null. -/
  null_of_image : ∀ (a : Fin (d.1 + 1)) (w : List (Fin (d.1 + 1))),
    (a :: w).IsChain (fun x y => listFace d x x y) → (a :: w).getLast? = some a →
    IsNullPath dY (walkImage f π (a :: w)) → IsNullPath d (a :: w)
  /-- A path between images is the image of a path, up to moves. -/
  exists_preimage : ∀ (a b : Fin (d.1 + 1)) (v : List (Fin (dY.1 + 1))),
    (a : ℕ) ∈ d.2.flatten → (b : ℕ) ∈ d.2.flatten →
    (f a :: v).IsChain (fun x y => listFace dY x x y) → (f a :: v).getLast? = some (f b) →
    ∃ w, (a :: w).IsChain (fun x y => listFace d x x y) ∧ (a :: w).getLast? = some b ∧
      ∃ n, MovesWithin (listFace dY) n (walkImage f π (a :: w)) (f a :: v)
  /-- Every component of the target is met. -/
  exists_path_to : ∀ y : Fin (dY.1 + 1), (y : ℕ) ∈ dY.2.flatten →
    ∃ (a : Fin (d.1 + 1)) (v : List (Fin (dY.1 + 1))), (a : ℕ) ∈ d.2.flatten ∧
      (f a :: v).IsChain (fun x y => listFace dY x x y) ∧ (f a :: v).getLast? = some y

/-- Every chain of cuts in the space has fewer than `j` cuts, so at most `j` stages. -/
def HasStagesLE (Y : Type*) [TopologicalSpace Y] (j : ℕ) : Prop :=
  ∀ (X : ℕ → Set Y) (g : ℕ → Y → Circle) (n : ℕ), IsCutChain X g n → n < j

/-- A space of depth at most `d` has at most `d + 1` stages in a chain. -/
theorem HasDepthLE.hasStagesLE {Y : Type*} [TopologicalSpace Y] {d : ℕ} (h : HasDepthLE Y d) :
    HasStagesLE Y (d + 1) := fun X g n hc => Nat.lt_succ_of_le (h X g n hc)

/-- A space has height `k` as a level if some `j` bounds the stages of its chains with
`2 * j + 1 ≤ k`, or with `2 * j ≤ k` and discs retreating into its boundary. -/
def HasLevelHeight (k : ℕ) (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ j, HasStagesLE Y j ∧
    (2 * j + 1 ≤ k ∨ 2 * j ≤ k ∧ DiscsRetreat univ (edgeSet (univ : Set Y)))

/-- **A level** of height `k` and size `s`: two pieces of space pulled from one target, which is
placed linearly in the space of the ladder and embeds topologically in space. -/
def IsLevel (k s m : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
    (g g' : EuclideanSpace ℝ (Fin 3) → Fin m → ℝ) : Prop :=
  ∃ (dY : ℕ × List (List ℕ)) (ε : (Fin (dY.1 + 1) → ℝ) →ₗ[ℝ] Fin m → ℝ)
    (g₀ g₀' : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ),
    Injective ε ∧ IsTetrahedronList dY ∧ (tetraList dY).length ≤ s ∧ dY.1 ≤ s ∧
    TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY) ∧
    Manifold3.IsIrreducible (tetrahedraSpace dY) ∧
    (∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), Topology.IsEmbedding e) ∧
    HasLevelHeight k (tetrahedraSpace dY) ∧
    EqOn g (ε ∘ g₀) (frontier X) ∧ EqOn g' (ε ∘ g₀') (frontier X') ∧
    (∃ d P f π, IsPulledPiece s dY X g₀ d P f π) ∧
    ∃ d P f π, IsPulledPiece s dY X' g₀' d P f π

/-- **The bottom.**  A level whose pieces have spheres as frontiers of their components is a pair
of balls over the placed boundary of the target. -/
theorem IsLevel.exists_isBallsOver {k s m : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
    {g g' : EuclideanSpace ℝ (Fin 3) → Fin m → ℝ} (h : IsLevel k s m X X' g g')
    (hX : ∀ x ∈ X, (interior (connectedComponentIn X x)).Nonempty ∧
      Nonempty (frontier (connectedComponentIn X x) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hX' : ∀ x ∈ X', (interior (connectedComponentIn X' x)).Nonempty ∧
      Nonempty (frontier (connectedComponentIn X' x) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ B, IsBallsOver s B X g ∧ IsBallsOver s B X' g' := by
  obtain ⟨dY, ε, g₀, g₀', hε, -, -, -, -, -, -, -, hg, hg', ⟨d, P, f, π, hp⟩,
    ⟨d', P', f', π', hp'⟩⟩ := h
  refine ⟨ε '' edgeSet (tetrahedraSpace dY), ?_, ?_⟩
  · refine ⟨hp.isPolyhedronWith, fun x hx => (hX x hx).1, fun x hx => (hX x hx).2, ?_, ?_, ?_⟩
    · refine (((hasPiecesOn_affine ε.toAffineMap univ).comp hp.pieces (mapsTo_univ _ _)).congr
        fun z hz => (hg hz).symm).mono (one_mul s).le
    · exact (ε.continuous_of_finiteDimensional.comp_continuousOn hp.continuousOn).congr hg
    · exact (((hε.injOn).bijOn_image).comp hp.bijOn).congr hg.symm
  · refine ⟨hp'.isPolyhedronWith, fun x hx => (hX' x hx).1, fun x hx => (hX' x hx).2, ?_, ?_, ?_⟩
    · refine (((hasPiecesOn_affine ε.toAffineMap univ).comp hp'.pieces (mapsTo_univ _ _)).congr
        fun z hz => (hg' hz).symm).mono (one_mul s).le
    · exact (ε.continuous_of_finiteDimensional.comp_continuousOn hp'.continuousOn).congr hg'
    · exact (((hε.injOn).bijOn_image).comp hp'.bijOn).congr hg'.symm

end LowDimensionalTopology.Tower
