/-
Systems of discs cutting a pared 3-manifold into balls.
-/
import Canon.Lemmas.Topology.CechHolonomy
import Canon.TopManifold.Boundary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Disc systems of a pair `(X, P)`

A disc system is a finite family of disjoint discs with product neighbourhoods that cut the
3-manifold `X` into balls, each disc meeting the part `P` of the boundary in a number of arcs,
its edges.  The faces are the components of `P` in the balls.  The system is prime when each
disc has at least two edges and a face meets a side of a disc in one edge at most.

The crossings of a path with the discs give an element of the free group on the discs, its
word, which depends only on the homotopy class of the path.

## Main definitions

* `SkeinStructure.Guts.DiscSystem`: disc systems.
* `SkeinStructure.Guts.DiscSystem.face`: the face of a point.
* `SkeinStructure.Guts.DiscSystem.IsPrime`: prime systems.
* `SkeinStructure.Guts.DiscSystem.word`: the word of a path.
-/

open Set Topology Metric Filter

noncomputable section

namespace SkeinStructure.Guts

/-- A finite family of disjoint discs with product neighbourhoods `slab i`, each meeting `P` in
`sides i` arcs of its rim, which cut `X` into balls when the open slabs of height `1` are
removed. -/
structure DiscSystem {X : Type*} [TopologicalSpace X] (P : Set X) (m : ℕ) where
  /-- The product neighbourhoods of the discs. -/
  slab : Fin m → closedBall (0 : ℂ) 1 × ℝ → X
  /-- The numbers of edges. -/
  sides : Fin m → ℕ
  isOpenEmbedding_slab (i : Fin m) : IsOpenEmbedding (slab i)
  disjoint_range : Pairwise fun i j => Disjoint (range (slab i)) (range (slab j))
  slab_mem_boundary_iff (i : Fin m) (p : closedBall (0 : ℂ) 1 × ℝ) :
    slab i p ∈ TopManifold.boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1
  slab_mem_iff (i : Fin m) (p : closedBall (0 : ℂ) 1 × ℝ) :
    slab i p ∈ P ↔ ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ sides i).im
  nonempty_homeomorph_ball (x : X) (hx : ∀ i, x ∉ slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) :
    Nonempty (↥(connectedComponentIn {y | ∀ i, y ∉ slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}} x) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  face_mem_nhdsWithin (x : X) (hx : x ∈ P)
    (hx' : ∀ i, x ∉ slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) :
    connectedComponentIn (P ∩ {y | ∀ i, y ∉ slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}}) x ∈
      𝓝[P ∩ {y | ∀ i, y ∉ slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}}] x

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} (D : DiscSystem P m)

/-- The union of the balls. -/
def cut : Set X :=
  {y | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}}

/-- The height of a side. -/
def height (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The point `z` of the side `b` of the disc `i`. -/
def side (i : Fin m) (b : Bool) (z : closedBall (0 : ℂ) 1) : X :=
  D.slab i (z, height b)

/-- The edges of the disc `i`. -/
def edges (i : Fin m) : Set (closedBall (0 : ℂ) 1) :=
  {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ ((z : ℂ) ^ D.sides i).im}

/-- The face of a point of `P` in a ball. -/
def face (x : X) : Set X :=
  connectedComponentIn (P ∩ D.cut) x

/-- A system is prime when every disc has at least two edges and no face meets one side of a
disc in two of them. -/
structure IsPrime : Prop where
  two_le_sides : ∀ i, 2 ≤ D.sides i
  edge_eq : ∀ (i : Fin m) (b : Bool), ∀ z ∈ D.edges i, ∀ z' ∈ D.edges i,
    D.face (D.side i b z) = D.face (D.side i b z') → z' ∈ connectedComponentIn (D.edges i) z

/-- The middle discs. -/
def middle : Set X :=
  ⋃ i, D.slab i '' {p | p.2 = 0}

/-- The middles of the discs form a closed set. -/
theorem isClosed_middle [T2Space X] : IsClosed D.middle := by
  refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
  refine IsCompact.image ?_ (D.isOpenEmbedding_slab i).continuous
  convert (isCompact_univ : IsCompact (univ : Set (closedBall (0 : ℂ) 1))).prod
    (isCompact_singleton : IsCompact ({0} : Set ℝ)) using 1
  ext p
  simp

open scoped Classical in
/-- The local logarithms of the crossings: trivial off the middle discs, and in a slab the
letter of the disc on the upper half. -/
def crossings [T2Space X] : Topology.LocalPrimitives (Option (Fin m)) X (FreeGroup (Fin m)) where
  U a := a.elim D.middleᶜ fun i => range (D.slab i)
  g a x := a.elim 1 fun i => if x ∈ D.slab i '' {p | 0 ≤ p.2} then FreeGroup.of i else 1
  isOpen_U a := by
    cases a with
    | none => exact D.isClosed_middle.isOpen_compl
    | some i => exact (D.isOpenEmbedding_slab i).isOpen_range
  exists_mem_U x := by
    by_cases h : x ∈ D.middle
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
      exact ⟨some i, mem_range_self p⟩
    · exact ⟨none, h⟩
  eventually_eq a b x hxa hxb := by
    have key : ∀ i, x ∈ range (D.slab i) → x ∉ D.middle → ∀ᶠ y in 𝓝 x,
        (y ∈ D.slab i '' {p | 0 ≤ p.2} ↔ x ∈ D.slab i '' {p | 0 ≤ p.2}) := by
      rintro i ⟨⟨z, t⟩, rfl⟩ hx
      have ht : t ≠ 0 := fun h => hx (mem_iUnion.2 ⟨i, (z, t), h, rfl⟩)
      rw [← (D.isOpenEmbedding_slab i).map_nhds_eq, eventually_map]
      have hev : ∀ᶠ p : closedBall (0 : ℂ) 1 × ℝ in 𝓝 (z, t), (0 ≤ p.2 ↔ 0 ≤ t) := by
        rcases ht.lt_or_gt with h | h
        · filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const h] with p hp
          exact iff_of_false hp.not_ge h.not_ge
        · filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt h] with p hp
          exact iff_of_true hp.le h.le
      filter_upwards [hev] with p hp
      simp [(D.isOpenEmbedding_slab i).injective.mem_set_image, hp]
    match a, b with
    | none, none => exact ⟨univ, univ_mem, fun y _ _ _ => rfl⟩
    | none, some i =>
      refine ⟨_, key i hxb hxa, fun y hy _ _ => ?_⟩
      simp only [Option.elim_none, Option.elim_some, inv_one, mul_one]
      by_cases h : x ∈ D.slab i '' {p | 0 ≤ p.2}
      · rw [if_pos h, if_pos (hy.2 h)]
      · rw [if_neg h, if_neg fun h' => h (hy.1 h')]
    | some i, none =>
      refine ⟨_, key i hxa hxb, fun y hy _ _ => ?_⟩
      simp only [Option.elim_none, Option.elim_some, one_mul]
      by_cases h : x ∈ D.slab i '' {p | 0 ≤ p.2}
      · rw [if_pos h, if_pos (hy.2 h)]
      · rw [if_neg h, if_neg fun h' => h (hy.1 h')]
    | some i, some j =>
      obtain rfl : i = j := by
        by_contra h
        exact disjoint_left.1 (D.disjoint_range h) hxa hxb
      exact ⟨univ, univ_mem, fun y _ _ _ => by simp⟩

variable [T2Space X]

/-- The word of a path: its crossings with the discs, in the free group on them. -/
def word {x y : X} (γ : Path x y) : FreeGroup (Fin m) :=
  D.crossings.hol γ

/-- Homotopic paths have one word. -/
theorem word_eq_of_homotopic {x y : X} {γ γ' : Path x y} (h : γ.Homotopic γ') :
    D.word γ = D.word γ' :=
  D.crossings.hol_eq_of_homotopic h

/-- The word of a concatenation. -/
theorem word_trans {x y z : X} (γ : Path x y) (γ' : Path y z) :
    D.word (γ.trans γ') = D.word γ * D.word γ' :=
  D.crossings.hol_trans γ γ'

/-- The word of a reversed path. -/
theorem word_symm {x y : X} (γ : Path x y) : D.word γ.symm = (D.word γ)⁻¹ :=
  D.crossings.hol_symm γ

/-- A path off the middle discs has the trivial word. -/
theorem word_eq_one_of_forall_notMem {x y : X} (γ : Path x y) (h : ∀ t, γ t ∉ D.middle) :
    D.word γ = 1 := by
  rw [word, D.crossings.hol_eq_of_forall_mem none γ h]
  simp [crossings]

end DiscSystem

end SkeinStructure.Guts

end
