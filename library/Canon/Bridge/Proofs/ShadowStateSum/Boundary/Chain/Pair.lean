/-
Two balls meeting in the free part of a figure on their spheres.
-/
import Canon.Bridge.Proofs.KneserMilnor.DiscGlue
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Basic

/-!
# Pairs of balls with figures

A block of a shadow, the part of a boundary at a vertex or along an edge, and a chain of blocks
are all alike: two balls that meet in the free part of their spheres, the rest of each sphere
being a figure of nodes and bands.

## Main definitions

* `Canon.ShadowRow.RibbonFigure.free`: the points off the open nodes and the open bands;
* `Canon.ShadowRow.BallPair`: a pair of balls with figures;
* `Canon.ShadowRow.BallPair.support`, `nodePart`, `bandPart`: its pieces;
* `Canon.ShadowRow.BallPair.bandCoord`: the coordinates along and across a band.

## Main results

* `Canon.ShadowRow.RibbonFigure.free_union_support`: the free part and the figure cover;
* `Canon.ShadowRow.BallPair.bandCoord_eq`: the coordinates of a point over a band.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.ShadowRow

namespace RibbonFigure

variable {X : Type*} [TopologicalSpace X] {N B : Type*} (F : RibbonFigure X N B)

/-- The open part of a band, with the inner points of its ends. -/
def openBand : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioo (-1) 1

/-- The points off the open nodes and the open bands. -/
def free : Set X := ((⋃ n, F.node n '' ball 0 1) ∪ ⋃ e, F.band e '' openBand)ᶜ

theorem openBand_subset : openBand ⊆ bandDomain := prod_mono Subset.rfl Ioo_subset_Icc_self

theorem mem_free_iff {x : X} : x ∈ F.free ↔
    (∀ n, ∀ z ∈ ball (0 : ℂ) 1, F.node n z ≠ x) ∧ ∀ e, ∀ p ∈ openBand, F.band e p ≠ x := by
  simp [free]

theorem notMem_free_node {n : N} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : F.node n z ∉ F.free :=
  fun h => (F.mem_free_iff.1 h).1 n z hz rfl

/-- Everything is in the free part or in the figure. -/
theorem free_union_support : F.free ∪ F.support = univ :=
  eq_univ_of_forall fun x => (em (x ∈ F.free)).imp id fun h => by
    rw [free, notMem_compl_iff] at h
    refine h.imp (fun h => ?_) fun h => ?_ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h <;>
      refine mem_iUnion.2 ⟨i, image_mono ?_ hi⟩
    exacts [ball_subset_closedBall, openBand_subset]

/-- A point of a band is in no open node. -/
theorem band_ne_node {e : B} {n : N} {p : ℝ × ℝ} (hp : p ∈ bandDomain) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : F.node n z ≠ F.band e p := fun h => by
  obtain ⟨b, hb, hn⟩ := F.band_node e n p hp ⟨z, ball_subset_closedBall hz, h⟩
  obtain ⟨w, hw, hw'⟩ := F.band_end e b p.2 hp.2
  rw [hn, ← hb] at hw'
  rw [← F.injOn_node n (sphere_subset_closedBall hw) (ball_subset_closedBall hz)
    (hw'.trans h.symm)] at hz
  exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)

/-- The two sides of a band are free. -/
theorem band_mem_free_iff {e : B} {p : ℝ × ℝ} (hp : p ∈ bandDomain) :
    F.band e p ∈ F.free ↔ p.2 = -1 ∨ p.2 = 1 := by
  rw [mem_free_iff]
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    exact h.2 e p ⟨hp.1, hp.2.1.lt_of_ne' hne.1, hp.2.2.lt_of_ne hne.2⟩ rfl
  · intro h
    refine ⟨fun n z hz => F.band_ne_node hp hz, fun f q hq e' => ?_⟩
    have hfe : f = e := by
      by_contra hne
      exact disjoint_left.1 (F.disjoint_band hne) ⟨q, openBand_subset hq, e'⟩
        (mem_image_of_mem _ hp)
    subst hfe
    rw [F.injOn_band f (openBand_subset hq) hp e'] at hq
    rcases h with h | h
    · exact hq.2.1.ne' h
    · exact hq.2.2.ne h

/-- A point of the circle of a node is free or inside an end of a band there. -/
theorem circle_cases {n : N} {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    F.node n z ∈ F.free ∨
      ∃ e b, ∃ a ∈ Ioo (-1 : ℝ) 1, F.ends e b = n ∧ F.band e (endTime b, a) = F.node n z := by
  by_cases h : F.node n z ∈ F.free
  · exact .inl h
  rw [free, notMem_compl_iff] at h
  rcases h with h | h
  · obtain ⟨m, w, hw, e⟩ := mem_iUnion.1 h
    have hmn : m = n := by
      by_contra hne
      exact disjoint_left.1 (F.disjoint_node hne) ⟨w, ball_subset_closedBall hw, e⟩
        (mem_image_of_mem _ (sphere_subset_closedBall hz))
    subst hmn
    rw [← F.injOn_node m (ball_subset_closedBall hw) (sphere_subset_closedBall hz) e] at hz
    exact absurd (mem_sphere_zero_iff_norm.1 hz) (mem_ball_zero_iff.1 hw).ne
  · obtain ⟨e, p, hp, he⟩ := mem_iUnion.1 h
    obtain ⟨b, hb, hn⟩ := F.band_node e n p (openBand_subset hp)
      (he ▸ mem_image_of_mem _ (sphere_subset_closedBall hz))
    exact .inr ⟨e, b, p.2, hp.2, hn, by rw [← hb]; exact he⟩

end RibbonFigure

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two balls in a space meeting in the free part of their spheres, where their charts agree;
each sphere carries a figure, with the same free part. -/
structure BallPair (Y : Type*) [TopologicalSpace Y] (N B : Type*) where
  /-- The two balls. -/
  side : Bool → Set Y
  /-- Their charts. -/
  toBall : Bool → Y → E3
  /-- The figures on their spheres. -/
  figure : Bool → RibbonFigure TwoSphere N B
  isCompact_side : ∀ b, IsCompact (side b)
  continuousOn_toBall : ∀ b, ContinuousOn (toBall b) (side b)
  bijOn_toBall : ∀ b, BijOn (toBall b) (side b) (closedBall 0 1)
  free_eq : (figure true).free = (figure false).free
  isClosed_free : IsClosed (figure true).free
  ends_eq : (figure true).ends = (figure false).ends
  band_side : ∀ e, ∀ p ∈ bandDomain, p.2 = -1 ∨ p.2 = 1 →
    (figure true).band e p = (figure false).band e p
  mem_other_iff : ∀ b, ∀ y ∈ side b,
    (y ∈ side (!b) ↔ toBall b y ∈ Subtype.val '' (figure b).free)
  toBall_eq : ∀ y ∈ side true ∩ side false, toBall true y = toBall false y

namespace BallPair

variable {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] {N B : Type*}
  (P : BallPair Y N B)

/-- The union of the two balls. -/
def support : Set Y := P.side true ∪ P.side false

/-- The points over a node. -/
def nodePart (n : N) : Set Y :=
  {y | ∃ b, y ∈ P.side b ∧ ∃ z ∈ closedBall (0 : ℂ) 1, P.toBall b y = (P.figure b).node n z}

/-- The points over a band. -/
def bandPart (e : B) : Set Y :=
  {y | ∃ b, y ∈ P.side b ∧ ∃ p ∈ bandDomain, P.toBall b y = (P.figure b).band e p}

/-- The coordinates along and across a band of a point of a side over it. -/
def bandCoord (b : Bool) (e : B) (y : Y) : ℝ × ℝ :=
  invFunOn (fun p => ((P.figure b).band e p : E3)) bandDomain (P.toBall b y)

theorem bandCoord_eq {b : Bool} {e : B} {y : Y} {p : ℝ × ℝ} (hp : p ∈ bandDomain)
    (h : P.toBall b y = (P.figure b).band e p) : P.bandCoord b e y = p := by
  have hi : InjOn (fun p => ((P.figure b).band e p : E3)) bandDomain :=
    Subtype.val_injective.comp_injOn ((P.figure b).injOn_band e)
  rw [bandCoord, h]
  exact hi.leftInvOn_invFunOn hp

theorem free_eq_bool (b c : Bool) : (P.figure b).free = (P.figure c).free := by
  cases b <;> cases c <;> simp [P.free_eq]

end BallPair

end Canon.ShadowRow

end
