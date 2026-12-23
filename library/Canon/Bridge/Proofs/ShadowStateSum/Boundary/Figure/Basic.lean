import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Figures of discs and bands

A figure in a space consists of finitely many disjoint closed discs, the nodes, and finitely many
disjoint rectangles, the bands, each of which meets the nodes exactly in its two end segments,
these lying on the circles of the nodes.  Each piece comes with a parametrisation.

## Main definitions

* `Canon.ShadowRow.RibbonFigure`: the figure, with its charts and the nodes at the ends of bands;
* `Canon.ShadowRow.RibbonFigure.support`: the union of the pieces;
* `Canon.ShadowRow.RibbonFigure.Connected`: no set of nodes is cut off from the others;
* `Canon.ShadowRow.RibbonFigure.map`: the figure carried by an injective map;
* `Canon.ShadowRow.RibbonFigure.part`: some of the nodes and bands;
* `Canon.ShadowRow.RibbonFigure.flip`: some bands turned over across their length.
-/

open Set Metric

noncomputable section

namespace Canon.ShadowRow

/-- The rectangle that parametrises a band: along it and across it. -/
def bandDomain : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1

/-- The parameter along a band of one of its ends. -/
def endTime (b : Bool) : ℝ := cond b 1 0

/-- Turning a band over across its length, or not. -/
def bandFlip (s : Bool) (x : ℝ × ℝ) : ℝ × ℝ := (x.1, cond s (-x.2) x.2)

theorem endTime_mem (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

theorem isCompact_bandDomain : IsCompact bandDomain := isCompact_Icc.prod isCompact_Icc

@[simp]
theorem bandFlip_false (x : ℝ × ℝ) : bandFlip false x = x := rfl

@[simp]
theorem bandFlip_fst (s : Bool) (x : ℝ × ℝ) : (bandFlip s x).1 = x.1 := rfl

theorem continuous_bandFlip (s : Bool) : Continuous (bandFlip s) := by
  cases s
  · exact continuous_id
  · exact continuous_fst.prodMk continuous_snd.neg

@[simp]
theorem bandFlip_bandFlip (s : Bool) (x : ℝ × ℝ) : bandFlip s (bandFlip s x) = x := by
  cases s <;> simp [bandFlip]

theorem bandFlip_mem {s : Bool} {x : ℝ × ℝ} (hx : x ∈ bandDomain) : bandFlip s x ∈ bandDomain := by
  obtain ⟨h₁, h₂, h₃⟩ := hx
  cases s
  · exact ⟨h₁, h₂, h₃⟩
  · exact ⟨h₁, show (-1 : ℝ) ≤ -x.2 by linarith, show -x.2 ≤ 1 by linarith⟩

/-- Disjoint closed discs and disjoint rectangles that meet them exactly in their end segments,
which lie on the circles of the discs, each piece with a parametrisation. -/
structure RibbonFigure (X : Type*) [TopologicalSpace X] (N B : Type*) where
  /-- The parametrisation of a node by the closed unit disc. -/
  node : N → ℂ → X
  /-- The parametrisation of a band by `bandDomain`. -/
  band : B → ℝ × ℝ → X
  /-- The node at an end of a band. -/
  ends : B → Bool → N
  continuousOn_node : ∀ n, ContinuousOn (node n) (closedBall 0 1)
  injOn_node : ∀ n, InjOn (node n) (closedBall 0 1)
  continuousOn_band : ∀ e, ContinuousOn (band e) bandDomain
  injOn_band : ∀ e, InjOn (band e) bandDomain
  disjoint_node : Pairwise fun m n => Disjoint (node m '' closedBall 0 1) (node n '' closedBall 0 1)
  disjoint_band : Pairwise fun e f => Disjoint (band e '' bandDomain) (band f '' bandDomain)
  band_end : ∀ e b a, a ∈ Icc (-1 : ℝ) 1 → band e (endTime b, a) ∈ node (ends e b) '' sphere 0 1
  band_node : ∀ e n x, x ∈ bandDomain → band e x ∈ node n '' closedBall 0 1 →
    ∃ b, x.1 = endTime b ∧ ends e b = n

namespace RibbonFigure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N B : Type*}
  (F : RibbonFigure X N B)

/-- The union of the nodes and the bands. -/
def support : Set X := (⋃ n, F.node n '' closedBall 0 1) ∪ ⋃ e, F.band e '' bandDomain

/-- No set of nodes is cut off: every proper one is left by some band. -/
def Connected : Prop :=
  ∀ S : Set N, S.Nonempty → S ≠ univ → ∃ e b, F.ends e b ∈ S ∧ F.ends e (!b) ∉ S

theorem node_mem_support {n : N} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    F.node n z ∈ F.support :=
  .inl (mem_iUnion.2 ⟨n, mem_image_of_mem _ hz⟩)

theorem band_mem_support {e : B} {x : ℝ × ℝ} (hx : x ∈ bandDomain) : F.band e x ∈ F.support :=
  .inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ hx⟩)

theorem isCompact_support [Finite N] [Finite B] : IsCompact F.support :=
  (isCompact_iUnion fun n => (isCompact_closedBall _ _).image_of_continuousOn
    (F.continuousOn_node n)).union
      (isCompact_iUnion fun e => isCompact_bandDomain.image_of_continuousOn
        (F.continuousOn_band e))

/-- The figure carried along by a map that is continuous and injective on it. -/
@[simps]
def map (g : X → Y) (hc : ContinuousOn g F.support) (hi : InjOn g F.support) :
    RibbonFigure Y N B where
  node n := g ∘ F.node n
  band e := g ∘ F.band e
  ends := F.ends
  continuousOn_node n := hc.comp (F.continuousOn_node n) fun _ => F.node_mem_support
  injOn_node n := hi.comp (F.injOn_node n) fun _ => F.node_mem_support
  continuousOn_band e := hc.comp (F.continuousOn_band e) fun _ => F.band_mem_support
  injOn_band e := hi.comp (F.injOn_band e) fun _ => F.band_mem_support
  disjoint_node m n h := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact Set.disjoint_left.1 (F.disjoint_node h) ⟨z, hz, rfl⟩
      ⟨w, hw, hi (F.node_mem_support hw) (F.node_mem_support hz) e⟩
  disjoint_band e f h := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e'⟩
    exact Set.disjoint_left.1 (F.disjoint_band h) ⟨z, hz, rfl⟩
      ⟨w, hw, hi (F.band_mem_support hw) (F.band_mem_support hz) e'⟩
  band_end e b a ha := by
    obtain ⟨z, hz, e'⟩ := F.band_end e b a ha
    exact ⟨z, hz, congrArg g e'⟩
  band_node e n x hx := by
    rintro ⟨z, hz, e'⟩
    exact F.band_node e n x hx
      ⟨z, hz, hi (F.node_mem_support hz) (F.band_mem_support hx) e'⟩

/-- The nodes in `Q` and bands in `P`, the ends of the latter being among the former. -/
@[simps]
def part (Q : Set N) (P : Set B) (h : ∀ e ∈ P, ∀ b, F.ends e b ∈ Q) : RibbonFigure X Q P where
  node n := F.node n
  band e := F.band e
  ends e b := ⟨F.ends e b, h e e.2 b⟩
  continuousOn_node n := F.continuousOn_node n
  injOn_node n := F.injOn_node n
  continuousOn_band e := F.continuousOn_band e
  injOn_band e := F.injOn_band e
  disjoint_node _ _ hne := F.disjoint_node (Subtype.coe_ne_coe.2 hne)
  disjoint_band _ _ hne := F.disjoint_band (Subtype.coe_ne_coe.2 hne)
  band_end e b a ha := F.band_end e b a ha
  band_node e n x hx hm := by
    obtain ⟨b, hb, hn⟩ := F.band_node e n x hx hm
    exact ⟨b, hb, Subtype.ext hn⟩

/-- The figure with the bands marked by `σ` turned over across their length. -/
@[simps]
def flip (σ : B → Bool) : RibbonFigure X N B where
  node := F.node
  band e := F.band e ∘ bandFlip (σ e)
  ends := F.ends
  continuousOn_node := F.continuousOn_node
  injOn_node := F.injOn_node
  continuousOn_band e := (F.continuousOn_band e).comp (continuous_bandFlip _).continuousOn
    fun _ => bandFlip_mem
  injOn_band e x hx y hy h := by
    simpa using congrArg (bandFlip (σ e))
      (F.injOn_band e (bandFlip_mem hx) (bandFlip_mem hy) h)
  disjoint_node := F.disjoint_node
  disjoint_band e f h := (F.disjoint_band h).mono
    (by rw [image_comp]; exact image_mono (image_subset_iff.2 fun _ => bandFlip_mem))
    (by rw [image_comp]; exact image_mono (image_subset_iff.2 fun _ => bandFlip_mem))
  band_end e b a ha :=
    F.band_end e b _ (bandFlip_mem (x := (endTime b, a)) (s := σ e) ⟨endTime_mem b, ha⟩).2
  band_node e n x hx hm := F.band_node e n (bandFlip (σ e) x) (bandFlip_mem hx) hm

end RibbonFigure

end Canon.ShadowRow

end
