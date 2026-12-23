import Canon.CobordismProgram.Wall.Proofs.Planar.Graphs
import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Graphs over a box as bordisms with frames

A graph over the box of a grid with at most one label, and at each place `n` linearly independent
times, is a bordism with a field of `n` vectors: the tangent vectors of the graph with these times.
It depends only on the map and the times over the box, and reindexing gives the graph of the
pulled back map with the pulled back times.

## Main definitions

* `CobordismProgram.Walls.Planar.GraphData`: a grid, an optional label, a map and times.
* `CobordismProgram.Walls.Planar.GraphData.bordism`: the bordism with frames.

## Main results

* `CobordismProgram.Walls.Planar.GraphData.bordism_ext`.
* `CobordismProgram.Walls.Planar.GraphData.reindex_bordism`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- No point at all is a family of bordisms. -/
theorem isBordismFamily_noPoints {l : ℕ} (I : IntervalGrid k l) :
    IsBordismFamily I (∅ : Set (Point n l)) where
  mem_box p hp := hp.elim
  exists_chart := ⟨0, fun p hp ↦ hp.elim, by simp [IsFibrewiseSubmanifold.empty]⟩
  isClosed p hp := by simp at hp
  proper K _ _ := by simp
  bounded := by simp
  submersive p hp := hp.elim

/-- A graph over a box with at most one label, with times at each place. -/
structure GraphData (n m : ℕ) (k : Fin n → ℕ) (a : SimplexCategory) where
  /-- The grid. -/
  grid : IntervalGrid k a.len
  /-- The label of the graph, if it is not empty. -/
  label : Option (Fin m)
  /-- The map whose graph is taken. -/
  map : (Fin n → ℝ) × TopologicalSimplex a.len → ℕ → ℝ
  /-- The times of the frame. -/
  times : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → Fin n → ℝ
  isGraphMap : IsGraphMap grid map
  continuousOn_times : ContinuousOn times grid.box
  linearIndependent : ∀ q ∈ grid.box, LinearIndependent ℝ (times q)

namespace GraphData

variable (D : GraphData n m k a)

/-- The parts of the graph. -/
def part (β : Fin m) : Set (Point n a.len) := {p | D.label = some β ∧ p ∈ graphSet D.grid D.map}

/-- A labelled part is the graph. -/
theorem part_eq {β : Fin m} (h : D.label = some β) : D.part β = graphSet D.grid D.map :=
  Set.ext fun _ ↦ and_iff_right h

/-- The family of bordisms of a graph. -/
def family : BordismFamily n m k a.len where
  intervals := D.grid
  part := D.part
  isBordismFamily β := by
    by_cases h : D.label = some β
    · rw [D.part_eq h]
      exact D.isGraphMap.isBordismFamily
    · rw [show D.part β = ∅ from Set.eq_empty_iff_forall_notMem.2 fun p hp ↦ h hp.1]
      exact isBordismFamily_noPoints _
  disjoint _ _ hne := Set.disjoint_left.2 fun _ h h' ↦
    hne (Option.some_injective _ (h.1.symm.trans h'.1))

/-- A point of the family is one of the graph. -/
theorem mem_total_iff {p : Point n a.len} :
    p ∈ D.family.total ↔ D.label.isSome ∧ p ∈ graphSet D.grid D.map := by
  refine ⟨fun h ↦ ?_, fun ⟨h, hp⟩ ↦ ?_⟩
  · obtain ⟨β, hβ, hp⟩ := mem_iUnion.1 h
    exact ⟨by simp [hβ], hp⟩
  · obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 h
    exact mem_iUnion.2 ⟨β, hβ, hp⟩

/-- The family with a label is the graph. -/
theorem total_eq (h : D.label.isSome) : D.family.total = graphSet D.grid D.map :=
  Set.ext fun _ ↦ D.mem_total_iff.trans (and_iff_right h)

/-- Times and parameters determine the points. -/
theorem injOn_timeParam : InjOn timeParam D.family.total := fun p hp p' hp' h ↦ by
  obtain ⟨ht, hs⟩ := Prod.ext_iff.1 h
  refine Prod.ext (Prod.ext ?_ ht) hs
  rw [(D.mem_total_iff.1 hp).2.2, (D.mem_total_iff.1 hp').2.2, h]

/-- The field of frames of the graph. -/
def field : TangentField (frameType n n) D.family.total where
  value p i := graphVelocity D.map (timeParam p.1) (D.times (timeParam p.1) i)
  continuous_value := continuous_pi fun i ↦ by
    have hbox : ∀ p : D.family.total, timeParam p.1 ∈ D.grid.box := fun p ↦
      (D.mem_total_iff.1 p.2).2.1
    have hq : Continuous fun p : D.family.total ↦ timeParam p.1 :=
      continuous_timeParam.comp continuous_subtype_val
    exact D.isGraphMap.continuousOn_graphVelocity.comp_continuous
      (hq.prodMk ((continuous_apply i).comp (D.continuousOn_times.comp_continuous hq hbox)))
      fun p ↦ ⟨hbox p, mem_univ _⟩
  isAdmissible p := by
    obtain ⟨hl, hp⟩ := D.mem_total_iff.1 p.2
    refine ⟨(D.linearIndependent _ hp.1).of_comp (LinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ)), ?_⟩
    intro i
    rw [congrArg (fun T ↦ verticalTangent T p.1) (D.total_eq hl),
      D.isGraphMap.mem_verticalTangent_iff hp]
    simp

/-- **The bordism with frames of a graph.** -/
def bordism : StructuredFamily (fieldStructure (frameType n n)) m k a :=
  ⟨D.family, D.field⟩

/-- The times of the frame of a graph are the given ones. -/
theorem snd_value_bordism (p : D.bordism.family.total) (i : Fin n) :
    (CobordismLow.Opens.value D.bordism p i).2 = D.times (timeParam p.1) i :=
  rfl

/-- The bordism of a graph depends only on grid, label and the values over the box. -/
theorem bordism_ext {E : GraphData n m k a} (hI : D.grid = E.grid) (hφ : D.label = E.label)
    (h : ∀ q ∈ D.grid.box, D.label.isSome → D.map q = E.map q ∧ D.times q = E.times q) :
    D.bordism = E.bordism := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ funext fun i ↦ ?_
  · change D.label = some β ∧ p ∈ graphSet D.grid D.map ↔
      E.label = some β ∧ p ∈ graphSet E.grid E.map
    rw [← hφ]
    refine and_congr_right fun hl ↦ ?_
    simp only [graphSet, mem_ofPred_eq, ← hI]
    exact and_congr_right fun hq ↦ by rw [(h _ hq (by simp [hl])).1]
  · obtain ⟨hl, hpg⟩ := D.mem_total_iff.1 hp
    change graphVelocity D.map (timeParam p) (D.times (timeParam p) i) =
      graphVelocity E.map (timeParam p) (E.times (timeParam p) i)
    rw [(h _ hpg.1 hl).2]
    refine Prod.ext (funext fun j ↦ ?_) rfl
    refine congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (E.times (timeParam p) i))
      (Filter.EventuallyEq.fderiv_eq ?_)
    exact eventually_of_mem
      ((D.grid.isOpen_box.preimage (Continuous.prodMk_left (timeParam p).2)).mem_nhds hpg.1)
      fun t ht ↦ congrFun (h _ ht hl).1 j

/-- The pulled back data along a map of labels, levels and parameters. -/
def reindex (D : GraphData n m k b) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) : GraphData n m' k' a where
  grid := D.grid.reindex g f
  label := D.label.bind φ
  map q := D.map (q.1, TopologicalSimplex.map f q.2)
  times q := D.times (q.1, TopologicalSimplex.map f q.2)
  isGraphMap := by
    obtain ⟨N, hN, hs⟩ := D.isGraphMap.exists_smooth
    refine ⟨⟨N, fun q hq ↦ hN _ (D.grid.mapsTo_box_reindex g f hq),
      (hs.pullback (TopologicalSimplex.map f).continuous).mono
        fun q hq ↦ D.grid.mapsTo_box_reindex g f hq⟩, D.isGraphMap.bounded.subset ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, D.grid.mapsTo_box_reindex g f hq, rfl⟩
  continuousOn_times := D.continuousOn_times.comp
    (continuous_fst.prodMk ((TopologicalSimplex.map f).continuous.comp continuous_snd)).continuousOn
    fun q hq ↦ D.grid.mapsTo_box_reindex g f hq
  linearIndependent q hq := D.linearIndependent _ (D.grid.mapsTo_box_reindex g f hq)

/-- **Reindexing the bordism of a graph gives the bordism of the pulled back data.** -/
theorem reindex_bordism (D : GraphData n m k b) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    StructuredFamily.reindex D.bordism φ g f = (D.reindex φ g f).bordism := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · change timeParam p ∈ (D.grid.reindex g f).box ∧
        (∃ γ, φ γ = some β ∧ (p.1, TopologicalSimplex.map f p.2) ∈ D.part γ) ↔
      D.label.bind φ = some β ∧ p ∈ graphSet (D.grid.reindex g f) _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨hbox, γ, hγ, hl, -, hG⟩
      exact ⟨⟨γ, hl, hγ⟩, hbox, hG⟩
    · rintro ⟨⟨γ, hl, hγ⟩, hbox, hG⟩
      exact ⟨hbox, γ, hγ, hl,
        IntervalGrid.mapsTo_box_reindex D.grid g f (x := timeParam p) hbox, hG⟩
  · have hb : (p.1, TopologicalSimplex.map f p.2) ∈ D.family.total :=
      (D.bordism.family.isOpenPullback_reindex φ g f p hp).1
    change (D.field.value ⟨_, hb⟩ : Fin n → Ambient n) = (D.reindex φ g f).field.value ⟨p, hp'⟩
    funext i
    rfl

end GraphData

end CobordismProgram.Walls.Planar
