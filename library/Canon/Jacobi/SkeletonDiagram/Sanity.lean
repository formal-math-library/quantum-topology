import Canon.Jacobi.SkeletonDiagram
import Canon.Jacobi.OpenDiagram.Degree.Sanity
import Canon.Jacobi.SupportDiagram
import Canon.Manifold.Orientation.Interval
import Mathlib.Data.Finset.Sort

/-!
# Tests of `Jacobi.SkeletonDiagram`

Diagrams all of whose legs are labelled, diagrams with components without legs, diagrams on the
unit interval with its standard orientation, the conditions on the points of attachment, the degree,
the change of the orientation of the skeleton, the boundary-connected diagrams, and the comparison
with the diagrams on an interval whose legs are listed in their order along the interval
(`Jacobi.ListedDiagram` and, where every component has a leg, `Jacobi.TangleDiagram`).
-/

namespace Jacobi

namespace SkeletonDiagram

open scoped Manifold ContDiff

section General

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 1) X] [IsManifold (𝓡∂ 1) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 1) X} {Y : Type*} [Finite Y] {V L : Type*}

/-- A graph all of whose legs carry labels is a diagram based on any skeleton: no leg needs to be
attached to the skeleton. -/
def ofLabels (Γ : Diagram V L) (f : L → Y) : SkeletonDiagram X o Y V L where
  toDiagram := Γ
  place l := Sum.inr (f l)
  isInteriorPoint_of_place _ _ h := nomatch h
  eq_of_place _ _ _ h := nomatch h

/-- When the skeleton is empty every leg carries a label. -/
theorem exists_place_eq_inr_of_isEmpty [IsEmpty X] (D : SkeletonDiagram X o Y V L) (l : L) :
    ∃ y : Y, D.place l = Sum.inr y := by
  rcases h : D.place l with x | y
  · exact isEmptyElim x
  · exact ⟨y, rfl⟩

/-- When there are no labels, the legs are attached at different points of the skeleton. -/
theorem place_injective [IsEmpty Y] (D : SkeletonDiagram X o Y V L) :
    Function.Injective D.place := by
  intro l l' h
  rcases hl : D.place l with x | y
  · exact D.eq_of_place l l' x hl (h ▸ hl)
  · exact isEmptyElim y

/-- With an empty skeleton and no labels a diagram has no legs. -/
theorem isEmpty_legs_of_isEmpty [IsEmpty X] [IsEmpty Y] (D : SkeletonDiagram X o Y V L) :
    IsEmpty L :=
  ⟨fun l => isEmptyElim (D.place l)⟩

/-- The diagrams without legs are the vertex-oriented trivalent graphs, whatever the skeleton and
the labels are. -/
theorem bijective_toDiagram [IsEmpty L] :
    Function.Bijective (toDiagram : SkeletonDiagram X o Y V L → Diagram V L) := by
  refine ⟨?_, fun Γ => ⟨ofLabels Γ fun l => isEmptyElim l, rfl⟩⟩
  rintro ⟨Γ, p, _, _⟩ ⟨Γ', p', _, _⟩ h
  obtain rfl : Γ = Γ' := h
  obtain rfl : p = p' := funext fun l => isEmptyElim l
  rfl

/-- The graph of a diagram is that of an open diagram in the sense of `Jacobi.OpenDiagram` exactly
when each of its components has a leg. -/
theorem exists_openDiagram_iff (D : SkeletonDiagram X o Y V L) :
    (∃ Γ : OpenDiagram V L, Γ.toDiagram = D.toDiagram) ↔
      ∀ v, ∃ l, D.Linked (Sum.inl v) (Sum.inr l) :=
  ⟨fun ⟨Γ, h⟩ => h ▸ Γ.linked_leg, fun h => ⟨⟨D.toDiagram, h⟩, rfl⟩⟩

/-- No component of the graph is disjoint from the skeleton: every vertex is linked to a leg that is
attached to the skeleton.  In the source these are the boundary-connected diagrams. -/
def IsBoundaryConnected (D : SkeletonDiagram X o Y V L) : Prop :=
  ∀ a, ∃ l x, D.place l = Sum.inl x ∧ D.Linked a (Sum.inr l)

/-- The theta graph beside the skeleton is not boundary-connected. -/
theorem not_isBoundaryConnected_theta (D : SkeletonDiagram X o Y (Fin 2) Empty) :
    ¬ D.IsBoundaryConnected :=
  fun h => (h (Sum.inl 0)).choose.elim

/-- No leg is attached to a point of the boundary of the skeleton. -/
theorem notMem_boundary_of_place (D : SkeletonDiagram X o Y V L) {l : L} {x : X}
    (h : D.place l = Sum.inl x) : x ∉ (𝓡∂ 1).boundary X :=
  ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint x).1 (D.isInteriorPoint_of_place l x h)

/-- The number of the vertices of the graph is twice the degree. -/
theorem two_mul_degree (D : SkeletonDiagram X o Y V L) :
    2 * D.degree = Nat.card V + Nat.card L :=
  Nat.two_mul_div_two_of_even (DiagramSanity.even_natCard_vertices D.toDiagram)

/-- The diagram is assigned the degree of its open diagram, whatever the labels are. -/
theorem degree_ofLabels (Γ : OpenDiagram V L) (f : L → Y) :
    (ofLabels (X := X) (o := o) Γ.toDiagram f).degree = Γ.degree :=
  (OpenDiagram.degree_eq_natCard Γ).symm

/-- A theta graph beside the skeleton has degree one. -/
theorem degree_theta (D : SkeletonDiagram X o Y (Fin 2) Empty) : D.degree = 1 := by
  simp [degree]

/-- The orientation of the skeleton is a datum of the skeleton alone: a diagram based on the
skeleton with the orientation `o` gives a diagram based on the skeleton with any other
orientation `o'`, with the same open diagram and the same labels and points of attachment. -/
def reorient (o' : Manifold.Orientation (𝓡∂ 1) X) (D : SkeletonDiagram X o Y V L) :
    SkeletonDiagram X o' Y V L where
  toDiagram := D.toDiagram
  place := D.place
  isInteriorPoint_of_place := D.isInteriorPoint_of_place
  eq_of_place := D.eq_of_place

/-- Changing the orientation of the skeleton and changing it back gives the diagram back. -/
theorem reorient_reorient (o' : Manifold.Orientation (𝓡∂ 1) X) (D : SkeletonDiagram X o Y V L) :
    (D.reorient o').reorient o = D :=
  rfl

/-- The diagrams based on a skeleton with one orientation correspond to the diagrams based on it
with another orientation, in particular with the opposite one. -/
theorem bijective_reorient (o' : Manifold.Orientation (𝓡∂ 1) X) :
    Function.Bijective (reorient o' : SkeletonDiagram X o Y V L → SkeletonDiagram X o' Y V L) :=
  ⟨fun D D' h => by
      rw [← reorient_reorient o' D, h, reorient_reorient],
    fun D => ⟨D.reorient o, reorient_reorient o D⟩⟩

end General

section Interval

variable {Y : Type*} [Finite Y] {V L : Type*}

/-- The `i`-th of `n` equally spaced interior points of the unit interval. -/
noncomputable def point (n : ℕ) (i : Fin n) : Set.Icc (0 : ℝ) 1 :=
  ⟨((i : ℕ) + 1 : ℝ) / (n + 1), by positivity, by
    rw [div_le_one (by positivity)]
    have := i.isLt
    exact_mod_cast (by omega : (i : ℕ) + 1 ≤ n + 1)⟩

theorem point_strictMono (n : ℕ) : StrictMono (point n) := by
  intro i j h
  show ((i : ℕ) + 1 : ℝ) / (n + 1) < ((j : ℕ) + 1 : ℝ) / (n + 1)
  have hij : (i : ℕ) < j := h
  gcongr

theorem isInteriorPoint_point (n : ℕ) (i : Fin n) : (𝓡∂ 1).IsInteriorPoint (point n i) := by
  refine Icc_isInteriorPoint_interior ⟨?_, ?_⟩
  · show (0 : ℝ) < ((i : ℕ) + 1 : ℝ) / (n + 1)
    positivity
  · show ((i : ℕ) + 1 : ℝ) / (n + 1) < 1
    rw [div_lt_one (by positivity)]
    have := i.isLt
    exact_mod_cast (by omega : (i : ℕ) + 1 < n + 1)

/-- A graph with numbered legs, attached to the unit interval in the order of their numbers, is a
diagram based on the interval: no leg carries a label. -/
noncomputable def onInterval {n : ℕ} (Γ : Diagram V (Fin n)) :
    SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Y V (Fin n) where
  toDiagram := Γ
  place l := Sum.inl (point n l)
  isInteriorPoint_of_place l x h := by
    obtain rfl := Sum.inl_injective h
    exact isInteriorPoint_point n l
  eq_of_place l l' x h h' := (point_strictMono n).injective (Sum.inl_injective (h.trans h'.symm))

/-- A chord on the interval: the strut with its two ends attached at the points `1/3` and
`2/3`. -/
noncomputable def chord :
    SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty Empty (Fin 2) :=
  onInterval OpenDiagram.strut.toDiagram

/-- The two ends of the chord are attached at the points `1/3` and `2/3`. -/
theorem place_chord :
    chord.place 0 = Sum.inl ⟨1 / 3, by norm_num, by norm_num⟩ ∧
      chord.place 1 = Sum.inl ⟨2 / 3, by norm_num, by norm_num⟩ := by
  refine ⟨congrArg Sum.inl (Subtype.ext ?_), congrArg Sum.inl (Subtype.ext ?_)⟩ <;>
    simp [point] <;> norm_num

/-- The chord has degree one and the tripod on the interval has degree two. -/
theorem degree_chord_tripod :
    chord.degree = 1 ∧ (onInterval (Y := Empty) Diagram.tripod).degree = 2 := by
  simp [degree]

/-- The chord is boundary-connected, and a chord with a theta graph beside it is not: without labels
the condition is not empty. -/
theorem isBoundaryConnected_chord :
    chord.IsBoundaryConnected ∧
      ∃ D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty
          (Empty ⊕ Fin 2) (Fin 2 ⊕ Empty),
        D.toDiagram = chord.toDiagram.sum Diagram.theta ∧ ¬ D.IsBoundaryConnected := by
  refine ⟨?_, ⟨chord.toDiagram.sum Diagram.theta,
    fun l => Sum.inl (point 2 (l.elim id Empty.elim)), ?_, ?_⟩, rfl, fun h => ?_⟩
  · rintro (v | l)
    · exact v.elim
    · exact ⟨l, _, rfl, Diagram.Linked.refl _ _⟩
  · intro l x h
    obtain rfl := Sum.inl_injective h
    exact isInteriorPoint_point 2 _
  · rintro (l | l) (l' | l') x h h'
    · exact congrArg Sum.inl ((point_strictMono 2).injective (Sum.inl_injective (h.trans h'.symm)))
    · exact l'.elim
    · exact l.elim
    · exact l.elim
  · obtain ⟨l, -, -, hl⟩ := h (Sum.inl (Sum.inr 0))
    have h := OperationsSanity.linked_sum_isLeft _ _ hl
    rcases l with l | l
    · simp at h
    · exact l.elim

/-- A tripod with one leg attached to the middle of the interval and two legs carrying the same
label. -/
noncomputable def mixed :
    SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Unit (Fin 1) (Fin 3) where
  toDiagram := Diagram.tripod
  place l := if l = 0 then Sum.inl (point 1 0) else Sum.inr ()
  isInteriorPoint_of_place l x h := by
    split_ifs at h
    obtain rfl := Sum.inl_injective h
    exact isInteriorPoint_point 1 0
  eq_of_place l l' x h h' := by
    split_ifs at h h' with hl hl'
    rw [hl, hl']

/-- In this diagram the first leg is attached at the point `1/2`, and the other two legs carry
one and the same label. -/
theorem place_mixed :
    mixed.place 0 = Sum.inl ⟨1 / 2, by norm_num, by norm_num⟩ ∧
      mixed.place 1 = Sum.inr () ∧ mixed.place 2 = Sum.inr () := by
  refine ⟨congrArg Sum.inl (Subtype.ext ?_), rfl, rfl⟩
  simp [point]
  norm_num

/-- One label may be carried by several legs: there is a tripod all of whose legs carry the same
label. -/
theorem exists_place_eq_inr :
    ∃ D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Unit (Fin 1)
        (Fin 3),
      ∀ l, D.place l = Sum.inr () :=
  ⟨ofLabels Diagram.tripod fun _ => (), fun _ => rfl⟩

/-- A label need not be used: there is a tripod based on the interval and two labels on which
one of the labels does not occur. -/
theorem exists_place_ne_inr :
    ∃ D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Bool (Fin 1)
        (Fin 3),
      ∀ l, D.place l ≠ Sum.inr true :=
  ⟨ofLabels Diagram.tripod fun _ => false, fun _ h => by cases h⟩

/-- A component of the graph need not have a leg: a theta graph beside the interval is a
diagram. -/
theorem exists_toDiagram_eq_theta :
    ∃ D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Unit (Fin 2) Empty,
      D.toDiagram = Diagram.theta :=
  bijective_toDiagram.surjective Diagram.theta

/-- No leg of a diagram based on the interval is attached at an end point of the interval. -/
theorem place_ne_bot_top
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Y V L) (l : L) :
    D.place l ≠ Sum.inl ⊥ ∧ D.place l ≠ Sum.inl ⊤ :=
  ⟨fun h => notMem_boundary_of_place D h (by rw [boundary_Icc]; simp),
    fun h => notMem_boundary_of_place D h (by rw [boundary_Icc]; simp)⟩

/-- There is no tripod with a leg attached at the end point `0` of the interval. -/
theorem not_exists_place_eq_bot :
    ¬ ∃ (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Unit (Fin 1)
        (Fin 3)) (l : Fin 3),
      D.place l = Sum.inl ⊥ :=
  fun ⟨D, l, h⟩ => (place_ne_bot_top D l).1 h

/-- There is no tripod with two legs attached at one point of the interval. -/
theorem not_exists_place_eq_place :
    ¬ ∃ (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Unit (Fin 1)
        (Fin 3))
      (x : Set.Icc (0 : ℝ) 1), D.place 0 = Sum.inl x ∧ D.place 1 = Sum.inl x :=
  fun ⟨D, x, h0, h1⟩ => absurd (D.eq_of_place 0 1 x h0 h1) (by decide)

end Interval

section Position

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 1) X] [IsManifold (𝓡∂ 1) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 1) X} {V L : Type*}

/-- The point of the skeleton at which a leg of a diagram without labels is attached. -/
def position (D : SkeletonDiagram X o Empty V L) (l : L) : X :=
  (D.place l).elim id Empty.elim

theorem place_eq_inl_position (D : SkeletonDiagram X o Empty V L) (l : L) :
    D.place l = Sum.inl (D.position l) := by
  unfold position
  rcases D.place l with x | e
  · rfl
  · exact e.elim

theorem position_injective (D : SkeletonDiagram X o Empty V L) : Function.Injective D.position :=
  fun l l' h => D.eq_of_place l l' _ (D.place_eq_inl_position l)
    (h ▸ D.place_eq_inl_position l')

end Position

section Tangle

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- The legs of a diagram without labels on the interval, listed in the order of the points at
which they are attached. -/
noncomputable def sortedLegs
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty V L) : List L :=
  letI : LinearOrder L := LinearOrder.lift' D.position D.position_injective
  (Finset.univ : Finset L).sort

omit [Fintype V] [DecidableEq V] [DecidableEq L] in
theorem nodup_sortedLegs
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty V L) :
    D.sortedLegs.Nodup :=
  Finset.sort_nodup _ _

omit [Fintype V] [DecidableEq V] [DecidableEq L] in
theorem mem_sortedLegs
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty V L) (l : L) :
    l ∈ D.sortedLegs :=
  (Finset.mem_sort _).2 (Finset.mem_univ l)

omit [Fintype V] [DecidableEq V] [DecidableEq L] in
theorem pairwise_sortedLegs
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty V L) :
    D.sortedLegs.Pairwise fun l l' => D.position l ≤ D.position l' :=
  letI : LinearOrder L := LinearOrder.lift' D.position D.position_injective
  Finset.pairwise_sort (Finset.univ : Finset L) (· ≤ ·)

/-- A diagram without labels based on the interval gives a diagram on an interval in the sense of
`Jacobi.ListedDiagram`, of which the library's space of Jacobi diagrams based on a skeleton is
formed: the same graph, with its legs listed in their order along the interval. -/
noncomputable def toListedDiagram
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty V L) :
    ListedDiagram Unit :=
  ListedDiagram.mk V L D.toDiagram (fun _ => D.sortedLegs) (fun _ => D.nodup_sortedLegs)
    (fun s t h => absurd (Subsingleton.elim s t) h) fun l => ⟨(), D.mem_sortedLegs l⟩

/-- The legs are listed in the order of their points on the interval. -/
theorem pairwise_legs_toListedDiagram
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty V L) :
    (D.toListedDiagram.legs ()).Pairwise fun l l' => D.position l ≤ D.position l' :=
  D.pairwise_sortedLegs

/-- The two notions of degree agree. -/
theorem degree_toListedDiagram
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty V L) :
    D.toListedDiagram.degree = D.degree := by
  rw [degree, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rfl

/-- A diagram without labels based on the interval, each component of which has a leg, gives a
diagram on an interval in the sense of `Jacobi.TangleDiagram`: the same graph, with its legs listed
in their order along the interval. -/
noncomputable def toTangleDiagram
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty V L)
    (h : ∀ v, ∃ l, D.Linked (Sum.inl v) (Sum.inr l)) : TangleDiagram Unit :=
  OpenDiagram.toTangleDiagram ⟨D.toDiagram, h⟩ D.sortedLegs D.nodup_sortedLegs D.mem_sortedLegs

/-- The graph is not changed. -/
theorem graph_toTangleDiagram
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty V L)
    (h : ∀ v, ∃ l, D.Linked (Sum.inl v) (Sum.inr l)) :
    (D.toTangleDiagram h).graph = D.toDiagram :=
  rfl

/-- The two notions of degree agree. -/
theorem degree_toTangleDiagram
    (D : SkeletonDiagram (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) Empty V L)
    (h : ∀ v, ∃ l, D.Linked (Sum.inl v) (Sum.inr l)) :
    (D.toTangleDiagram h).degree = D.degree :=
  (OpenDiagram.degree_toTangleDiagram _ _ _ _).trans (OpenDiagram.degree_eq_natCard _)

omit [Fintype V] [DecidableEq V] in
/-- The legs of a diagram attached to the interval in the order of their numbers are listed in
that order. -/
theorem sortedLegs_onInterval {n : ℕ} (Γ : Diagram V (Fin n)) :
    (onInterval (Y := Empty) Γ).sortedLegs = List.finRange n := by
  refine List.Perm.eq_of_pairwise (le := fun l l' => l ≤ l') (fun a b _ _ => le_antisymm) ?_
    (List.pairwise_le_finRange n) ?_
  · exact (pairwise_sortedLegs (onInterval Γ)).imp fun {a b} hab =>
      (point_strictMono n).le_iff_le.1 hab
  · exact (List.perm_ext_iff_of_nodup (nodup_sortedLegs _) (List.nodup_finRange n)).2 fun l =>
      iff_of_true (mem_sortedLegs _ l) (List.mem_finRange l)

/-- The two ends of the chord are listed in the order of the points `1/3` and `2/3`. -/
theorem legs_toListedDiagram_chord : chord.toListedDiagram.legs () = [(0 : Fin 2), 1] :=
  sortedLegs_onInterval OpenDiagram.strut.toDiagram

end Tangle

end SkeletonDiagram

end Jacobi
