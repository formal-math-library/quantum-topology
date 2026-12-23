/-
Tests for connected plane diagrams and trivial knot diagrams.
-/
import Canon.Diagram.PlaneConnected
import Canon.Diagram.PlaneIsotopy
import Canon.Diagram.Presents
import Canon.Diagram.Projection
import Canon.Diagram.Witnesses.Standard
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsConnected
import Canon.Lemmas.Diagram.Reduced
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Knot.Curl
import Canon.Lemmas.Knot.Reparam

/-!
# Tests for `Diagram.PlaneDiagram.IsConnected` and `Diagram.PlaneDiagram.IsTrivial`

Connected diagrams.

* Examples: every knot diagram is connected, in particular the round circle and the figure eight;
  the two stacked circles form a connected diagram with two components.
* Non-examples: the empty diagram; `n` disjoint circles are connected only for `n = 1`.
* Characterization: a diagram is connected exactly when it has a component and any two components
  are joined by a chain of components each of which meets the next; for two components, exactly
  when the two curves meet.
* Properties: a connected diagram with at least two components has a crossing, so a connected
  diagram without crossings is a knot diagram; connectedness is kept by the mirror image, by
  relabelling and reversing components, and by isotopies of the plane.
* Codes: a plane diagram is connected exactly when the code read off it is connected in the sense
  of `Diagram.PD.IsConnected`.

Trivial diagrams.

* Example: the round circle, which is a diagram of the unknot.
* Non-example: the figure eight, although it is a diagram of the unknot as well.
* Characterizations: the number of crossings is zero; the curve is injective on the circle; no
  branch is an overcrossing.
* Properties: the writhe of a trivial diagram is zero; triviality is kept by the mirror image, by
  reversal, and by isotopies of the plane.
* Codes: a knot diagram is trivial exactly when the code read off it is the code
  `Diagram.Example.unknot` of the round circle, up to relabelling.
-/

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-! ### Connected diagrams -/

/-- The image of a component of a diagram is a closed subset of the plane. -/
theorem isClosed_range_component (D : PlaneDiagram n) (i : Fin n) : IsClosed (Set.range (D i)) := by
  rw [← (D.periodic i).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0]
  exact (isCompact_Icc.image (D.contDiff i).continuous).isClosed

/-- The image of a component of a diagram is connected. -/
theorem isConnected_range_component (D : PlaneDiagram n) (i : Fin n) :
    _root_.IsConnected (Set.range (D i)) :=
  isConnected_range (D.contDiff i).continuous

/-- The empty diagram is not connected. -/
theorem not_isConnected_of_isEmpty (D : PlaneDiagram 0) : ¬ D.IsConnected := by
  intro h
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
  exact i.elim0

/-- A connected diagram has at least one component. -/
theorem IsConnected.pos {D : PlaneDiagram n} (h : D.IsConnected) : 0 < n := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
  exact i.pos

/-- Every knot diagram is connected. -/
theorem isConnected_of_knot (D : PlaneDiagram 1) : D.IsConnected := by
  have h : (⋃ i, Set.range (D i)) = Set.range (D 0) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨t, by rw [Subsingleton.elim i 0]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩
  unfold IsConnected
  rw [h]
  exact D.isConnected_range_component 0

/-- A diagram is connected exactly when it has a component and any two components are joined by a
chain of components in which each meets the next. -/
theorem isConnected_iff (D : PlaneDiagram n) :
    D.IsConnected ↔ 0 < n ∧ ∀ i j, Relation.ReflTransGen
      (fun a b => (Set.range (D a) ∩ Set.range (D b)).Nonempty) i j := by
  constructor
  · intro h
    refine ⟨h.pos, fun i j => ?_⟩
    by_contra hij
    set S : Set (Fin n) := {a | Relation.ReflTransGen
      (fun a b => (Set.range (D a) ∩ Set.range (D b)).Nonempty) i a} with hS
    set A : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ a ∈ S, Set.range (D a) with hA
    set B : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ a ∈ Sᶜ, Set.range (D a) with hB
    have hAc : IsClosed A :=
      (Set.toFinite S).isClosed_biUnion fun a _ => D.isClosed_range_component a
    have hBc : IsClosed B :=
      (Set.toFinite Sᶜ).isClosed_biUnion fun a _ => D.isClosed_range_component a
    have hcover : (⋃ a, Set.range (D a)) ⊆ A ∪ B := by
      intro x hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
      by_cases haS : a ∈ S
      · exact Or.inl (Set.mem_biUnion haS ha)
      · exact Or.inr (Set.mem_biUnion haS ha)
    have hdisj : (⋃ a, Set.range (D a)) ∩ (A ∩ B) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hxA, hxB⟩
      obtain ⟨a, haS, hxa⟩ := Set.mem_iUnion₂.1 hxA
      obtain ⟨b, hbS, hxb⟩ := Set.mem_iUnion₂.1 hxB
      exact hbS (Relation.ReflTransGen.tail haS ⟨x, hxa, hxb⟩)
    have hi : D i 0 ∈ A := Set.mem_biUnion (Relation.ReflTransGen.refl : i ∈ S) ⟨0, rfl⟩
    have hj : D j 0 ∈ B := Set.mem_biUnion (show j ∈ Sᶜ from hij) ⟨0, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 h.isPreconnected A B hAc hBc hcover hdisj
      with h1 | h1
    · have hjA : D j 0 ∈ A := h1 (Set.mem_iUnion.2 ⟨j, 0, rfl⟩)
      have : D j 0 ∈ (⋃ a, Set.range (D a)) ∩ (A ∩ B) := ⟨Set.mem_iUnion.2 ⟨j, 0, rfl⟩, hjA, hj⟩
      rw [hdisj] at this
      exact this
    · have hiB : D i 0 ∈ B := h1 (Set.mem_iUnion.2 ⟨i, 0, rfl⟩)
      have : D i 0 ∈ (⋃ a, Set.range (D a)) ∩ (A ∩ B) := ⟨Set.mem_iUnion.2 ⟨i, 0, rfl⟩, hi, hiB⟩
      rw [hdisj] at this
      exact this
  · rintro ⟨hn, h⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact IsConnected.iUnion_of_reflTransGen (fun i => D.isConnected_range_component i) h

/-- In a connected diagram with at least two components every component meets another one. -/
theorem IsConnected.exists_meets {D : PlaneDiagram n} (h : D.IsConnected) (hn : 2 ≤ n)
    (i : Fin n) : ∃ j, j ≠ i ∧ (Set.range (D i) ∩ Set.range (D j)).Nonempty := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, j₀ ≠ i := by
    by_cases hi : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by simp [← h'] at hi⟩
    · exact ⟨⟨0, by omega⟩, fun h' => hi (by rw [← h'])⟩
  have key : ∀ b, Relation.ReflTransGen
      (fun a b => (Set.range (D a) ∩ Set.range (D b)).Nonempty) i b →
      b = i ∨ ∃ j, j ≠ i ∧ (Set.range (D i) ∩ Set.range (D j)).Nonempty := by
    intro b hb
    induction hb with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      rcases ih with rfl | ih
      · by_cases hba : b = a
        · exact Or.inl hba
        · exact Or.inr ⟨b, hba, hab⟩
      · exact Or.inr ih
  rcases key j₀ ((D.isConnected_iff.1 h).2 i j₀) with h1 | h1
  · exact absurd h1 hj₀
  · exact h1

/-- A connected diagram with at least two components has a crossing. -/
theorem IsConnected.crossingNumber_pos {D : PlaneDiagram n} (h : D.IsConnected) (hn : 2 ≤ n) :
    0 < D.crossingNumber := by
  obtain ⟨j, hj, x, ⟨s, hs⟩, ⟨t, ht⟩⟩ := h.exists_meets hn ⟨0, by omega⟩
  have hx : x ∈ D.crossings := ⟨_, j, s, t, hs, ht, fun h' => hj h'.1.symm⟩
  exact (Set.ncard_pos D.finite_crossings).2 ⟨x, hx⟩

/-- A connected diagram without crossings is a knot diagram. -/
theorem IsConnected.eq_one_of_crossingNumber_eq_zero {D : PlaneDiagram n} (h : D.IsConnected)
    (h0 : D.crossingNumber = 0) : n = 1 := by
  have h1 := h.pos
  by_contra hn
  have h2 := h.crossingNumber_pos (by omega)
  omega

/-- A diagram with two components is connected exactly when its two curves meet. -/
theorem isConnected_iff_of_two (D : PlaneDiagram 2) :
    D.IsConnected ↔ (Set.range (D 0) ∩ Set.range (D 1)).Nonempty := by
  constructor
  · intro h
    obtain ⟨j, hj, hx⟩ := h.exists_meets le_rfl 0
    have : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    rwa [this] at hx
  · intro h
    refine D.isConnected_iff.2 ⟨by norm_num, fun i j => ?_⟩
    have h' : (Set.range (D 1) ∩ Set.range (D 0)).Nonempty := by rwa [Set.inter_comm]
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h
    · exact Relation.ReflTransGen.single h'
    · exact Relation.ReflTransGen.refl

/-- The mirror image of a diagram is connected exactly when the diagram is. -/
theorem isConnected_mirror (D : PlaneDiagram n) : D.mirror.IsConnected ↔ D.IsConnected := Iff.rfl

/-- Relabelling the components does not change connectedness. -/
theorem isConnected_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).IsConnected ↔ D.IsConnected := by
  have h : (⋃ j, Set.range (D.reindex σ j)) = ⋃ i, Set.range (D i) :=
    σ.surjective.iUnion_comp fun i => Set.range (D i)
  unfold IsConnected
  rw [h]

/-- Reversing components does not change connectedness. -/
theorem isConnected_reorient (D : PlaneDiagram n) (ε : Fin n → Bool) :
    (D.reorient ε).IsConnected ↔ D.IsConnected := by
  have h : ∀ i, Set.range (D.reorient ε i) = Set.range (D i) := by
    intro i
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨flipParam (ε i) t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨flipParam (ε i) t, by rw [reorient_apply, flipParam_flipParam]⟩
  unfold IsConnected
  simp only [h]

/-- A plane isotopy between two diagrams is realized by a permutation of the components, a
homeomorphism of the plane and strictly increasing surjective changes of parameter. -/
theorem PlaneIsotopic.exists_homeomorph_comp {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    ∃ (σ : Equiv.Perm (Fin n)) (g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
      (φ : Fin n → ℝ → ℝ),
      (∀ i, StrictMono (φ i)) ∧ (∀ i, Function.Surjective (φ i)) ∧
      (∀ i t (k : ℤ), φ i (t + k * (2 * Real.pi)) = φ i t + k * (2 * Real.pi)) ∧
      ∀ i t, D' i t = g (D (σ i) (φ i t)) := by
  obtain ⟨σ, φ, hφ, ⟨-, -, ψ, -, -, hψ1⟩, -⟩ := h
  have hmono : ∀ i, StrictMono (φ i) := fun i => strictMono_of_deriv_pos (hφ i).2.2
  have hper : ∀ i t (k : ℤ), φ i (t + k * (2 * Real.pi)) = φ i t + k * (2 * Real.pi) :=
    fun i t k => Knot.Link.add_int_mul_two_pi_of_add_two_pi (hφ i).2.1 t k
  refine ⟨σ, (ψ 1).toHomeomorph, φ, hmono, fun i => ?_, hper,
    fun i t => (congrFun hψ1 (i, t)).symm⟩
  refine (hφ i).1.continuous.surjective ?_ ?_
  · refine Filter.tendsto_atTop_atTop.2 fun b => ?_
    obtain ⟨k, hk⟩ := exists_int_gt ((b - φ i 0) / (2 * Real.pi))
    refine ⟨0 + k * (2 * Real.pi), fun a ha => ?_⟩
    have h1 := hper i 0 k
    have h2 : b < φ i 0 + k * (2 * Real.pi) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hk
      linarith
    have h3 := (hmono i).monotone ha
    linarith
  · refine Filter.tendsto_atBot_atBot.2 fun b => ?_
    obtain ⟨k, hk⟩ := exists_int_lt ((b - φ i 0) / (2 * Real.pi))
    refine ⟨0 + k * (2 * Real.pi), fun a ha => ?_⟩
    have h1 := hper i 0 k
    have h2 : φ i 0 + k * (2 * Real.pi) < b := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hk
      linarith
    have h3 := (hmono i).monotone ha
    linarith

/-- Plane isotopic diagrams are both connected or both not connected. -/
theorem PlaneIsotopic.isConnected_iff {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    D.IsConnected ↔ D'.IsConnected := by
  obtain ⟨σ, g, φ, -, hsurj, -, hD'⟩ := h.exists_homeomorph_comp
  have hrange : (⋃ i, Set.range (D' i)) = g '' ⋃ i, Set.range (D i) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨D (σ i) (φ i t), ⟨σ i, φ i t, rfl⟩, (hD' i t).symm⟩
    · rintro ⟨y, ⟨i, s, rfl⟩, rfl⟩
      obtain ⟨t, rfl⟩ := hsurj (σ.symm i) s
      exact ⟨σ.symm i, t, by rw [hD', Equiv.apply_symm_apply]⟩
  unfold IsConnected
  rw [hrange, g.isConnected_image]

/-- The round circle is a connected diagram. -/
theorem isConnected_circle : PlaneExample.circle.IsConnected := isConnected_of_knot _

/-- The figure eight is a connected diagram. -/
theorem isConnected_curlDiagram : Knot.curlDiagram.IsConnected := isConnected_of_knot _

/-- The diagram of `n` disjoint circles is connected only if `n = 1`. -/
theorem isConnected_splitCircles_iff (n : ℕ) :
    (PlaneExample.splitCircles n).IsConnected ↔ n = 1 := by
  constructor
  · intro h
    refine h.eq_one_of_crossingNumber_eq_zero ?_
    rw [crossingNumber_eq_zero_iff]
    exact PlaneExample.crossings_splitCircles n
  · rintro rfl
    exact isConnected_of_knot _

/-- The diagram without components is not connected. -/
theorem not_isConnected_splitCircles_zero : ¬ (PlaneExample.splitCircles 0).IsConnected :=
  not_isConnected_of_isEmpty _

/-- Two disjoint circles do not form a connected diagram. -/
theorem not_isConnected_splitCircles_two : ¬ (PlaneExample.splitCircles 2).IsConnected := by
  rw [isConnected_splitCircles_iff]
  norm_num

/-- The two stacked circles form a connected diagram. -/
theorem isConnected_stackedCircles : PlaneExample.stackedCircles.IsConnected :=
  (isConnected_iff_of_two _).2
    ⟨_, ⟨Real.pi / 3, rfl⟩, ⟨Real.pi - Real.pi / 3, PlaneExample.stackedCircles_meet.symm⟩⟩

/-- A plane diagram is connected exactly when the code read off it is connected: for diagrams
given by curves in the plane and for diagrams given by codes, being in one piece means the same. -/
theorem isConnected_iff_of_presents {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
    (h : P.Presents o D) : D.IsConnected ↔ P.IsConnected :=
  h.numPieces_add_loops_eq_one_iff.symm.trans P.isConnected_iff_numPieces_add_loops.symm

/-! ### Trivial diagrams -/

/-- A knot diagram is trivial exactly when its number of crossings is zero. -/
theorem isTrivial_iff_crossingNumber_eq_zero (D : PlaneDiagram 1) :
    D.IsTrivial ↔ D.crossingNumber = 0 :=
  D.crossingNumber_eq_zero_iff.symm

/-- A knot diagram is trivial exactly when its curve is a simple closed curve: two parameters with
the same image differ by a multiple of `2π`. -/
theorem isTrivial_iff_injective (D : PlaneDiagram 1) :
    D.IsTrivial ↔ ∀ s t, D 0 s = D 0 t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  unfold IsTrivial
  rw [crossings_eq_empty_iff]
  constructor
  · intro h s t hst
    exact (h 0 0 s t hst).2
  · intro h i j s t hst
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    exact ⟨rfl, h s t hst⟩

/-- A knot diagram is trivial exactly when no branch of it is an overcrossing. -/
theorem isTrivial_iff_not_isOver (D : PlaneDiagram 1) : D.IsTrivial ↔ ∀ t, ¬ D.IsOver 0 t := by
  constructor
  · intro h t
    exact D.not_over_of_crossings_eq_empty h 0 t
  · intro h
    unfold IsTrivial
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨i, j, s, t, -, -, -, ho, -⟩ := D.exists_over_of_mem_crossings hp
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact h s ho

/-- The writhe of a trivial diagram is zero. -/
theorem IsTrivial.writhe_eq_zero {D : PlaneDiagram 1} (h : D.IsTrivial) : D.writhe = 0 :=
  D.writhe_eq_zero_of_crossings_eq_empty h

/-- The mirror image of a diagram is trivial exactly when the diagram is. -/
theorem isTrivial_mirror (D : PlaneDiagram 1) : D.mirror.IsTrivial ↔ D.IsTrivial := Iff.rfl

/-- Reversing the direction of a knot diagram does not change triviality. -/
theorem isTrivial_reorient (D : PlaneDiagram 1) (ε : Fin 1 → Bool) :
    (D.reorient ε).IsTrivial ↔ D.IsTrivial := by
  unfold IsTrivial
  rw [crossings_reorient]

/-- Plane isotopic knot diagrams are both trivial or both not trivial. -/
theorem PlaneIsotopic.isTrivial_iff {D D' : PlaneDiagram 1} (h : D.PlaneIsotopic D') :
    D.IsTrivial ↔ D'.IsTrivial := by
  obtain ⟨σ, g, φ, hmono, hsurj, hper, hD'⟩ := h.exists_homeomorph_comp
  have hσ : ∀ i, σ i = i := fun i => Subsingleton.elim _ _
  simp only [hσ] at hD'
  rw [isTrivial_iff_injective, isTrivial_iff_injective]
  constructor
  · intro hD s t hst
    rw [hD', hD'] at hst
    obtain ⟨k, hk⟩ := hD _ _ (g.injective hst)
    refine ⟨k, ?_⟩
    have h1 : φ 0 s = φ 0 (t + k * (2 * Real.pi)) := by
      rw [hper]
      linarith
    have := (hmono 0).injective h1
    linarith
  · intro hD a b hab
    obtain ⟨s, rfl⟩ := hsurj 0 a
    obtain ⟨t, rfl⟩ := hsurj 0 b
    obtain ⟨k, hk⟩ := hD s t (by rw [hD', hD', hab])
    refine ⟨k, ?_⟩
    have h1 : s = t + k * (2 * Real.pi) := by linarith
    rw [h1, hper]
    ring

/-- The round circle is a trivial diagram. -/
theorem isTrivial_circle : PlaneExample.circle.IsTrivial := PlaneExample.crossings_circle

/-- The unknot has a trivial diagram. -/
theorem exists_isDiagramOf_unknot_isTrivial :
    ∃ D : PlaneDiagram 1, D.IsDiagramOf Knot.unknot ∧ D.IsTrivial :=
  ⟨PlaneExample.circle, PlaneExample.circle_isDiagramOf_unknot, isTrivial_circle⟩

/-- The figure eight is not a trivial diagram, although it is a diagram of the unknot. -/
theorem not_isTrivial_curlDiagram : ¬ Knot.curlDiagram.IsTrivial := by
  rw [isTrivial_iff_crossingNumber_eq_zero, Knot.crossingNumber_curlDiagram]
  norm_num

/-- A diagram of the unknot need not be trivial. -/
theorem exists_isDiagramOf_unknot_not_isTrivial :
    ∃ D : PlaneDiagram 1, D.IsDiagramOf Knot.unknot ∧ ¬ D.IsTrivial :=
  ⟨Knot.curlDiagram, Knot.curlDiagram_isDiagramOf_unknot, not_isTrivial_curlDiagram⟩

/-- A knot diagram is trivial exactly when the code read off it has no crossing. -/
theorem isTrivial_iff_numCrossings_eq_zero {P : PD} {o : P.Orientation} {D : PlaneDiagram 1}
    (h : P.Presents o D) : D.IsTrivial ↔ P.numCrossings = 0 := by
  rw [D.isTrivial_iff_crossingNumber_eq_zero, h.numCrossings_eq]

/-- A knot diagram is trivial exactly when the code read off it is, up to relabelling, the code of
the round circle: no crossing and one closed curve. -/
theorem isTrivial_iff_iso_unknot {P : PD} {o : P.Orientation} {D : PlaneDiagram 1}
    (h : P.Presents o D) : D.IsTrivial ↔ P.Iso Example.unknot := by
  constructor
  · intro hD
    have h0 : P.numCrossings = 0 := (isTrivial_iff_numCrossings_eq_zero h).1 hD
    have hl : P.loops = 1 := by
      rw [h.loops_eq, show D.crossings = ∅ from hD]
      simp
    have hE : IsEmpty P.Crossing := ⟨fun c => absurd c.isLt (by omega)⟩
    have hE' : IsEmpty Example.unknot.Crossing := ⟨fun c => c.elim0⟩
    exact ⟨hl, Equiv.equivOfIsEmpty _ _, fun _ => 0, fun c => hE.elim c, fun c => hE.elim c⟩
  · rintro ⟨-, e, -⟩
    refine (isTrivial_iff_numCrossings_eq_zero h).2 ?_
    have hcard := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard

end PlaneDiagram

end Diagram
