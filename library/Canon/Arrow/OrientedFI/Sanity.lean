import Canon.Arrow.OrientedFI
import Canon.Arrow.DiagramModule
import Canon.Lemmas.Arrow.OrientedFI
import Canon.Lemmas.Arrow.DiagramModule
import Canon.Lemmas.Arrow.Listed

/-!
# Tests for the oriented FI relation

Isolated arrows are found in diagrams on the long line, on two strands and on the circle: the
arrow may point forward or backward, an end of another arrow between its ends or ends on two
different strands prevent it, and on the circle the first and the last letter of a word are
next to each other. The relation consists of the combinations of diagrams with an isolated
arrow. In the module of arrow diagrams modulo the 6T relation it kills every diagram with one
or two arrows on the circle, and neither the empty diagram nor an arrow between two strands.
-/

namespace Arrow.OrientedFI.Sanity

open Arrow Arrow.Listed

universe u v w

variable {R : Type*} [CommRing R] {V : Type u} [Quiver.{v} V] {C : Type w}

/-! ### Isolated arrows -/

/-- On the long line the arrow that points forward is isolated. -/
theorem line_forward :
    (diagram [(0, 1)] 0 1 [[Sum.inl 0, Sum.inr 0]] []).HasIsolatedArrow := by
  decide

/-- On the long line the arrow that points backward is isolated as well: the head may come
first. -/
theorem line_backward :
    (diagram [(0, 1)] 0 1 [[Sum.inr 0, Sum.inl 0]] []).HasIsolatedArrow := by
  decide

/-- Two arrows on the long line each of which has an end of the other between its ends: no
arrow is isolated. -/
theorem line_crossed :
    ¬ (diagram [(0, 1)] 0 2 [[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]] []).HasIsolatedArrow := by
  decide

/-- One isolated arrow is enough: of two nested arrows on the long line the inner one is
isolated, the outer one is not. -/
theorem line_nested :
    (diagram [(0, 1)] 0 2 [[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]] []).HasIsolatedArrow := by
  decide

/-- An arrow from one strand to another is not isolated: its ends are not on one edge. -/
theorem strands_arrow :
    ¬ (diagram [(0, 1), (2, 3)] 0 1 [[Sum.inl 0], [Sum.inr 0]] []).HasIsolatedArrow := by
  decide

/-- On the circle there is no first and no last point: the arrow whose tail is the first and
whose head is the last letter of the word is isolated. With the same word on the long line no
arrow is isolated. -/
theorem circle_wrap :
    (diagram [] 1 3 []
        [[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2, Sum.inr 0]]).HasIsolatedArrow ∧
      ¬ (diagram [(0, 1)] 0 3
        [[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2, Sum.inr 0]] []).HasIsolatedArrow := by
  decide

/-- A diagram without arrows has no isolated arrow. -/
theorem not_hasIsolatedArrow_of_degree_eq_zero (D : DiagramOn V C) (h : D.degree = 0) :
    ¬ D.HasIsolatedArrow := by
  rintro ⟨n, N, a, e, rfl, -⟩
  obtain rfl : n = 0 := h
  exact a.elim0

/-- Two arrows on the circle that cross: their ends alternate. -/
abbrev crossing : DiagramOn (Graph []) (Fin 1) :=
  diagram [] 1 2 [] [[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]]

/-- Two arrows on the circle that do not cross, one along the circle and one against it. -/
abbrev opposite : DiagramOn (Graph []) (Fin 1) :=
  diagram [] 1 2 [] [[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]]

/-- Two arrows on the circle that do not cross, both along the circle. -/
abbrev along : DiagramOn (Graph []) (Fin 1) :=
  diagram [] 1 2 [] [[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]]

/-- Two arrows on the circle that do not cross, both against the circle. -/
abbrev against : DiagramOn (Graph []) (Fin 1) :=
  diagram [] 1 2 [] [[Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1]]

/-- Of the four diagrams with two arrows on the circle, the crossing arrows are the only one
without an isolated arrow. -/
theorem circle_two :
    ¬ crossing.HasIsolatedArrow ∧ opposite.HasIsolatedArrow ∧ along.HasIsolatedArrow ∧
      against.HasIsolatedArrow := by
  decide

/-! ### The relation -/

/-- The relation consists of the formal combinations of diagrams with an isolated arrow. -/
theorem mem_iff (x : DiagramOn V C →₀ R) :
    x ∈ orientedFI R V C ↔ ∀ D ∈ x.support, D.HasIsolatedArrow :=
  mem_orientedFI_iff

/-- A diagram is declared to be zero exactly when it has an isolated arrow. -/
theorem single_mem_iff [Nontrivial R] (D : DiagramOn V C) :
    Finsupp.single D (1 : R) ∈ orientedFI R V C ↔ D.HasIsolatedArrow := by
  rw [mem_orientedFI_iff, Finsupp.support_single _ one_ne_zero]
  simp

/-- The arrow that points forward on the long line is declared to be zero. -/
theorem line_forward_mem :
    Finsupp.single (diagram [(0, 1)] 0 1 [[Sum.inl 0, Sum.inr 0]] []) (1 : ℤ) ∈
      orientedFI ℤ (Graph [(0, 1)]) (Fin 0) :=
  (single_mem_iff _).2 line_forward

/-- The arrow that points backward on the long line is declared to be zero: both arrows
vanish, they are not merely set equal. -/
theorem line_backward_mem :
    Finsupp.single (diagram [(0, 1)] 0 1 [[Sum.inr 0, Sum.inl 0]] []) (1 : ℤ) ∈
      orientedFI ℤ (Graph [(0, 1)]) (Fin 0) :=
  (single_mem_iff _).2 line_backward

/-- The two crossed arrows on the long line are not declared to be zero. -/
theorem line_crossed_not_mem :
    Finsupp.single (diagram [(0, 1)] 0 2 [[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]] [])
      (1 : ℤ) ∉ orientedFI ℤ (Graph [(0, 1)]) (Fin 0) :=
  fun h => line_crossed ((single_mem_iff _).1 h)

/-- One isolated arrow is enough: the two nested arrows on the long line, of which only the
inner one is isolated, are declared to be zero. -/
theorem line_nested_mem :
    Finsupp.single (diagram [(0, 1)] 0 2 [[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]] [])
      (1 : ℤ) ∈ orientedFI ℤ (Graph [(0, 1)]) (Fin 0) :=
  (single_mem_iff _).2 line_nested

/-- The arrow from one strand to another is not declared to be zero. -/
theorem strands_arrow_not_mem :
    Finsupp.single (diagram [(0, 1), (2, 3)] 0 1 [[Sum.inl 0], [Sum.inr 0]] []) (1 : ℤ) ∉
      orientedFI ℤ (Graph [(0, 1), (2, 3)]) (Fin 0) :=
  fun h => strands_arrow ((single_mem_iff _).1 h)

/-- On the circle the first and the last letter of a word are next to each other: the diagram
whose arrow `0` has its tail at the beginning and its head at the end of the word, with the
ends of two crossed arrows in between, is declared to be zero on the circle, and the diagram
with the same word on the long line is not. -/
theorem circle_wrap_mem :
    Finsupp.single (diagram [] 1 3 []
        [[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2, Sum.inr 0]]) (1 : ℤ) ∈
        orientedFI ℤ (Graph []) (Fin 1) ∧
      Finsupp.single (diagram [(0, 1)] 0 3
        [[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2, Sum.inr 0]] []) (1 : ℤ) ∉
        orientedFI ℤ (Graph [(0, 1)]) (Fin 0) :=
  ⟨(single_mem_iff _).2 circle_wrap.1, fun h => circle_wrap.2 ((single_mem_iff _).1 h)⟩

/-- Of the four diagrams with two arrows on the circle, the crossing arrows are the only one
that is not declared to be zero. -/
theorem circle_two_mem :
    Finsupp.single crossing (1 : ℤ) ∉ orientedFI ℤ (Graph []) (Fin 1) ∧
      Finsupp.single opposite (1 : ℤ) ∈ orientedFI ℤ (Graph []) (Fin 1) ∧
      Finsupp.single along (1 : ℤ) ∈ orientedFI ℤ (Graph []) (Fin 1) ∧
      Finsupp.single against (1 : ℤ) ∈ orientedFI ℤ (Graph []) (Fin 1) :=
  ⟨fun h => circle_two.1 ((single_mem_iff _).1 h), (single_mem_iff _).2 circle_two.2.1,
    (single_mem_iff _).2 circle_two.2.2.1, (single_mem_iff _).2 circle_two.2.2.2⟩

/-- A combination of diagrams is in the relation only if each of its diagrams has an isolated
arrow: the difference of the arrow pointing forward and the two crossed arrows is not. -/
theorem line_forward_sub_crossed_not_mem :
    Finsupp.single (diagram [(0, 1)] 0 1 [[Sum.inl 0, Sum.inr 0]] []) (1 : ℤ) -
        Finsupp.single (diagram [(0, 1)] 0 2 [[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]] [])
          (1 : ℤ) ∉ orientedFI ℤ (Graph [(0, 1)]) (Fin 0) :=
  fun h => line_crossed_not_mem (by
    have h' := Submodule.sub_mem _ line_forward_mem h
    rwa [sub_sub_cancel] at h')

/-- The empty diagram is not declared to be zero, on any skeleton. -/
theorem single_not_mem_of_degree_eq_zero [Nontrivial R] (D : DiagramOn V C) (h : D.degree = 0) :
    Finsupp.single D (1 : R) ∉ orientedFI R V C :=
  fun hD => not_hasIsolatedArrow_of_degree_eq_zero D h ((single_mem_iff D).1 hD)

/-! ### The module of arrow diagrams modulo the oriented FI relation -/

/-- The marked diagram with `n` numbered arrows on the skeleton with the edges `es` and `c`
circles that has the words `ws` along the edges and the words `cs` along the circles. -/
def marked (es : List (ℕ × ℕ)) (c n : ℕ) (ws cs : List (List ((Fin n ⊕ Fin n) ⊕ Fin 3)))
    (h : IsWording (wordsOf ws cs es.length c) := by decide) : Marked (Graph es) (Fin c) n :=
  ⟨fun x => wordsOf ws cs es.length c (place es c x), h.comp_equiv (place es c)⟩

/-- Modulo the 6T relation and the oriented FI relation every diagram with two arrows on the
circle is zero: three of the four have an isolated arrow, and by a 6T relation the crossing
arrows are twice the opposite arrows minus the arrows along the circle. -/
theorem circle_crossing_mem_map :
    DiagramModule.of ℤ crossing ∈
      (orientedFI ℤ (Graph []) (Fin 1)).map DiagramModule.proj := by
  have h := DiagramModule.sixT ℤ (marked [] 1 0 [] [[Sum.inr 0, Sum.inr 1, Sum.inr 2]])
  have e1 : DiagramOn.mk ((marked [] 1 0 [] [[Sum.inr 0, Sum.inr 1, Sum.inr 2]]).insert
      0 1 0 2) = crossing := by decide
  have e2 : DiagramOn.mk ((marked [] 1 0 [] [[Sum.inr 0, Sum.inr 1, Sum.inr 2]]).insert
      0 1 1 2) = along := by decide
  have e3 : DiagramOn.mk ((marked [] 1 0 [] [[Sum.inr 0, Sum.inr 1, Sum.inr 2]]).insert
      0 2 1 2) = crossing := by decide
  have e4 : DiagramOn.mk ((marked [] 1 0 [] [[Sum.inr 0, Sum.inr 1, Sum.inr 2]]).insert
      0 2 0 1) = opposite := by decide
  have e5 : DiagramOn.mk ((marked [] 1 0 [] [[Sum.inr 0, Sum.inr 1, Sum.inr 2]]).insert
      1 2 0 1) = crossing := by decide
  have e6 : DiagramOn.mk ((marked [] 1 0 [] [[Sum.inr 0, Sum.inr 1, Sum.inr 2]]).insert
      1 2 0 2) = opposite := by decide
  rw [e1, e2, e3, e4, e5, e6] at h
  have hx : DiagramModule.of ℤ crossing =
      DiagramModule.proj
        (Finsupp.single opposite (1 : ℤ) + Finsupp.single opposite 1 - Finsupp.single along 1) := by
    rw [map_sub, map_add, DiagramModule.proj_single_one, DiagramModule.proj_single_one,
      eq_sub_iff_add_eq]
    have h' : DiagramModule.of ℤ crossing + DiagramModule.of ℤ along + DiagramModule.of ℤ crossing =
        DiagramModule.of ℤ opposite + DiagramModule.of ℤ opposite + DiagramModule.of ℤ crossing := by
      rw [h, add_right_comm]
    exact add_right_cancel h'
  rw [hx]
  refine Submodule.mem_map_of_mem (Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
  · exact (single_mem_iff _).2 circle_two.2.1
  · exact (single_mem_iff _).2 circle_two.2.1
  · exact (single_mem_iff _).2 circle_two.2.2.1

/-- A diagram with at most one arrow and without an isolated arrow survives: there is a linear
map on the module of arrow diagrams that is `1` on it and vanishes on the oriented FI
relation. -/
theorem exists_dual_of_degree_le_one (R : Type*) [CommRing R] (D₀ : DiagramOn V C)
    (h₀ : D₀.degree ≤ 1) (hi : ¬ D₀.HasIsolatedArrow) :
    ∃ f : DiagramModule R V C →ₗ[R] R, f (DiagramModule.of R D₀) = 1 ∧
      ∀ x ∈ (orientedFI R V C).map DiagramModule.proj, f x = 0 := by
  classical
  have hne : ∀ {n : ℕ} (W : Marked V C n) (i j k l : Fin 3),
      DiagramOn.mk (W.insert i j k l) ≠ D₀ := by
    intro n W i j k l e
    have hd : n + 2 = D₀.degree := congrArg DiagramOn.degree e
    omega
  refine ⟨DiagramModule.lift (fun D => if D = D₀ then 1 else 0) fun n W => ?_, ?_, ?_⟩
  · simp only [if_neg (hne W _ _ _ _)]
  · rw [DiagramModule.lift_of, if_pos rfl]
  · rintro _ ⟨y, hy, rfl⟩
    refine Submodule.span_induction (p := fun y _ => DiagramModule.lift _ _
      (DiagramModule.proj y) = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨D, hD, rfl⟩
      rw [DiagramModule.proj_single_one, DiagramModule.lift_of, if_neg]
      rintro rfl
      exact hi hD
    · rw [map_zero, map_zero]
    · intro a b _ _ ha hb
      rw [map_add, map_add, ha, hb, add_zero]
    · intro r a _ ha
      rw [map_smul, map_smul, ha, smul_zero]

/-- The diagrams without arrows are not zero in the module of arrow diagrams modulo the
oriented FI relation. -/
theorem of_not_mem_map_of_degree_eq_zero [Nontrivial R] (D : DiagramOn V C) (h : D.degree = 0) :
    DiagramModule.of R D ∉ (orientedFI R V C).map DiagramModule.proj := by
  obtain ⟨f, h1, h0⟩ := exists_dual_of_degree_le_one R D (by omega)
    (not_hasIsolatedArrow_of_degree_eq_zero D h)
  intro hD
  rw [h0 _ hD] at h1
  exact zero_ne_one h1

/-- The oriented FI relation does not kill the arrow from one strand to another: its class is
not zero in the module of arrow diagrams modulo the oriented FI relation. -/
theorem strands_arrow_not_mem_map :
    DiagramModule.of ℤ (diagram [(0, 1), (2, 3)] 0 1 [[Sum.inl 0], [Sum.inr 0]] []) ∉
      (orientedFI ℤ (Graph [(0, 1), (2, 3)]) (Fin 0)).map DiagramModule.proj := by
  obtain ⟨f, h1, h0⟩ := exists_dual_of_degree_le_one ℤ
    (diagram [(0, 1), (2, 3)] 0 1 [[Sum.inl 0], [Sum.inr 0]] []) (Nat.le_refl 1) strands_arrow
  intro hD
  rw [h0 _ hD] at h1
  exact zero_ne_one h1

/-- The arrow on the circle is zero modulo the oriented FI relation, and so is the arrow that
points forward on the long line. -/
theorem arrow_mem_map :
    DiagramModule.of ℤ (diagram [] 1 1 [] [[Sum.inl 0, Sum.inr 0]]) ∈
        (orientedFI ℤ (Graph []) (Fin 1)).map DiagramModule.proj ∧
      DiagramModule.of ℤ (diagram [(0, 1)] 0 1 [[Sum.inl 0, Sum.inr 0]] []) ∈
        (orientedFI ℤ (Graph [(0, 1)]) (Fin 0)).map DiagramModule.proj :=
  ⟨Submodule.mem_map_of_mem ((single_mem_iff _).2 (by decide)),
    Submodule.mem_map_of_mem line_forward_mem⟩

end Arrow.OrientedFI.Sanity
