/-
Tests for the completed spaces of chord diagrams.
-/
import Canon.ChordDiagram.CompletedSpace
import Canon.ChordDiagram.Algebra
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.ChordDiagram.Space.Sanity
import Canon.Lemmas.ChordDiagram.OrderCount
import Canon.Lemmas.ChordDiagram.Deframe

/-!
# Tests for the completed spaces of chord diagrams

* A series is exactly a sequence of homogeneous elements, one in each degree, and the module
  operations are taken term by term.
* The term of degree zero can be the diagram without chords, but that diagram is not the term
  of degree one of any series.
* Series with infinitely many non-zero terms: the diagrams with `d` chords joining two circles
  (unframed), and the diagrams with `d` pairwise crossing chords on one circle (framed).
* The unframed series are the term-by-term images of the framed ones.
* For one circle the series are the elements of the graded completion of the algebra of chord
  diagrams, with the same terms.
* The one-term relations are in force in the unframed series and absent from the framed ones: on
  one circle an unframed series has no term of degree one, and its terms of degrees two and three
  range over spaces of dimension one, while those of a framed series range over spaces of
  dimensions one, two and three (CDM p.106); the diagrams of `d` chords side by side form the
  unit series among the unframed series and a series without vanishing term among the framed
  ones.
* Explicit series on one circle: the unframed series whose only term is the diagram of two
  crossing chords, which is not zero; the exponential series `exp (α Θ) = Σ αⁿ Θⁿ / n!` of the
  diagram `Θ` with one chord among the framed series, where `Θⁿ` is the diagram of `n` chords
  side by side.
-/

namespace ChordDiagram

namespace CompletedSpaceSanity

variable {k : ℕ} {R : Type*} [CommRing R]

/-! ### The terms of a series -/

/-- The term of degree `d` of a series of unframed diagrams is homogeneous of degree `d`. -/
theorem term_mem_degree (x : Completed R k) (d : ℕ) :
    Completed.term x d ∈ ReducedSpace.degree R k d :=
  (x d).2

/-- The term of degree `d` of a series of framed diagrams is homogeneous of degree `d`. -/
theorem space_term_mem_degree (x : Space.Completed R k) (d : ℕ) :
    Space.Completed.term x d ∈ Space.degree R k d :=
  (x d).2

/-- Every sequence of homogeneous elements, the `d`-th of degree `d`, is the sequence of terms of
exactly one series of unframed diagrams: nothing is asked about how many terms vanish. -/
theorem existsUnique_terms (y : ℕ → ReducedSpace R k)
    (hy : ∀ d, y d ∈ ReducedSpace.degree R k d) :
    ∃! x : Completed R k, ∀ d, Completed.term x d = y d := by
  refine ⟨fun d => ⟨y d, hy d⟩, fun d => rfl, fun x hx => ?_⟩
  funext d
  exact Subtype.ext (hx d)

/-- Every sequence of homogeneous elements, the `d`-th of degree `d`, is the sequence of terms of
exactly one series of framed diagrams. -/
theorem space_existsUnique_terms (y : ℕ → Space R k) (hy : ∀ d, y d ∈ Space.degree R k d) :
    ∃! x : Space.Completed R k, ∀ d, Space.Completed.term x d = y d := by
  refine ⟨fun d => ⟨y d, hy d⟩, fun d => rfl, fun x hx => ?_⟩
  funext d
  exact Subtype.ext (hx d)

/-- Sums and multiples of series are taken term by term. -/
theorem add_smul_apply (r : R) (x y : Completed R k) (d : ℕ) :
    Completed.term (x + r • y) d = Completed.term x d + r • Completed.term y d :=
  rfl

/-- Sums and multiples of series of framed diagrams are taken term by term. -/
theorem space_add_smul_apply (r : R) (x y : Space.Completed R k) (d : ℕ) :
    Space.Completed.term (x + r • y) d
      = Space.Completed.term x d + r • Space.Completed.term y d :=
  rfl

/-! ### The diagram without chords -/

/-- The series of framed diagrams whose only term is the diagram without chords, in degree
zero. -/
theorem space_exists_unit_series :
    ∃ x : Space.Completed R k,
      Space.Completed.term x 0 = Space.of R (OnCircles.mk (fun _ => []) isCode_empty) ∧
        ∀ d, 0 < d → Space.Completed.term x d = 0 := by
  have h0 : Space.of R (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_empty)
      ∈ Space.degree R k 0 := by
    have h := Space.of_mem_degree R (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_empty)
    rwa [OnCircles.order_mk, Finset.sum_eq_zero fun c _ => List.length_nil] at h
  refine ⟨fun d => ⟨if d = 0 then Space.of R (OnCircles.mk (fun _ => []) isCode_empty) else 0,
    ?_⟩, ?_, fun d hd => ?_⟩
  · split_ifs with h
    · rw [h]
      exact h0
    · exact Submodule.zero_mem _
  · exact if_pos (c := (0 : ℕ) = 0) (t := Space.of R (OnCircles.mk (fun _ => []) isCode_empty))
      (e := (0 : Space R k)) rfl
  · exact if_neg (c := d = 0) (t := Space.of R (OnCircles.mk (fun _ => []) isCode_empty))
      (e := (0 : Space R k)) hd.ne'

/-- The series of unframed diagrams whose only term is the diagram without chords, in degree
zero. -/
theorem exists_unit_series :
    ∃ x : Completed R k,
      Completed.term x 0 = ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty) ∧
        ∀ d, 0 < d → Completed.term x d = 0 := by
  have h0 : ReducedSpace.of R (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_empty)
      ∈ ReducedSpace.degree R k 0 := by
    have h := ReducedSpace.of_mem_degree R
      (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_empty)
    rwa [OnCircles.order_mk, Finset.sum_eq_zero fun c _ => List.length_nil] at h
  refine ⟨fun d => ⟨if d = 0 then ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty)
    else 0, ?_⟩, ?_, fun d hd => ?_⟩
  · split_ifs with h
    · rw [h]
      exact h0
    · exact Submodule.zero_mem _
  · exact if_pos (c := (0 : ℕ) = 0)
      (t := ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty))
      (e := (0 : ReducedSpace R k)) rfl
  · exact if_neg (c := d = 0) (t := ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty))
      (e := (0 : ReducedSpace R k)) hd.ne'

/-- A linear functional on the space of unframed diagrams that is one at the diagram without
chords and vanishes on every homogeneous element of positive degree. -/
theorem exists_linearMap_empty (k : ℕ) (R : Type*) [CommRing R] :
    ∃ ε : ReducedSpace R k →ₗ[R] R,
      ε (ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty)) = 1 ∧
        ∀ d, 0 < d → ∀ y ∈ ReducedSpace.degree R k d, ε y = 0 := by
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_of_feet R (k := k)
    fun p => if ∀ c, p c = 0 then (1 : R) else 0
  refine ⟨ε, ?_, fun d hd => ?_⟩
  · rw [hε, if_pos fun c => List.nodup_nil, if_pos fun c => List.length_nil]
  · have hle : ReducedSpace.degree R k d ≤ LinearMap.ker ε := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨D, hD, rfl⟩
      obtain ⟨w, hw, rfl⟩ := D.exists_mk
      have hD' : (OnCircles.mk w hw).order = d := hD
      rw [OnCircles.order_mk] at hD'
      rw [SetLike.mem_coe, LinearMap.mem_ker, hε]
      split_ifs with h1 h2
      · rw [Finset.sum_eq_zero fun c _ => h2 c] at hD'
        omega
      · rfl
      · rfl
    exact fun y hy => LinearMap.mem_ker.mp (hle hy)

/-- The diagram without chords is not the term of degree one of a series of unframed diagrams:
the terms are homogeneous, and degrees are counted from zero. -/
theorem empty_ne_term_one [Nontrivial R] (x : Completed R k) :
    Completed.term x 1 ≠ ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty) := by
  obtain ⟨ε, h1, h2⟩ := exists_linearMap_empty k R
  intro h
  have h3 := h2 1 Nat.one_pos (Completed.term x 1) (x 1).2
  rw [h, h1] at h3
  exact one_ne_zero h3

/-- The homogeneous parts of the space of unframed diagrams are the images of those of the space
of framed diagrams. -/
theorem degree_eq_map (k d : ℕ) (R : Type*) [CommRing R] :
    ReducedSpace.degree R k d = (Space.degree R k d).map (Space.toReduced R k) := by
  unfold ReducedSpace.degree Space.degree
  rw [Submodule.map_span, Set.image_image]
  rfl

/-- The diagram without chords is not the term of degree one of a series of framed diagrams. -/
theorem space_empty_ne_term_one [Nontrivial R] (x : Space.Completed R k) :
    Space.Completed.term x 1 ≠ Space.of R (OnCircles.mk (fun _ => []) isCode_empty) := by
  obtain ⟨ε, h1, h2⟩ := exists_linearMap_empty k R
  intro h
  have hx : Space.toReduced R k (Space.Completed.term x 1) ∈ ReducedSpace.degree R k 1 := by
    rw [degree_eq_map]
    exact Submodule.mem_map_of_mem (x 1).2
  have h3 := h2 1 Nat.one_pos _ hx
  rw [h, Space.toReduced_of, h1] at h3
  exact one_ne_zero h3

/-! ### Series with infinitely many terms -/

/-- The word `0 1 … d-1` on each of two circles is a Gauss code: `d` chords joining the two
circles. -/
theorem isCode_range_two (d : ℕ) : IsCode (fun _ : Fin 2 => List.range d) := by
  intro c a ha
  rw [Fin.sum_univ_two, List.count_eq_one_of_mem List.nodup_range ha]

/-- A series of unframed diagrams on two circles none of whose terms vanishes: its term of
degree `d` is the diagram of `d` chords joining the two circles. -/
theorem exists_series_ne_zero [Nontrivial R] :
    ∃ x : Completed R 2, ∀ d,
      Completed.term x d
          = ReducedSpace.of R (OnCircles.mk (fun _ => List.range d) (isCode_range_two d)) ∧
        Completed.term x d ≠ 0 := by
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_of_feet R (k := 2) fun _ => (1 : R)
  have hne : ∀ d, ReducedSpace.of R (OnCircles.mk (fun _ : Fin 2 => List.range d)
      (isCode_range_two d)) ≠ 0 := by
    intro d h
    have h1 := hε (fun _ => List.range d) (isCode_range_two d)
    rw [if_pos fun c => List.nodup_range, h, map_zero] at h1
    exact zero_ne_one h1
  refine ⟨fun d => ⟨ReducedSpace.of R (OnCircles.mk (fun _ => List.range d)
    (isCode_range_two d)), ?_⟩, fun d => ⟨rfl, hne d⟩⟩
  have h := ReducedSpace.of_mem_degree R
    (OnCircles.mk (fun _ : Fin 2 => List.range d) (isCode_range_two d))
  rwa [OnCircles.order_mk, Fin.sum_univ_two, List.length_range, ← two_mul,
    Nat.mul_div_cancel_left _ two_pos] at h

/-- The word `0 1 … d-1 0 1 … d-1` on one circle is a Gauss code: `d` chords that cross
pairwise. -/
theorem isCode_range_append (d : ℕ) :
    IsCode (fun _ : Fin 1 => List.range d ++ List.range d) := by
  intro c a ha
  have ha' : a ∈ List.range d := by
    rcases List.mem_append.mp ha with h | h <;> exact h
  rw [Fin.sum_univ_one, List.count_append, List.count_eq_one_of_mem List.nodup_range ha']

/-- A series of framed diagrams on one circle none of whose terms vanishes: its term of degree
`d` is the diagram of `d` chords that cross pairwise. -/
theorem space_exists_series_ne_zero [Nontrivial R] :
    ∃ x : Space.Completed R 1, ∀ d,
      Space.Completed.term x d
          = Space.of R (OnCircles.mk (fun _ => List.range d ++ List.range d)
            (isCode_range_append d)) ∧
        Space.Completed.term x d ≠ 0 := by
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_of_feet R (k := 1) fun _ => (1 : R)
  have hne : ∀ d, Space.of R (OnCircles.mk (fun _ : Fin 1 => List.range d ++ List.range d)
      (isCode_range_append d)) ≠ 0 := by
    intro d h
    have h1 := hε (fun _ => List.range d ++ List.range d) (isCode_range_append d)
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  refine ⟨fun d => ⟨Space.of R (OnCircles.mk (fun _ => List.range d ++ List.range d)
    (isCode_range_append d)), ?_⟩, fun d => ⟨rfl, hne d⟩⟩
  have h := Space.of_mem_degree R
    (OnCircles.mk (fun _ : Fin 1 => List.range d ++ List.range d) (isCode_range_append d))
  rwa [OnCircles.order_mk, Fin.sum_univ_one, List.length_append, List.length_range, ← two_mul,
    Nat.mul_div_cancel_left _ two_pos] at h

/-! ### Framed and unframed series -/

/-- Projecting the terms of a series of framed diagrams gives a series of unframed diagrams. -/
theorem exists_toReduced (x : Space.Completed R k) :
    ∃ y : Completed R k, ∀ d,
      Completed.term y d = Space.toReduced R k (Space.Completed.term x d) := by
  refine ⟨fun d => ⟨Space.toReduced R k (x d), ?_⟩, fun d => rfl⟩
  rw [degree_eq_map]
  exact Submodule.mem_map_of_mem (x d).2

/-- Every series of unframed diagrams is the projection, term by term, of a series of framed
diagrams. -/
theorem exists_of_toReduced (y : Completed R k) :
    ∃ x : Space.Completed R k, ∀ d,
      Completed.term y d = Space.toReduced R k (Space.Completed.term x d) := by
  have h : ∀ d, ∃ z ∈ Space.degree R k d, Space.toReduced R k z = y d :=
    fun d => (degree_eq_map k d R).le (y d).2
  choose z hz hzy using h
  exact ⟨fun d => ⟨z d, hz d⟩, fun d => (hzy d).symm⟩

/-! ### The graded completion of the algebra of chord diagrams -/

/-- For one circle, the series of unframed diagrams are the elements of the graded completion of
the algebra of unframed chord diagrams: a linear bijection carries a series to the element with
the same terms. -/
theorem exists_linearEquiv_gradedCompletion (R : Type*) [CommRing R] :
    ∃ e : Completed R 1 ≃ₗ[R] GradedCompletion (ReducedSpace.degree R 1),
      ∀ (x : Completed R 1) (d : ℕ),
        GradedCompletion.component (ReducedSpace.degree R 1) d (e x) = Completed.term x d :=
  ⟨(GradedCompletion.equivPi (ReducedSpace.degree R 1)).symm,
    fun x d => GradedCompletion.component_mk x d⟩

/-- For one circle, the series of framed diagrams are the elements of the graded completion of
the algebra of chord diagrams: a linear bijection carries a series to the element with the same
terms. -/
theorem space_exists_linearEquiv_gradedCompletion (R : Type*) [CommRing R] :
    ∃ e : Space.Completed R 1 ≃ₗ[R] GradedCompletion (Space.degree R 1),
      ∀ (x : Space.Completed R 1) (d : ℕ),
        GradedCompletion.component (Space.degree R 1) d (e x) = Space.Completed.term x d :=
  ⟨(GradedCompletion.equivPi (Space.degree R 1)).symm,
    fun x d => GradedCompletion.component_mk x d⟩

/-! ### The one-term relations -/

/-- On one circle a series of unframed diagrams has no term of degree one: the only diagram with
one chord has an isolated chord, so `A₁ = 0`. -/
theorem term_one_eq_zero (x : Completed R 1) : Completed.term x 1 = 0 := by
  have hbot : ReducedSpace.degree R 1 1 = ⊥ := by
    unfold ReducedSpace.degree
    rw [Submodule.span_eq_bot]
    rintro _ ⟨D, hD, rfl⟩
    have hD' : D.order = 1 := hD
    rw [(SpaceSanity.order_eq_one_iff D).mp hD']
    exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R SpaceSanity.isolated_one_chord
  exact (Submodule.mem_bot R).mp (hbot.le (x 1).2)

/-- A series of unframed diagrams is zero as soon as all its terms vanish. -/
theorem eq_zero_of_term_eq_zero (x : Completed R k) (h : ∀ d, Completed.term x d = 0) : x = 0 := by
  funext d
  exact Subtype.ext (h d)

/-- On one circle a series of unframed diagrams whose terms vanish outside degree one is the zero
series. -/
theorem eq_zero_of_term_eq_zero_of_ne_one (x : Completed R 1)
    (h : ∀ d, d ≠ 1 → Completed.term x d = 0) : x = 0 := by
  refine eq_zero_of_term_eq_zero x fun d => ?_
  by_cases hd : d = 1
  · rw [hd]
    exact term_one_eq_zero x
  · exact h d hd

/-- Among the series of framed diagrams on one circle there is one that is not zero and whose
terms vanish outside degree one: its term of degree one is the diagram with one chord. -/
theorem space_exists_ne_zero_of_ne_one [Nontrivial R] :
    ∃ x : Space.Completed R 1,
      Space.Completed.term x 1 = Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ∧
        (∀ d, d ≠ 1 → Space.Completed.term x d = 0) ∧ x ≠ 0 := by
  have h1 : Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ∈ Space.degree R 1 1 :=
    Space.of_mem_degree R (OnCircles.mk ![[0, 0]] (by decide))
  refine ⟨fun d => ⟨if d = 1 then Space.of R (OnCircles.mk ![[0, 0]] (by decide)) else 0, ?_⟩,
    ?_, fun d hd => ?_, fun h0 => ?_⟩
  · split_ifs with h
    · rw [h]
      exact h1
    · exact Submodule.zero_mem _
  · exact if_pos (c := (1 : ℕ) = 1) (t := Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
      (e := (0 : Space R 1)) rfl
  · exact if_neg (c := d = 1) (t := Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
      (e := (0 : Space R 1)) hd
  · have h2 := congrArg (fun x : Space.Completed R 1 => Space.Completed.term x 1) h0
    have h3 : Space.of R (OnCircles.mk ![[0, 0]] (by decide)) = 0 := h2
    exact Space.of_ne_zero R _ h3

/-- The word `0 0 1 1 … d-1 d-1` on one circle: `d` chords side by side, each joining two
neighbouring points. -/
def sideBySide (d : ℕ) : Fin 1 → List ℕ :=
  fun _ => (List.range d).flatMap fun a => [a, a]

/-- Every letter of the word of `d` chords side by side stands in it twice. -/
theorem count_sideBySide (d a : ℕ) :
    (sideBySide d 0).count a = if a < d then 2 else 0 := by
  unfold sideBySide
  induction d with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append, ih]
    by_cases h1 : a < n
    · have h2 : a ≠ n := h1.ne
      have h3 : a < n + 1 := Nat.lt_succ_of_lt h1
      simp [h1, h3, Ne.symm h2]
    · by_cases h2 : a = n
      · subst h2
        simp
      · have h3 : ¬ a < n + 1 := by omega
        simp [h1, h3, Ne.symm h2]

/-- The word of `d` chords side by side is a Gauss code. -/
theorem isCode_sideBySide (d : ℕ) : IsCode (sideBySide d) := by
  intro c a ha
  have hc : c = 0 := Subsingleton.elim _ _
  subst hc
  rw [Fin.sum_univ_one, count_sideBySide]
  have hpos : 0 < (sideBySide d 0).count a := List.count_pos_iff.mpr ha
  rw [count_sideBySide] at hpos
  split_ifs with h
  · rfl
  · rw [if_neg h] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- The word of `d` chords side by side has `2 d` letters. -/
theorem length_sideBySide (d : ℕ) : (sideBySide d 0).length = 2 * d := by
  unfold sideBySide
  induction d with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

/-- The diagram of `d` chords side by side has order `d`. -/
theorem order_sideBySide (d : ℕ) : (OnCircles.mk (sideBySide d) (isCode_sideBySide d)).order = d := by
  rw [OnCircles.order_mk, Fin.sum_univ_one, length_sideBySide,
    Nat.mul_div_cancel_left _ two_pos]

/-- For `d > 0` the diagram of `d` chords side by side has an isolated chord. -/
theorem hasIsolatedChord_sideBySide {d : ℕ} (hd : 0 < d) :
    (OnCircles.mk (sideBySide d) (isCode_sideBySide d)).HasIsolatedChord := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  refine OnCircles.hasIsolatedChord_mk_of_isRotated (isCode_sideBySide (n + 1)) (c := 0) (a := 0)
    (s := []) (v := (List.range n).flatMap fun a => [a + 1, a + 1]) ?_ (by simp)
  have h : sideBySide (n + 1) 0 = 0 :: ([] ++ 0 :: (List.range n).flatMap fun a => [a + 1, a + 1]) := by
    unfold sideBySide
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rfl
  rw [h]

/-- The diagrams of `d` chords side by side are the terms of a series of unframed diagrams on one
circle, and this is the series whose only term is the diagram without chords: every term of
positive degree is a diagram with an isolated chord, so it vanishes. -/
theorem exists_series_sideBySide :
    ∃ x : Completed R 1,
      (∀ d, Completed.term x d
          = ReducedSpace.of R (OnCircles.mk (sideBySide d) (isCode_sideBySide d))) ∧
        ∀ d, 0 < d → Completed.term x d = 0 := by
  refine ⟨fun d => ⟨ReducedSpace.of R (OnCircles.mk (sideBySide d) (isCode_sideBySide d)), ?_⟩,
    fun d => rfl, fun d hd => ?_⟩
  · have h := ReducedSpace.of_mem_degree R (OnCircles.mk (sideBySide d) (isCode_sideBySide d))
    rwa [order_sideBySide] at h
  · exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R (hasIsolatedChord_sideBySide hd)

/-- The diagrams of `d` chords side by side are the terms of a series of framed diagrams on one
circle none of whose terms vanishes. -/
theorem space_exists_series_sideBySide [Nontrivial R] :
    ∃ x : Space.Completed R 1, ∀ d,
      Space.Completed.term x d
          = Space.of R (OnCircles.mk (sideBySide d) (isCode_sideBySide d)) ∧
        Space.Completed.term x d ≠ 0 := by
  refine ⟨fun d => ⟨Space.of R (OnCircles.mk (sideBySide d) (isCode_sideBySide d)), ?_⟩,
    fun d => ⟨rfl, Space.of_ne_zero R _⟩⟩
  have h := Space.of_mem_degree R (OnCircles.mk (sideBySide d) (isCode_sideBySide d))
  rwa [order_sideBySide] at h

/-! ### Dimensions in small degrees -/

/-- The series of unframed diagrams on `k` circles all of whose terms vanish outside
degree `d`. -/
def homogeneous (R : Type*) [CommRing R] (k d : ℕ) : Submodule R (Completed R k) where
  carrier := {x | ∀ e, e ≠ d → Completed.term x e = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy e he => by
    have h : Completed.term (x + y) e = Completed.term x e + Completed.term y e := rfl
    rw [h, hx e he, hy e he, add_zero]
  smul_mem' := fun r x hx e he => by
    have h : Completed.term (r • x) e = r • Completed.term x e := rfl
    rw [h, hx e he, smul_zero]

/-- The series of framed diagrams on `k` circles all of whose terms vanish outside degree `d`. -/
def spaceHomogeneous (R : Type*) [CommRing R] (k d : ℕ) : Submodule R (Space.Completed R k) where
  carrier := {x | ∀ e, e ≠ d → Space.Completed.term x e = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy e he => by
    have h : Space.Completed.term (x + y) e
        = Space.Completed.term x e + Space.Completed.term y e := rfl
    rw [h, hx e he, hy e he, add_zero]
  smul_mem' := fun r x hx e he => by
    have h : Space.Completed.term (r • x) e = r • Space.Completed.term x e := rfl
    rw [h, hx e he, smul_zero]

/-- Reading off the term of degree `d` is a linear bijection from the series of unframed diagrams
with no other term onto the part of degree `d` of the space of unframed diagrams. -/
theorem exists_linearEquiv_homogeneous (R : Type*) [CommRing R] (k d : ℕ) :
    ∃ e : homogeneous R k d ≃ₗ[R] ReducedSpace.degree R k d,
      ∀ x : homogeneous R k d, (e x : ReducedSpace R k) = Completed.term x.1 d := by
  classical
  let f : homogeneous R k d →ₗ[R] ReducedSpace.degree R k d :=
    { toFun := fun x => x.1 d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext e
    by_cases he : e = d
    · subst he
      exact hxy
    · exact Subtype.ext ((x.2 e he).trans (y.2 e he).symm)
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨⟨fun e => if h : e = d then h ▸ y else 0, fun e he => ?_⟩, ?_⟩
    · change ((if h : e = d then h ▸ y else 0 : ReducedSpace.degree R k e) : ReducedSpace R k) = 0
      rw [dif_neg he]
      rfl
    · change (if h : d = d then h ▸ y else 0 : ReducedSpace.degree R k d) = y
      rw [dif_pos rfl]
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩

/-- Reading off the term of degree `d` is a linear bijection from the series of framed diagrams
with no other term onto the part of degree `d` of the space of chord diagrams. -/
theorem space_exists_linearEquiv_homogeneous (R : Type*) [CommRing R] (k d : ℕ) :
    ∃ e : spaceHomogeneous R k d ≃ₗ[R] Space.degree R k d,
      ∀ x : spaceHomogeneous R k d, (e x : Space R k) = Space.Completed.term x.1 d := by
  classical
  let f : spaceHomogeneous R k d →ₗ[R] Space.degree R k d :=
    { toFun := fun x => x.1 d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext e
    by_cases he : e = d
    · subst he
      exact hxy
    · exact Subtype.ext ((x.2 e he).trans (y.2 e he).symm)
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨⟨fun e => if h : e = d then h ▸ y else 0, fun e he => ?_⟩, ?_⟩
    · change ((if h : e = d then h ▸ y else 0 : Space.degree R k e) : Space R k) = 0
      rw [dif_neg he]
      rfl
    · change (if h : d = d then h ▸ y else 0 : Space.degree R k d) = y
      rw [dif_pos rfl]
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩

/-- The dimensions of the spaces of homogeneous series of unframed diagrams on one circle, over
the rational numbers, in the degrees `0`, `1`, `2`, `3`: they are `1`, `0`, `1`, `1`, the
dimensions of the spaces `A₀`, `A₁`, `A₂`, `A₃` of unframed chord diagrams (CDM p.106). -/
theorem finrank_homogeneous :
    Module.finrank ℚ (homogeneous ℚ 1 0) = 1 ∧ Module.finrank ℚ (homogeneous ℚ 1 1) = 0 ∧
      Module.finrank ℚ (homogeneous ℚ 1 2) = 1 ∧ Module.finrank ℚ (homogeneous ℚ 1 3) = 1 := by
  obtain ⟨e₀, -⟩ := exists_linearEquiv_homogeneous ℚ 1 0
  obtain ⟨e₁, -⟩ := exists_linearEquiv_homogeneous ℚ 1 1
  obtain ⟨e₂, -⟩ := exists_linearEquiv_homogeneous ℚ 1 2
  obtain ⟨e₃, -⟩ := exists_linearEquiv_homogeneous ℚ 1 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e₀.finrank_eq, SpaceSanity.finrank_reduced_degree_zero]
  · rw [e₁.finrank_eq, SpaceSanity.reduced_degree_one, finrank_bot]
  · rw [e₂.finrank_eq, SpaceSanity.finrank_reduced_degree_two]
  · rw [e₃.finrank_eq, SpaceSanity.finrank_reduced_degree_three]

/-- The dimensions of the spaces of homogeneous series of framed diagrams on one circle, over the
rational numbers, in the degrees `0`, `1`, `2`, `3`: they are `1`, `1`, `2`, `3`, the dimensions
of the spaces of framed chord diagrams of these orders (CDM p.106). -/
theorem finrank_spaceHomogeneous :
    Module.finrank ℚ (spaceHomogeneous ℚ 1 0) = 1 ∧
      Module.finrank ℚ (spaceHomogeneous ℚ 1 1) = 1 ∧
      Module.finrank ℚ (spaceHomogeneous ℚ 1 2) = 2 ∧
      Module.finrank ℚ (spaceHomogeneous ℚ 1 3) = 3 := by
  obtain ⟨e₀, -⟩ := space_exists_linearEquiv_homogeneous ℚ 1 0
  obtain ⟨e₁, -⟩ := space_exists_linearEquiv_homogeneous ℚ 1 1
  obtain ⟨e₂, -⟩ := space_exists_linearEquiv_homogeneous ℚ 1 2
  obtain ⟨e₃, -⟩ := space_exists_linearEquiv_homogeneous ℚ 1 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e₀.finrank_eq, SpaceSanity.finrank_degree_zero]
  · rw [e₁.finrank_eq, SpaceSanity.finrank_degree_one]
  · rw [e₂.finrank_eq, SpaceSanity.finrank_degree_two]
  · rw [e₃.finrank_eq, SpaceSanity.finrank_degree_three]

/-! ### Explicit series on one circle -/

/-- A series of unframed diagrams on one circle, over the rational numbers, whose only term is
the diagram of two crossing chords, in degree two.  That diagram has no isolated chord and its
class does not vanish, so the series is not zero. -/
theorem exists_series_cross :
    ∃ x : Completed ℚ 1,
      Completed.term x 2 = ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ∧
        (∀ d, d ≠ 2 → Completed.term x d = 0) ∧ Completed.term x 2 ≠ 0 ∧ x ≠ 0 := by
  have hx : ∃ x : Completed ℚ 1,
      Completed.term x 2 = ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ∧
        ∀ d, d ≠ 2 → Completed.term x d = 0 := by
    refine ⟨fun d => ⟨if d = 2 then ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
      else 0, ?_⟩, ?_, fun d hd => ?_⟩
    · split_ifs with h
      · rw [h]
        exact SpaceSanity.reduced_of_cross_mem_degree
      · exact Submodule.zero_mem _
    · exact if_pos (c := (2 : ℕ) = 2)
        (t := ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        (e := (0 : ReducedSpace ℚ 1)) rfl
    · exact if_neg (c := d = 2)
        (t := ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        (e := (0 : ReducedSpace ℚ 1)) hd
  obtain ⟨x, h2, h0⟩ := hx
  have hne : Completed.term x 2 ≠ 0 := by
    rw [h2]
    exact SpaceSanity.reduced_of_cross_ne_zero
  refine ⟨x, h2, h0, hne, fun hx0 => hne ?_⟩
  rw [hx0]
  rfl

/-- The word of `d + 1` chords side by side is the word of the first chord followed by the word
of `d` chords side by side with the names of the chords moved up by one. -/
theorem sideBySide_succ (d : ℕ) :
    sideBySide (d + 1) 0 = 0 :: 0 :: (sideBySide d 0).map (· + 1) := by
  unfold sideBySide
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.map_flatMap]
  rfl

/-- The product of the diagram with one chord and the diagram of `d` chords side by side, in the
algebra of chord diagrams on a circle, is the diagram of `d + 1` chords side by side. -/
theorem of_oneChord_mul_of_sideBySide (R : Type*) [CommRing R] (d : ℕ) :
    Space.of R (OnCircles.mk ![[0, 0]] (by decide))
        * Space.of R (OnCircles.mk (sideBySide d) (isCode_sideBySide d))
      = Space.of R (OnCircles.mk (sideBySide (d + 1)) (isCode_sideBySide (d + 1))) := by
  rw [Space.mul_eq_connectedSum, Space.connectedSum_of_mk_eq_of]
  congr 1
  refine (OnCircles.mk_eq_mk_iff (isCode_sideBySide (d + 1)) _).2
    ⟨fun _ => 0, fun a => if a = 0 then 1 else 2 * (a - 1), fun a _ b _ h => ?_, fun c => ?_⟩
  · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, if_true, if_false] at h <;>
      omega
  · have hc : c = 0 := Subsingleton.elim _ _
    subst hc
    rw [List.rotate_zero, sideBySide_succ]
    unfold sumWords spliceWords
    rw [prependAt_self]
    simp only [Matrix.cons_val_zero, List.map_cons, List.map_nil, List.map_map, if_true,
      List.cons_append, List.nil_append]
    congr 2

/-- The powers of the diagram `Θ` with one chord, in the algebra of chord diagrams on a circle,
are the diagrams of chords side by side. -/
theorem of_oneChord_pow (R : Type*) [CommRing R] (d : ℕ) :
    Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ^ d
      = Space.of R (OnCircles.mk (sideBySide d) (isCode_sideBySide d)) := by
  induction d with
  | zero =>
    rw [pow_zero, Space.one_eq_of]
    rfl
  | succ n ih => rw [pow_succ', ih, of_oneChord_mul_of_sideBySide]

/-- The exponential series `exp (α Θ) = Σ αⁿ Θⁿ / n!` of the diagram `Θ` with one chord is a
series of framed diagrams on one circle: its term of degree `n` is `(αⁿ / n!) Θⁿ`, with the
powers taken in the algebra of chord diagrams.  For `α ≠ 0` none of its terms vanishes, and its
terms of positive degree are sent to zero in the space of unframed diagrams. -/
theorem space_exists_exp_oneChord (α : ℚ) :
    ∃ x : Space.Completed ℚ 1,
      (∀ d, Space.Completed.term x d
          = (α ^ d / (d.factorial : ℚ)) • Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide)) ^ d) ∧
        (α ≠ 0 → ∀ d, Space.Completed.term x d ≠ 0) ∧
        ∀ d, 0 < d → Space.toReduced ℚ 1 (Space.Completed.term x d) = 0 := by
  have hmem : ∀ d, (α ^ d / (d.factorial : ℚ))
      • Space.of ℚ (OnCircles.mk (sideBySide d) (isCode_sideBySide d)) ∈ Space.degree ℚ 1 d := by
    intro d
    refine Submodule.smul_mem _ _ ?_
    have h := Space.of_mem_degree ℚ (OnCircles.mk (sideBySide d) (isCode_sideBySide d))
    rwa [order_sideBySide] at h
  refine ⟨fun d => ⟨_, hmem d⟩, fun d => ?_, fun hα d => ?_, fun d hd => ?_⟩
  · rw [of_oneChord_pow]
    rfl
  · exact smul_ne_zero (div_ne_zero (pow_ne_zero d hα)
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))) (Space.of_ne_zero ℚ _)
  · have h : Space.Completed.term (R := ℚ) (k := 1) (fun d => ⟨_, hmem d⟩) d
        = (α ^ d / (d.factorial : ℚ))
          • Space.of ℚ (OnCircles.mk (sideBySide d) (isCode_sideBySide d)) := rfl
    rw [h, map_smul, Space.toReduced_of,
      ReducedSpace.of_eq_zero_of_hasIsolatedChord ℚ (hasIsolatedChord_sideBySide hd), smul_zero]


end CompletedSpaceSanity

end ChordDiagram
