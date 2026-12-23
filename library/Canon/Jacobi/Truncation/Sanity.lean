import Canon.Jacobi.Truncation
import Canon.Jacobi.Space.Sanity
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.JacobiDiagram.TrivalentGraph
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Tests for the algebra of trivalent graphs, its grading, its truncations and its completion

On graphs without legs the disjoint union is a commutative product with the empty graph as unit,
and the product of two graphs is their disjoint union. The degree of a graph is half the number
of its trivalent vertices: the theta graph, with two vertices, lies in the part of degree one, its
square in the part of degree two, the empty graph in the part of degree zero, which it spans, and
a graph with `2 * d` vertices in the part of degree `d`; a trivalent graph has an even number of
vertices, so every graph has a degree. Over the rationals the theta graph lies in no other part
than that of degree one, and its square in no other part than that of degree two. The parts of
different degrees meet in zero, the degree is additive under the product, and the parts are a
grading: every element is in exactly one way a sum of elements of the parts. The index is not the
number of vertices: the part of degree one is the span of the graphs with two vertices, and over
the rationals it is not zero, while no graph has one vertex.

The ideal of the graphs with more than `d` vertices is their linear span; it does not contain the
empty graph, so the truncated algebra is not zero. An element vanishes in the truncation
`A(∅)/D_{>n}` exactly when its parts of degree at most `n` vanish: an element of degree greater
than `n` is zero there, and a nonzero element of degree at most `n` is not. So the theta graph,
of degree one, is zero in `A(∅)/D_{>0}` and not in `A(∅)/D_{>1}`, where its square is zero. The
square of the theta graph is the graph made of two disjoint theta graphs; over the rationals it
is neither zero nor the theta graph. The scalars act on the algebra through the empty graph.

In the completed algebra a graph is the formal series whose only term is that graph, at the index
given by its degree. The product of two graphs is their disjoint union, the empty graph is the
unit, and the product is commutative. The formal series `1 + θ + θ² + ⋯` of the powers of the
theta graph is an element, the inverse of `1 - θ`; over the rationals it is not a finite sum up
to degree one, since `θ²` does not vanish. A power series whose constant term is the theta graph
is not an element over the rationals, because a term of index `d` has degree `d`, and neither is
the series with the theta graph at the index two, the number of its vertices. Cutting a formal
series after its terms of degree at most `n` and taking the class in `A(∅)/D_{>n}` is
multiplicative, keeps the unit, sends a graph to its class, and vanishes exactly on the series
without terms of degree at most `n`.

For the empty 1-manifold the space of diagrams on a support, `Jacobi.SupportSpace`, is the space
of trivalent graphs, and its part of each degree is the part of that degree of the latter.

The algebra of trivalent graphs is the algebra `JacobiAlgebra R Empty` of Jacobi diagrams without
skeleton and labels, with the same degrees and ideals. The completed algebra is the completion
`VacuumJacobiAlgebra R` of that algebra.
-/

noncomputable section

namespace Jacobi.Space.TruncationSanity

open Jacobi Jacobi.Space

variable (R : Type*) [CommRing R] {L : Type*} [DecidableEq L]

/-- Property. The product of graphs without legs is their disjoint union. -/
theorem mul_cls {V W : Type*} [Fintype V] [Fintype W] (D : Diagram V Empty)
    (E : Diagram W Empty) : D.cls R * E.cls R = (D.closedSum E).cls R :=
  cls_mul_cls R D E

/-- Value. The unit of the algebra of trivalent graphs is the empty graph. -/
theorem one_eq_of_nil : (1 : Space R Empty) = Space.of R 0 (Diagram.nil (Fin 0) Empty) := by
  rw [one_def, Diagram.cls_fin]

/-- Property. The product is commutative. -/
theorem mul_comm_test (x y : Space R Empty) : x * y = y * x := mul_comm x y

/-- Property. The product is the union followed by the renaming of the legs, of which there are
none. -/
theorem mul_eq_union (x y : Space R Empty) :
    x * y = Space.relabelLegs R (Equiv.sumEmpty Empty Empty) (union R x y) := rfl

/-- The coefficient of the empty graph: the linear map that sends the empty graph to `1` and every
graph with a trivalent vertex to `0`. -/
def aug : Space R Empty →ₗ[R] R :=
  Space.lift (fun n _ => if n = 0 then 1 else 0) (fun _ _ _ => rfl)
    (fun n _ v _ _ _ => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])
    (fun n _ v _ _ _ => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])

theorem aug_of (n : ℕ) (D : Diagram (Fin n) Empty) :
    aug R (Space.of R n D) = if n = 0 then 1 else 0 :=
  Space.lift_of _ _ _ _ n D

/-- Value. The coefficient of the empty graph in the unit is `1`. -/
theorem aug_one : aug R 1 = 1 := by
  rw [one_eq_of_nil, aug_of, if_pos rfl]

/-- Value. The coefficient of the empty graph in the theta graph is `0`. -/
theorem aug_theta : aug R (Diagram.theta.cls R) = 0 := by
  rw [Diagram.cls_fin, aug_of, if_neg (by decide)]

/-- Example. Over a nontrivial ring the algebra of trivalent graphs is not zero. -/
theorem one_ne_zero_test [Nontrivial R] : (1 : Space R Empty) ≠ 0 := by
  intro h
  have := aug_one R
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- Value. The theta graph, with two trivalent vertices, lies in the part of degree one. -/
theorem theta_mem : Diagram.theta.cls R ∈ degreePart R 1 := by
  rw [Diagram.cls_fin]
  exact of_mem_trivalentPart R 2 _

/-- Value. The square of the theta graph, with four trivalent vertices, lies in the part of
degree two. -/
theorem theta_sq_mem : Diagram.theta.cls R * Diagram.theta.cls R ∈ degreePart R 2 := by
  have h : Diagram.theta.cls R * Diagram.theta.cls R ∈ degreePart R (1 + 1) :=
    mul_mem_degreePart R (theta_mem R) (theta_mem R)
  exact h

/-- Value. The unit, the graph without vertices, lies in the part of degree zero. -/
theorem one_mem : (1 : Space R Empty) ∈ degreePart R 0 := by
  rw [one_eq_of_nil]
  exact of_mem_trivalentPart R 0 _

/-- Value. A graph with `2 * d` trivalent vertices lies in the part of degree `d`: the degree is
half the number of vertices. -/
theorem cls_mem_degreePart {V : Type*} [Fintype V] (D : Diagram V Empty) {d : ℕ}
    (hV : Fintype.card V = 2 * d) : D.cls R ∈ degreePart R d := by
  have h := cls_mem_trivalentPart R D
  rwa [hV] at h

/-- Property. The projection onto the part with `d` vertices is the identity on that part. -/
theorem vertexProj_of_mem (d : ℕ) {x : Space R L} (hx : x ∈ trivalentPart R L d) :
    vertexProj R L d x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [vertexProj_of, if_pos rfl]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, hx]

/-- Property. The projection onto the part with `d` vertices kills the part with `e ≠ d`
vertices. -/
theorem vertexProj_of_mem_ne {d e : ℕ} (hde : e ≠ d) {x : Space R L}
    (hx : x ∈ trivalentPart R L e) : vertexProj R L d x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [vertexProj_of, if_neg hde]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- Property. The projection onto the part with `d` vertices takes its values in that part. -/
theorem vertexProj_mem (d : ℕ) (x : Space R L) : vertexProj R L d x ∈ trivalentPart R L d := by
  induction x using Space.induction_on with
  | h0 => rw [map_zero]; exact zero_mem _
  | hof n D =>
    rw [vertexProj_of]
    split_ifs with h
    · subst h
      exact of_mem_trivalentPart R n D
    · exact zero_mem _
  | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
  | hsmul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Property. The spans of the graphs with different numbers of trivalent vertices meet in
zero. -/
theorem trivalentPart_disjoint {d e : ℕ} (hde : e ≠ d) {x : Space R L}
    (hd : x ∈ trivalentPart R L d) (he : x ∈ trivalentPart R L e) : x = 0 := by
  rw [← vertexProj_of_mem R d hd]
  exact vertexProj_of_mem_ne R hde he

/-- Property. The parts of different degrees meet in zero. -/
theorem degreePart_disjoint {d e : ℕ} (hde : e ≠ d) {x : Space R Empty}
    (hd : x ∈ degreePart R d) (he : x ∈ degreePart R e) : x = 0 :=
  trivalentPart_disjoint R (by omega) hd he

/-- Non-example. Over a nontrivial ring the empty graph, of degree zero, does not lie in the part
of degree one. -/
theorem one_notMem [Nontrivial R] : (1 : Space R Empty) ∉ degreePart R 1 := fun h =>
  one_ne_zero_test R (degreePart_disjoint R (by decide) (one_mem R) h)

/-- Non-example. The product is not the projection onto a factor: over the rationals the square
of the theta graph, of degree two, is not the theta graph. -/
theorem theta_mul_theta_ne_theta :
    Diagram.theta.cls ℚ * Diagram.theta.cls ℚ ≠ Diagram.theta.cls ℚ := fun h =>
  SpaceSanity.theta_cls_ne_zero
    (degreePart_disjoint ℚ (by decide) (theta_mem ℚ) (h ▸ theta_sq_mem ℚ))

/-- Value. The scalars act on the algebra of trivalent graphs through the empty graph. -/
theorem algebraMap_eq (r : R) : algebraMap R (Space R Empty) r = r • (1 : Space R Empty) :=
  Algebra.algebraMap_eq_smul_one r

/-- Property. A trivalent graph has an even number of vertices: there is no graph without legs on
an odd number of trivalent vertices. -/
theorem isEmpty_diagram_of_odd {d : ℕ} (hd : Odd d) : IsEmpty (Diagram (Fin d) Empty) := by
  refine ⟨fun D => ?_⟩
  have h2 : D.pair ^ 2 = 1 := Equiv.ext fun x => by
    rw [sq, Equiv.Perm.mul_apply, D.pair_pair, Equiv.Perm.one_apply]
  have hs : D.pair.support = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.mpr (D.pair_ne x)
  have h := Equiv.Perm.two_dvd_card_support h2
  rw [hs, Finset.card_univ] at h
  simp only [HalfEdge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_empty, add_zero] at h
  obtain ⟨k, rfl⟩ := hd
  omega

/-- Value. There is no nonzero combination of graphs without legs with an odd number of
trivalent vertices, so the degree, half the number of vertices, is an integer on every graph. -/
theorem trivalentPart_eq_bot_of_odd {d : ℕ} (hd : Odd d) : trivalentPart R Empty d = ⊥ := by
  have := isEmpty_diagram_of_odd hd
  rw [trivalentPart, Set.range_eq_empty, Submodule.span_empty]

/-- Value. Every graph without legs lies in the part whose degree is half the number of its
vertices. -/
theorem cls_mem_degreePart_card_div_two {V : Type*} [Fintype V] (D : Diagram V Empty) :
    D.cls R ∈ degreePart R (Fintype.card V / 2) := by
  rcases Nat.even_or_odd (Fintype.card V) with h | h
  · exact cls_mem_degreePart R D (Nat.two_mul_div_two_of_even h).symm
  · exact ((isEmpty_diagram_of_odd h).false (D.relabel (Fintype.equivFin V))).elim

/-- Value. The part of degree one is the span of the graphs with two trivalent vertices, and not
of the graphs with one vertex, of which there are none: the index is the degree, half the number
of vertices. -/
theorem degreePart_one :
    degreePart R 1 = Submodule.span R (Set.range (Space.of R (L := Empty) 2)) ∧
      trivalentPart R Empty 1 = ⊥ :=
  ⟨rfl, trivalentPart_eq_bot_of_odd R odd_one⟩

/-- Value. The part of degree zero of the space of trivalent graphs is spanned by the empty
graph. -/
theorem degreePart_zero : degreePart R 0 = Submodule.span R {(1 : Space R Empty)} := by
  have h : Set.range (Space.of R (L := Empty) 0) = {1} := by
    ext x
    constructor
    · rintro ⟨D, rfl⟩
      rw [Set.mem_singleton_iff, one_eq_of_nil]
      congr 1
      ext y
      rcases y with ⟨v, _⟩ | l
      · exact v.elim0
      · exact l.elim
    · rintro rfl
      exact ⟨_, (one_eq_of_nil R).symm⟩
  rw [degreePart, trivalentPart, h]

/-- Value. The projection onto the span of the graphs with two vertices keeps the theta graph,
the projection onto the span of the graphs without vertices kills it. -/
theorem vertexProj_theta :
    vertexProj R Empty 2 (Diagram.theta.cls R) = Diagram.theta.cls R ∧
      vertexProj R Empty 0 (Diagram.theta.cls R) = 0 :=
  ⟨vertexProj_of_mem R 2 (theta_mem R), vertexProj_of_mem_ne R (by decide) (theta_mem R)⟩

/-- Property. An element is the sum of its parts: the difference between an element and the sum
of its projections onto the parts with at most `d` vertices is a combination of graphs with more
than `d` vertices. -/
theorem sub_sum_vertexProj_mem (d : ℕ) (x : Space R L) :
    x - ∑ j ∈ Finset.range (d + 1), vertexProj R L j x ∈
      Submodule.span R {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) L, y = Space.of R n D} := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    by_cases hn : n ≤ d
    · have : ∑ j ∈ Finset.range (d + 1), vertexProj R L j (Space.of R n D) = Space.of R n D := by
        rw [Finset.sum_eq_single n]
        · rw [vertexProj_of, if_pos rfl]
        · intro j _ hj
          rw [vertexProj_of, if_neg (Ne.symm hj)]
        · intro h
          exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [this, sub_self]
      exact zero_mem _
    · have : ∑ j ∈ Finset.range (d + 1), vertexProj R L j (Space.of R n D) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [vertexProj_of, if_neg (by have := Finset.mem_range.mp hj; omega)]
      rw [this, sub_zero]
      exact Submodule.subset_span ⟨n, by omega, D, rfl⟩
  | hadd x y hx hy =>
    have : x + y - ∑ j ∈ Finset.range (d + 1), vertexProj R L j (x + y) =
        (x - ∑ j ∈ Finset.range (d + 1), vertexProj R L j x) +
          (y - ∑ j ∈ Finset.range (d + 1), vertexProj R L j y) := by
      simp only [map_add, Finset.sum_add_distrib]
      abel
    rw [this]
    exact add_mem hx hy
  | hsmul r x hx =>
    have : r • x - ∑ j ∈ Finset.range (d + 1), vertexProj R L j (r • x) =
        r • (x - ∑ j ∈ Finset.range (d + 1), vertexProj R L j x) := by
      simp only [map_smul, smul_sub, Finset.smul_sum]
    rw [this]
    exact Submodule.smul_mem _ r hx

/-- Property. A multiple of a graph with more than `d` vertices is a combination of graphs with
more than `d` vertices. -/
theorem mul_of_mem_span (d : ℕ) (x : Space R Empty) {n : ℕ} (hn : d < n)
    (D : Diagram (Fin n) Empty) :
    x * Space.of R n D ∈
      Submodule.span R {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) Empty, y = Space.of R n D} := by
  induction x using Space.induction_on with
  | h0 => rw [zero_mul]; exact zero_mem _
  | hof m E =>
    rw [← Diagram.cls_fin, ← Diagram.cls_fin (R := R) n D, cls_mul_cls]
    refine Submodule.subset_span ⟨Fintype.card (Fin m ⊕ Fin n), ?_, _, rfl⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  | hadd x y hx hy => rw [add_mul]; exact add_mem hx hy
  | hsmul r x hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- Property. A multiple of a combination of graphs with more than `d` vertices is such a
combination. -/
theorem mul_mem_span (d : ℕ) (a : Space R Empty) {y : Space R Empty}
    (hy : y ∈ Submodule.span R
      {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) Empty, y = Space.of R n D}) :
    a * y ∈ Submodule.span R
      {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) Empty, y = Space.of R n D} := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, hn, D, rfl⟩ := hz
    exact mul_of_mem_span R d a hn D
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- Property. The ideal generated by the graphs with more than `d` trivalent vertices is their
linear span. -/
theorem mem_vertexGT_iff (d : ℕ) (x : Space R Empty) :
    x ∈ vertexGT R d ↔
      x ∈ Submodule.span R {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) Empty, y = Space.of R n D} := by
  constructor
  · intro hx
    unfold vertexGT at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a y _ hy =>
      rw [smul_eq_mul]
      exact mul_mem_span R d a hy
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Ideal.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul r y _ hy =>
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hy

/-- Property. The projections onto the parts with at most `d` vertices kill the combinations of
graphs with more than `d` vertices. -/
theorem vertexProj_of_mem_span {d j : ℕ} (hj : j ≤ d) {x : Space R L}
    (hx : x ∈ Submodule.span R {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) L, y = Space.of R n D}) :
    vertexProj R L j x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, hn, D, rfl⟩ := hy
    rw [vertexProj_of, if_neg (by omega)]
  | zero => rw [map_zero]
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul r y _ hy => rw [map_smul, hy, smul_zero]

/-- Property. An element vanishes in the truncated algebra `A(∅)/D_{>n}` exactly when its parts
with at most `2 * n` trivalent vertices, the parts of degree at most `n`, vanish. -/
theorem mk_eq_zero_iff (n : ℕ) (x : Space R Empty) :
    Truncated.mk R n x = 0 ↔ ∀ j ≤ 2 * n, vertexProj R Empty j x = 0 := by
  have hmk : Truncated.mk R n x = 0 ↔ x ∈ vertexGT R (2 * n) := Ideal.Quotient.eq_zero_iff_mem
  rw [hmk, mem_vertexGT_iff]
  constructor
  · intro hx j hj
    exact vertexProj_of_mem_span R hj hx
  · intro h
    have hs := sub_sum_vertexProj_mem R (2 * n) x
    have h0 : ∑ j ∈ Finset.range (2 * n + 1), vertexProj R Empty j x = 0 :=
      Finset.sum_eq_zero fun j hj => h j (by have := Finset.mem_range.mp hj; omega)
    rwa [h0, sub_zero] at hs

/-- Example. Over a nontrivial ring the truncated algebra is not zero: the class of the empty
graph does not vanish. -/
theorem mk_one_ne_zero [Nontrivial R] (n : ℕ) : Truncated.mk R n 1 ≠ 0 := by
  rw [Ne, mk_eq_zero_iff]
  intro h
  have h0 := h 0 (Nat.zero_le (2 * n))
  rw [vertexProj_of_mem R 0 (one_mem R)] at h0
  exact one_ne_zero_test R h0

/-- Property. The index of a part is the degree by which the algebra is truncated: an element
of the part of degree `e` vanishes in `A(∅)/D_{>n}` when `n < e`. -/
theorem mk_eq_zero_of_mem_degreePart {n e : ℕ} (hne : n < e) {x : Space R Empty}
    (hx : x ∈ degreePart R e) : Truncated.mk R n x = 0 := by
  rw [mk_eq_zero_iff]
  intro j hj
  exact vertexProj_of_mem_ne R (by omega) hx

/-- Property. An element of the part of degree `e` vanishes in `A(∅)/D_{>n}` with `e ≤ n` only
when it is zero: the truncation keeps the parts of degree at most `n`. -/
theorem mk_eq_zero_iff_of_mem_degreePart {n e : ℕ} (hen : e ≤ n) {x : Space R Empty}
    (hx : x ∈ degreePart R e) : Truncated.mk R n x = 0 ↔ x = 0 := by
  rw [mk_eq_zero_iff]
  constructor
  · intro h
    have h2 := h (2 * e) (by omega)
    rwa [vertexProj_of_mem R (2 * e) hx] at h2
  · intro h j _
    rw [h, map_zero]

/-- Value. The theta graph, of degree one, vanishes in `A(∅)/D_{>0}`. -/
theorem mk_theta_eq_zero : Truncated.mk R 0 (Diagram.theta.cls R) = 0 :=
  mk_eq_zero_of_mem_degreePart R Nat.zero_lt_one (theta_mem R)

/-- Value. The theta graph, of degree one, does not vanish in `A(∅)/D_{>1}` exactly when it does
not vanish in `A(∅)`: the index is the degree, half the number of trivalent vertices, and not the
number of trivalent vertices. -/
theorem mk_theta_eq_zero_iff :
    Truncated.mk R 1 (Diagram.theta.cls R) = 0 ↔ Diagram.theta.cls R = 0 := by
  rw [mk_eq_zero_iff]
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    rwa [vertexProj_of_mem R 2 (theta_mem R)] at h2
  · intro h j _
    rw [h, map_zero]

/-- Value. Over the rationals the theta graph, of degree one, does not vanish in `A(∅)/D_{>1}`,
although it has more than one trivalent vertex. -/
theorem mk_theta_ne_zero : Truncated.mk ℚ 1 (Diagram.theta.cls ℚ) ≠ 0 := fun h =>
  SpaceSanity.theta_cls_ne_zero ((mk_theta_eq_zero_iff ℚ).1 h)

/-- Value. The square of the theta graph, of degree two, vanishes in `A(∅)/D_{>1}`, the quotient
by the graphs of degree greater than one. -/
theorem mk_theta_sq_eq_zero :
    Truncated.mk R 1 (Diagram.theta.cls R * Diagram.theta.cls R) = 0 := by
  rw [mk_eq_zero_iff]
  intro j hj
  exact vertexProj_of_mem_ne R (by omega) (theta_sq_mem R)

/-- Property. The class map to the truncated algebra is multiplicative: the class of a disjoint
union is the product of the classes. -/
theorem mk_mul (n : ℕ) (x y : Space R Empty) :
    Truncated.mk R n (x * y) = Truncated.mk R n x * Truncated.mk R n y :=
  map_mul _ x y

/-- Property. Every element of the truncated algebra is the class of a combination of graphs. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (Truncated.mk R n) :=
  Ideal.Quotient.mk_surjective

section ThetaSquare

open SpaceSanity

/-- The pairing of two disjoint theta graphs, on the vertices `0, 1` and on the vertices
`2, 3`. -/
def twoThetasFun : HalfEdge (Fin 4) Empty → HalfEdge (Fin 4) Empty
  | Sum.inl (v, i) => Sum.inl (![1, 0, 3, 2] v, -i)
  | Sum.inr e => Sum.inr e

theorem twoThetasFun_involutive : Function.Involutive twoThetasFun := by
  intro x; revert x; decide

/-- Two disjoint theta graphs: one on the vertices `0, 1`, the other on the vertices `2, 3`. -/
def twoThetas : Diagram (Fin 4) Empty where
  pair := twoThetasFun_involutive.toPerm
  pair_pair := twoThetasFun_involutive
  pair_ne := by decide

/-- Value. The square of the theta graph is the graph made of two disjoint theta graphs. -/
theorem theta_mul_theta : Diagram.theta.cls R * Diagram.theta.cls R = twoThetas.cls R := by
  have h : (Diagram.theta.closedSum Diagram.theta).relabel finSumFinEquiv = twoThetas := by
    apply Diagram.ext
    decide
  rw [cls_mul_cls, ← h, Diagram.cls_relabel]

/-- The colouring of two disjoint theta graphs that gives the half-edges of the vertices `0` and
`2` the colours `0, 1, 2`. -/
def twoThetasColouring : HalfEdge (Fin 4) Empty → Fin 3
  | Sum.inl (v, i) => if v = 0 ∨ v = 2 then i else -i
  | Sum.inr e => e.elim

/-- The weight of two disjoint theta graphs for the Lie algebra of the cross product is
positive. -/
theorem weight_twoThetas_pos (κ : Empty → Fin 3) : 0 < SpaceSanity.weight κ 4 twoThetas := by
  classical
  have hge : ∀ c : HalfEdge (Fin 4) Empty → Fin 3,
      0 ≤ (if IsColouring twoThetas κ c then ∏ v, vertexFactor c v else 0) := by
    intro c
    split_ifs with hc
    · have e1 : vertexFactor c 1 = - vertexFactor c 0 := by
        have h0 : c (Sum.inl (1, 0)) = c (Sum.inl (0, 0)) := hc.1 (Sum.inl (0, 0))
        have h1 : c (Sum.inl (1, 2)) = c (Sum.inl (0, 1)) := hc.1 (Sum.inl (0, 1))
        have h2 : c (Sum.inl (1, 1)) = c (Sum.inl (0, 2)) := hc.1 (Sum.inl (0, 2))
        unfold vertexFactor
        rw [h0, h1, h2, eps_swap_right]
      have e3 : vertexFactor c 3 = - vertexFactor c 2 := by
        have h0 : c (Sum.inl (3, 0)) = c (Sum.inl (2, 0)) := hc.1 (Sum.inl (2, 0))
        have h1 : c (Sum.inl (3, 2)) = c (Sum.inl (2, 1)) := hc.1 (Sum.inl (2, 1))
        have h2 : c (Sum.inl (3, 1)) = c (Sum.inl (2, 2)) := hc.1 (Sum.inl (2, 2))
        unfold vertexFactor
        rw [h0, h1, h2, eps_swap_right]
      have e : ∏ v, vertexFactor c v = (vertexFactor c 0 * vertexFactor c 2) ^ 2 := by
        rw [Fin.prod_univ_four, e1, e3]
        ring
      rw [e]
      exact sq_nonneg _
    · exact le_rfl
  have hc0 : IsColouring twoThetas κ twoThetasColouring := ⟨by decide, fun l => l.elim⟩
  have hlt : 0 < (if IsColouring twoThetas κ twoThetasColouring then
      ∏ v, vertexFactor twoThetasColouring v else 0) := by
    rw [if_pos hc0, Fin.prod_univ_four]
    decide
  have := Finset.sum_lt_sum (fun c _ => hge c) ⟨twoThetasColouring, Finset.mem_univ _, hlt⟩
  rw [Finset.sum_const_zero] at this
  exact this

/-- Example. Over the rationals the square of the theta graph is not zero: the product of two
graphs that do not vanish need not vanish, and the algebra is not its part of degree at most
one. -/
theorem theta_sq_ne_zero : Diagram.theta.cls ℚ * Diagram.theta.cls ℚ ≠ 0 := by
  intro h
  rw [theta_mul_theta] at h
  have h2 := weightHom_cls ℚ (fun e : Empty => e.elim) twoThetas
  rw [h, map_zero] at h2
  have h3 := weight_twoThetas_pos (fun e : Empty => e.elim)
  have h4 : SpaceSanity.weight (fun e : Empty => e.elim) 4 twoThetas = 0 := by
    exact_mod_cast h2.symm
  omega

end ThetaSquare

/-- Property. The degree is additive under the disjoint union: the product of an element of the
part of degree `d` and an element of the part of degree `e` lies in the part of degree
`d + e`. -/
theorem mul_mem_degreePart_add {d e : ℕ} {x y : Space R Empty} (hx : x ∈ degreePart R d)
    (hy : y ∈ degreePart R e) : x * y ∈ degreePart R (d + e) :=
  SetLike.GradedMul.mul_mem hx hy

/-- Property. The parts are a grading of the space of trivalent graphs: every element is, in
exactly one way, a sum of elements of the parts of degrees `0, 1, 2, …`. The parts span the
space because a trivalent graph has an even number of vertices. -/
theorem isInternal_degreePart : DirectSum.IsInternal (degreePart R) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro d
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hker : (⨆ e, ⨆ (_ : e ≠ d), degreePart R e) ≤
        LinearMap.ker (vertexProj R Empty (2 * d)) :=
      iSup₂_le fun e he x hx =>
        LinearMap.mem_ker.2 (vertexProj_of_mem_ne R (by omega : 2 * e ≠ 2 * d) hx)
    rw [← vertexProj_of_mem R (2 * d) hx]
    exact LinearMap.mem_ker.1 (hker hx')
  · have h : ∀ x : Space R Empty, x ∈ ⨆ d, degreePart R d := by
      intro x
      induction x using Space.induction_on with
      | h0 => exact zero_mem _
      | hof n D =>
        have hD := cls_mem_degreePart_card_div_two R D
        rw [Diagram.cls_fin] at hD
        exact Submodule.mem_iSup_of_mem _ hD
      | hadd x y hx hy => exact add_mem hx hy
      | hsmul r x hx => exact Submodule.smul_mem _ r hx
    exact eq_top_iff.2 fun x _ => h x

/-- Non-example. Over the rationals the theta graph, of degree one, lies neither in the part of
degree two nor in the part of degree zero, and its square, of degree two, lies neither in the
part of degree one nor in the part of degree four. -/
theorem theta_notMem_degreePart :
    Diagram.theta.cls ℚ ∉ degreePart ℚ 2 ∧ Diagram.theta.cls ℚ ∉ degreePart ℚ 0 ∧
      Diagram.theta.cls ℚ * Diagram.theta.cls ℚ ∉ degreePart ℚ 1 ∧
      Diagram.theta.cls ℚ * Diagram.theta.cls ℚ ∉ degreePart ℚ 4 :=
  ⟨fun h => SpaceSanity.theta_cls_ne_zero (degreePart_disjoint ℚ (by decide) (theta_mem ℚ) h),
    fun h => SpaceSanity.theta_cls_ne_zero (degreePart_disjoint ℚ (by decide) (theta_mem ℚ) h),
    fun h => theta_sq_ne_zero (degreePart_disjoint ℚ (by decide) (theta_sq_mem ℚ) h),
    fun h => theta_sq_ne_zero (degreePart_disjoint ℚ (by decide) (theta_sq_mem ℚ) h)⟩

/-- Value. Over the rationals the part of degree one is not zero: it contains the theta
graph. -/
theorem degreePart_one_ne_bot : degreePart ℚ 1 ≠ ⊥ := fun h =>
  SpaceSanity.theta_cls_ne_zero ((Submodule.mem_bot ℚ).1 (h ▸ theta_mem ℚ))

section Completed

/-- A graph without legs with `2 * d` trivalent vertices as a formal series of trivalent graphs:
the series whose only term is the class of the graph, at the index `d`, its degree. -/
def graphSeries {V : Type*} [Fintype V] (D : Diagram V Empty) {d : ℕ}
    (hV : Fintype.card V = 2 * d) : Completed R :=
  GradedCompletion.ofHomogeneous (degreePart R) d ⟨D.cls R, cls_mem_degreePart R D hV⟩

/-- The theta graph as a formal series: its only term is at the index one, its degree. -/
def thetaSeries : Completed R := graphSeries R Diagram.theta (d := 1) rfl

/-- Value. The term of a graph, read as a formal series, at the index given by its degree is the
class of the graph, and its other terms vanish. -/
theorem component_graphSeries {V : Type*} [Fintype V] (D : Diagram V Empty) {d : ℕ}
    (hV : Fintype.card V = 2 * d) (e : ℕ) :
    GradedCompletion.component (degreePart R) e (graphSeries R D hV) =
      if e = d then D.cls R else 0 :=
  GradedCompletion.component_ofHomogeneous _ _ _

/-- Value. In the completed algebra the product of two graphs is their disjoint union, and the
degrees add up. -/
theorem graphSeries_mul {V W : Type*} [Fintype V] [Fintype W] (D : Diagram V Empty)
    (E : Diagram W Empty) {d e : ℕ} (hV : Fintype.card V = 2 * d)
    (hW : Fintype.card W = 2 * e) :
    graphSeries R D hV * graphSeries R E hW =
      graphSeries R (D.closedSum E) (d := d + e)
        (by rw [Fintype.card_sum, hV, hW, Nat.mul_add]) := by
  apply Subtype.ext
  change PowerSeries.monomial d (D.cls R) * PowerSeries.monomial e (E.cls R) =
    PowerSeries.monomial (d + e) ((D.closedSum E).cls R)
  rw [PowerSeries.monomial_mul_monomial, cls_mul_cls]

/-- Value. The unit of the completed algebra is the empty graph. -/
theorem graphSeries_nil :
    graphSeries R (Diagram.nil (Fin 0) Empty) (d := 0) (by simp) = 1 := by
  apply Subtype.ext
  change PowerSeries.monomial 0 ((Diagram.nil (Fin 0) Empty).cls R) = 1
  rw [PowerSeries.monomial_zero_eq_C_apply, ← one_def, map_one]

/-- Property. The completed algebra is commutative. -/
theorem completed_mul_comm (x y : Completed R) : x * y = y * x := mul_comm x y

/-- Property. The product is extended to the formal series term by term: the term of degree `d`
of a product collects the products of the terms of degrees `i` and `j` with `i + j = d`. -/
theorem component_completed_mul (d : ℕ) (x y : Completed R) :
    GradedCompletion.component (degreePart R) d (x * y) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        GradedCompletion.component (degreePart R) p.1 x *
        GradedCompletion.component (degreePart R) p.2 y :=
  GradedCompletion.component_mul d x y

/-- The powers of the theta graph: the disjoint union of `j` theta graphs has degree `j`. -/
theorem theta_pow_mem (j : ℕ) : Diagram.theta.cls R ^ j ∈ degreePart R j := by
  have h := SetLike.pow_mem_graded j (theta_mem R)
  rwa [smul_eq_mul, mul_one] at h

/-- The formal series `1 + θ + θ² + ⋯` of trivalent graphs, in which `θ^j` is the disjoint union
of `j` theta graphs: its term of degree `j` is `θ^j`. -/
def thetaGeometric : Completed R :=
  ⟨PowerSeries.mk fun d => Diagram.theta.cls R ^ d, fun d => by
    rw [PowerSeries.coeff_mk]
    exact theta_pow_mem R d⟩

/-- Value. The terms of the formal series `1 + θ + θ² + ⋯`. -/
theorem component_thetaGeometric (d : ℕ) :
    GradedCompletion.component (degreePart R) d (thetaGeometric R) = Diagram.theta.cls R ^ d :=
  PowerSeries.coeff_mk d fun d => Diagram.theta.cls R ^ d

/-- Multiplying a formal series by the theta graph moves its terms up by one degree. -/
theorem component_theta_mul (d : ℕ) (x : Completed R) :
    GradedCompletion.component (degreePart R) d (thetaSeries R * x) =
      if 1 ≤ d then Diagram.theta.cls R * GradedCompletion.component (degreePart R) (d - 1) x
      else 0 := by
  have hm : PowerSeries.monomial 1 (Diagram.theta.cls R) =
      PowerSeries.C (Diagram.theta.cls R) * PowerSeries.X ^ 1 := by
    rw [PowerSeries.X_pow_eq, ← PowerSeries.monomial_zero_eq_C_apply,
      PowerSeries.monomial_mul_monomial, zero_add, mul_one]
  change PowerSeries.coeff d (PowerSeries.monomial 1 (Diagram.theta.cls R) *
    (x : PowerSeries (Space R Empty))) = _
  rw [hm, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rfl
  · rw [mul_zero]

/-- Example. An infinite formal sum is an element of the completed algebra, and the product of
formal series collects the terms of equal degree: the series `1 + θ + θ² + ⋯` is the inverse of
`1 - θ`. -/
theorem one_sub_theta_mul_thetaGeometric :
    (1 - thetaSeries R) * thetaGeometric R = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [sub_mul, one_mul, map_sub, component_theta_mul, GradedCompletion.component_one]
  rcases d with _ | e
  · rw [component_thetaGeometric, if_neg (by omega), sub_zero, if_pos rfl, pow_zero]
  · rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel, component_thetaGeometric,
      component_thetaGeometric, pow_succ', sub_self]

/-- Example. The power series `1 - θ X`, the unit minus the theta graph at the index one, has an
inverse in the completed algebra: the formal series `1 + θ + θ² + ⋯`, which is not a finite
sum. -/
theorem exists_mul_one_sub_theta :
    ∃ x : Completed R, (x : PowerSeries (Space R Empty)) *
      (1 - PowerSeries.monomial 1 (Diagram.theta.cls R)) = 1 :=
  ⟨thetaGeometric R, by
    rw [mul_comm]
    exact congrArg Subtype.val (one_sub_theta_mul_thetaGeometric R)⟩

/-- Value. The theta graph, with two vertices, is a formal series of graphs at the index one: the
index of a term is its degree, half its number of vertices. -/
theorem monomial_theta_mem :
    PowerSeries.monomial 1 (Diagram.theta.cls R) ∈ Completed R :=
  (thetaSeries R).2

/-- Non-example. Over the rationals the theta graph is not a formal series of graphs at the
index two, the number of its vertices: the term of index two of a series has degree two, that
is, four vertices. -/
theorem monomial_two_theta_notMem :
    PowerSeries.monomial 2 (Diagram.theta.cls ℚ) ∉ Completed ℚ := fun h => by
  have h2 := h 2
  rw [PowerSeries.coeff_monomial_same] at h2
  exact SpaceSanity.theta_cls_ne_zero (degreePart_disjoint ℚ (by decide) (theta_mem ℚ) h2)

/-- Value. Over the rationals, the coefficients of the source, the series `1 + θ + θ² + ⋯` is not
cut off after the degree one: its term of degree two, the disjoint union of two theta graphs,
does not vanish. -/
theorem component_two_thetaGeometric_ne_zero :
    GradedCompletion.component (degreePart ℚ) 2 (thetaGeometric ℚ) ≠ 0 := by
  rw [component_thetaGeometric, pow_two]
  exact theta_sq_ne_zero

/-- Non-example. A term of index `d` of a formal series of graphs is a combination of graphs of
degree `d`: over the rationals the power series whose constant term is the theta graph, which
has degree one, is not an element of the completed algebra. -/
theorem C_theta_notMem : PowerSeries.C (Diagram.theta.cls ℚ) ∉ Completed ℚ := fun h => by
  have h0 := h 0
  rw [PowerSeries.coeff_zero_C] at h0
  exact SpaceSanity.theta_cls_ne_zero (degreePart_disjoint ℚ (by decide) (theta_mem ℚ) h0)

/-- A formal series cut after its terms of degree at most `n`, as an element of the truncated
algebra `A(∅)/D_{>n}`. -/
def truncate (n : ℕ) (x : Completed R) : Truncated R n :=
  Truncated.mk R n (∑ j ∈ Finset.range (n + 1), GradedCompletion.component (degreePart R) j x)

/-- Value. Cutting a graph of degree at most `n`, read as a formal series, gives its class in
`A(∅)/D_{>n}`. -/
theorem truncate_graphSeries (n : ℕ) {V : Type*} [Fintype V] (D : Diagram V Empty) {d : ℕ}
    (hV : Fintype.card V = 2 * d) (hd : d ≤ n) :
    truncate R n (graphSeries R D hV) = Truncated.mk R n (D.cls R) := by
  unfold truncate
  rw [Finset.sum_eq_single d]
  · rw [component_graphSeries, if_pos rfl]
  · intro j _ hj
    rw [component_graphSeries, if_neg hj]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Value. Cutting the unit series gives the unit of `A(∅)/D_{>n}`. -/
theorem truncate_one (n : ℕ) : truncate R n 1 = 1 := by
  rw [← graphSeries_nil, truncate_graphSeries R n _ _ (Nat.zero_le n), ← one_def, map_one]

/-- The part with `j` vertices of a formal series cut after its terms of degree at most `N` is
its term of degree `j / 2` if `j` is even and `j / 2 ≤ N`, and zero if `j` is odd. -/
theorem vertexProj_sum_component {N : ℕ} (j : ℕ) (hj : j / 2 ≤ N) (x : Completed R) :
    vertexProj R Empty j
        (∑ i ∈ Finset.range (N + 1), GradedCompletion.component (degreePart R) i x) =
      if Even j then GradedCompletion.component (degreePart R) (j / 2) x else 0 := by
  rw [map_sum]
  split_ifs with he
  · rw [Finset.sum_eq_single (j / 2)]
    · have hmem : GradedCompletion.component (degreePart R) (j / 2) x ∈
          trivalentPart R Empty (2 * (j / 2)) :=
        GradedCompletion.component_mem (𝒜 := degreePart R) (j / 2) x
      rw [Nat.two_mul_div_two_of_even he] at hmem
      exact vertexProj_of_mem R j hmem
    · intro i _ hij
      exact vertexProj_of_mem_ne R (by omega) (GradedCompletion.component_mem i x)
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · refine Finset.sum_eq_zero fun i _ => ?_
    refine vertexProj_of_mem_ne R ?_ (GradedCompletion.component_mem i x)
    intro h
    exact he (h ▸ even_two_mul i)

/-- Property. A formal series vanishes in `A(∅)/D_{>n}` exactly when it has no term of degree at
most `n`. -/
theorem truncate_eq_zero_iff (n : ℕ) (x : Completed R) :
    truncate R n x = 0 ↔ x ∈ GradedCompletion.degreeGE (degreePart R) (n + 1) := by
  unfold truncate
  rw [mk_eq_zero_iff, GradedCompletion.mem_degreeGE]
  constructor
  · intro h d hd
    have h2 := h (2 * d) (by omega)
    rwa [vertexProj_sum_component R (2 * d) (by omega) x, if_pos (even_two_mul d),
      Nat.mul_div_cancel_left d Nat.two_pos] at h2
  · intro h j hj
    rw [vertexProj_sum_component R j (by omega) x]
    split_ifs
    · exact h (j / 2) (by omega)
    · rfl

/-- Property. Cutting formal series after the degree `n` is multiplicative: the product of formal
series induces the product of the truncated algebra `A(∅)/D_{>n}`, the disjoint union. -/
theorem truncate_mul (n : ℕ) (x y : Completed R) :
    truncate R n (x * y) = truncate R n x * truncate R n y := by
  unfold truncate
  rw [← map_mul, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  intro j hj
  rw [map_sub, sub_eq_zero, vertexProj_sum_component R j (by omega), Finset.sum_mul_sum, map_sum]
  simp_rw [map_sum]
  rw [← Finset.sum_product']
  have hterm : ∀ p : ℕ × ℕ, vertexProj R Empty j
      (GradedCompletion.component (degreePart R) p.1 x *
        GradedCompletion.component (degreePart R) p.2 y) =
      if 2 * (p.1 + p.2) = j then GradedCompletion.component (degreePart R) p.1 x *
        GradedCompletion.component (degreePart R) p.2 y else 0 := by
    intro p
    have hmem := mul_mem_degreePart R (GradedCompletion.component_mem p.1 x)
      (GradedCompletion.component_mem p.2 y)
    split_ifs with h
    · exact vertexProj_of_mem R j (h ▸ hmem)
    · exact vertexProj_of_mem_ne R h hmem
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  split_ifs with he
  · rw [GradedCompletion.component_mul]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    have := Nat.two_mul_div_two_of_even he
    omega
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    exact absurd ((Finset.mem_filter.1 hp).2 ▸ even_two_mul (p.1 + p.2)) he

end Completed


/-! ### The empty 1-manifold -/

section EmptySupport

variable (R : Type*) [CommRing R] (closed : Empty → Bool)

/-- The map from trivalent graphs to the diagrams with the empty support. -/
private def toSupport : Space R Empty →ₗ[R] SupportSpace R closed :=
  Space.lift (fun n G => SupportSpace.of R closed (ListedDiagram.ofClosed Empty G))
    (fun n G e => SupportSpace.of_iso
      (D := ListedDiagram.ofClosed Empty G) (E := ListedDiagram.ofClosed Empty (G.relabel e))
      ⟨e, Equiv.refl _, rfl, fun x => x.elim⟩)
    (fun n G v i j hij => SupportSpace.of_swapSlots (ListedDiagram.ofClosed Empty G) v hij)
    (fun n G v w hvw h => SupportSpace.of_ihx_add (ListedDiagram.ofClosed Empty G) hvw h)

/-- The diagram with the empty support of a trivalent graph. -/
private theorem toSupport_of (n : ℕ) (G : Diagram (Fin n) Empty) :
    toSupport R closed (Space.of R n G) =
      SupportSpace.of R closed (ListedDiagram.ofClosed Empty G) :=
  Space.lift_of _ _ _ _ n G

/-- With the empty support every diagram is one without univalent vertices on its trivalent
graph. -/
private theorem toSupport_toClosed (a : SupportSpace R closed) :
    toSupport R closed (SupportSpace.toClosed a) = a := by
  induction a using SupportSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul r a ha => simp [ha]
  | hof D =>
    have hL : IsEmpty D.L := ⟨fun l => (D.legs_cover l).choose.elim⟩
    rw [SupportSpace.toClosed_of, SupportSpace.closedClass_eq D hL, Diagram.cls,
      toSupport_of]
    refine SupportSpace.of_iso
      ⟨Fintype.equivFin D.V, @Equiv.equivEmpty D.L hL, ?_, fun x => x.elim⟩
    rw [Diagram.relabel, Diagram.relabelLegs, Diagram.map_map]
    show Diagram.map _ D.graph = Diagram.map _ D.graph
    congr 1
    ext a
    rcases a with ⟨v, i⟩ | l
    · rfl
    · exact (hL.false l).elim

/-- Property. For the empty 1-manifold the space `A(X; R)` of diagrams on `X` is the space of
trivalent graphs, and its part of degree `d` is the part of degree `d` of the trivalent graphs:
the notion is the case `X = ∅` of the general one. -/
theorem exists_equiv_supportSpace_degreePart :
    ∃ e : SupportSpace R closed ≃ₗ[R] Space R Empty,
      ∀ d, (SupportSpace.degreePart R closed d).map e.toLinearMap = degreePart R d := by
  have hto : ∀ n (G : Diagram (Fin n) Empty),
      SupportSpace.toClosed (toSupport R closed (Space.of R n G)) = Space.of R n G := by
    intro n G
    rw [toSupport_of, SupportSpace.toClosed_of_ofClosed, Diagram.cls_fin]
  refine ⟨LinearEquiv.ofLinearMap SupportSpace.toClosed (toSupport R closed)
    (Space.hom_ext hto) (LinearMap.ext (toSupport_toClosed R closed)), fun d => le_antisymm ?_ ?_⟩
  · rw [Submodule.map_le_iff_le_comap, SupportSpace.degreePart, Submodule.span_le]
    rintro _ ⟨D, rfl, rfl⟩
    have hL : IsEmpty D.L := ⟨fun l => (D.legs_cover l).choose.elim⟩
    have hL0 : Fintype.card D.L = 0 := Fintype.card_eq_zero
    show SupportSpace.toClosed (SupportSpace.of R closed D) ∈ degreePart R D.degree
    rw [SupportSpace.toClosed_of, SupportSpace.closedClass_eq D hL, ListedDiagram.degree, hL0,
      Nat.add_zero]
    exact cls_mem_degreePart_card_div_two R _
  · rw [degreePart, trivalentPart, Submodule.span_le]
    rintro _ ⟨G, rfl⟩
    refine ⟨toSupport R closed (Space.of R (2 * d) G), ?_, hto _ G⟩
    rw [toSupport_of]
    refine Submodule.subset_span ⟨ListedDiagram.ofClosed Empty G, ?_, rfl⟩
    show (Fintype.card (Fin (2 * d)) + Fintype.card Empty) / 2 = d
    rw [Fintype.card_fin, Fintype.card_empty]
    omega

end EmptySupport

/-! ### The algebra of Jacobi diagrams without skeleton and labels -/

section JacobiAlgebra

open JacobiDiagram

private theorem lift_graph_rel ⦃x y : FreeAlgebra R (JacobiDiagram (.twist 0) Empty)⦄
    (h : AlgRel R Empty x y) :
    FreeAlgebra.lift R (fun D => D.graph.cls R) x =
      FreeAlgebra.lift R (fun D => D.graph.cls R) y := by
  cases h with
  | union h =>
    rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      cls_mul_cls]
    exact h.cls_graph R
  | empty h =>
    rw [FreeAlgebra.lift_ι_apply, map_one, one_def]
    exact cls_graph_of_ends_eq_empty R h
  | relator h =>
    rw [map_zero]
    cases h with
    | iso h =>
      simp only [map_sub, Finsupp.linearCombination_single, one_smul, FreeAlgebra.lift_ι_apply]
      rw [h.cls_graph_eq R, sub_self]
    | as _ h =>
      simp only [map_add, Finsupp.linearCombination_single, one_smul, FreeAlgebra.lift_ι_apply]
      rw [h.cls_graph_eq R, add_neg_cancel]
    | ihx _ h =>
      simp only [map_add, Finsupp.linearCombination_single, one_smul, FreeAlgebra.lift_ι_apply]
      exact h.cls_graph_add R
    | stu h =>
      obtain ⟨_, j, _⟩ := h
      exact j.elim (fun i => i.elim0) fun i => i.elim0

/-- The graph of a diagram without skeleton and labels, as a map of algebras. -/
private def ofJacobiAlgebra : JacobiAlgebra R Empty →ₐ[R] Space R Empty :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun D => D.graph.cls R, lift_graph_rel R⟩

private theorem ofJacobiAlgebra_ofDiagram (D : JacobiDiagram (.twist 0) Empty) :
    ofJacobiAlgebra R (JacobiAlgebra.ofDiagram R D) = D.graph.cls R := by
  rw [ofJacobiAlgebra, JacobiAlgebra.ofDiagram, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The diagram of a trivalent graph, as a map of algebras. -/
private def toJacobiAlgebra : Space R Empty →ₐ[R] JacobiAlgebra R Empty :=
  AlgHom.ofLinearMap (JacobiAlgebra.ofTrivalentSpace R)
    (by
      rw [one_def, JacobiAlgebra.ofTrivalentSpace_cls R Fin.valEmbedding, ← map_one
        (RingQuot.mkAlgHom R (AlgRel R Empty))]
      refine RingQuot.mkAlgHom_rel R
        (AlgRel.empty (Finset.eq_empty_of_forall_notMem fun e he => ?_))
      obtain ⟨⟨v, _⟩ | l, -⟩ := (mem_ofTrivalent _ _).1 he
      · exact v.elim0
      · exact l.elim)
    fun x y => by
      induction x using Space.induction_on with
      | h0 => simp
      | hadd x x' hx hx' => simp only [map_add, add_mul, hx, hx']
      | hsmul r x hx => simp only [map_smul, smul_mul_assoc, hx]
      | hof n D =>
        induction y using Space.induction_on with
        | h0 => simp
        | hadd y y' hy hy' => simp only [map_add, mul_add, hy, hy']
        | hsmul r y hy => simp only [map_smul, mul_smul_comm, hy]
        | hof m E =>
          rw [← Diagram.cls_fin, ← Diagram.cls_fin (R := R) m E, cls_mul_cls]
          exact JacobiAlgebra.ofTrivalentSpace_cls_unionClosed R D E

/-- Property. The algebra of trivalent graphs is the algebra `JacobiAlgebra R Empty` of Jacobi
diagrams without skeleton and labels, whose half-edges are numbered: a diagram goes to its graph, a
diagram of degree `d` to an element of degree `d`, and the ideal of the diagrams of degree at least
`n + 1` to the ideal of the graphs of degree greater than `n`. -/
theorem exists_algEquiv_jacobiAlgebra :
    ∃ e : JacobiAlgebra R Empty ≃ₐ[R] Space R Empty,
      (∀ D : JacobiDiagram (.twist 0) Empty,
        e (JacobiAlgebra.ofDiagram R D) = D.graph.cls R ∧ D.graph.cls R ∈ degreePart R D.degree) ∧
      ∀ n, (JacobiAlgebra.degreeIdeal R Empty (n + 1)).map e = degreeGT R n := by
  have hcls : ∀ {n : ℕ} (G : Diagram (Fin n) Empty), ofJacobiAlgebra R
      (JacobiAlgebra.ofDiagram R (ofTrivalent Fin.valEmbedding G)) = Space.of R n G := by
    intro n G
    rw [ofJacobiAlgebra_ofDiagram, graph_ofTrivalent, Diagram.cls_relabel, Diagram.cls_fin]
  have h1 : (ofJacobiAlgebra R).comp (toJacobiAlgebra R) = AlgHom.id R _ := by
    refine AlgHom.toLinearMap_injective (Space.hom_ext fun n G => ?_)
    refine (congrArg (ofJacobiAlgebra R) ?_).trans (hcls G)
    rw [← Diagram.cls_fin]
    exact JacobiAlgebra.ofTrivalentSpace_cls R _ G
  have h2 : (toJacobiAlgebra R).comp (ofJacobiAlgebra R) = AlgHom.id R _ := by
    refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun D => ?_))
    exact (congrArg (toJacobiAlgebra R) (ofJacobiAlgebra_ofDiagram R D)).trans
      (JacobiAlgebra.ofTrivalentSpace_cls_graph R D)
  refine ⟨AlgEquiv.ofAlgHom (ofJacobiAlgebra R) (toJacobiAlgebra R) h1 h2,
    fun D => ⟨ofJacobiAlgebra_ofDiagram R D, ?_⟩, fun n => ?_⟩
  · rw [degree_eq_card_vertex]
    exact cls_mem_degreePart_card_div_two R D.graph
  · rw [JacobiAlgebra.degreeIdeal, Ideal.map_span, ← Set.image_comp, degreeGT, vertexGT]
    congr 1
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      rw [Set.mem_ofPred_eq, degree_eq_card_vertex] at hD
      exact ⟨_, by omega, _, ofJacobiAlgebra_ofDiagram R D⟩
    · rintro ⟨m, hm, G, rfl⟩
      refine ⟨ofTrivalent Fin.valEmbedding G, ?_, hcls G⟩
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | h
      · rw [Set.mem_ofPred_eq, degree_ofTrivalent, Fintype.card_fin]
        omega
      · exact ((isEmpty_diagram_of_odd h).false G).elim

/-- Property. The completed algebra is the completion `VacuumJacobiAlgebra R` of the algebra of
Jacobi diagrams without skeleton and labels by the degree: the formal series of the graph of a
diagram goes to the class of the diagram. -/
theorem exists_algEquiv_vacuumJacobiAlgebra :
    ∃ e : Completed R ≃ₐ[R] VacuumJacobiAlgebra R,
      ∀ (D : JacobiDiagram (.twist 0) Empty) (d : ℕ) (hd : Fintype.card D.Vertex = 2 * d),
        e (graphSeries R D.graph hd) =
          JacobiAlgebra.toCompletion R Empty (JacobiAlgebra.ofDiagram R D) := by
  obtain ⟨e₀, he₀, hI⟩ := exists_algEquiv_jacobiAlgebra R
  let I := JacobiAlgebra.degreeIdeal R Empty
  have hmem : ∀ n x, e₀.symm x ∈ I (n + 1) ↔ Truncated.mk R n x = 0 := fun n x => by
    refine Iff.trans ?_ Ideal.Quotient.eq_zero_iff_mem.symm
    rw [← hI]
    exact ⟨fun h => e₀.apply_symm_apply x ▸ Ideal.mem_map_of_mem e₀ h, fun h => by
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective e₀ e₀.surjective).1 h
      rwa [e₀.symm_apply_apply]⟩
  have h0 : ∀ x, x ∈ I 0 := fun x => by
    have h1 : (1 : JacobiAlgebra R Empty) ∈ I 0 := by
      refine Ideal.subset_span ⟨ofTrivalent Fin.valEmbedding (Diagram.nil (Fin 0) Empty),
        Nat.zero_le _, e₀.injective ?_⟩
      change e₀ (JacobiAlgebra.ofDiagram R _) = _
      rw [(he₀ _).1, graph_ofTrivalent, Diagram.cls_relabel, map_one, one_def]
    exact (Ideal.eq_top_iff_one _).2 h1 ▸ Submodule.mem_top
  let s (n : ℕ) (x : Completed R) : Space R Empty :=
    ∑ j ∈ Finset.range n, GradedCompletion.component (degreePart R) j x
  have hs : ∀ m n x, m ≤ n → e₀.symm (s n x) - e₀.symm (s m x) ∈ I m := fun m n x hmn => by
    rcases m with _ | k
    · exact h0 _
    rw [← map_sub, hmem, mk_eq_zero_iff]
    intro j hj
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hmn)
    rw [map_sub, vertexProj_sum_component R j (by omega), vertexProj_sum_component R j (by omega),
      sub_self]
  let f (n : ℕ) : Completed R →ₗ[R] JacobiAlgebra R Empty ⧸ I n :=
    (Ideal.Quotient.mkₐ R (I n)).toLinearMap ∘ₗ e₀.symm.toLinearMap ∘ₗ
      ∑ j ∈ Finset.range n, GradedCompletion.component (degreePart R) j
  have hf : ∀ n x, f n x = Ideal.Quotient.mk (I n) (e₀.symm (s n x)) := fun n x => by
    simp [f, s]
  have hzero : ∀ x y : JacobiAlgebra R Empty ⧸ I 0, x = y := fun x y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.2 (h0 _)
  have hone : ∀ n, f n 1 = 1 := fun n => by
    rcases n with _ | n
    · exact hzero _ _
    rw [hf, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, ← map_one e₀.symm, ← map_sub, hmem,
      map_sub, map_one, sub_eq_zero]
    exact truncate_one R n
  have hmul : ∀ n x y, f n (x * y) = f n x * f n y := fun n x y => by
    rcases n with _ | n
    · exact hzero _ _
    rw [hf, hf, hf, ← map_mul, Ideal.Quotient.eq, ← map_mul, ← map_sub, hmem, map_sub, map_mul,
      sub_eq_zero]
    exact truncate_mul R n x y
  let ψ : Completed R →ₐ[R] VacuumJacobiAlgebra R :=
    (AlgHom.pi fun n => AlgHom.ofLinearMap (f n) (hone n) (hmul n)).codRestrict _ fun x m n h => by
      change Ideal.Quotient.factor _ (f n x) = f m x
      rw [hf, hf, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
      exact hs m n x h
  have hψ : ∀ x n, (ψ x : ∀ n, JacobiAlgebra R Empty ⧸ I n) n = f n x := fun _ _ => rfl
  refine ⟨AlgEquiv.ofBijective ψ ⟨?_, fun y => ?_⟩, fun D d hd => ?_⟩
  · refine (injective_iff_map_eq_zero ψ).2 fun x hx => GradedCompletion.ext fun d => ?_
    have h1 : f (d + 1) x = 0 := by rw [← hψ, hx]; rfl
    rw [hf, Ideal.Quotient.eq_zero_iff_mem, hmem] at h1
    exact GradedCompletion.mem_degreeGE.1 ((truncate_eq_zero_iff R d x).1 h1) d (Nat.lt_succ_self d)
  · choose b hb using fun n =>
      Ideal.Quotient.mk_surjective ((y : ∀ n, JacobiAlgebra R Empty ⧸ I n) n)
    refine ⟨GradedCompletion.mk _ fun d =>
      ⟨vertexProj R Empty (2 * d) (e₀ (b (d + 1))), vertexProj_mem R _ _⟩, ?_⟩
    refine Subtype.ext (funext fun n => ?_)
    rcases n with _ | n
    · exact hzero _ _
    rw [hψ, hf, ← hb, Ideal.Quotient.eq, ← e₀.symm_apply_apply (b (n + 1)), ← map_sub, hmem,
      mk_eq_zero_iff]
    intro j hj
    rw [map_sub, vertexProj_sum_component R j (by omega), sub_eq_zero]
    split_ifs with he
    · have h1 := y.2 (j / 2 + 1) (n + 1) (by omega)
      rw [← hb, ← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← e₀.symm_apply_apply (_ - _),
        hmem, mk_eq_zero_iff] at h1
      have h2 := h1 j (Nat.two_mul_div_two_of_even he).ge
      rw [map_sub, map_sub, sub_eq_zero] at h2
      rw [h2, GradedCompletion.component_mk]
      exact congrArg (fun i => vertexProj R Empty i _) (Nat.two_mul_div_two_of_even he)
    · have h1 := vertexProj_mem R j (e₀ (b (n + 1)))
      rw [trivalentPart_eq_bot_of_odd R (Nat.not_even_iff_odd.1 he), Submodule.mem_bot] at h1
      exact h1.symm
  · refine Subtype.ext (funext fun n => ?_)
    rcases n with _ | n
    · exact hzero _ _
    refine (hf _ _).trans (Ideal.Quotient.eq.2 ?_)
    rw [← e₀.symm_apply_apply (JacobiAlgebra.ofDiagram R D), (he₀ D).1, ← map_sub, hmem, map_sub,
      sub_eq_zero]
    rcases le_or_gt d n with h | h
    · exact truncate_graphSeries R n _ hd h
    · rw [mk_eq_zero_of_mem_degreePart R h (cls_mem_degreePart R D.graph hd)]
      exact (truncate_eq_zero_iff R n _).2
        (GradedCompletion.degreeGE_antitone _ h (GradedCompletion.ofHomogeneous_mem_degreeGE _ _))

end JacobiAlgebra

end Jacobi.Space.TruncationSanity

end
