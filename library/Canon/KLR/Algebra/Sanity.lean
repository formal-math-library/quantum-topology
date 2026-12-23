import Canon.KLR.Algebra
import Canon.KLR.Grading
import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KLR.BraidCorrection
import Canon.Lemmas.KLR.DoubleCrossing
import Canon.Lemmas.KLR.DividedDifference
import Canon.Lemmas.KLR.NilHeckeTwoStrands
import Canon.Lemmas.KLR.Spanning
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.List
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.FinCases

/-!
# Tests for Khovanov–Lauda–Rouquier algebras

Tests for the sequences `KLRAlgebra.Seq ν`, the algebra `KLRAlgebra Q ν`, the matrix
`KLRAlgebra.graphDatum G` and the form `KLRAlgebra.graphForm G` of a graph, and the grading
`KLRAlgebra.grading`: the small cases `R(0) = k`, `R(i) = k[x]`, `R(2i)`, the relations (2.16)
of Khovanov and Lauda, the double crossing and the correction of the braid relation for a
matrix `Q` that is not symmetric in its two variables, elements that do not vanish, degrees, and
the finiteness of the homogeneous parts.
-/

namespace KLRAlgebra.AlgebraSanity

universe u v

open Finset

/-! ### Sequences -/

section Sequences

variable {I : Type u}

/-- `Seq(2i + j) = {iij, iji, jii}` has three elements. -/
theorem seq_two_i_plus_j_card : Nat.card (Seq ({0, 0, 1} : Multiset (Fin 2))) = 3 := by
  have h : Seq ({0, 0, 1} : Multiset (Fin 2)) =
      {f : Fin 3 → Fin 2 // (Finset.univ : Finset (Fin 3)).val.map f = {0, 0, 1}} := rfl
  rw [h, Nat.card_eq_fintype_card]
  decide

/-- Each vertex occurs in a sequence of `Seq ν` as often as in `ν`. -/
theorem seq_count_eq [DecidableEq I] (ν : Multiset I) (s : Seq ν) (x : I) :
    (Finset.univ.filter fun a => s.1 a = x).card = ν.count x :=
  Seq.card_filter_eq_count s x

/-- `Seq ν` is Mathlib's `Multiset.lists ν`, the set of all orderings of `ν`: written as lists, its
sequences are the lists with the elements of `ν`. -/
theorem exists_equiv_lists (ν : Multiset I) :
    ∃ e : Seq ν ≃ {l : List I // l ∈ ν.lists}, ∀ s : Seq ν, (e s : List I) = List.ofFn s.1 := by
  have hmem (s : Seq ν) : List.ofFn s.1 ∈ ν.lists := by
    rw [Multiset.mem_lists_iff]
    exact s.2.symm.trans (Fin.univ_val_map s.1)
  refine ⟨Equiv.ofBijective (fun s => ⟨List.ofFn s.1, hmem s⟩) ⟨fun s t h => ?_, fun l => ?_⟩,
    fun _ => rfl⟩
  · exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  · obtain ⟨l, hl⟩ := l
    rw [Multiset.mem_lists_iff] at hl
    subst hl
    exact ⟨⟨l.get, (Fin.univ_val_map _).trans (congrArg _ (List.ofFn_get l))⟩,
      Subtype.ext (List.ofFn_get l)⟩

/-- In a sequence of `Seq(2i + j)` the vertex `i` occurs twice. -/
theorem seq_two_i_plus_j_count :
    ∀ s : Seq ({0, 0, 1} : Multiset (Fin 2)), (Finset.univ.filter fun a => s.1 a = 0).card = 2 :=
  fun s => Seq.card_filter_eq_count s 0

/-- The sequence `iii` is not in `Seq(2i + j)`. -/
theorem seq_two_i_plus_j_not_const :
    ∀ s : Seq ({0, 0, 1} : Multiset (Fin 2)), ¬ ∀ a, s.1 a = 0 := by
  intro s hs
  have h := Seq.card_filter_eq_count s 1
  have h2 : (Finset.univ.filter fun a => s a = 1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun a _ ha => by
      have := hs a
      exact absurd (ha.symm.trans this) (by decide)
  rw [h2] at h
  exact absurd h (by decide)

/-- The sequences `iij`, `iji`, `jii` belong to `Seq(2i + j)`. -/
theorem seq_two_i_plus_j_mem :
    (∃ s : Seq ({0, 0, 1} : Multiset (Fin 2)), s.1 = ![0, 0, 1]) ∧
    (∃ s : Seq ({0, 0, 1} : Multiset (Fin 2)), s.1 = ![0, 1, 0]) ∧
    ∃ s : Seq ({0, 0, 1} : Multiset (Fin 2)), s.1 = ![1, 0, 0] :=
  ⟨⟨⟨![0, 0, 1], by decide⟩, rfl⟩, ⟨⟨![0, 1, 0], by decide⟩, rfl⟩, ⟨⟨![1, 0, 0], by decide⟩, rfl⟩⟩

/-- There is a sequence of every content. -/
theorem seq_nonempty (ν : Multiset I) : Nonempty (Seq ν) := Seq.nonempty ν

/-- There is exactly one sequence of content `0`, the empty one. -/
theorem seq_zero_card : Nat.card (Seq (0 : Multiset I)) = 1 := by
  have : Subsingleton (Seq (0 : Multiset I)) :=
    Seq.subsingleton_of_forall_eq fun x hx => absurd hx (Multiset.notMem_zero x)
  have : Nonempty (Seq (0 : Multiset I)) := Seq.nonempty 0
  exact Nat.card_unique

/-- `Seq(m i)` has at most one element: with `seq_nonempty`, it is the one sequence
`i i … i`. -/
theorem seq_replicate_subsingleton (m : ℕ) (i : I) :
    Subsingleton (Seq (Multiset.replicate m i)) :=
  Seq.subsingleton_of_forall_eq fun _ hx _ hy =>
    (Multiset.eq_of_mem_replicate hx).trans (Multiset.eq_of_mem_replicate hy).symm

/-- The right strand of the `a`-th pair of neighbours is the strand `a + 1`. -/
theorem hi_val_eq (n : ℕ) (a : Fin (n - 1)) : (hi a).1 = a.1 + 1 := rfl

/-- The left strand of the `a`-th pair of neighbours is the strand `a`. -/
theorem lo_val_eq (n : ℕ) (a : Fin (n - 1)) : (lo a).1 = a.1 := rfl

/-- The transposition `s_a` exchanges the entries at `a` and `a + 1`. -/
theorem swap_exchanges (ν : Multiset I) (a : Fin (Multiset.card ν - 1)) (s : Seq ν) :
    (s.swap a).1 (lo a) = s.1 (hi a) ∧ (s.swap a).1 (hi a) = s.1 (lo a) :=
  ⟨Seq.swap_apply_lo a s, Seq.swap_apply_hi a s⟩

/-- The transposition `s_a` is an involution of `Seq ν`. -/
theorem swap_involutive (ν : Multiset I) (a : Fin (Multiset.card ν - 1)) (s : Seq ν) :
    (s.swap a).swap a = s := Seq.swap_swap a s

/-- The second transposition sends `iij` to `iji`. -/
theorem swap_iij :
    ∀ s : Seq ({0, 0, 1} : Multiset (Fin 2)), s.1 = ![0, 0, 1] →
      (s.swap ⟨1, by decide⟩).1 = ![0, 1, 0] := by
  intro s hs
  have h1 : (s.swap ⟨1, by decide⟩).1 =
      s.1 ∘ Equiv.swap (lo ⟨1, by decide⟩) (hi ⟨1, by decide⟩) := rfl
  rw [h1, hs]
  funext c
  have hc : ∀ c : Fin 3, (![0, 0, 1] ∘ Equiv.swap (lo (n := 3) ⟨1, by decide⟩)
      (hi (n := 3) ⟨1, by decide⟩)) c = (![0, 1, 0] : Fin 3 → Fin 2) c := by decide
  exact hc c

end Sequences

/-! ### The algebra -/

section Algebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- `1_i` is an idempotent. -/
theorem idem_idempotent (i : Seq ν) : idem Q i * idem Q i = idem Q i := idem_mul_idem Q i

/-- The idempotents `1_i`, `1_j` are orthogonal for `i ≠ j`. -/
theorem idem_orthogonal (i j : Seq ν) (h : i ≠ j) : idem Q i * idem Q j = 0 :=
  idem_mul_idem_of_ne Q h

/-- `1 = ∑_i 1_i`. -/
theorem finsum_idem_eq_one : ∑ᶠ i : Seq ν, idem Q i = 1 := finsum_idem Q

/-- `x_{a,i}` lies in `1_i R(ν) 1_i`. -/
theorem dot_corner (a : Fin (Multiset.card ν)) (i : Seq ν) :
    idem Q i * dot Q a i = dot Q a i ∧ dot Q a i * idem Q i = dot Q a i :=
  ⟨idem_mul_dot Q a i, dot_mul_idem Q a i⟩

/-- `τ_{a,i}` lies in `1_{s_a i} R(ν) 1_i`. -/
theorem cross_corner (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    idem Q (i.swap a) * cross Q a i = cross Q a i ∧ cross Q a i * idem Q i = cross Q a i :=
  ⟨idem_mul_cross Q a i, cross_mul_idem Q a i⟩

/-- Dots commute. -/
theorem dot_comm (a b : Fin (Multiset.card ν)) (i : Seq ν) :
    dot Q a i * dot Q b i = dot Q b i * dot Q a i := dot_mul_dot_comm Q a b i

/-- The nilHecke relations (2.5), (2.6) on two strands of the same colour:
`τ x_a - x_{a+1} τ = 1 = x_a τ - τ x_{a+1}`. -/
theorem nilHecke_relations (a : Fin (Multiset.card ν - 1)) (i : Seq ν)
    (h : i.1 (lo a) = i.1 (hi a)) :
    cross Q a i * dot Q (lo a) i = dot Q (hi a) i * cross Q a i + idem Q i ∧
    cross Q a i * dot Q (hi a) i + idem Q i = dot Q (lo a) i * cross Q a i :=
  ⟨cross_mul_dot_lo_of_eq Q h, cross_mul_dot_hi_of_eq Q h⟩

/-- A double crossing of strands of the same colour is zero, relation (2.3). -/
theorem cross_sq_same_colour (a : Fin (Multiset.card ν - 1)) (i : Seq ν)
    (h : i.1 (lo a) = i.1 (hi a)) : cross Q a (i.swap a) * cross Q a i = 0 :=
  cross_mul_cross_of_eq Q h

/-- A dot slides through a crossing of strands of different colours, relation (2.4). -/
theorem dot_slide (a : Fin (Multiset.card ν - 1)) (i : Seq ν) (h : i.1 (lo a) ≠ i.1 (hi a)) :
    cross Q a i * dot Q (lo a) i = dot Q (hi a) (i.swap a) * cross Q a i ∧
    cross Q a i * dot Q (hi a) i = dot Q (lo a) (i.swap a) * cross Q a i :=
  ⟨cross_mul_dot_lo_of_ne Q h, cross_mul_dot_hi_of_ne Q h⟩

/-- A dot slides through a crossing of two other strands: `τ_a x_b = x_b τ_a` for
`b ≠ a, a + 1`, whatever the colours. -/
theorem dot_slide_far (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν)) (i : Seq ν)
    (h1 : b ≠ lo a) (h2 : b ≠ hi a) :
    cross Q a i * dot Q b i = dot Q b (i.swap a) * cross Q a i :=
  cross_mul_dot_far Q i h1 h2

/-- Distant crossings commute. -/
theorem cross_far_comm (a b : Fin (Multiset.card ν - 1)) (i : Seq ν) (h : a.1 + 1 < b.1) :
    cross Q a (i.swap b) * cross Q b i = cross Q b (i.swap a) * cross Q a i :=
  cross_mul_cross_far Q i h

/-- The braid relation (2.7), unless the outer strands have the same colour and the middle one
another. -/
theorem braid_relation (a b : Fin (Multiset.card ν - 1)) (i : Seq ν) (hab : b.1 = a.1 + 1)
    (h : ¬ (i.1 (lo a) = i.1 (hi b) ∧ i.1 (lo a) ≠ i.1 (hi a))) :
    cross Q a ((i.swap a).swap b) * cross Q b (i.swap a) * cross Q a i =
      cross Q b ((i.swap b).swap a) * cross Q a (i.swap b) * cross Q b i :=
  braid Q i hab h

/-- `R(0) = k`: the structure map of `R(0)` is bijective. -/
theorem zero_eq_base : Function.Bijective (algebraMap k (KLRAlgebra Q (0 : Multiset I))) :=
  algebraMap_zero_bijective Q

/-- `R(i) = k[x]`: evaluation of polynomials at the dot `x_{1,i}` is bijective. -/
theorem single_eq_polynomial (i : I) (a : Fin (Multiset.card ({i} : Multiset I)))
    (s : Seq ({i} : Multiset I)) :
    Function.Bijective (Polynomial.aeval (dot Q a s) : Polynomial k → KLRAlgebra Q {i}) :=
  aeval_dot_bijective Q i a s

/-- In `R(2i)` the idempotent `1_{ii}` and the crossing are not zero. -/
theorem pair_ne_zero [Nontrivial k] (i : I) (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    (s : Seq ({i, i} : Multiset I)) : idem Q s ≠ 0 ∧ cross Q a s ≠ 0 :=
  ⟨idem_pair_ne_zero Q i s, cross_pair_ne_zero Q i a s⟩

/-- In the nilHecke ring `R(i + i)` every element is a combination of the elements `x₁^m x₂^n` and
`x₁^m x₂^n τ`. -/
theorem pair_mem_span (i : I) (a : Fin (Multiset.card (({i} : Multiset I) + {i}) - 1))
    (s : Seq (({i} : Multiset I) + {i})) (y : KLRAlgebra Q (({i} : Multiset I) + {i})) :
    y ∈ Submodule.span k {z | ∃ m n : ℕ, z = dot Q (lo a) s ^ m * dot Q (hi a) s ^ n ∨
      z = dot Q (lo a) s ^ m * dot Q (hi a) s ^ n * cross Q a s} := by
  obtain ⟨f, g, hy⟩ := exists_dotPairHom_add_mul_crossSum Q i y
  have hmon : ∀ (m : Unit ⊕ Unit →₀ ℕ) (c : k), dotPairHom Q i (MvPolynomial.monomial m c) =
      c • (dot Q (lo a) s ^ m (Sum.inl ()) * dot Q (hi a) s ^ m (Sum.inr ())) := by
    intro m c
    rw [dot_pair_eq_dotSum, dot_pair_eq_dotSum, lo_pair, hi_pair, ← dotPairHom_X_inl Q i (),
      ← dotPairHom_X_inr Q i (), MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique, MvPolynomial.C_mul',
      map_smul, map_mul, map_pow, map_pow]
  rw [hy, ← f.support_sum_monomial_coeff, ← g.support_sum_monomial_coeff, map_sum, map_sum,
    Finset.sum_mul, ← cross_pair_eq_crossSum Q a s]
  refine add_mem (sum_mem fun m _ => ?_) (sum_mem fun m _ => ?_)
  · rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, Or.inl rfl⟩)
  · rw [hmon, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, Or.inr rfl⟩)

/-- For pairwise different colours and `Q i j = 1`, no product of two crossings vanishes. -/
theorem cross_mul_cross_ne_zero [Nontrivial k] (hν : ν.Nodup) (hQ : ∀ i j, i ≠ j → Q i j = 1)
    (a b : Fin (Multiset.card ν - 1)) (s : Seq ν) : cross Q a (s.swap b) * cross Q b s ≠ 0 :=
  cross_mul_cross_ne_zero_of_nodup Q hν hQ a b s

/-- For two strands of different colours `i`, `j` with `Q = 1`, a double crossing is not zero. -/
theorem cross_sq_ne_zero_two :
    ∀ (a : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)) - 1))
      (s : Seq ({0, 1} : Multiset (Fin 2))),
      cross (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) a (s.swap a) *
        cross (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) a s ≠ 0 :=
  fun a s => cross_mul_cross_ne_zero_of_nodup _ (by decide) (fun _ _ _ => rfl) a a s

/-- For three strands of pairwise different colours with `Q = 1`, no product of two crossings
vanishes. -/
theorem cross_mul_cross_ne_zero_three :
    ∀ (a b : Fin (Multiset.card ({0, 1, 2} : Multiset (Fin 3)) - 1))
      (s : Seq ({0, 1, 2} : Multiset (Fin 3))),
      cross (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) a (s.swap b) *
        cross (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) b s ≠ 0 :=
  fun a b s => cross_mul_cross_ne_zero_of_nodup _ (by decide) (fun _ _ _ => rfl) a b s

end Algebra

/-! ### The form and the matrix of a graph -/

section Graph

variable {I : Type u} {k : Type v} [CommRing k] (G : SimpleGraph I)

/-- `i · i = 2`. -/
theorem graphForm_self (i : I) : graphForm G i i = 2 := by
  simp [graphForm]

/-- `i · j = -1` for vertices joined by an edge. -/
theorem graphForm_adj (i j : I) (h : G.Adj i j) : graphForm G i j = -1 := by
  simp [graphForm, h.ne, h]

/-- `i · j = 0` for different vertices not joined by an edge. -/
theorem graphForm_not_adj (i j : I) (hij : i ≠ j) (h : ¬ G.Adj i j) : graphForm G i j = 0 := by
  simp [graphForm, hij, h]

/-- The form of a graph is symmetric. -/
theorem graphForm_symm (i j : I) : graphForm G i j = graphForm G j i := by
  by_cases hij : i = j
  · rw [hij]
  · by_cases h : G.Adj i j
    · rw [graphForm_adj G i j h, graphForm_adj G j i h.symm]
    · rw [graphForm_not_adj G i j hij h,
        graphForm_not_adj G j i (fun h' => hij h'.symm) fun h' => h h'.symm]

/-- For one vertex, `i · i = 2`. -/
theorem graphForm_self_example : graphForm (⊥ : SimpleGraph (Fin 1)) 0 0 = 2 :=
  graphForm_self _ 0

/-- For the graph with two vertices and one edge, the form is the Cartan matrix of type `A₂`. -/
theorem graphForm_edge :
    Matrix.of (graphForm (⊤ : SimpleGraph (Fin 2))) = !![2, -1; -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [graphForm]

/-- The matrix of the form is twice the identity minus Mathlib's adjacency matrix of the graph. -/
theorem graphForm_eq_adjMatrix [DecidableEq I] [DecidableRel G.Adj] :
    Matrix.of (graphForm G) = 2 - G.adjMatrix ℤ := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [graphForm_self, Matrix.ofNat_apply]
  · by_cases h : G.Adj i j
    · simp [graphForm_adj G i j h, Matrix.ofNat_apply, hij, h]
    · simp [graphForm_not_adj G i j hij h, Matrix.ofNat_apply, hij, h]

/-- The form of a graph is the pairing `i · j = d_i a_{ij}` of a Cartan datum with all
`d_i = 1`. -/
theorem graphForm_eq_cartan_pairing :
    ∃ C : QuantumGroup.CartanDatum I, C.IsSymmetric ∧ ∀ i j, C.pairing i j = graphForm G i j := by
  refine ⟨QuantumGroup.CartanDatum.ofSymm (Matrix.of (graphForm G)) (graphForm_self G) ?_
    (Matrix.IsSymm.ext fun i j => graphForm_symm G j i), fun _ => rfl, fun i j => ?_⟩
  · intro i j hij
    by_cases h : G.Adj i j
    · simp [graphForm_adj G i j h]
    · simp [graphForm_not_adj G i j hij h]
  · simp [QuantumGroup.CartanDatum.pairing, QuantumGroup.CartanDatum.ofSymm]

/-- `Q i i = 0`. -/
theorem graphDatum_self (i : I) : graphDatum (k := k) G i i = 0 := by
  simp [graphDatum]

/-- `Q i j = u + v` for vertices joined by an edge. -/
theorem graphDatum_adj (i j : I) (h : G.Adj i j) :
    graphDatum (k := k) G i j = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [graphDatum, h.ne, h]

/-- `Q i j = 1` for different vertices not joined by an edge. -/
theorem graphDatum_not_adj (i j : I) (hij : i ≠ j) (h : ¬ G.Adj i j) :
    graphDatum (k := k) G i j = 1 := by
  simp [graphDatum, hij, h]

/-- `Q_{ji}(u, v) = Q_{ij}(v, u)`. -/
theorem graphDatum_swap (i j : I) :
    graphDatum (k := k) G j i = MvPolynomial.rename (Equiv.swap 0 1) (graphDatum G i j) := by
  by_cases hij : i = j
  · subst hij; simp [graphDatum]
  · by_cases h : G.Adj i j
    · rw [graphDatum_adj G i j h, graphDatum_adj G j i h.symm]
      simp [add_comm]
    · rw [graphDatum_not_adj G i j hij h,
        graphDatum_not_adj G j i (fun h' => hij h'.symm) fun h' => h h'.symm]
      simp

/-- For the graph with two vertices and one edge, `Q_{10}(u, v) = Q_{01}(v, u)`. -/
theorem graphDatum_swap_edge :
    graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2)) 1 0 =
      MvPolynomial.rename (Equiv.swap 0 1) (graphDatum (⊤ : SimpleGraph (Fin 2)) 0 1) :=
  graphDatum_swap _ 0 1

/-- The matrix of a graph is homogeneous for the form of the graph. -/
theorem graphDatum_isHomogeneous : IsHomogeneous (graphForm G) (graphDatum (k := k) G) :=
  isHomogeneous_graph G

/-- For the graph with two vertices and one edge, the matrix `Q` is homogeneous. -/
theorem graphDatum_isHomogeneous_edge :
    IsHomogeneous (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) :=
  isHomogeneous_graph _

variable {ν : Multiset I}

/-- Relation (2.16), first case: `δ_{k,s_k(i)} δ_{k,i} = 0` if `i_k = i_{k+1}`. -/
theorem double_cross_eq (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (h : s.1 (lo a) = s.1 (hi a)) :
    cross (graphDatum (k := k) G) a (s.swap a) * cross (graphDatum G) a s = 0 :=
  cross_mul_cross_graph_of_eq G h

/-- Relation (2.16), second case: `δ_{k,s_k(i)} δ_{k,i} = 1_i` if `i_k · i_{k+1} = 0`. -/
theorem double_cross_not_adj (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (h : s.1 (lo a) ≠ s.1 (hi a)) (h' : ¬ G.Adj (s.1 (lo a)) (s.1 (hi a))) :
    cross (graphDatum (k := k) G) a (s.swap a) * cross (graphDatum G) a s =
      idem (graphDatum G) s :=
  cross_mul_cross_graph_of_not_adj G h h'

/-- Relation (2.16), third case: `δ_{k,s_k(i)} δ_{k,i} = x_{k,i} + x_{k+1,i}` if
`i_k · i_{k+1} = -1`. -/
theorem double_cross_adj (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (h : G.Adj (s.1 (lo a)) (s.1 (hi a))) :
    cross (graphDatum (k := k) G) a (s.swap a) * cross (graphDatum G) a s =
      dot (graphDatum G) (lo a) s + dot (graphDatum G) (hi a) s :=
  cross_mul_cross_graph_of_adj G h

/-- Relation (2.8): for neighbouring strands coloured `i j i` with `i · j = -1`, the two sides of
the braid relation differ by `1_i`, the diagram of vertical strands. -/
theorem braid_relation_adj (a b : Fin (Multiset.card ν - 1)) (s : Seq ν) (hab : b.1 = a.1 + 1)
    (h1 : s.1 (lo a) = s.1 (hi b)) (h2 : G.Adj (s.1 (lo a)) (s.1 (hi a))) :
    cross (graphDatum (k := k) G) a ((s.swap a).swap b) * cross (graphDatum G) b (s.swap a) *
        cross (graphDatum G) a s =
      cross (graphDatum G) b ((s.swap b).swap a) * cross (graphDatum G) a (s.swap b) *
        cross (graphDatum G) b s + idem (graphDatum G) s :=
  braid_graph_of_adj G hab h1 h2

/-- Relation (2.7) for neighbouring strands coloured `i j i` with `i · j = 0`: the braid
relation holds without a correction. -/
theorem braid_relation_not_adj (a b : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (hab : b.1 = a.1 + 1) (h1 : s.1 (lo a) = s.1 (hi b)) (h2 : s.1 (lo a) ≠ s.1 (hi a))
    (h3 : ¬ G.Adj (s.1 (lo a)) (s.1 (hi a))) :
    cross (graphDatum (k := k) G) a ((s.swap a).swap b) * cross (graphDatum G) b (s.swap a) *
        cross (graphDatum G) a s =
      cross (graphDatum G) b ((s.swap b).swap a) * cross (graphDatum G) a (s.swap b) *
        cross (graphDatum G) b s :=
  braid_graph_of_not_adj G hab h1 h2 h3

/-- In `R(2i + j)`, for two vertices `i`, `j` joined by an edge and a nontrivial ring of
coefficients, no idempotent `1_s` vanishes. -/
theorem idem_edge_ne_zero {k : Type v} [CommRing k] [Nontrivial k]
    (s : Seq ({0, 0, 1} : Multiset (Fin 2))) :
    idem (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) s ≠ 0 :=
  KLRAlgebra.idem_edge_ne_zero k s

/-- In `R(2i + j)`, for two vertices `i`, `j` joined by an edge and a nontrivial ring of
coefficients, no crossing `τ_{a,s}` vanishes. -/
theorem cross_edge_ne_zero {k : Type v} [CommRing k] [Nontrivial k]
    (a : Fin (Multiset.card ({0, 0, 1} : Multiset (Fin 2)) - 1))
    (s : Seq ({0, 0, 1} : Multiset (Fin 2))) :
    cross (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) a s ≠ 0 :=
  KLRAlgebra.cross_edge_ne_zero k a s

/-- In `R(2i + j)`, for two vertices `i`, `j` joined by an edge and a nontrivial ring of
coefficients: on the sequence `jii`, the product `τ_1 x_3` of the crossing of the first two
strands and a dot on the third strand is not zero. -/
theorem cross_mul_dot_far_ne_zero {k : Type v} [CommRing k] [Nontrivial k]
    (a : Fin (Multiset.card ({0, 0, 1} : Multiset (Fin 2)) - 1))
    (b : Fin (Multiset.card ({0, 0, 1} : Multiset (Fin 2))))
    (s : Seq ({0, 0, 1} : Multiset (Fin 2))) (ha : a.1 = 0) (hb : b.1 = 2)
    (hs : s.1 (lo a) = 1) :
    cross (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) a s *
      dot (graphDatum (⊤ : SimpleGraph (Fin 2))) b s ≠ 0 :=
  cross_mul_dot_edge_ne_zero k a b s ha hb hs

/-- In `R(2i + j)`, for two vertices `i`, `j` joined by an edge and a nontrivial ring of
coefficients, the two sides of the braid relation for the sequence `iji` are different. -/
theorem braid_sides_ne {k : Type v} [CommRing k] [Nontrivial k]
    (a b : Fin (Multiset.card ({0, 0, 1} : Multiset (Fin 2)) - 1))
    (s : Seq ({0, 0, 1} : Multiset (Fin 2))) (hab : b.1 = a.1 + 1)
    (h1 : s.1 (lo a) = s.1 (hi b)) (h2 : s.1 (lo a) ≠ s.1 (hi a)) :
    cross (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) a ((s.swap a).swap b) *
        cross (graphDatum (⊤ : SimpleGraph (Fin 2))) b (s.swap a) *
        cross (graphDatum (⊤ : SimpleGraph (Fin 2))) a s ≠
      cross (graphDatum (⊤ : SimpleGraph (Fin 2))) b ((s.swap b).swap a) *
        cross (graphDatum (⊤ : SimpleGraph (Fin 2))) a (s.swap b) *
        cross (graphDatum (⊤ : SimpleGraph (Fin 2))) b s := by
  intro h
  have h3 := braid_graph_of_adj (k := k) (⊤ : SimpleGraph (Fin 2)) hab h1
    ((SimpleGraph.top_adj _ _).2 h2)
  rw [h] at h3
  exact KLRAlgebra.idem_edge_ne_zero k s (left_eq_add.1 h3)

end Graph

/-! ### A matrix that is not symmetric in its variables -/

section Asymmetric

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- The double crossing for an entry of `Q` that is not symmetric in `u`, `v`: the first
variable of `Q_{i_a, i_{a+1}}` is the dot on the strand `a`, the second the dot on the strand
`a + 1`. For `Q_{i_a, i_{a+1}} = u² + v` the double crossing is `x_a² + x_{a+1}`. -/
theorem double_cross_sq_add (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (h : s.1 (lo a) ≠ s.1 (hi a))
    (hQ : Q (s.1 (lo a)) (s.1 (hi a)) = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1) :
    cross Q a (s.swap a) * cross Q a s = dot Q (lo a) s ^ 2 + dot Q (hi a) s :=
  cross_mul_cross_of_sq_add Q h hQ

/-- The mirrored case: for `Q_{i_a, i_{a+1}} = u + v²` the double crossing is
`x_a + x_{a+1}²`. -/
theorem double_cross_add_sq (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (h : s.1 (lo a) ≠ s.1 (hi a))
    (hQ : Q (s.1 (lo a)) (s.1 (hi a)) = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) :
    cross Q a (s.swap a) * cross Q a s = dot Q (lo a) s + dot Q (hi a) s ^ 2 :=
  cross_mul_cross_of_add_sq Q h hQ

/-- In `R(i + j)` over `ℤ`, for two colours `0`, `1` with `Q 0 1 = u² + v` and on the sequence
`0 1`, the double crossing is not `x_a + x_{a+1}²`, the element that `Q 0 1` with its two
variables exchanged would give (for instance `Q 1 0 = u + v²` in the place of `Q 0 1`). -/
theorem double_cross_sq_add_ne (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ)
    (hQ : Q 0 1 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1)
    (a : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)) - 1))
    (s : Seq ({0, 1} : Multiset (Fin 2))) (h0 : s.1 (lo a) = 0) :
    cross Q a (s.swap a) * cross Q a s ≠ dot Q (lo a) s + dot Q (hi a) s ^ 2 :=
  cross_mul_cross_ne_add_sq Q hQ a s h0

/-- For `Q_{i,j} = u - v`, Rouquier's polynomial of an arrow, the double crossing is
`x_a - x_{a+1}`. -/
theorem double_cross_sub (a : Fin (Multiset.card ν - 1)) (s : Seq ν) (h : s.1 (lo a) ≠ s.1 (hi a))
    (hQ : Q (s.1 (lo a)) (s.1 (hi a)) = MvPolynomial.X 0 - MvPolynomial.X 1) :
    cross Q a (s.swap a) * cross Q a s = dot Q (lo a) s - dot Q (hi a) s :=
  cross_mul_cross_of_sub Q h hQ

/-- In `R(i + j)` over `ℤ` with `Q 0 1 = u - v` and on the sequence `0 1`, the double crossing is
not `x_a + x_{a+1}`: the coefficients of the polynomial count. -/
theorem double_cross_sub_ne (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ)
    (hQ : Q 0 1 = MvPolynomial.X 0 - MvPolynomial.X 1)
    (a : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)) - 1))
    (s : Seq ({0, 1} : Multiset (Fin 2))) (h0 : s.1 (lo a) = 0) :
    cross Q a (s.swap a) * cross Q a s ≠ dot Q (lo a) s + dot Q (hi a) s :=
  cross_mul_cross_ne_add Q hQ a s h0

/-- The braid relation on strands coloured `i j i` for `Q_{i,j} = u² + v`: the two sides differ
by `x_a + x_{a+2}`, the divided difference of `u² + v` in `u` at the dots of the outer
strands. -/
theorem braid_relation_sq_add (a b : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (hab : b.1 = a.1 + 1) (h1 : s.1 (lo a) = s.1 (hi b)) (h2 : s.1 (lo a) ≠ s.1 (hi a))
    (hQ : Q (s.1 (lo a)) (s.1 (hi a)) = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1) :
    cross Q a ((s.swap a).swap b) * cross Q b (s.swap a) * cross Q a s =
      cross Q b ((s.swap b).swap a) * cross Q a (s.swap b) * cross Q b s +
        (dot Q (lo a) s + dot Q (hi b) s) :=
  braid_of_sq_add Q hab h1 h2 hQ

/-- The mirrored case: for `Q_{i,j} = u + v²` the two sides of the braid relation on strands
coloured `i j i` differ by `1_s`. -/
theorem braid_relation_add_sq (a b : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (hab : b.1 = a.1 + 1) (h1 : s.1 (lo a) = s.1 (hi b)) (h2 : s.1 (lo a) ≠ s.1 (hi a))
    (hQ : Q (s.1 (lo a)) (s.1 (hi a)) = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) :
    cross Q a ((s.swap a).swap b) * cross Q b (s.swap a) * cross Q a s =
      cross Q b ((s.swap b).swap a) * cross Q a (s.swap b) * cross Q b s + idem Q s :=
  braid_of_add_sq Q hab h1 h2 hQ

/-- For `Q_{i,j} = u v` the two sides of the braid relation on strands coloured `i j i` differ
by `x_{a+1}`, the dot on the middle strand. -/
theorem braid_relation_mul (a b : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (hab : b.1 = a.1 + 1) (h1 : s.1 (lo a) = s.1 (hi b)) (h2 : s.1 (lo a) ≠ s.1 (hi a))
    (hQ : Q (s.1 (lo a)) (s.1 (hi a)) = MvPolynomial.X 0 * MvPolynomial.X 1) :
    cross Q a ((s.swap a).swap b) * cross Q b (s.swap a) * cross Q a s =
      cross Q b ((s.swap b).swap a) * cross Q a (s.swap b) * cross Q b s + dot Q (hi a) s :=
  braid_of_mul Q hab h1 h2 hQ

/-- Rouquier's braid relation for every `Q`: on strands coloured `i j i` with `i ≠ j`, the
difference of the two sides times `x_a - x_{a+2}` is
`Q_{i,j}(x_a, x_{a+1}) - Q_{i,j}(x_{a+2}, x_{a+1})`. -/
theorem braid_correction_mul_sub (a b : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (hab : b.1 = a.1 + 1) (h1 : s.1 (lo a) = s.1 (hi b)) (h2 : s.1 (lo a) ≠ s.1 (hi a)) :
    (cross Q a ((s.swap a).swap b) * cross Q b (s.swap a) * cross Q a s -
        cross Q b ((s.swap b).swap a) * cross Q a (s.swap b) * cross Q b s) *
        (dot Q (lo a) s - dot Q (hi b) s) =
      evalTwo (Q (s.1 (lo a)) (s.1 (hi a))) (idem Q s) (dot Q (lo a) s) (dot Q (hi a) s) -
        evalTwo (Q (s.1 (lo a)) (s.1 (hi a))) (idem Q s) (dot Q (hi b) s) (dot Q (hi a) s) :=
  braid_sub_mul_dot_sub Q hab h1 h2

/-- In `R(2i + j)` over `ℤ`, for two colours `0`, `1` with `Q 0 1 = u² + v` and
`Q 1 0 = u + v²`: on the sequence `0 1 0` the two sides of the braid relation do not differ by
`2 x_a`, the derivative of `u² + v` in `u` at the dot of the first strand; the correction
`x_a + x_{a+2}` is a divided difference. -/
theorem braid_relation_sq_add_ne (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ)
    (hQ : Q 0 1 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1)
    (hQ' : Q 1 0 = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2)
    (a b : Fin (Multiset.card ({0, 0, 1} : Multiset (Fin 2)) - 1))
    (s : Seq ({0, 0, 1} : Multiset (Fin 2))) (hab : b.1 = a.1 + 1)
    (h1 : s.1 (lo a) = s.1 (hi b)) (h2 : s.1 (lo a) ≠ s.1 (hi a)) :
    cross Q a ((s.swap a).swap b) * cross Q b (s.swap a) * cross Q a s ≠
      cross Q b ((s.swap b).swap a) * cross Q a (s.swap b) * cross Q b s +
        2 • dot Q (lo a) s :=
  braid_sq_add_ne_two_smul_dot Q hQ hQ' a b s hab h1 h2

end Asymmetric

/-! ### The grading -/

section Grading

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (ν : Multiset I)

/-- `deg 1_i = 0`, `deg x_{a,i} = i_a · i_a`, `deg τ_{a,i} = -(i_a · i_{a+1})`. -/
theorem generator_degrees (i : Seq ν) (a : Fin (Multiset.card ν))
    (b : Fin (Multiset.card ν - 1)) :
    idem Q i ∈ grading c Q ν 0 ∧ dot Q a i ∈ grading c Q ν (c (i.1 a) (i.1 a)) ∧
      cross Q b i ∈ grading c Q ν (-c (i.1 (lo b)) (i.1 (hi b))) :=
  ⟨idem_mem_grading c Q ν i, dot_mem_grading c Q ν a i, cross_mem_grading c Q ν b i⟩

/-- For a graph a dot has degree `2`. -/
theorem dot_degree_graph (G : SimpleGraph I) (i : Seq ν) (a : Fin (Multiset.card ν)) :
    dot (graphDatum (k := k) G) a i ∈ grading (graphForm G) (graphDatum G) ν 2 := by
  have h := dot_mem_grading (graphForm G) (graphDatum (k := k) G) ν a i
  rwa [graphForm_self] at h

/-- The unit has degree `0` and degrees add under multiplication. -/
theorem grading_one_mul (d e : ℤ) (x y : KLRAlgebra Q ν) (hx : x ∈ grading c Q ν d)
    (hy : y ∈ grading c Q ν e) :
    (1 : KLRAlgebra Q ν) ∈ grading c Q ν 0 ∧ x * y ∈ grading c Q ν (d + e) :=
  ⟨one_mem_grading c Q ν, mul_mem_grading c Q ν hx hy⟩

/-- For the matrix of a graph, `R(ν)` is the direct sum of its homogeneous parts. -/
theorem grading_isInternal (G : SimpleGraph I) :
    DirectSum.IsInternal (grading (graphForm G) (graphDatum (k := k) G) ν) :=
  DirectSum.Decomposition.isInternal _

/-- For every matrix `Q` that is homogeneous for the form `c`, `R(ν)` is the direct sum of its
homogeneous parts. -/
theorem grading_isInternal_of_isHomogeneous (hQ : IsHomogeneous c Q) :
    DirectSum.IsInternal (grading c Q ν) :=
  haveI : Fact (IsHomogeneous c Q) := ⟨hQ⟩
  DirectSum.Decomposition.isInternal _

/-- In `R(2i)` over `ℚ` the idempotent `1_{ii}` is not homogeneous of degree `4`. -/
theorem idem_not_mem_grading_four :
    ∀ s : Seq ({0, 0} : Multiset (Fin 1)),
      idem (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) s ∉
        grading (graphForm (⊥ : SimpleGraph (Fin 1))) (graphDatum (⊥ : SimpleGraph (Fin 1)))
          {0, 0} 4 := by
  intro s h4
  have h0 := idem_mem_grading (graphForm (⊥ : SimpleGraph (Fin 1)))
    (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) {0, 0} s
  have hind := (grading_isInternal (k := ℚ) ({0, 0} : Multiset (Fin 1))
    (⊥ : SimpleGraph (Fin 1))).submodule_iSupIndep
  have hd := hind.pairwiseDisjoint (by decide : (0 : ℤ) ≠ 4)
  have hz := Submodule.disjoint_def.1 hd _ h0 h4
  exact idem_pair_ne_zero _ 0 s hz

/-- In `R(2i)` over `ℚ` the crossing, which has degree `-2`, is not homogeneous of degree
`2`. -/
theorem cross_not_mem_grading_two :
    ∀ (a : Fin (Multiset.card ({0, 0} : Multiset (Fin 1)) - 1))
      (s : Seq ({0, 0} : Multiset (Fin 1))),
      cross (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) a s ∉
        grading (graphForm (⊥ : SimpleGraph (Fin 1))) (graphDatum (⊥ : SimpleGraph (Fin 1)))
          {0, 0} 2 := by
  intro a s h2
  have h0 := cross_mem_grading (graphForm (⊥ : SimpleGraph (Fin 1)))
    (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) {0, 0} a s
  have hdeg : -graphForm (⊥ : SimpleGraph (Fin 1)) (s.1 (lo a)) (s.1 (hi a)) = -2 := by
    rw [Subsingleton.elim (s.1 (lo a)) (s.1 (hi a)), graphForm_self]
  rw [hdeg] at h0
  have hind := (grading_isInternal (k := ℚ) ({0, 0} : Multiset (Fin 1))
    (⊥ : SimpleGraph (Fin 1))).submodule_iSupIndep
  have hd := hind.pairwiseDisjoint (by decide : (-2 : ℤ) ≠ 2)
  have hz := Submodule.disjoint_def.1 hd _ h0 h2
  exact cross_pair_ne_zero _ 0 a s hz

/-- For a graph, a crossing of two strands of one colour has degree `-2`, a crossing of two
strands whose colours are joined by an edge has degree `1`, and a crossing of two strands of
different colours that are not joined has degree `0`. -/
theorem cross_degree_graph (G : SimpleGraph I) (i : Seq ν) (b : Fin (Multiset.card ν - 1)) :
    (i.1 (lo b) = i.1 (hi b) →
      cross (graphDatum (k := k) G) b i ∈ grading (graphForm G) (graphDatum G) ν (-2)) ∧
    (G.Adj (i.1 (lo b)) (i.1 (hi b)) →
      cross (graphDatum (k := k) G) b i ∈ grading (graphForm G) (graphDatum G) ν 1) ∧
    (i.1 (lo b) ≠ i.1 (hi b) → ¬ G.Adj (i.1 (lo b)) (i.1 (hi b)) →
      cross (graphDatum (k := k) G) b i ∈ grading (graphForm G) (graphDatum G) ν 0) := by
  have h := cross_mem_grading (graphForm G) (graphDatum (k := k) G) ν b i
  refine ⟨fun he => ?_, fun ha => ?_, fun hne hna => ?_⟩
  · rwa [he, graphForm_self] at h
  · rwa [graphForm_adj G _ _ ha, neg_neg] at h
  · rwa [graphForm_not_adj G _ _ hne hna, neg_zero] at h

/-- For the matrix of a graph, an element of `R(ν)` that is homogeneous of two different
degrees is zero. -/
theorem eq_zero_of_mem_grading_of_mem_grading (G : SimpleGraph I) {d e : ℤ} (hde : d ≠ e)
    {x : KLRAlgebra (graphDatum (k := k) G) ν}
    (hd : x ∈ grading (graphForm G) (graphDatum G) ν d)
    (he : x ∈ grading (graphForm G) (graphDatum G) ν e) : x = 0 :=
  Submodule.disjoint_def.1
    ((grading_isInternal (k := k) ν G).submodule_iSupIndep.pairwiseDisjoint hde) x hd he

/-- `R(0)` is concentrated in degree `0`: the empty diagram is its only generator, so the
homogeneous part of any other degree is zero. -/
theorem grading_zero_eq_bot {d : ℤ} (hd : d ≠ 0) : grading c Q (0 : Multiset I) d = ⊥ := by
  rw [grading, Submodule.span_eq_bot]
  rintro _ ⟨l, hl, rfl⟩
  exfalso
  apply hd
  rw [← hl]
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨g, _, rfl⟩ := List.mem_map.1 hn
  rcases g with s | ⟨a, s⟩ | ⟨a, s⟩
  · rfl
  · exact absurd a.2 (by simp)
  · exact absurd a.2 (by simp)

/-- For a graph, the homogeneous parts of `R(ν)` vanish in low degrees and are finitely
generated over `k`: the relations leave finitely many products of crossings, up to monomials in
the dots, which have positive degree. -/
theorem grading_graph_finite (G : SimpleGraph I) :
    ∃ m₀ : ℤ, (∀ m < m₀, grading (graphForm G) (graphDatum (k := k) G) ν m = ⊥) ∧
      ∀ m, Module.Finite k (grading (graphForm G) (graphDatum (k := k) G) ν m) :=
  exists_grading_eq_bot_and_finite (graphDatum G) (graphForm G) fun i _ => by
    rw [graphForm_self]
    norm_num

end Grading

end KLRAlgebra.AlgebraSanity
