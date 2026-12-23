import Canon.Graph.EdgeList.Sanity
import Canon.Graph.EdgeListCode.Sanity
import Canon.Graph.TutteEvaluation
import Canon.Graph.TuttePlane.Sanity
import Canon.Lemmas.Graph.EdgeListTutte
import Canon.Lemmas.Graph.EdgeListTutteSmall
import Canon.Lemmas.Graph.TutteDeletionContraction
import Canon.Lemmas.Graph.TutteHyperbola
import Mathlib.Tactic

/-!
# Tests for the problem of evaluating the Tutte polynomial at a point

The problem `Graph.tutteEvaluation.problem a b`, the first component of
`Graph.tutteEvaluation a b`, is run on the codes of small multigraphs and on words that are no
codes, at the two points `(1, 1)` and `(2, 2)` and along the hyperbola `(x - 1) (y - 1) = 1`; the
set `Graph.tutteEvaluation.exceptionalSet`, its second component, is compared with its two parts,
with the points that it must contain and with points that it must not contain.
-/

namespace Graph.TutteEvaluationSanity

open MvPolynomial

/-! ### Inputs and outputs -/

/-- On the code of a multigraph the required output is the value at `(a, b)` of the Tutte
polynomial of that multigraph, and nothing else: the code determines the multigraph. -/
theorem mem_tutteEvaluation_iff (a b : ℂ) (G : Σ n : ℕ, List (Sym2 (Fin n))) (z : ℂ) :
    (edgeListCode G, z) ∈ tutteEvaluation.problem a b ↔
      z = aeval ![a, b] (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  constructor
  · rintro ⟨G', hG'⟩
    have h1 : G' = G := edgeListCode_injective (congrArg Prod.fst hG')
    subst h1
    exact (congrArg Prod.snd hG').symm
  · rintro rfl
    exact ⟨G, rfl⟩

/-- The required output on the code of the multigraph with `n` vertices and the list `es` of
edges, once each edge is written as the pair of its smaller and its larger end. -/
theorem mem_tutteEvaluation_of_pairs (a b : ℂ) {n : ℕ} (es : List (Sym2 (Fin n)))
    (ps : List (Fin n × Fin n)) (h : es.map (fun e => (e.inf, e.sup)) = ps) (z : ℂ) :
    (edgeListCode ⟨n, es⟩, z) ∈ tutteEvaluation.problem a b ↔
      z = aeval ![a, b] (Code.toGraph ps).tuttePolynomialB := by
  rw [mem_tutteEvaluation_iff]
  subst h
  rfl

/-- Every code of a multigraph is an input with exactly one required output. -/
theorem existsUnique_output (a b : ℂ) (G : Σ n : ℕ, List (Sym2 (Fin n))) :
    ∃! z, (edgeListCode G, z) ∈ tutteEvaluation.problem a b :=
  ⟨_, (mem_tutteEvaluation_iff a b G _).2 rfl, fun _ h => (mem_tutteEvaluation_iff a b G _).1 h⟩

/-- No input has two outputs. -/
theorem output_unique (a b : ℂ) (w : List Bool) (z z' : ℂ)
    (h : (w, z) ∈ tutteEvaluation.problem a b) (h' : (w, z') ∈ tutteEvaluation.problem a b) :
    z = z' := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hG
  exact ((mem_tutteEvaluation_iff a b G z').1 h').symm

/-- The inputs are the codes of the multigraphs, at every point: only the output depends on
`(a, b)`. -/
theorem inputs_tutteEvaluation (a b : ℂ) :
    Prod.fst '' tutteEvaluation.problem a b = Set.range edgeListCode := by
  ext w
  constructor
  · rintro ⟨-, ⟨G, rfl⟩, rfl⟩
    exact ⟨G, rfl⟩
  · rintro ⟨G, rfl⟩
    exact ⟨_, ⟨G, rfl⟩, rfl⟩

/-- Every input is the code of exactly one multigraph. -/
theorem existsUnique_of_mem (a b : ℂ) (w : List Bool) (z : ℂ)
    (h : (w, z) ∈ tutteEvaluation.problem a b) : ∃! G, edgeListCode G = w := by
  obtain ⟨G, hG⟩ := h
  have h1 : edgeListCode G = w := congrArg Prod.fst hG
  exact ⟨G, h1, fun G' hG' => edgeListCode_injective (hG'.trans h1.symm)⟩

/-- The empty word is not an input. -/
theorem nil_notMem (a b z : ℂ) : ([], z) ∉ tutteEvaluation.problem a b := by
  rintro ⟨G, hG⟩
  have h := length_edgeListCode_ge G
  have h1 : edgeListCode G = [] := congrArg Prod.fst hG
  rw [h1] at h
  simp at h

/-- An input has at least eight letters. -/
theorem length_of_mem (a b : ℂ) (w : List Bool) (z : ℂ)
    (h : (w, z) ∈ tutteEvaluation.problem a b) : 8 ≤ w.length := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨rfl, -⟩ := Prod.mk.inj hG
  exact le_trans (Nat.le_add_right _ _) (length_edgeListCode_ge G)

/-- A word that begins with the end mark `0`, `1` of a numeral is not an input, whatever
follows. -/
theorem mark_notMem (a b : ℂ) (u : List Bool) (z : ℂ) :
    (false :: true :: u, z) ∉ tutteEvaluation.problem a b := by
  rintro ⟨⟨n, es⟩, hG⟩
  have h1 : edgeListCode ⟨n, es⟩ = false :: true :: u := congrArg Prod.fst hG
  obtain ⟨c, w, hw⟩ := selfDelimitingNat_head n
  rw [edgeListCode_eq_flatMap, List.flatMap_cons, hw] at h1
  simp only [List.cons_append, List.cons.injEq] at h1
  obtain ⟨rfl, h2, -⟩ := h1
  exact Bool.false_ne_true h2

/-- An input shows where it ends: a word that continues an input is not an input. -/
theorem append_notMem (a b : ℂ) (w u : List Bool) (z z' : ℂ)
    (h : (w, z) ∈ tutteEvaluation.problem a b) (hu : u ≠ []) :
    (w ++ u, z') ∉ tutteEvaluation.problem a b := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨rfl, -⟩ := Prod.mk.inj hG
  rintro ⟨G', hG'⟩
  have h2 : edgeListCode G' = edgeListCode G ++ u := congrArg Prod.fst hG'
  have h1 : G = G' := eq_of_edgeListCode_prefix ⟨u, h2.symm⟩
  subst h1
  exact hu (List.append_right_eq_self.1 h2.symm)

/-! ### Outputs on small multigraphs -/

/-- The multigraph without vertices: its code, spelled out, is an input, and the output is
`1`. -/
theorem mem_tutteEvaluation_empty (a b z : ℂ) :
    ([false, false, false, true, false, false, false, true], z) ∈ tutteEvaluation.problem a b ↔
      z = 1 := by
  rw [← edgeListCode_empty, mem_tutteEvaluation_of_pairs a b [] [] rfl,
    tuttePolynomial_toGraph_nil, map_one]

/-- A multigraph without edges has the output `1` at every point. -/
theorem mem_tutteEvaluation_isolated (a b : ℂ) (n : ℕ) (z : ℂ) :
    (edgeListCode ⟨n, []⟩, z) ∈ tutteEvaluation.problem a b ↔ z = 1 := by
  rw [mem_tutteEvaluation_of_pairs a b [] [] rfl, tuttePolynomial_toGraph_nil, map_one]

/-- One edge between two vertices, with its code spelled out: the output is the first coordinate
of the point. -/
theorem mem_tutteEvaluation_bridge (a b z : ℂ) :
    ([true, true, false, false, false, true, true, true, false, true,
      true, true, false, true, true, true, false, false, false, true], z) ∈
        tutteEvaluation.problem a b ↔ z = a := by
  rw [← edgeListCode_edge, mem_tutteEvaluation_of_pairs a b [s(0, 1)] [(0, 1)] (by decide),
    tuttePolynomial_toGraph_bridge, aeval_X]
  rfl

/-- One loop at one vertex, with its code spelled out: the output is the second coordinate of the
point. -/
theorem mem_tutteEvaluation_loop (a b z : ℂ) :
    ([true, true, false, true, true, true, false, true,
      true, true, false, true, true, true, false, true], z) ∈ tutteEvaluation.problem a b ↔
      z = b := by
  rw [← edgeListCode_loop, mem_tutteEvaluation_of_pairs a b [s(0, 0)] [(0, 0)] (by decide),
    tuttePolynomial_toGraph_loop, aeval_X]
  rfl

/-- Two parallel edges: the output is `a + b`. -/
theorem mem_tutteEvaluation_parallel (a b z : ℂ) :
    (edgeListCode ⟨2, [s(0, 1), s(0, 1)]⟩, z) ∈ tutteEvaluation.problem a b ↔
      z = a + b := by
  rw [mem_tutteEvaluation_of_pairs a b [s(0, 1), s(0, 1)] [(0, 1), (0, 1)] (by decide),
    tuttePolynomial_toGraph_two_parallel]
  simp

/-- The triangle: the output is `a ^ 2 + a + b`. -/
theorem mem_tutteEvaluation_triangle (a b z : ℂ) :
    (edgeListCode ⟨3, [s(0, 1), s(1, 2), s(2, 0)]⟩, z) ∈ tutteEvaluation.problem a b ↔
      z = a ^ 2 + a + b := by
  rw [mem_tutteEvaluation_of_pairs a b [s(0, 1), s(1, 2), s(2, 0)] [(0, 1), (1, 2), (0, 2)]
    (by decide), tuttePolynomial_toGraph_triangle_sorted]
  simp

/-- A bridge and a loop, listed in the two orders: two different input words with the one
output `a * b`. -/
theorem mem_tutteEvaluation_bridge_loop (a b z : ℂ) :
    ((edgeListCode ⟨2, [s(0, 1), s(1, 1)]⟩, z) ∈ tutteEvaluation.problem a b ↔
        z = a * b) ∧
      ((edgeListCode ⟨2, [s(1, 1), s(0, 1)]⟩, z) ∈ tutteEvaluation.problem a b ↔
        z = a * b) ∧
      edgeListCode ⟨2, [s(0, 1), s(1, 1)]⟩ ≠ edgeListCode ⟨2, [s(1, 1), s(0, 1)]⟩ := by
  refine ⟨?_, ?_, by decide⟩
  · rw [mem_tutteEvaluation_of_pairs a b [s(0, 1), s(1, 1)] [(0, 1), (1, 1)] (by decide),
      tuttePolynomial_toGraph_bridge_loop]
    simp
  · rw [mem_tutteEvaluation_of_pairs a b [s(1, 1), s(0, 1)] [(1, 1), (0, 1)] (by decide),
      tuttePolynomial_toGraph_loop_bridge]
    simp

/-! ### Outputs at the points of the source -/

/-- At a point with integer coordinates a polynomial with integer coefficients is evaluated in
the integers. -/
theorem aeval_intCast (a b : ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    aeval ![(a : ℂ), (b : ℂ)] p = ((eval ![a, b] p : ℤ) : ℂ) := by
  have h : ![(a : ℂ), (b : ℂ)] = algebraMap ℤ ℂ ∘ ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [h, aeval_algebraMap_apply]
  rfl

/-- On the hyperbola `(x - 1) (y - 1) = 1` the output is read off from the rank `r(E)` and the
number `m` of edges: it is `(a - 1) ^ r(E) * b ^ m`. -/
theorem mem_tutteEvaluation_of_hyperbola (a b : ℂ) (h : (a - 1) * (b - 1) = 1)
    (G : Σ n : ℕ, List (Sym2 (Fin n))) (z : ℂ) :
    (edgeListCode G, z) ∈ tutteEvaluation.problem a b ↔
      z = (a - 1) ^ (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).rank Set.univ *
        b ^ G.2.length := by
  have hl : b ^ (G.2.map fun e : Sym2 (Fin G.1) => (e.inf, e.sup)).length = b ^ G.2.length := by
    rw [List.length_map]
  rw [mem_tutteEvaluation_iff,
    aeval_tuttePolynomial_of_hyperbola (Set.toFinite _) (Set.toFinite _) h,
    ncard_edgeSet_toGraph, hl]
  rfl

/-- At `(2, 2)`, a point of the hyperbola, the output is the number `2 ^ m` of sets of edges. -/
theorem mem_tutteEvaluation_two_two (G : Σ n : ℕ, List (Sym2 (Fin n))) (z : ℂ) :
    (edgeListCode G, z) ∈ tutteEvaluation.problem 2 2 ↔ z = 2 ^ G.2.length := by
  rw [mem_tutteEvaluation_of_hyperbola 2 2 (by norm_num)]
  norm_num

/-- At `(0, 0)`, another point of the hyperbola, the output is `0` as soon as there is an
edge. -/
theorem mem_tutteEvaluation_zero_zero (G : Σ n : ℕ, List (Sym2 (Fin n))) (h : G.2 ≠ [])
    (z : ℂ) : (edgeListCode G, z) ∈ tutteEvaluation.problem 0 0 ↔ z = 0 := by
  rw [mem_tutteEvaluation_of_hyperbola 0 0 (by norm_num),
    zero_pow (List.length_pos_iff.2 h).ne', mul_zero]

/-- At a point with integer coordinates the output is an integer. -/
theorem mem_tutteEvaluation_intCast (a b : ℤ) (G : Σ n : ℕ, List (Sym2 (Fin n))) (z : ℂ) :
    (edgeListCode G, z) ∈ tutteEvaluation.problem a b ↔
      z = ((eval ![a, b]
        (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB : ℤ) : ℂ) := by
  rw [mem_tutteEvaluation_iff, aeval_intCast]

open Classical in
/-- At `(1, 1)` the output is the number of sets of edges of nullity zero and of full rank: the
spanning forests with as many components as the multigraph. -/
theorem mem_tutteEvaluation_one_one (G : Σ n : ℕ, List (Sym2 (Fin n))) (z : ℂ) :
    (edgeListCode G, z) ∈ tutteEvaluation.problem 1 1 ↔ z =
      (((Finset.univ.filter fun A : Finset (Fin (G.2.map fun e => (e.inf, e.sup)).length) =>
        (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).rank Set.univ ≤
            (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).rank (A : Set _) ∧
          (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).nullity (A : Set _) = 0).card : ℕ) :
        ℂ) := by
  have h := mem_tutteEvaluation_intCast 1 1 G z
  rw [eval_one_one_tuttePolynomial (Set.toFinite _) (Set.toFinite _)] at h
  simp only [Int.cast_one] at h
  rw [h, Int.cast_natCast]
  have h1 : (Set.toFinite E(Code.toGraph (G.2.map fun e => (e.inf, e.sup)))).toFinset.powerset =
      Finset.univ := by
    ext A
    simp [edgeSet_toGraph]
  rw [h1]
  rfl

/-- At `(1, 1)` the output is never `0`: a spanning forest of full rank exists. -/
theorem zero_notMem_tutteEvaluation_one_one (G : Σ n : ℕ, List (Sym2 (Fin n))) :
    (edgeListCode G, (0 : ℂ)) ∉ tutteEvaluation.problem 1 1 := by
  have h := mem_tutteEvaluation_intCast 1 1 G 0
  simp only [Int.cast_one] at h
  rw [h]
  have h1 := one_le_eval_tuttePolynomial (R := ℤ)
    (G := Code.toGraph (G.2.map fun e => (e.inf, e.sup))) (Set.toFinite _) (Set.toFinite _)
    (x := 1) (y := 1) le_rfl le_rfl
  have h2 : eval₂ (Int.castRingHom ℤ) ![(1 : ℤ), 1]
      (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB =
      eval ![1, 1] (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
    rw [Int.castRingHom_int]
    rfl
  rw [h2] at h1
  intro h3
  have h4 : eval ![1, 1] (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB = 0 := by
    exact_mod_cast h3.symm
  omega

/-- The triangle at `(1, 1)`: the output is `3`, the number of its spanning trees. -/
theorem mem_tutteEvaluation_one_one_triangle (z : ℂ) :
    (edgeListCode ⟨3, [s(0, 1), s(1, 2), s(2, 0)]⟩, z) ∈ tutteEvaluation.problem 1 1 ↔
      z = 3 := by
  rw [mem_tutteEvaluation_triangle]
  norm_num

/-- The problems at two different points differ: the bridge reads off the first coordinate and
the loop the second. -/
theorem tutteEvaluation_injective {a b a' b' : ℂ}
    (h : tutteEvaluation.problem a b = tutteEvaluation.problem a' b') : a = a' ∧ b = b' := by
  constructor
  · have h1 := (mem_tutteEvaluation_of_pairs a b (n := 2) [s(0, 1)] [(0, 1)] (by decide) a).2
      (by rw [tuttePolynomial_toGraph_bridge, aeval_X]; rfl)
    rw [h, mem_tutteEvaluation_of_pairs a' b' (n := 2) [s(0, 1)] [(0, 1)] (by decide),
      tuttePolynomial_toGraph_bridge, aeval_X] at h1
    exact h1
  · have h1 := (mem_tutteEvaluation_of_pairs a b (n := 1) [s(0, 0)] [(0, 0)] (by decide) b).2
      (by rw [tuttePolynomial_toGraph_loop, aeval_X]; rfl)
    rw [h, mem_tutteEvaluation_of_pairs a' b' (n := 1) [s(0, 0)] [(0, 0)] (by decide),
      tuttePolynomial_toGraph_loop, aeval_X] at h1
    exact h1

/-- For a point `(a, b)` of a subfield `K` of `ℂ` the outputs lie in `K`: the problem is the set
of the pairs of a code and the value in `K` of the Tutte polynomial, the function of the
dichotomy theorem. -/
theorem tutteEvaluation_coe {K : Subfield ℂ} (a b : K) :
    tutteEvaluation.problem a b = Set.range fun G : Σ n : ℕ, List (Sym2 (Fin n)) =>
      (edgeListCode G,
        ((aeval ![a, b] (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB : K) :
          ℂ)) := by
  have h : ![(a : ℂ), (b : ℂ)] = algebraMap K ℂ ∘ ![a, b] := by
    funext i
    fin_cases i <;> rfl
  unfold tutteEvaluation.problem
  congr 1
  funext G
  rw [h, aeval_algebraMap_apply]
  rfl

/-! ### The exceptional set -/

/-- The exceptional points without reference to the exponential: the points of the curve
`x * y = x + y`, the four points `(1, 1)`, `(-1, -1)`, `(0, -1)`, `(-1, 0)`, the pairs `(a, -a)`
with `a² = -1` and the pairs `(a, a²)` with `a² + a + 1 = 0`. -/
theorem mem_exceptionalSet_iff (a b : ℂ) :
    (a, b) ∈ tutteEvaluation.exceptionalSet ↔
      a * b = a + b ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) ∨ (a = 0 ∧ b = -1) ∨
        (a = -1 ∧ b = 0) ∨ (a ^ 2 = -1 ∧ b = -a) ∨ (a ^ 2 + a + 1 = 0 ∧ b = a ^ 2) := by
  have h : (a - 1) * (b - 1) = 1 ↔ a * b = a + b :=
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  show ((a - 1) * (b - 1) = 1 ∨ (a, b) ∈ tutteSpecialPoints) ↔ _
  rw [mem_tutteSpecialPoints_iff, h]

/-- The point `(1, 1)` is exceptional: it is one of the eight points, and it is not on the
hyperbola. -/
theorem one_one_mem :
    ((1 : ℂ), (1 : ℂ)) ∈ tutteEvaluation.exceptionalSet ∧ ((1 : ℂ) - 1) * (1 - 1) ≠ 1 :=
  ⟨Or.inr Graph.one_one_mem, by norm_num⟩

/-- The point `(2, 2)` is exceptional: it lies on the hyperbola, and it is none of the eight
points. -/
theorem two_two_mem :
    ((2 : ℂ), (2 : ℂ)) ∈ tutteEvaluation.exceptionalSet ∧
      ((2 : ℂ), (2 : ℂ)) ∉ tutteSpecialPoints :=
  ⟨Or.inl (by show ((2 : ℂ) - 1) * (2 - 1) = 1; norm_num), two_two_not_mem⟩

/-- The origin lies on the hyperbola. -/
theorem zero_zero_mem : ((0 : ℂ), (0 : ℂ)) ∈ tutteEvaluation.exceptionalSet :=
  Or.inl (by show ((0 : ℂ) - 1) * (0 - 1) = 1; norm_num)

/-- The hyperbola is the curve `s ↦ (1 + s, 1 + 1 / s)`: all these points are exceptional. -/
theorem hyperbola_point_mem (s : ℂ) (hs : s ≠ 0) :
    (1 + s, 1 + s⁻¹) ∈ tutteEvaluation.exceptionalSet :=
  Or.inl (by
    show (1 + s - 1) * (1 + s⁻¹ - 1) = 1
    have h : (1 + s - 1) * (1 + s⁻¹ - 1) = s * s⁻¹ := by ring
    rw [h, mul_inv_cancel₀ hs])

/-- The eight points: the six with rational or Gaussian coordinates. -/
theorem special_mem :
    ((-1 : ℂ), (-1 : ℂ)) ∈ tutteEvaluation.exceptionalSet ∧
      ((0 : ℂ), (-1 : ℂ)) ∈ tutteEvaluation.exceptionalSet ∧
      ((-1 : ℂ), (0 : ℂ)) ∈ tutteEvaluation.exceptionalSet ∧
      (Complex.I, -Complex.I) ∈ tutteEvaluation.exceptionalSet ∧
      (-Complex.I, Complex.I) ∈ tutteEvaluation.exceptionalSet :=
  ⟨Or.inr neg_one_neg_one_mem, Or.inr zero_neg_one_mem, Or.inr neg_one_zero_mem,
    Or.inr I_neg_I_mem, Or.inr neg_I_I_mem⟩

/-- The two points with the cube roots of unity `j = -1/2 + (√3/2) i` and
`j² = -1/2 - (√3/2) i`. -/
theorem cube_root_mem :
    ((⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ), (⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ)) ∈
        tutteEvaluation.exceptionalSet ∧
      ((⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ), (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ)) ∈
        tutteEvaluation.exceptionalSet :=
  ⟨Or.inr j_j_sq_mem, Or.inr j_sq_j_mem⟩

/-- The points `(2, 1)` and `(1, 2)`, where the Tutte polynomial counts forests and connected
spanning subgraphs, are not exceptional. -/
theorem two_one_notMem :
    ((2 : ℂ), (1 : ℂ)) ∉ tutteEvaluation.exceptionalSet ∧
      ((1 : ℂ), (2 : ℂ)) ∉ tutteEvaluation.exceptionalSet := by
  rw [mem_exceptionalSet_iff, mem_exceptionalSet_iff]
  norm_num

/-- The hyperbola `(x - 1) (y - 1) = 2` is not part of the exceptional set: its points `(2, 3)`
and `(3, 2)` are not exceptional, while `(0, -1)` is. -/
theorem two_three_notMem :
    ((2 : ℂ), (3 : ℂ)) ∉ tutteEvaluation.exceptionalSet ∧
      ((3 : ℂ), (2 : ℂ)) ∉ tutteEvaluation.exceptionalSet := by
  rw [mem_exceptionalSet_iff, mem_exceptionalSet_iff]
  norm_num

/-- The point `(-2, 0)`, where the Tutte polynomial counts the colourings with three colours,
is not exceptional. -/
theorem neg_two_zero_notMem : ((-2 : ℂ), (0 : ℂ)) ∉ tutteEvaluation.exceptionalSet := by
  rw [mem_exceptionalSet_iff]
  norm_num

/-- On the line `x = 1` the only exceptional point is `(1, 1)`. -/
theorem one_mem_iff (b : ℂ) : ((1 : ℂ), b) ∈ tutteEvaluation.exceptionalSet ↔ b = 1 := by
  rw [mem_exceptionalSet_iff]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact absurd (by linear_combination (-1 : ℂ) * h) (one_ne_zero (α := ℂ))
    · exact h
    all_goals norm_num at h
  · rintro rfl
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- On the diagonal the exceptional points are `(0, 0)`, `(2, 2)`, `(1, 1)` and `(-1, -1)`. -/
theorem diagonal_mem_iff (a : ℂ) :
    (a, a) ∈ tutteEvaluation.exceptionalSet ↔ a = 0 ∨ a = 2 ∨ a = 1 ∨ a = -1 := by
  rw [mem_exceptionalSet_iff]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
    · have h1 : a * (a - 2) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl (by linear_combination h2))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · rw [h] at h'; norm_num at h'
    · rw [h] at h'; norm_num at h'
    · have h2 : a = 0 := by
        have h3 : (2 : ℂ) * a = 0 := by linear_combination h'
        simpa using h3
      rw [h2] at h; norm_num at h
    · have h2 : (2 : ℂ) * a + 1 = 0 := by linear_combination h + h'
      have h3 : (3 : ℂ) = 0 := by linear_combination 4 * h - (2 * a + 1) * h2
      norm_num at h3
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- The exceptional set is symmetric in the two coordinates, as the duality
`T(G; x, y) = T(G*; y, x)` of planar graphs requires. -/
theorem swap_mem {a b : ℂ} (h : (a, b) ∈ tutteEvaluation.exceptionalSet) :
    (b, a) ∈ tutteEvaluation.exceptionalSet := by
  rcases h with h | h
  · exact Or.inl (by
      have h' : (a - 1) * (b - 1) = 1 := h
      show (b - 1) * (a - 1) = 1
      rw [mul_comm]; exact h')
  · exact Or.inr (swap_mem_tutteSpecialPoints h)

/-- The two parts do not meet, and the part off the hyperbola has exactly eight points. -/
theorem ncard_diff_hyperbola :
    (tutteEvaluation.exceptionalSet \ {p | (p.1 - 1) * (p.2 - 1) = 1}) = tutteSpecialPoints ∧
      (tutteEvaluation.exceptionalSet \ {p | (p.1 - 1) * (p.2 - 1) = 1}).ncard = 8 := by
  have h : (tutteEvaluation.exceptionalSet \ {p | (p.1 - 1) * (p.2 - 1) = 1}) =
      tutteSpecialPoints := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h1
      exact ⟨Or.inr h1, sub_one_mul_sub_one_ne_one h1⟩
  exact ⟨h, h ▸ ncard_tutteSpecialPoints⟩

/-- The exceptional set is infinite, and so is its complement: the points `(n + 2, 1)` are not
exceptional. -/
theorem infinite_exceptionalSet :
    tutteEvaluation.exceptionalSet.Infinite ∧ tutteEvaluation.exceptionalSetᶜ.Infinite := by
  constructor
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((n : ℂ) + 2, 1 + ((n : ℂ) + 1)⁻¹)) ?_ ?_
    · intro m n h
      have h1 : (m : ℂ) + 2 = (n : ℂ) + 2 := congrArg Prod.fst h
      exact_mod_cast add_right_cancel h1
    · intro n
      have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h2 := hyperbola_point_mem ((n : ℂ) + 1) h1
      have h3 : (1 : ℂ) + ((n : ℂ) + 1) = (n : ℂ) + 2 := by ring
      rwa [h3] at h2
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((n : ℂ) + 2, (1 : ℂ))) ?_ ?_
    · intro m n h
      have h1 : (m : ℂ) + 2 = (n : ℂ) + 2 := congrArg Prod.fst h
      exact_mod_cast add_right_cancel h1
    · intro n
      show _ ∉ tutteEvaluation.exceptionalSet
      rw [mem_exceptionalSet_iff]
      have h1 : (n : ℂ) + 2 ≠ 1 := by
        intro h; have h2 : ((n + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
        exact Nat.succ_ne_zero n (by exact_mod_cast h2)
      have h2 : (1 : ℂ) ≠ -1 := by norm_num
      have h3 : (1 : ℂ) ≠ 0 := one_ne_zero
      rintro (h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · exact zero_ne_one (α := ℂ) (by linear_combination h)
      · exact h1 h
      · exact h2 h
      · exact h2 h
      · exact h3 h
      · have h4 : ((n + 3 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h'
        exact Nat.succ_ne_zero (n + 2) (by exact_mod_cast h4)
      · have h4 : ((n : ℂ) + 2) + 2 = 0 := by linear_combination h + h'
        have h5 : ((n + 4 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h4
        exact Nat.succ_ne_zero (n + 3) (by exact_mod_cast h5)

/-- For a point `(a, b)` of a subfield of `ℂ`, being exceptional is the hypothesis of the
dichotomy theorem: on the hyperbola, the equation read in the subfield, or one of the eight
points. -/
theorem coe_mem_iff {K : Subfield ℂ} (a b : K) :
    ((a : ℂ), (b : ℂ)) ∈ tutteEvaluation.exceptionalSet ↔
      (a - 1) * (b - 1) = 1 ∨ ((a : ℂ), (b : ℂ)) ∈ tutteSpecialPoints := by
  have h : ((a : ℂ) - 1) * ((b : ℂ) - 1) = 1 ↔ (a - 1) * (b - 1) = 1 := by
    constructor
    · intro h
      exact Subtype.ext (by push_cast; exact h)
    · intro h
      have := congrArg (Subtype.val) h
      push_cast at this
      exact this
  rw [← h]
  rfl

/-! ### The problem together with the exceptional set -/

/-- The two components of `Graph.tutteEvaluation a b`: the problem at the point `(a, b)` and the
exceptional set. -/
theorem tutteEvaluation_eq (a b : ℂ) :
    tutteEvaluation a b = (tutteEvaluation.problem a b, tutteEvaluation.exceptionalSet) :=
  rfl

/-- The exceptional set is one set of points of the plane: it is the same at every point at
which the polynomial is evaluated. -/
theorem tutteEvaluation_snd (a b a' b' : ℂ) :
    (tutteEvaluation a b).2 = (tutteEvaluation a' b').2 :=
  rfl

/-- The problems at two different points differ, while the exceptional set stays. -/
theorem tutteEvaluation_fst_injective {a b a' b' : ℂ}
    (h : (tutteEvaluation a b).1 = (tutteEvaluation a' b').1) : a = a' ∧ b = b' :=
  tutteEvaluation_injective h

/-- The evaluation at the special point `(1, 1)`: the point is exceptional, and on the triangle
the required output is `3`. -/
theorem tutteEvaluation_one_one (z : ℂ) :
    ((1 : ℂ), (1 : ℂ)) ∈ (tutteEvaluation 1 1).2 ∧
      ((edgeListCode ⟨3, [s(0, 1), s(1, 2), s(2, 0)]⟩, z) ∈ (tutteEvaluation 1 1).1 ↔
        z = 3) :=
  ⟨one_one_mem.1, mem_tutteEvaluation_one_one_triangle z⟩

/-- The evaluation at `(2, 2)`, a point of the hyperbola: the point is exceptional, and on a
multigraph with `m` edges the required output is `2 ^ m`. -/
theorem tutteEvaluation_two_two (G : Σ n : ℕ, List (Sym2 (Fin n))) (z : ℂ) :
    ((2 : ℂ), (2 : ℂ)) ∈ (tutteEvaluation 2 2).2 ∧
      ((edgeListCode G, z) ∈ (tutteEvaluation 2 2).1 ↔ z = 2 ^ G.2.length) :=
  ⟨two_two_mem.1, mem_tutteEvaluation_two_two G z⟩

/-- The evaluation at `(2, 3)`: the point is not exceptional, while `(2, 2)` stays an
exceptional point, and on the triangle the required output is `2 ^ 2 + 2 + 3 = 9`. -/
theorem tutteEvaluation_two_three (z : ℂ) :
    ((2 : ℂ), (3 : ℂ)) ∉ (tutteEvaluation 2 3).2 ∧
      ((2 : ℂ), (2 : ℂ)) ∈ (tutteEvaluation 2 3).2 ∧
      ((edgeListCode ⟨3, [s(0, 1), s(1, 2), s(2, 0)]⟩, z) ∈ (tutteEvaluation 2 3).1 ↔
        z = 9) := by
  refine ⟨two_three_notMem.1, two_two_mem.1, ?_⟩
  show _ ∈ tutteEvaluation.problem 2 3 ↔ _
  rw [mem_tutteEvaluation_triangle]
  norm_num

end Graph.TutteEvaluationSanity
