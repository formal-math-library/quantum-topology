import Canon.Algebra.Homology.MatrixFactorization.Basic.Sanity
import Canon.FoamCategories.MarkedWeb
import Canon.Lemmas.FurtherTheory.FoamCategories.MarkedWebHomotopy
import Canon.Lemmas.FurtherTheory.MarkedWeb.AddMark
import Canon.Lemmas.FurtherTheory.MarkedWeb.FiniteHomology
import Canon.Lemmas.FurtherTheory.MarkedWeb.GraphHomology
import Canon.Lemmas.FurtherTheory.MarkedWeb.LoopHomology
import Canon.Lemmas.FurtherTheory.MarkedWeb.NullHomotopy
import Canon.Lemmas.FurtherTheory.MarkedWeb.OpenHomology
import Canon.Lemmas.FurtherTheory.MarkedWeb.Renumber
import Canon.Lemmas.FoamCategories.ColouredKR.Koszul
import Canon.Lemmas.FoamCategories.Comparison.MarkedWebRows
import Canon.Lemmas.FoamCategories.Comparison.OpenWebs
import Canon.Topology.Knot.KhovanovRozansky.GraphHomology.Sanity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the factorizations of marked webs

The differential squares to the potential of the web, a mark gives Khovanov and Rozansky's arc
factorization, a splitting vertex is shifted and takes the elementary symmetric polynomials of the
union, the first entries telescope from `e₁` on, and the identity of an arc is not null-homotopic
while zero is; no web has a dead end; a wide edge and a marked loop give the factorizations of
Khovanov and Rozansky; the coefficient of `e_∅` is linear and homogeneous, but no morphism.  A
merge followed by a split has the shift of a wide edge.  A wide edge has the first entries `u₁` and
`u₂` of Khovanov and Rozansky and the potential `x₁^{N+1} + x₂^{N+1} - x₃^{N+1} - x₄^{N+1}`; the
potential of every web lies in the variables of its boundary, as for the two wide edges of their
Figure 7.  At a vertex of any valence every homogeneous choice of first entries with that potential
gives an isomorphic factorization; a vertex is never empty, keeps a non-erased segment on both
sides or on neither, and does not care how its segments are ordered.  The orders at the vertices
say which webs lie in the plane, connected or not, and the factorization does not depend on them or
on the numbering of the vertices; over an algebra in which the variables of an edge are `0` its
vertex is one with all edges out or all in, of the potential of Khovanov and Rozansky; the pieces
of a split, a merge and a wide edge have their degrees; the null-homotopic maps form an ideal, with
the examples of Khovanov and Rozansky, and their homotopies are linear over the ring of the
boundary and no more.

The homology of a closed web is the kernel of the differential modulo its range and the direct sum
of its pieces, and it is the homology `H(Γ)` of the MOY graph; a loop labelled `a` contributes the
cohomology of a Grassmannian, of graded dimension `[N]` for `a = 1`.  The homology of every web has
finite dimension, does not change with a further mark and depends on the homotopy class of the
factorization alone.
-/

namespace FoamCat

open MvPolynomial

namespace MarkedWeb

namespace Sanity

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (k : Type) [CommRing k]

/-- The potential of a vertex: the value of `p_{N+1}` at the union of the alphabets leaving it
minus that at the union of those entering it. -/
noncomputable def vertexPotential (N : ℕ) (v : Fin W.numVertices) : MvPolynomial W.Var k :=
  aeval (fun i : Fin (W.size v) => W.esymmUnion k (W.outs v) ((i : ℕ) + 1))
      (powerSumInElementary k (W.size v) N) -
    aeval (fun i : Fin (W.size v) => W.esymmUnion k (W.ins v) ((i : ℕ) + 1))
      (powerSumInElementary k (W.size v) N)

/-- A sum over the rows is a sum over the vertices and positions. -/
theorem sum_row (f : (Σ v : Fin W.numVertices, Fin (W.size v)) → MvPolynomial W.Var k) :
    ∑ r, f (W.row r) = ∑ s, f s :=
  Equiv.sum_comp (finSigmaFinEquiv.symm : Fin W.numRows ≃ _) f

/-- The rows at one vertex add up to its potential. -/
theorem sum_at_vertex (N : ℕ) (v : Fin W.numVertices) :
    ∑ i : Fin (W.size v), telescopingQuotient k (powerSumInElementary k (W.size v) N)
        (fun i => W.esymmUnion k (W.outs v) ((i : ℕ) + 1))
        (fun i => W.esymmUnion k (W.ins v) ((i : ℕ) + 1)) i *
      (W.esymmUnion k (W.outs v) (i + 1) - W.esymmUnion k (W.ins v) (i + 1)) =
      vertexPotential W k N v :=
  MvPolynomial.sum_telescopingQuotient_mul_sub k _ _ _

/-- The product of the two entries of a row, through its vertex and position. -/
theorem rowLeft_mul_rowRight (N : ℕ) (r : Fin W.numRows) :
    W.rowLeft k N r * W.rowRight k r =
      (fun s : (Σ v : Fin W.numVertices, Fin (W.size v)) =>
        telescopingQuotient k (powerSumInElementary k (W.size s.1) N)
          (fun i => W.esymmUnion k (W.outs s.1) ((i : ℕ) + 1))
          (fun i => W.esymmUnion k (W.ins s.1) ((i : ℕ) + 1)) s.2 *
        (W.esymmUnion k (W.outs s.1) (s.2 + 1) - W.esymmUnion k (W.ins s.1) (s.2 + 1)))
      (W.row r) := by
  rw [rowLeft, rowRight]

/-- The rows of a web add up to the sum of the potentials of its vertices. -/
theorem sum_rowLeft_mul_rowRight (N : ℕ) :
    ∑ r, W.rowLeft k N r * W.rowRight k r = ∑ v, vertexPotential W k N v := by
  rw [Finset.sum_congr rfl fun r _ => rowLeft_mul_rowRight W k N r]
  refine (sum_row W k fun s : (Σ v : Fin W.numVertices, Fin (W.size v)) =>
    telescopingQuotient k (powerSumInElementary k (W.size s.1) N)
      (fun i => W.esymmUnion k (W.outs s.1) ((i : ℕ) + 1))
      (fun i => W.esymmUnion k (W.ins s.1) ((i : ℕ) + 1)) s.2 *
    (W.esymmUnion k (W.outs s.1) (s.2 + 1) - W.esymmUnion k (W.ins s.1) (s.2 + 1))).trans ?_
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun v _ => sum_at_vertex W k N v

/-- The differential of the factorization of a web squares to its potential. -/
theorem differential_differential (N : ℕ) (x : W.Space k) :
    W.differential k N (W.differential k N x) = (∑ v, vertexPotential W k N v) • x := by
  rw [← sum_rowLeft_mul_rowRight]
  exact Koszul.linearCombination_linearCombination (W.rowLeft k N) (W.rowRight k) x

/-- Over every algebra the differential squares to the potential of the web there. -/
theorem differential_differential_algebra (N : ℕ) {A : Type} [CommRing A]
    [Algebra (MvPolynomial W.Var k) A] (x : Finset (Fin W.numRows) →₀ A) :
    W.differential k N (W.differential k N x) =
      algebraMap (MvPolynomial W.Var k) A (∑ v, vertexPotential W k N v) • x := by
  have h := Koszul.linearCombination_linearCombination
    (fun r => algebraMap (MvPolynomial W.Var k) A (W.rowLeft k N r))
    (fun r => algebraMap (MvPolynomial W.Var k) A (W.rowRight k r)) x
  simp only [← apply_ite (algebraMap (MvPolynomial W.Var k) A), ← map_mul, ← map_sum,
    sum_rowLeft_mul_rowRight] at h
  exact h

/-- Colour is conserved: over all vertices of a web the colours of the segments that leave add
up to those of the segments that enter. -/
theorem sum_colour_outs (v : List (Fin W.numVertices)) :
    (((v.map W.outs).flatten).map W.colour).sum = (((v.map W.ins).flatten).map W.colour).sum := by
  induction v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, ih]
    exact congrArg (· + _) (W.balanced a)

/-- No web has a single boundary segment of colour `1`: a strand does not end inside a web. -/
theorem isEmpty_dead_end : IsEmpty (MarkedWeb (Fin 1) fun _ => 1) := by
  refine ⟨fun W => ?_⟩
  have h := sum_colour_outs W (List.finRange W.numVertices)
  simp only [← List.ofFn_eq_map] at h
  classical
  rw [← List.sum_toFinset _ W.outs_nodup, ← List.sum_toFinset _ W.ins_nodup] at h
  have hsplit : ∀ s : Finset (Fin 1 ⊕ W.Inner), (∀ i, Sum.inr i ∈ s) →
      ∑ x ∈ s, W.colour x = (∑ i, W.colInner i) + if Sum.inl 0 ∈ s then 1 else 0 := by
    intro s hs
    have : s = (Finset.univ.map .inr) ∪ (if Sum.inl 0 ∈ s then {Sum.inl 0} else ∅) := by
      ext (b | i)
      · obtain rfl := Subsingleton.elim b 0
        by_cases hb : (Sum.inl 0 : Fin 1 ⊕ W.Inner) ∈ s <;> simp [hb]
      · simp [hs i]
    by_cases hb : (Sum.inl 0 : Fin 1 ⊕ W.Inner) ∈ s
    · rw [if_pos hb] at this ⊢
      rw [this, Finset.sum_union (by simp)]
      simp [colour]
    · rw [if_neg hb] at this ⊢
      rw [this]
      simp [colour]
  rw [hsplit _ fun i => List.mem_toFinset.2 (W.inner_mem i).1,
    hsplit _ fun i => List.mem_toFinset.2 (W.inner_mem i).2] at h
  have hb := W.boundary_mem 0
  simp only [List.mem_toFinset] at h
  split_ifs at h with h1 h2 h2 <;> first | omega | tauto

/-- A mark on a strand of colour `1`, from the segment `1` to the segment `0`. -/
def thinMark : MarkedWeb (Fin 2) (fun _ => 1) where
  Inner := Empty
  colInner := Empty.elim
  numVertices := 1
  outs _ := [Sum.inl 0]
  ins _ := [Sum.inl 1]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced _ := rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := s.elim
  boundary_mem b := by fin_cases b <;> simp

/-- The single row of a mark. -/
theorem eq_of_row (r s : Fin thinMark.numRows) : r = s :=
  Fin.ext (by
    have h : thinMark.numRows = 1 := rfl
    omega)

/-- A vertex splitting the colour `5` into `2` and `3`. -/
def split : MarkedWeb (Fin 3) ![2, 3, 5] where
  Inner := Empty
  colInner := Empty.elim
  numVertices := 1
  outs _ := [Sum.inl 0, Sum.inl 1]
  ins _ := [Sum.inl 2]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced _ := rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := s.elim
  boundary_mem b := by fin_cases b <;> simp

/-- A vertex merging the colours `2` and `3` into `5`. -/
def merge : MarkedWeb (Fin 3) ![2, 3, 5] where
  Inner := Empty
  colInner := Empty.elim
  numVertices := 1
  outs _ := [Sum.inl 2]
  ins _ := [Sum.inl 0, Sum.inl 1]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced _ := rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := s.elim
  boundary_mem b := by fin_cases b <;> simp

/-- A splitting vertex is shifted down by the product of the two colours, a merging one is not. -/
theorem shift_split : split.shift = -6 ∧ merge.shift = 0 := by
  constructor <;> decide

/-- A splitting vertex has one row for each elementary symmetric polynomial of the thick edge. -/
theorem numRows_split : split.numRows = 5 ∧ thinMark.numRows = 1 := by
  constructor <;> decide

/-- The degree of the odd generator of a mark of colour `1` is `1 - N`, as for the arc of
Khovanov and Rozansky, and the degrees at a splitting vertex rise by `2`. -/
theorem rowDegree_thinMark (N : ℕ) :
    thinMark.rowDegree N ⟨0, by decide⟩ = 1 - (N : ℤ) := by
  have h : ((thinMark.row ⟨0, by decide⟩).2 : ℕ) = 0 := by decide
  simp only [rowDegree, h]
  push_cast
  ring

/-- The variable of the segment `i` of a mark of colour `1`. -/
noncomputable def thinVar (i : Fin 2) : MvPolynomial thinMark.Var k :=
  X ⟨Sum.inl i, ⟨0, Nat.one_pos⟩⟩

/-- The elementary symmetric polynomial `e₁` of a segment of colour `1` is its variable. -/
theorem esymmUnion_thinMark (i : Fin 2) :
    thinMark.esymmUnion k [Sum.inl i] 1 = thinVar k i := by
  unfold esymmUnion
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [show (Finset.univ : Finset (Fin (thinMark.colour (Sum.inl i)))) = {⟨0, Nat.one_pos⟩} from
    rfl, Finset.sum_singleton]
  simp [thinVar, Polynomial.coeff_one]

/-- The second entry at a mark of colour `1` is `x₀ - x₁`. -/
theorem rowRight_thinMark (r : Fin thinMark.numRows) :
    thinMark.rowRight k r = thinVar k 0 - thinVar k 1 := by
  have h : ((thinMark.row r).2 : ℕ) = 0 := by
    have := (thinMark.row r).2.isLt
    have : thinMark.size (thinMark.row r).1 = 1 := rfl
    omega
  rw [rowRight, h]
  exact congrArg₂ (· - ·) (esymmUnion_thinMark k 0) (esymmUnion_thinMark k 1)

/-- The potential of a mark of colour `1` is `x₀^{N+1} - x₁^{N+1}`, the outgoing end counted
positively. -/
theorem vertexPotential_thinMark (N : ℕ) (v : Fin thinMark.numVertices) :
    vertexPotential thinMark k N v = thinVar k 0 ^ (N + 1) - thinVar k 1 ^ (N + 1) := by
  have hp : powerSumInElementary k 1 N = X 0 ^ (N + 1) :=
    MatrixFactorizationSanity.powerSumInElementary_eq_of_aeval_esymm k 1 N (X 0 ^ (N + 1)) (by
      simp [esymm, psum, Finset.powersetCard_one])
  have h1 : ∀ (l : List (Fin 2 ⊕ thinMark.Inner)),
      aeval (fun i : Fin 1 => thinMark.esymmUnion k l ((i : ℕ) + 1))
        (powerSumInElementary k 1 N) = thinMark.esymmUnion k l 1 ^ (N + 1) := fun l => by
    simp [hp]
  exact congrArg₂ (· - ·) ((h1 _).trans (congrArg (· ^ (N + 1)) (esymmUnion_thinMark k 0)))
    ((h1 _).trans (congrArg (· ^ (N + 1)) (esymmUnion_thinMark k 1)))

/-- The first entry at a mark of colour `1` times `x₀ - x₁` is `x₀^{N+1} - x₁^{N+1}`: the arc
factorization of Khovanov and Rozansky, with the potential of the outgoing end counted
positively. -/
theorem differential_differential_thinMark (N : ℕ) (x : thinMark.Space k) :
    thinMark.differential k N (thinMark.differential k N x) =
      (thinVar k 0 ^ (N + 1) - thinVar k 1 ^ (N + 1)) • x := by
  rw [differential_differential]
  exact congrArg (· • x) ((Fin.sum_univ_one (fun v : Fin 1 => vertexPotential thinMark k N v)).trans
    (vertexPotential_thinMark k N ⟨0, Nat.one_pos⟩))

/-- Zero is null-homotopic. -/
theorem isNullHomotopic_zero (W' : MarkedWeb B col) (N : ℕ) (j : ℤ) :
    IsNullHomotopic N (0 : W.Space k →ₗ[k] W'.Space k) j :=
  ⟨0, fun p x => by simp, fun ε' j' x _ => (W'.piece k N _ _).zero_mem, by simp⟩

/-- The first entry at a mark of colour `1` is `∑ x₀ⁱ x₁^{N-i}`. -/
theorem rowLeft_thinMark [IsDomain k] (N : ℕ) (r : Fin thinMark.numRows) :
    thinMark.rowLeft k N r =
      ∑ i ∈ Finset.range (N + 1), thinVar k 0 ^ i * thinVar k 1 ^ (N - i) := by
  have h := sum_rowLeft_mul_rowRight thinMark k N
  have hu : (Finset.univ : Finset (Fin thinMark.numRows)) = {r} := by
    ext s
    simpa using eq_of_row s r
  rw [hu, Finset.sum_singleton, rowRight_thinMark] at h
  refine mul_right_cancel₀ (b := thinVar k 0 - thinVar k 1) ?_ (h.trans ?_)
  · rw [sub_ne_zero]
    intro e
    have := X_injective (R := k) e
    simp at this
  · exact ((Fin.sum_univ_one (fun v : Fin 1 => vertexPotential thinMark k N v)).trans
      (vertexPotential_thinMark k N ⟨0, Nat.one_pos⟩)).trans (geom_sum₂_mul _ _ _).symm

/-- The entries of a mark of colour `1` vanish at the origin. -/
theorem constantCoeff_entries [IsDomain k] {N : ℕ} (hN : 0 < N) (r : Fin thinMark.numRows) :
    constantCoeff (thinMark.rowRight k r) = 0 ∧ constantCoeff (thinMark.rowLeft k N r) = 0 := by
  refine ⟨by rw [rowRight_thinMark]; simp [thinVar], ?_⟩
  rw [rowLeft_thinMark, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [thinVar, hN.ne']
  · simp [thinVar, hi.ne']

/-- At a mark of colour `1` the generator `e_∅` is even of degree `0`, multiplication by a
variable raises the degree by `2`, and the other generator is odd of degree `1 - N`. -/
theorem mem_piece_thinMark (N : ℕ) (r : Fin thinMark.numRows) (i : Fin 2) :
    (Finsupp.single ∅ 1 : thinMark.Space k) ∈ thinMark.piece k N 0 0 ∧
      (Finsupp.single ∅ (thinVar k i) : thinMark.Space k) ∈ thinMark.piece k N 0 2 ∧
      (Finsupp.single {r} 1 : thinMark.Space k) ∈ thinMark.piece k N 1 (1 - N) := by
  have hr : thinMark.genDegree N {r} = 1 - (N : ℤ) := by
    rw [genDegree, Finset.sum_singleton, eq_of_row r ⟨0, by decide⟩, rowDegree_thinMark,
      show thinMark.shift = 0 by decide, zero_add]
  have h0 : thinMark.genDegree N ∅ = 0 := by
    rw [genDegree, Finset.sum_empty, show thinMark.shift = 0 by decide, zero_add]
  refine ⟨fun S => ?_, fun S => ?_, fun S => ?_⟩ <;> rw [Finsupp.single_apply] <;>
    split_ifs with h
  · subst h; exact ⟨by simp, by simpa [h0] using isWeightedHomogeneous_one k varDegree⟩
  · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k varDegree _⟩
  · subst h
    exact ⟨by simp, by simpa [h0, thinVar, varDegree] using
      isWeightedHomogeneous_X k varDegree (⟨Sum.inl i, ⟨0, Nat.one_pos⟩⟩ : thinMark.Var)⟩
  · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k varDegree _⟩
  · subst h; exact ⟨by simp, by simpa [hr] using isWeightedHomogeneous_one k varDegree⟩
  · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k varDegree _⟩

/-- The differential at a mark of colour `1` takes `e_∅` to an odd element of degree `N + 1`, and
`e_∅` itself is neither odd nor of degree `2`. -/
theorem differential_mem_piece_thinMark [IsDomain k] (N : ℕ) :
    thinMark.differential k N (Finsupp.single ∅ 1) ∈ thinMark.piece k N 1 (N + 1) ∧
      (Finsupp.single ∅ 1 : thinMark.Space k) ∉ thinMark.piece k N 1 0 ∧
      (Finsupp.single ∅ 1 : thinMark.Space k) ∉ thinMark.piece k N 0 2 := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [differential, Finsupp.linearCombination_single, one_smul]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [if_neg (Finset.notMem_empty r), Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
    intro S
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      have e : symmDiff ∅ {r} = ({r} : Finset (Fin thinMark.numRows)) := by
        ext; simp [Finset.mem_symmDiff]
      refine ⟨by simp [e], ?_⟩
      rw [e, rowLeft_thinMark, genDegree, Finset.sum_singleton, eq_of_row r ⟨0, by decide⟩,
        rowDegree_thinMark, show thinMark.shift = 0 by decide]
      refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
      have := Finset.mem_range_succ_iff.mp hi
      convert ((isWeightedHomogeneous_X k varDegree
        (⟨Sum.inl 0, ⟨0, Nat.one_pos⟩⟩ : thinMark.Var)).pow i).mul
        ((isWeightedHomogeneous_X k varDegree
          (⟨Sum.inl 1, ⟨0, Nat.one_pos⟩⟩ : thinMark.Var)).pow (N - i)) using 1
      · rfl
      · simp [varDegree, Nat.cast_sub this]; ring
    · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k varDegree _⟩
  · simpa using (h ∅).1 (by simp)
  · have h0 : thinMark.genDegree N ∅ = 0 := by
      rw [genDegree, Finset.sum_empty, show thinMark.shift = 0 by decide, zero_add]
    have := (h ∅).2.inj_right (n := 0) (by simp)
      (by simpa using isWeightedHomogeneous_one k varDegree)
    simp [h0] at this

/-- The identity of the factorization of a mark of colour `1` is not null-homotopic: all entries
of its differential vanish at the origin, so those of `h d + d h` do too. -/
theorem not_isNullHomotopic_id {N : ℕ} (hN : 0 < N) :
    ¬ IsNullHomotopic N (LinearMap.id : thinMark.Space ℚ →ₗ[ℚ] thinMark.Space ℚ) 0 := by
  rintro ⟨h, hlin, -, he⟩
  have key : ∀ y : thinMark.Space ℚ, ∀ T,
      constantCoeff ((thinMark.differential ℚ N y) T) = 0 := by
    intro y T
    rw [differential, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      map_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, map_mul, map_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
    obtain ⟨h1, h2⟩ := constantCoeff_entries ℚ hN r
    rw [Finsupp.single_apply]
    split_ifs <;> simp [h1, h2]
  have key' : ∀ (y : thinMark.Space ℚ), (∀ T, constantCoeff (y T) = 0) →
      ∀ T, constantCoeff (h y T) = 0 := by
    intro y hy T
    have hsum : y = ∑ S : Finset (Fin thinMark.numRows), Finsupp.single S (y S) :=
      (Finsupp.univ_sum_single y).symm
    rw [hsum, map_sum, Finsupp.finsetSum_apply, map_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    have hb : ∃ p : MvPolynomial thinMark.BoundaryVar ℚ,
        thinMark.boundaryInclusion ℚ p = y S := by
      refine exists_rename_eq_of_vars_subset_range (y S) _ (fun a b hab => ?_) ?_
      · obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := a, b
        cases hab
        rfl
      · rintro ⟨s, i⟩ -
        rcases s with s | s
        · exact ⟨⟨s, i⟩, rfl⟩
        · exact s.elim
    obtain ⟨p, hp⟩ := hb
    have hc : constantCoeff p = 0 := by
      rw [← hy S, ← hp, boundaryInclusion, constantCoeff_rename]
    have : (Finsupp.single S (y S) : thinMark.Space ℚ) =
        thinMark.boundaryInclusion ℚ p • Finsupp.single S 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, hp]
    rw [this, hlin, Finsupp.smul_apply, smul_eq_mul, map_mul]
    refine mul_eq_zero_of_left ?_ _
    rw [boundaryInclusion, constantCoeff_rename, hc]
  have e := congrArg (fun f : thinMark.Space ℚ →ₗ[ℚ] thinMark.Space ℚ =>
    constantCoeff ((f (Finsupp.single ∅ 1)) ∅)) he
  simp only [LinearMap.id_apply, Finsupp.single_eq_same, map_one, LinearMap.add_apply,
    LinearMap.comp_apply, Finsupp.add_apply, map_add, LinearMap.restrictScalars_apply] at e
  rw [key' _ (key _) _, key _ _] at e
  simp at e

/-- Taking the coefficient of `e_∅` at a mark of colour `1` is linear over the boundary ring and
homogeneous of degree `0`, but it does not commute with the differential, so it is no morphism. -/
theorem not_isMorphism_projection :
    let f : thinMark.Space ℚ →ₗ[ℚ] thinMark.Space ℚ :=
      (Finsupp.lsingle ∅).comp (Finsupp.lapply ∅)
    IsBoundaryLinear f ∧ IsHomogeneous 2 f 0 0 ∧ ¬ IsMorphism 2 f 0 := by
  intro f
  refine ⟨fun p x => by simp [f], fun ε j x hx S => ?_, fun h => ?_⟩
  · simp only [f, add_zero, LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply]
    rw [Finsupp.single_apply]
    split_ifs with hS
    · exact hS ▸ hx ∅
    · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero ℚ varDegree _⟩
  · let r : Fin thinMark.numRows := ⟨0, by decide⟩
    have e : thinMark.differential ℚ 2 (Finsupp.single {r} 1) =
        Finsupp.single ∅ (thinVar ℚ 0 - thinVar ℚ 1) := by
      rw [differential, Finsupp.linearCombination_single, one_smul,
        show (Finset.univ : Finset (Fin thinMark.numRows)) = {r} by decide,
        Finset.sum_singleton, symmDiff_self, if_pos (Finset.mem_singleton_self r),
        rowRight_thinMark, show (({r} : Finset _).filter (· < r)).card = 0 by decide, pow_zero,
        one_mul]
      rfl
    have h0 := congrArg (fun F : thinMark.Space ℚ →ₗ[ℚ] thinMark.Space ℚ =>
      F (Finsupp.single {r} 1) ∅) h.2.2
    simp [f, e] at h0
    have := congrArg (MvPolynomial.eval fun v : thinMark.Var =>
      Sum.elim (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0) (fun _ => 0) v.1) h0
    norm_num [thinVar] at this

/-- A mark on a strand of colour `2`. -/
def doubleMark : MarkedWeb (Fin 2) (fun _ => 2) where
  Inner := Empty
  colInner := Empty.elim
  numVertices := 1
  outs _ := [Sum.inl 0]
  ins _ := [Sum.inl 1]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced _ := rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := s.elim
  boundary_mem b := by fin_cases b <;> simp

/-- The variable `e₂` of the segment `i` of a mark of colour `2`. -/
noncomputable def secondVar (i : Fin 2) : MvPolynomial doubleMark.Var k :=
  X ⟨Sum.inl i, ⟨1, Nat.one_lt_two⟩⟩

/-- The elementary symmetric polynomial `e₂` of a segment of colour `2` is its second variable. -/
theorem esymmUnion_doubleMark (i : Fin 2) :
    doubleMark.esymmUnion k [Sum.inl i] 2 = secondVar k i := by
  unfold esymmUnion
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [show (Finset.univ : Finset (Fin (doubleMark.colour (Sum.inl i)))) =
      {⟨0, Nat.two_pos⟩, ⟨1, Nat.one_lt_two⟩} from rfl,
    Finset.sum_pair (fun h => by simpa using congrArg Fin.val h)]
  simp [secondVar, Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- The first row of a mark of colour `2`. -/
def doubleRow₀ : Fin doubleMark.numRows := ⟨0, by decide⟩

/-- The second row of a mark of colour `2`. -/
def doubleRow₁ : Fin doubleMark.numRows := ⟨1, by decide⟩

/-- The differential of a mark of colour `2` removes the second odd generator from the product of
both with the sign `-`, after passing the first. -/
theorem differential_doubleMark (N : ℕ) :
    doubleMark.differential k N (Finsupp.single {doubleRow₀, doubleRow₁} 1) {doubleRow₀} =
      -(secondVar k 0 - secondVar k 1) := by
  rw [differential, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply,
    Finset.sum_eq_single doubleRow₁]
  · have h1 : symmDiff ({doubleRow₀, doubleRow₁} : Finset (Fin doubleMark.numRows)) {doubleRow₁} =
        {doubleRow₀} := by decide
    have h2 : (({doubleRow₀, doubleRow₁} : Finset (Fin doubleMark.numRows)).filter
        (· < doubleRow₁)).card = 1 := by decide
    rw [h1, Finsupp.single_eq_same, if_pos (by decide), h2, pow_one, neg_one_mul, rowRight,
      show ((doubleMark.row doubleRow₁).2 : ℕ) = 1 by decide]
    exact congrArg Neg.neg (congrArg₂ (· - ·) (esymmUnion_doubleMark k 0)
      (esymmUnion_doubleMark k 1))
  · intro r _ hr
    rw [Finsupp.single_apply, if_neg]
    revert hr
    revert r
    decide
  · simp

/-- The variable `e₁` of the segment `i` of a mark of colour `2`. -/
noncomputable def firstVar (i : Fin 2) : MvPolynomial doubleMark.Var k :=
  X ⟨Sum.inl i, ⟨0, Nat.two_pos⟩⟩

/-- The elementary symmetric polynomial `e₁` of a segment of colour `2` is its first variable. -/
theorem esymmUnion_one_doubleMark (i : Fin 2) :
    doubleMark.esymmUnion k [Sum.inl i] 1 = firstVar k i := by
  unfold esymmUnion
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [show (Finset.univ : Finset (Fin (doubleMark.colour (Sum.inl i)))) =
      {⟨0, Nat.two_pos⟩, ⟨1, Nat.one_lt_two⟩} from rfl,
    Finset.sum_pair (fun h => by simpa using congrArg Fin.val h)]
  simp [firstVar, Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- For `sl₂` the first entry of the second row of a mark of colour `2` is `-3` times `e₁` of the
segment entering: the entries telescope from `e₁` on. -/
theorem rowLeft_doubleMark :
    doubleMark.rowLeft ℚ 2 doubleRow₁ = -3 * firstVar ℚ 1 := by
  have hrow : doubleMark.row doubleRow₁ = ⟨⟨0, by decide⟩, ⟨1, Nat.one_lt_two⟩⟩ := by decide
  rw [rowLeft, hrow]
  refine mul_right_cancel₀ (b := secondVar ℚ 0 - secondVar ℚ 1) ?_ ?_
  · rw [sub_ne_zero]
    intro e
    have := X_injective (R := ℚ) e
    simp at this
  · rw [← esymmUnion_doubleMark ℚ 0, ← esymmUnion_doubleMark ℚ 1]
    refine (MatrixFactorizationSanity.telescopingQuotient_mul_sub_eq_successive_difference ℚ _
      (fun i : Fin 2 => doubleMark.esymmUnion ℚ [Sum.inl 0] ((i : ℕ) + 1))
      (fun i : Fin 2 => doubleMark.esymmUnion ℚ [Sum.inl 1] ((i : ℕ) + 1)) 1).trans ?_
    rw [show powerSumInElementary ℚ (doubleMark.size ⟨0, by decide⟩) 2 = _ from
      MatrixFactorizationSanity.powerSumInElementary_two_two]
    simp [esymmUnion_one_doubleMark, esymmUnion_doubleMark, map_ofNat]
    ring

/-- At a splitting vertex `e₁` of the union of the two edges is `a₁ + b₁` and `e₂` is
`a₂ + b₂ + a₁ b₁`. -/
theorem esymmUnion_split :
    split.esymmUnion k [Sum.inl 0, Sum.inl 1] 1 =
        X ⟨Sum.inl 0, ⟨0, Nat.two_pos⟩⟩ + X ⟨Sum.inl 1, ⟨0, Nat.succ_pos 2⟩⟩ ∧
      split.esymmUnion k [Sum.inl 0, Sum.inl 1] 2 =
        X ⟨Sum.inl 0, ⟨1, Nat.one_lt_two⟩⟩ + X ⟨Sum.inl 1, ⟨1, Nat.succ_lt_succ Nat.two_pos⟩⟩ +
          X ⟨Sum.inl 0, ⟨0, Nat.two_pos⟩⟩ * X ⟨Sum.inl 1, ⟨0, Nat.succ_pos 2⟩⟩ := by
  unfold esymmUnion
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [show (Finset.univ : Finset (Fin (split.colour (Sum.inl (0 : Fin 3))))) =
      {⟨0, Nat.two_pos⟩, ⟨1, Nat.one_lt_two⟩} from rfl,
    show (Finset.univ : Finset (Fin (split.colour (Sum.inl (1 : Fin 3))))) =
      {⟨0, Nat.succ_pos 2⟩, ⟨1, Nat.succ_lt_succ Nat.two_pos⟩, ⟨2, Nat.lt_succ_self 2⟩} from rfl,
    Finset.sum_pair (fun h => by simpa using congrArg Fin.val h),
    Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff])]
  constructor <;>
    simp [add_mul, mul_add, Polynomial.coeff_one, Polynomial.coeff_X_pow, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul'] <;>
    ring

/-- For `sl₀` the entry `1` contracts the arc: its identity is null-homotopic. -/
theorem isNullHomotopic_id_zero :
    IsNullHomotopic 0 (LinearMap.id : thinMark.Space ℚ →ₗ[ℚ] thinMark.Space ℚ) 0 := by
  let r : Fin thinMark.numRows := ⟨0, by decide⟩
  let H : thinMark.Space ℚ →ₗ[MvPolynomial thinMark.Var ℚ] thinMark.Space ℚ :=
    (Finsupp.lsingle ∅).comp (Finsupp.lapply {r})
  have hdeg : thinMark.genDegree 0 {r} = 1 ∧ thinMark.genDegree 0 ∅ = 0 := by
    simp [genDegree, r, rowDegree_thinMark, show thinMark.shift = 0 by decide]
  refine ⟨H.restrictScalars ℚ, fun p x => H.map_smul _ _, fun ε j x hx S => ?_, ?_⟩
  · change ((S.card : ZMod 2) ≠ ε + 1 → Finsupp.single ∅ (x {r}) S = 0) ∧
      IsWeightedHomogeneous varDegree (Finsupp.single ∅ (x {r}) S) _
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      refine ⟨fun he => (hx {r}).1 fun h1 => he ?_, ?_⟩
      · rw [← h1, Finset.card_empty, Finset.card_singleton, Nat.cast_zero, Nat.cast_one]
        decide
      · have := (hx {r}).2
        rw [hdeg.1] at this
        convert this using 1
        rw [hdeg.2]
        ring
    · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero ℚ varDegree _⟩
  · refine Finsupp.lhom_ext fun S p => ?_
    have hd : ∀ T q, thinMark.differential ℚ 0 (Finsupp.single T q) =
        Finsupp.single (symmDiff T {r}) (if r ∈ T then q * (thinVar ℚ 0 - thinVar ℚ 1) else q) := by
      intro T q
      rw [differential, Finsupp.linearCombination_single, Fintype.sum_eq_single r
        (fun s hs => absurd (eq_of_row s r) hs), Finset.filter_false_of_mem
        (fun s _ => by simp [eq_of_row s r]), Finsupp.smul_single, smul_eq_mul,
        rowRight_thinMark, rowLeft_thinMark]
      split_ifs <;> simp
    have hS : S = ∅ ∨ S = {r} := by
      rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
      · exact .inl h
      · exact .inr (Finset.ext fun x => by simp [eq_of_row x a, eq_of_row r a, ha])
    have e1 : symmDiff (∅ : Finset (Fin thinMark.numRows)) {r} = {r} := by decide
    have ne : ({r} : Finset (Fin thinMark.numRows)) ≠ ∅ := Finset.singleton_ne_empty r
    rcases hS with rfl | rfl
    · simp [H, hd, e1]
    · simp [H, hd, e1, ne]

/-- A wide edge of Khovanov and Rozansky with the marks `0`, `1` ahead and `2`, `3` behind: one
vertex with two segments leaving and two entering. -/
@[reducible] def wideEdge : MarkedWeb (Fin 4) (fun _ => 1) where
  Inner := Empty
  colInner := Empty.elim
  numVertices := 1
  outs _ := [Sum.inl 0, Sum.inl 1]
  ins _ := [Sum.inl 2, Sum.inl 3]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced _ := rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := s.elim
  boundary_mem b := by fin_cases b <;> simp

/-- The variable of the segment `i` of a wide edge. -/
noncomputable def wideVar (i : Fin 4) : MvPolynomial wideEdge.Var k :=
  X ⟨Sum.inl i, ⟨0, Nat.one_pos⟩⟩

/-- The symmetric polynomials of two segments of colour `1` of a wide edge. -/
theorem esymmUnion_wideEdge (i j : Fin 4) :
    wideEdge.esymmUnion k [Sum.inl i, Sum.inl j] 1 = wideVar k i + wideVar k j ∧
      wideEdge.esymmUnion k [Sum.inl i, Sum.inl j] 2 = wideVar k i * wideVar k j := by
  have h : ∀ l : Fin 4, (Finset.univ : Finset (Fin (wideEdge.colour (Sum.inl l)))) =
      {⟨0, Nat.one_pos⟩} := fun l => rfl
  constructor <;> unfold esymmUnion <;>
    simp [h, wideVar, mul_add, add_mul, Polynomial.coeff_one, ← mul_assoc, Polynomial.coeff_X]

/-- The factorization of a wide edge has Khovanov and Rozansky's rows `x₁ + x₂ - x₃ - x₄` and
`x₁ x₂ - x₃ x₄`, their odd generators in the degrees `1 - N` and `3 - N`, and the shift `-1`. -/
theorem rows_wideEdge (N : ℕ) :
    wideEdge.shift = -1 ∧ wideEdge.numRows = 2 ∧
      wideEdge.rowRight k ⟨0, by decide⟩ = wideVar k 0 + wideVar k 1 - (wideVar k 2 + wideVar k 3) ∧
      wideEdge.rowRight k ⟨1, by decide⟩ = wideVar k 0 * wideVar k 1 - wideVar k 2 * wideVar k 3 ∧
      wideEdge.rowDegree N ⟨0, by decide⟩ = 1 - (N : ℤ) ∧
      wideEdge.rowDegree N ⟨1, by decide⟩ = 3 - (N : ℤ) := by
  have h0 : ((wideEdge.row ⟨0, by decide⟩).2 : ℕ) = 0 := by decide
  have h1 : ((wideEdge.row ⟨1, by decide⟩).2 : ℕ) = 1 := by decide
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [rowRight, h0]
    exact congrArg₂ (· - ·) (esymmUnion_wideEdge k 0 1).1 (esymmUnion_wideEdge k 2 3).1
  · rw [rowRight, h1]
    exact congrArg₂ (· - ·) (esymmUnion_wideEdge k 0 1).2 (esymmUnion_wideEdge k 2 3).2
  · simp only [rowDegree, h0]; push_cast; ring
  · simp only [rowDegree, h1]; push_cast; ring

/-- Two segments of colour `1` merged into a segment of colour `2`, which is then split again: a
wide edge drawn with its middle segment. -/
@[reducible] def mergeSplit : MarkedWeb (Fin 4) (fun _ => 1) where
  Inner := Unit
  colInner _ := 2
  numVertices := 2
  outs := ![[Sum.inr ()], [Sum.inl 0, Sum.inl 1]]
  ins := ![[Sum.inl 2, Sum.inl 3], [Sum.inr ()]]
  outs_ne_nil v := by fin_cases v <;> simp
  ins_ne_nil v := by fin_cases v <;> simp
  balanced v := by fin_cases v <;> rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := by simp
  boundary_mem b := by fin_cases b <;> simp

/-- A merge followed by a split has the shift `-1` of the wide edge: only the pairs of segments
that leave a vertex count, as counting those that enter as well would give `-2`. -/
theorem shift_mergeSplit : mergeSplit.shift = -1 ∧ mergeSplit.shift = wideEdge.shift := by
  constructor <;> decide

/-- An oriented loop of colour `1` with one mark: the segment leaves and enters the one vertex. -/
@[reducible] def loop : MarkedWeb Empty Empty.elim where
  Inner := Unit
  colInner _ := 1
  numVertices := 1
  outs _ := [Sum.inr ()]
  ins _ := [Sum.inr ()]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced _ := rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := by simp
  boundary_mem b := b.elim

/-- A loop with one mark has Khovanov and Rozansky's factorization of a closed arc: the entries
`(N + 1) xᴺ` and `0`, so that its homology is that of the loop without marks. -/
theorem rows_loop (N : ℕ) (r : Fin loop.numRows) :
    loop.rowRight k r = 0 ∧
      loop.rowLeft k N r = ((N : MvPolynomial loop.Var k) + 1) *
        X ⟨Sum.inr (), ⟨0, Nat.one_pos⟩⟩ ^ N := by
  have hp : powerSumInElementary k 1 N = X 0 ^ (N + 1) :=
    MatrixFactorizationSanity.powerSumInElementary_eq_of_aeval_esymm k 1 N (X 0 ^ (N + 1)) (by
      simp [esymm, psum, Finset.powersetCard_one])
  have he : loop.esymmUnion k [Sum.inr ()] 1 = X ⟨Sum.inr (), ⟨0, Nat.one_pos⟩⟩ := by
    unfold esymmUnion
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [show (Finset.univ : Finset (Fin (loop.colour (Sum.inr ())))) = {⟨0, Nat.one_pos⟩} from
      rfl, Finset.sum_singleton]
    simp [Polynomial.coeff_one]
  have hv : ∀ v : Fin loop.numVertices, loop.size v = 1 := fun _ => rfl
  refine ⟨sub_self _, ?_⟩
  have key : ∀ i : Fin 1, telescopingQuotient k (powerSumInElementary k 1 N)
      (fun i => loop.esymmUnion k [Sum.inr ()] ((i : ℕ) + 1))
      (fun i => loop.esymmUnion k [Sum.inr ()] ((i : ℕ) + 1)) i =
        ((N : MvPolynomial loop.Var k) + 1) * X ⟨Sum.inr (), ⟨0, Nat.one_pos⟩⟩ ^ N := by
    intro i
    obtain rfl := Subsingleton.elim i 0
    rw [hp, telescopingQuotient]
    simp only [map_pow, aeval_X, lt_self_iff_false, if_false, if_true]
    rw [MatrixFactorizationSanity.differenceQuotient_self_eq_derivative]
    simp [he]
  exact key (loop.row r).2

/-- A wide edge has the potential of Khovanov and Rozansky: both alphabets of each side count. -/
theorem differential_differential_wideEdge (N : ℕ) (x : wideEdge.Space k) :
    wideEdge.differential k N (wideEdge.differential k N x) =
      (wideVar k 0 ^ (N + 1) + wideVar k 1 ^ (N + 1) -
        (wideVar k 2 ^ (N + 1) + wideVar k 3 ^ (N + 1))) • x := by
  rw [differential_differential]
  refine congrArg (· • x) ((Fin.sum_univ_one fun v : Fin 1 =>
    vertexPotential wideEdge k N v).trans ?_)
  have h : ∀ i j : Fin 4, aeval (fun l : Fin 2 => wideEdge.esymmUnion k [Sum.inl i, Sum.inl j]
      ((l : ℕ) + 1)) (powerSumInElementary k 2 N) =
        wideVar k i ^ (N + 1) + wideVar k j ^ (N + 1) := fun i j => by
    rw [← MatrixFactorizationSanity.aeval_add_mul_powerSumInElementary_two k N (wideVar k i)
      (wideVar k j)]
    congr 2
    funext l
    fin_cases l
    · simpa using (esymmUnion_wideEdge k i j).1
    · simpa using (esymmUnion_wideEdge k i j).2
  exact congrArg₂ (· - ·) (h 0 1) (h 2 3)

/-- The first entries of a wide edge are the `u₁` and `u₂` of Khovanov and Rozansky: with `g` the
power sum in `x + y` and `x y`, the quotients of `g(x₁ + x₂, x₁ x₂) - g(x₃ + x₄, x₁ x₂)` by
`x₁ + x₂ - x₃ - x₄` and of `g(x₃ + x₄, x₁ x₂) - g(x₃ + x₄, x₃ x₄)` by `x₁ x₂ - x₃ x₄`. -/
theorem rowLeft_wideEdge (N : ℕ) :
    let g := fun s t => aeval ![s, t] (powerSumInElementary k 2 N)
    let x := wideVar k
    wideEdge.rowLeft k N ⟨0, by decide⟩ * (x 0 + x 1 - (x 2 + x 3)) =
        g (x 0 + x 1) (x 0 * x 1) - g (x 2 + x 3) (x 0 * x 1) ∧
      wideEdge.rowLeft k N ⟨1, by decide⟩ * (x 0 * x 1 - x 2 * x 3) =
        g (x 2 + x 3) (x 0 * x 1) - g (x 2 + x 3) (x 2 * x 3) := by
  intro g x
  have he (i j : Fin 4) : (fun l : Fin 2 => wideEdge.esymmUnion k [Sum.inl i, Sum.inl j]
      ((l : ℕ) + 1)) = ![x i + x j, x i * x j] := by
    funext l
    fin_cases l
    · simpa using (esymmUnion_wideEdge k i j).1
    · simpa using (esymmUnion_wideEdge k i j).2
  have h := MatrixFactorizationSanity.telescopingQuotient_mul_sub_eq_successive_difference k
    (powerSumInElementary k 2 N) ![x 0 + x 1, x 0 * x 1] ![x 2 + x 3, x 2 * x 3]
  have hl (i : Fin 2) (r : Fin wideEdge.numRows) (hr : wideEdge.row r = ⟨⟨0, by decide⟩, i⟩) :
      wideEdge.rowLeft k N r = telescopingQuotient k (powerSumInElementary k 2 N)
        ![x 0 + x 1, x 0 * x 1] ![x 2 + x 3, x 2 * x 3] i := by
    rw [rowLeft, hr, ← he, ← he]
    rfl
  constructor
  · rw [hl 0 _ (by decide)]
    refine (h 0).trans (congrArg₂ (· - ·) (congrArg (fun f => aeval f _) ?_)
      (congrArg (fun f => aeval f _) ?_)) <;> (funext l; fin_cases l <;> simp)
  · rw [hl 1 _ (by decide)]
    refine (h 1).trans (congrArg₂ (· - ·) (congrArg (fun f => aeval f _) ?_)
      (congrArg (fun f => aeval f _) ?_)) <;> (funext l; fin_cases l <;> simp)

open Classical in
/-- The differential of every web squares to a potential in the variables of the boundary alone,
each segment counting with the sign of its orientation there: the inner marks cancel. -/
theorem differential_differential_eq_boundary (K : Type) [Field K] [CharZero K] [Fintype B]
    (N : ℕ) (x : W.Space K) :
    W.differential K N (W.differential K N x) =
      W.boundaryInclusion K (∑ b, if Sum.inl b ∈ (List.ofFn W.outs).flatten then
        boundaryPower K col N b else -boundaryPower K col N b) • x := by
  rw [differential_differential, ← sum_rowLeft_mul_rowRight, sum_rowLeft_mul_rowRight_eq_flatten,
    ← List.sum_toFinset _ W.outs_nodup, ← List.sum_toFinset _ W.ins_nodup]
  refine congrArg (· • x) ?_
  have h (l : List (B ⊕ W.Inner)) (hl : ∀ i, Sum.inr i ∈ l) :
      ∑ s ∈ l.toFinset, W.segmentPower K N s =
        ∑ b, (if Sum.inl b ∈ l then W.segmentPower K N (Sum.inl b) else 0) +
          ∑ i, W.segmentPower K N (Sum.inr i) := by
    have e : ∑ s ∈ l.toFinset, W.segmentPower K N s =
        ∑ s, if s ∈ l then W.segmentPower K N s else 0 := by
      simp [← List.mem_toFinset, Finset.sum_ite_mem]
    rw [e, Fintype.sum_sum_type]
    simp [hl]
  rw [h _ fun i => (W.inner_mem i).1, h _ fun i => (W.inner_mem i).2, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := W.boundary_mem b
  by_cases ho : Sum.inl b ∈ (List.ofFn W.outs).flatten
  · rw [if_pos ho, if_neg (hb.1 ho), if_pos ho, sub_zero, boundaryInclusion_boundaryPower]
  · rw [if_neg ho, if_pos (not_not.1 fun h => ho (hb.2 h)), if_neg ho, zero_sub, map_neg,
      boundaryInclusion_boundaryPower]

/-- Two wide edges joined by arcs at the inner marks `3`, `5` and `6` of Khovanov and Rozansky's
Figure 7; the boundary marks `0`, …, `5` are their `1`, `2`, `4`, `7`, `8` and `9`. -/
@[reducible] def twoWideEdges : MarkedWeb (Fin 6) (fun _ => 1) where
  Inner := Fin 3
  colInner _ := 1
  numVertices := 4
  outs := ![[Sum.inl 0, Sum.inl 1], [Sum.inr 1, Sum.inr 2], [Sum.inr 0], [Sum.inl 3]]
  ins := ![[Sum.inr 0, Sum.inl 2], [Sum.inl 4, Sum.inl 5], [Sum.inr 1], [Sum.inr 2]]
  outs_ne_nil := by decide
  ins_ne_nil := by decide
  balanced v := by fin_cases v <;> rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := by fin_cases s <;> simp
  boundary_mem b := by fin_cases b <;> simp

/-- The potential of the two wide edges is that of Khovanov and Rozansky,
`x₁^{N+1} + x₂^{N+1} - x₄^{N+1} + x₇^{N+1} - x₈^{N+1} - x₉^{N+1}`. -/
theorem differential_differential_twoWideEdges (K : Type) [Field K] [CharZero K] (N : ℕ)
    (p : twoWideEdges.Space K) :
    let x : Fin 6 → MvPolynomial twoWideEdges.Var K := fun i => X ⟨Sum.inl i, ⟨0, Nat.one_pos⟩⟩
    twoWideEdges.differential K N (twoWideEdges.differential K N p) =
      (x 0 ^ (N + 1) + x 1 ^ (N + 1) - x 2 ^ (N + 1) + x 3 ^ (N + 1) - x 4 ^ (N + 1) -
        x 5 ^ (N + 1)) • p := by
  intro x
  have hp : powerSumInElementary K 1 N = X 0 ^ (N + 1) :=
    MatrixFactorizationSanity.powerSumInElementary_eq_of_aeval_esymm K 1 N (X 0 ^ (N + 1)) (by
      simp [esymm, psum, Finset.powersetCard_one])
  have hb (b : Fin 6) : twoWideEdges.boundaryInclusion K (boundaryPower K (fun _ => 1) N b) =
      x b ^ (N + 1) := by
    rw [boundaryPower, hp, map_pow, aeval_X, map_pow, boundaryInclusion, rename_X]
    rfl
  have ho : ∀ b : Fin 6, Sum.inl b ∈ (List.ofFn twoWideEdges.outs).flatten ↔
      b = 0 ∨ b = 1 ∨ b = 3 := fun b => by fin_cases b <;> simp
  rw [differential_differential_eq_boundary]
  refine congrArg (· • p) ?_
  simp only [map_sum, apply_ite (twoWideEdges.boundaryInclusion K), map_neg, hb, ho]
  simp [Fin.sum_univ_succ]
  ring

/-- The differential of every web has parity `1` and degree `N + 1` for the bigrading. -/
theorem differential_mem_piece (N : ℕ) (ε : ZMod 2) (j : ℤ) {x : W.Space k}
    (hx : x ∈ W.piece k N ε j) : W.differential k N x ∈ W.piece k N (ε + 1) (j + (N + 1)) :=
  W.isHomogeneous_differential k N ε j x hx

/-- The first entries are not unique, and it does not matter: at a vertex of any valence (a web
without inner segments is a family of such vertices) any homogeneous `g_j` with
`∑ g_j (e_j(X) - e_j(Y))` the potential give a factorization isomorphic by maps that keep parity
and degree. -/
theorem differential_choice_irrelevant (K : Type) [Field K] [CharZero K] [IsEmpty W.Inner]
    (N : ℕ) (g : Fin W.numRows → MvPolynomial W.Var K)
    (hg : ∀ r, IsWeightedHomogeneous varDegree (g r)
      (2 * ((N : ℤ) + 1) - 2 * ((((W.row r).2 : ℕ) : ℤ) + 1)))
    (hsum : ∑ r, g r * W.rowRight K r = ∑ v, vertexPotential W K N v) :
    ∃ φ : W.Space K ≃ₗ[MvPolynomial W.Var K] W.Space K,
      IsHomogeneous N (φ.toLinearMap.restrictScalars K) 0 0 ∧
        IsHomogeneous N (φ.symm.toLinearMap.restrictScalars K) 0 0 ∧
          ∀ x, φ (W.differential K N x) =
            Finsupp.linearCombination (MvPolynomial W.Var K)
              (fun S => ∑ r, Finsupp.single (symmDiff S {r})
                ((-1) ^ (S.filter (· < r)).card * if r ∈ S then W.rowRight K r else g r))
              (φ x) :=
  exists_iso_of_sum_eq (W.isExact_rowRight_of_isEmpty K) g hg
    (hsum.trans (sum_rowLeft_mul_rowRight W K N).symm)

/-- The choice is not unique: adding a multiple of one row to another first entry, and taking the
same multiple of that row back, keeps the potential of every web. -/
theorem sum_moved_rows (N : ℕ) (c : MvPolynomial W.Var k) (r s : Fin W.numRows) :
    ∑ l, (W.rowLeft k N l + (Pi.single r (c * W.rowRight k s) : Fin W.numRows → _) l -
        (Pi.single s (c * W.rowRight k r) : Fin W.numRows → _) l) * W.rowRight k l =
      ∑ v, vertexPotential W k N v := by
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_rowLeft_mul_rowRight, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- No vertex is a source or a sink: among the segments that are not erased, one leaves a vertex
exactly if one enters it. -/
theorem exists_pos_outs_iff_exists_pos_ins (v : Fin W.numVertices) :
    (∃ s ∈ W.outs v, 0 < W.colour s) ↔ ∃ s ∈ W.ins v, 0 < W.colour s := by
  have h : ∀ l : List (B ⊕ W.Inner), (∃ s ∈ l, 0 < W.colour s) ↔ 0 < (l.map W.colour).sum := by
    intro l
    rw [pos_iff_ne_zero (a := (l.map W.colour).sum), Ne, List.sum_eq_zero_iff]
    constructor
    · rintro ⟨s, hs, hpos⟩ h0
      exact hpos.ne' (h0 _ (List.mem_map_of_mem hs))
    · intro h0
      by_contra hc
      refine h0 fun x hx => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact Nat.le_zero.1 (not_lt.1 fun hpos => hc ⟨s, hs, hpos⟩)
  rw [h, h]
  exact Iff.of_eq (congrArg (0 < ·) (W.balanced v))

/-- No vertex is empty: without inner segments, a web all of whose ends leave it, or all of whose
ends enter it, has no vertex at all. -/
theorem numVertices_eq_zero [IsEmpty W.Inner]
    (h : (∀ b, Sum.inl b ∉ (List.ofFn W.ins).flatten) ∨
      ∀ b, Sum.inl b ∉ (List.ofFn W.outs).flatten) : W.numVertices = 0 := by
  by_contra hne
  let v : Fin W.numVertices := ⟨0, Nat.pos_of_ne_zero hne⟩
  rcases h with h | h
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ (W.ins_ne_nil v)
    rcases s with b | i
    · exact h b (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨v, rfl⟩, hs⟩)
    · exact isEmptyElim i
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ (W.outs_ne_nil v)
    rcases s with b | i
    · exact h b (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨v, rfl⟩, hs⟩)
    · exact isEmptyElim i

/-- The symmetric polynomials of a union do not depend on the order of its segments, so neither
does the factorization depend on how the edges are drawn around a vertex. -/
theorem esymmUnion_perm {l l' : List (B ⊕ W.Inner)} (h : l.Perm l') (j : ℕ) :
    W.esymmUnion k l j = W.esymmUnion k l' j := by
  unfold esymmUnion
  rw [(h.map _).prod_eq]

/-- The null-homotopic maps are closed under sums and absorbed by composition with morphisms on
either side, with the degrees added. -/
theorem isNullHomotopic_ideal {W W' W'' : MarkedWeb B col} {N : ℕ} {i j : ℤ}
    {f f' : W.Space k →ₗ[k] W'.Space k} (hf : IsNullHomotopic N f j)
    (hf' : IsNullHomotopic N f' j) :
    IsNullHomotopic N (f + f') j ∧ (∀ c : k, IsNullHomotopic N (c • f) j) ∧
      (∀ g : W'.Space k →ₗ[k] W''.Space k, IsMorphism N g i →
        IsNullHomotopic N (g ∘ₗ f) (j + i)) ∧
      ∀ g : W''.Space k →ₗ[k] W.Space k, IsMorphism N g i →
        IsNullHomotopic N (f ∘ₗ g) (i + j) :=
  ⟨FurtherTheory.isNullHomotopic_add hf hf', fun c => FurtherTheory.isNullHomotopic_smul c hf,
    fun _ hg => FurtherTheory.isNullHomotopic_comp_left hg hf,
    fun _ hg => FurtherTheory.isNullHomotopic_comp_right hg hf⟩

/-- A null-homotopic map is even and has the degree of its name. -/
theorem isHomogeneous_of_isNullHomotopic {W W' : MarkedWeb B col} {N : ℕ} {j : ℤ}
    {f : W.Space k →ₗ[k] W'.Space k} (hf : IsNullHomotopic N f j) : IsHomogeneous N f 0 j :=
  FurtherTheory.isHomogeneous_of_isNullHomotopic hf

/-- In every web, multiplication by either entry of a row is null-homotopic, of the degree of
that entry, by removing or adding the odd generator of the row. -/
theorem isNullHomotopic_mul_entries (N : ℕ) (r : Fin W.numRows) :
    IsNullHomotopic N
        ((LinearMap.lsmul (MvPolynomial W.Var k) (W.Space k) (W.rowRight k r)).restrictScalars k)
        (2 * ((((W.row r).2 : ℕ) : ℤ) + 1)) ∧
      IsNullHomotopic N
        ((LinearMap.lsmul (MvPolynomial W.Var k) (W.Space k) (W.rowLeft k N r)).restrictScalars k)
        (2 * ((N : ℤ) + 1) - 2 * ((((W.row r).2 : ℕ) : ℤ) + 1)) :=
  ⟨FurtherTheory.isNullHomotopic_rowRight W N r, FurtherTheory.isNullHomotopic_rowLeft W N r⟩

/-- At a mark multiplication by `x₀ - x₁` is null-homotopic of degree `2` and of no other one: the
variables on the two sides of a mark agree up to homotopy. -/
theorem isNullHomotopic_mark_variables (N : ℕ) (j : ℤ) :
    IsNullHomotopic N ((LinearMap.lsmul (MvPolynomial thinMark.Var ℚ) (thinMark.Space ℚ)
        (thinVar ℚ 0 - thinVar ℚ 1)).restrictScalars ℚ) j ↔ j = 2 := by
  let r : Fin thinMark.numRows := ⟨0, by decide⟩
  have h2 : IsNullHomotopic N ((LinearMap.lsmul (MvPolynomial thinMark.Var ℚ) (thinMark.Space ℚ)
        (thinVar ℚ 0 - thinVar ℚ 1)).restrictScalars ℚ) 2 := by
    have h := (isNullHomotopic_mul_entries thinMark ℚ N r).1
    rw [rowRight_thinMark, show ((thinMark.row r).2 : ℕ) = 0 by decide] at h
    simpa using h
  refine ⟨fun h => ?_, fun h => h ▸ h2⟩
  have h0 : thinMark.genDegree N ∅ = 0 := by
    rw [genDegree, Finset.sum_empty, show thinMark.shift = 0 by decide, zero_add]
  have hj := ((isHomogeneous_of_isNullHomotopic ℚ h) 0 0 _
    (mem_piece_thinMark ℚ N r 0).1 ∅).2
  have e2 := ((isHomogeneous_of_isNullHomotopic ℚ h2) 0 0 _
    (mem_piece_thinMark ℚ N r 0).1 ∅).2
  rw [h0, sub_zero, zero_add] at hj e2
  refine hj.inj_right ?_ e2
  simp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
    Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [sub_ne_zero]
  intro e
  have := X_injective (R := ℚ) e
  simp at this

/-- A homotopy need only be linear over the boundary: on a marked loop, whose boundary is empty,
there is a null-homotopic map that is not linear over the variable of the loop, so no homotopy
linear over it gives that map. -/
theorem exists_isNullHomotopic_not_linear {N : ℕ} (hN : 0 < N) :
    ∃ f : loop.Space ℚ →ₗ[ℚ] loop.Space ℚ, IsNullHomotopic N f (2 * N) ∧
      ¬ ∀ (p : MvPolynomial loop.Var ℚ) x, f (p • x) = p • f x := by
  let r : Fin loop.numRows := ⟨0, by decide⟩
  have hall : ∀ s : Fin loop.numRows, s = r := by decide
  let c : loop.Space ℚ →ₗ[ℚ] ℚ :=
    (lcoeff ℚ 0).comp ((Finsupp.lapply {r} :
      loop.Space ℚ →ₗ[MvPolynomial loop.Var ℚ] _).restrictScalars ℚ)
  let h : loop.Space ℚ →ₗ[ℚ] loop.Space ℚ :=
    ((Finsupp.lsingle ∅ : MvPolynomial loop.Var ℚ →ₗ[ℚ] loop.Space ℚ).comp
      (Algebra.linearMap ℚ (MvPolynomial loop.Var ℚ))).comp c
  have hh : ∀ x, h x = Finsupp.single ∅ (C (coeff 0 (x {r}))) := fun x => rfl
  refine ⟨_, ⟨h, fun p x => ?_, fun ε i x hx => ?_, rfl⟩, fun hlin => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a : ℚ, C a = p := ⟨coeff 0 p, (eq_C_of_isEmpty p).symm⟩
    rw [show loop.boundaryInclusion ℚ (C a) = C a from rename_C _ a,
      C_eq_smul_one, smul_assoc, one_smul, map_smul, smul_assoc, one_smul]
  · rw [hh]
    by_cases hc : coeff 0 (x {r}) = 0
    · simp [hc]
    · have h0 : loop.genDegree N ∅ = 0 ∧ loop.genDegree N {r} = 1 - (N : ℤ) := by
        refine ⟨by rw [genDegree, Finset.sum_empty, show loop.shift = 0 by decide, zero_add], ?_⟩
        rw [genDegree, Finset.sum_singleton, show loop.shift = 0 by decide, rowDegree,
          show ((loop.row r).2 : ℕ) = 0 by decide]
        push_cast
        ring
      have hw := (hx {r}).2 hc
      rw [map_zero, h0.2] at hw
      have hε : ε = 1 := by
        by_contra hne
        exact hc (by simp [(hx {r}).1 (by simpa using Ne.symm hne)])
      refine single_mem_piece (by rw [hε]; rfl) ?_
      rw [h0.1, show i + (2 * (N : ℤ) - ((N : ℤ) + 1)) - 0 = 0 by omega]
      exact isWeightedHomogeneous_C _ _
  · have hd : ∀ (S : Finset (Fin loop.numRows)) (p : MvPolynomial loop.Var ℚ),
        loop.differential ℚ N (Finsupp.single S p) = Finsupp.single (symmDiff S {r})
          (p * if r ∈ S then 0 else loop.rowLeft ℚ N r) := fun S p => by
      rw [differential, Finsupp.linearCombination_single, Fintype.sum_eq_single r
        (fun s hs => absurd (hall s) hs), Finset.filter_false_of_mem
        (fun s _ => by simp [hall s]), Finsupp.smul_single, smul_eq_mul, (rows_loop ℚ N r).1]
      simp
    let x : loop.Space ℚ := Finsupp.single {r} 1
    let p : MvPolynomial loop.Var ℚ := X ⟨Sum.inr (), ⟨0, Nat.one_pos⟩⟩
    have hr : symmDiff ({r} : Finset (Fin loop.numRows)) {r} = ∅ := symmDiff_self _
    have he : symmDiff (∅ : Finset (Fin loop.numRows)) {r} = {r} := by decide
    have := congrArg (fun y : loop.Space ℚ => y {r}) (hlin p x)
    simp [x, hh, hd, he, p, (rows_loop ℚ N r).2, hN.ne'] at this
    exact Nat.cast_add_one_ne_zero N this

/-- The Wu shift enters the bigrading with its sign and its place: `e_∅` of a splitting vertex has
degree `-6`, of a merging one `0`, and of a wide edge, in one vertex or in two, `-1`. -/
theorem mem_piece_shifted (N : ℕ) (j : ℤ) :
    ((Finsupp.single ∅ 1 : split.Space ℚ) ∈ split.piece ℚ N 0 j ↔ j = -6) ∧
      ((Finsupp.single ∅ 1 : merge.Space ℚ) ∈ merge.piece ℚ N 0 j ↔ j = 0) ∧
      ((Finsupp.single ∅ 1 : wideEdge.Space ℚ) ∈ wideEdge.piece ℚ N 0 j ↔ j = -1) ∧
      ((Finsupp.single ∅ 1 : mergeSplit.Space ℚ) ∈ mergeSplit.piece ℚ N 0 j ↔ j = -1) := by
  have key : ∀ {B' : Type} {col' : B' → ℕ} (V : MarkedWeb B' col') (a : ℤ),
      V.shift = a → ((Finsupp.single ∅ 1 : V.Space ℚ) ∈ V.piece ℚ N 0 j ↔ j = a) := by
    intro B' col' V a ha
    have h0 : V.genDegree N ∅ = a := by rw [genDegree, Finset.sum_empty, add_zero, ha]
    constructor
    · intro h
      have := (h ∅).2.inj_right (n := 0) (by simp)
        (by simpa using isWeightedHomogeneous_one ℚ varDegree)
      omega
    · rintro rfl
      refine single_mem_piece (by simp) ?_
      rw [h0, sub_self]
      exact isWeightedHomogeneous_one ℚ varDegree
  exact ⟨key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide)⟩


/-- A class map with a section that separates the classes counts them. -/
theorem card_quot_eq {α : Type} (r : α → α → Prop) (n : ℕ) (c : α → Fin n) (rep : Fin n → α)
    (hc : ∀ x y, r x y → c x = c y) (hrep : ∀ i, c (rep i) = i)
    (hconn : ∀ x, Quot.mk r x = Quot.mk r (rep (c x))) : Nat.card (Quot r) = n := by
  have e : Quot r ≃ Fin n :=
    { toFun := Quot.lift c hc
      invFun := fun i => Quot.mk r (rep i)
      left_inv := Quot.ind fun x => (hconn x).symm
      right_inv := hrep }
  rw [Nat.card_congr e, Nat.card_fin]

/-- The orbits of a map, counted by a class map whose classes are the orbits of a few steps. -/
theorem card_orbits_eq {α : Type} (f : α → α) (n m : ℕ) (c : α → Fin n) (rep : Fin n → α)
    (hc : ∀ x, c (f x) = c x) (hrep : ∀ i, c (rep i) = i)
    (hconn : ∀ x, ∃ i < m, f^[i] (rep (c x)) = x) :
    Nat.card (Quot fun x y => f x = y) = n := by
  refine card_quot_eq _ n c rep (fun x y h => h ▸ (hc x).symm) hrep fun x => ?_
  obtain ⟨i, -, hi⟩ := hconn x
  suffices h : ∀ (i : ℕ) y, Quot.mk (fun x y => f x = y) (f^[i] y) = Quot.mk _ y by
    have e := h i (rep (c x))
    rwa [hi] at e
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro y
    rw [Function.iterate_succ_apply']
    exact (Quot.sound (r := fun x y => f x = y) rfl).symm.trans (ih y)

/-- One end reaches every other in a few steps of two maps, so there is one component. -/
theorem card_components_eq_one {α : Type} [Fintype α] [DecidableEq α] (f g : α → α) (rep : α)
    (m : ℕ) (h : (fun S : Finset α => S ∪ S.image f ∪ S.image g)^[m] {rep} = Finset.univ) :
    Nat.card (Quot fun x y => f x = y ∨ g x = y) = 1 := by
  refine card_quot_eq _ 1 (fun _ => 0) (fun _ => rep) (fun _ _ _ => rfl)
    (fun i => Subsingleton.elim _ _) fun x => ?_
  suffices hs : ∀ (m : ℕ), ∀ y ∈ (fun S : Finset α => S ∪ S.image f ∪ S.image g)^[m] {rep},
      Quot.mk (fun x y => f x = y ∨ g x = y) y = Quot.mk _ rep by
    exact hs m x (h ▸ Finset.mem_univ x)
  intro m
  induction m with
  | zero => intro y hy; rw [Finset.mem_singleton.1 hy]
  | succ i ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Finset.mem_union, Finset.mem_union, Finset.mem_image,
      Finset.mem_image] at hy
    rcases hy with (hy | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · exact ih y hy
    · exact (Quot.sound (r := fun x y => f x = y ∨ g x = y) (Or.inl rfl)).symm.trans (ih z hz)
    · exact (Quot.sound (r := fun x y => f x = y ∨ g x = y) (Or.inr rfl)).symm.trans (ih z hz)

/-- Khovanov and Rozansky's wide edge lies in the plane, but it is no trivalent web. -/
theorem isPlane_wideEdge : wideEdge.IsPlane ∧ ¬ wideEdge.IsPlaneWeb := by
  refine ⟨?_, fun h => absurd (h.2.2 ⟨0, Nat.one_pos⟩) (by decide)⟩
  let σ : Equiv.Perm ((Fin 4 ⊕ Empty) × Bool) :=
    [(Sum.inl 1, true), (Sum.inl 0, true), (Sum.inl 2, false), (Sum.inl 3, false)].formPerm *
      [(Sum.inl 2, true), (Sum.inl 0, false), (Sum.inl 1, false), (Sum.inl 3, true)].formPerm
  refine ⟨σ, fun v => ?_, fun x y hx hy => ?_, ?_⟩
  · revert v
    decide
  · have : ∀ x y : (Fin 4 ⊕ Empty) × Bool,
        [(Sum.inl 1, true), (Sum.inl 0, true), (Sum.inl 2, false), (Sum.inl 3, false)].all
          (fun e => decide (x ≠ e)) = true →
        [(Sum.inl 1, true), (Sum.inl 0, true), (Sum.inl 2, false), (Sum.inl 3, false)].all
          (fun e => decide (y ≠ e)) = true →
        ∃ i : Fin 4, (σ ^ (i : ℕ)) x = y := by decide
    obtain ⟨i, hi⟩ := this x y
      (List.all_eq_true.2 fun e he => decide_eq_true fun h => hx ⟨0, Nat.one_pos⟩ (h.symm ▸ he))
      (List.all_eq_true.2 fun e he => decide_eq_true fun h => hy ⟨0, Nat.one_pos⟩ (h.symm ▸ he))
    exact ⟨i, by rw [zpow_natCast, hi]⟩
  · have hV : Nat.card (Quot fun x y => σ x = y) = 2 :=
      card_orbits_eq σ 2 4
        (fun e => if e.2 = true ↔ e.1 = Sum.inl 0 ∨ e.1 = Sum.inl 1 then 0 else 1)
        ![(Sum.inl 0, true), (Sum.inl 0, false)] (by decide) (by decide) (by decide)
    have hF : Nat.card (Quot fun x y => σ (wideEdge.flipEnd x) = y) = 4 :=
      card_orbits_eq (fun x => σ (wideEdge.flipEnd x)) 4 2
        (fun e => match e with
          | (Sum.inl 1, true) | (Sum.inl 3, true) => 0
          | (Sum.inl 0, true) | (Sum.inl 1, false) => 1
          | (Sum.inl 2, false) | (Sum.inl 0, false) => 2
          | _ => 3)
        ![(Sum.inl 1, true), (Sum.inl 0, true), (Sum.inl 2, false), (Sum.inl 3, false)]
        (by decide) (by decide) (by decide)
    have hC : Nat.card (Quot fun x y => σ x = y ∨ wideEdge.flipEnd x = y) = 1 :=
      card_components_eq_one σ wideEdge.flipEnd (Sum.inl 0, true) 8 (by decide)
    rw [hV, hF, hC, Nat.card_eq_fintype_card]
    rfl

/-- A merge followed by a split is a plane web with positive colours, one with every end on the
edge of the disc. -/
theorem isPlaneWeb_mergeSplit : mergeSplit.IsPlaneWeb := by
  refine ⟨?_, fun s => ?_, fun v => ?_⟩
  · let σ : Equiv.Perm ((Fin 4 ⊕ Unit) × Bool) :=
      [(Sum.inr (), true), (Sum.inl 2, false), (Sum.inl 3, false)].formPerm *
      [(Sum.inl 1, true), (Sum.inl 0, true), (Sum.inr (), false)].formPerm *
      [(Sum.inl 2, true), (Sum.inl 0, false), (Sum.inl 1, false), (Sum.inl 3, true)].formPerm
    refine ⟨σ, fun v => ?_, fun x y hx hy => ?_, ?_⟩
    · revert v
      decide
    · have : ∀ x y : (Fin 4 ⊕ Unit) × Bool,
          (([(Sum.inr (), true), (Sum.inl 2, false), (Sum.inl 3, false)] ++
            [(Sum.inl 1, true), (Sum.inl 0, true), (Sum.inr (), false)]) :
              List ((Fin 4 ⊕ Unit) × Bool)).all
                (fun e => decide (x ≠ e ∧ y ≠ e)) = true →
          ∃ i : Fin 4, (σ ^ (i : ℕ)) x = y := by decide
      obtain ⟨i, hi⟩ := this x y (List.all_eq_true.2 fun e he => decide_eq_true <| by
        rcases List.mem_append.1 he with he | he
        · exact ⟨fun h => hx 0 (h.symm ▸ he), fun h => hy 0 (h.symm ▸ he)⟩
        · exact ⟨fun h => hx 1 (h.symm ▸ he), fun h => hy 1 (h.symm ▸ he)⟩)
      exact ⟨i, by rw [zpow_natCast, hi]⟩
    · have hV : Nat.card (Quot fun x y => σ x = y) = 3 :=
        card_orbits_eq σ 3 4
          (fun e => match e with
            | (Sum.inr _, true) | (Sum.inl 2, false) | (Sum.inl 3, false) => 0
            | (Sum.inr _, false) | (Sum.inl 0, true) | (Sum.inl 1, true) => 1
            | _ => 2)
          ![(Sum.inr (), true), (Sum.inr (), false), (Sum.inl 2, true)]
          (by decide) (by decide) (by decide)
      have hF : Nat.card (Quot fun x y => σ (mergeSplit.flipEnd x) = y) = 4 :=
        card_orbits_eq (fun x => σ (mergeSplit.flipEnd x)) 4 3
          (fun e => match e with
            | (Sum.inr _, true) | (Sum.inl 1, true) | (Sum.inl 3, true) => 0
            | (Sum.inr _, false) | (Sum.inl 2, false) | (Sum.inl 0, false) => 1
            | (Sum.inl 0, true) | (Sum.inl 1, false) => 2
            | _ => 3)
          ![(Sum.inr (), true), (Sum.inr (), false), (Sum.inl 0, true), (Sum.inl 3, false)]
          (by decide) (by decide) (by decide)
      have hC : Nat.card (Quot fun x y => σ x = y ∨ mergeSplit.flipEnd x = y) = 1 :=
        card_components_eq_one σ mergeSplit.flipEnd (Sum.inl 0, true) 8 (by decide)
      rw [hV, hF, hC, Nat.card_eq_fintype_card]
      rfl
  · rcases s with b | u <;> simp [colour, mergeSplit]
  · fin_cases v <;> simp [mergeSplit]

/-- A circle with one mark is a closed web in the plane. -/
theorem isPlaneWeb_loop : loop.IsPlaneWeb := by
  let σ : Equiv.Perm ((Empty ⊕ Unit) × Bool) :=
    [(Sum.inr (), true), (Sum.inr (), false)].formPerm
  refine ⟨⟨σ, fun v => ?_, fun x y hx _ => absurd ?_ (hx ⟨0, Nat.one_pos⟩), ?_⟩, fun s => ?_,
    fun v => ?_⟩
  · revert v
    decide
  · rcases x with ⟨(b | s), t⟩
    · exact b.elim
    · cases t <;> simp [star]
  · have hV : Nat.card (Quot fun x y => σ x = y) = 1 :=
      card_orbits_eq σ 1 2 (fun _ => 0) (fun _ => (Sum.inr (), true)) (by decide) (by decide)
        (by decide)
    have hF : Nat.card (Quot fun x y => σ (loop.flipEnd x) = y) = 2 :=
      card_orbits_eq (fun x => σ (loop.flipEnd x)) 2 1 (fun e => if e.2 then 0 else 1)
        ![(Sum.inr (), true), (Sum.inr (), false)] (by decide) (by decide) (by decide)
    have hC : Nat.card (Quot fun x y => σ x = y ∨ loop.flipEnd x = y) = 1 :=
      card_components_eq_one σ loop.flipEnd (Sum.inr (), true) 2 (by decide)
    rw [hV, hF, hC, Nat.card_eq_fintype_card]
    rfl
  · rcases s with b | u
    · exact b.elim
    · exact Nat.one_pos
  · exact Nat.le_succ 2

/-- Two circles next to each other, each with one mark: a web of two components. -/
@[reducible] def twoLoops : MarkedWeb Empty Empty.elim where
  Inner := Fin 2
  colInner _ := 1
  numVertices := 2
  outs := ![[Sum.inr 0], [Sum.inr 1]]
  ins := ![[Sum.inr 0], [Sum.inr 1]]
  outs_ne_nil v := by fin_cases v <;> simp
  ins_ne_nil v := by fin_cases v <;> simp
  balanced v := by fin_cases v <;> rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := by fin_cases s <;> simp
  boundary_mem b := b.elim

/-- Two disjoint circles are a closed web in the plane: a web need not be connected, and every
component adds `2` to the Euler characteristic. -/
theorem isPlaneWeb_twoLoops : twoLoops.IsPlaneWeb := by
  let σ : Equiv.Perm ((Empty ⊕ Fin 2) × Bool) :=
    [(Sum.inr 0, true), (Sum.inr 0, false)].formPerm *
      [(Sum.inr 1, true), (Sum.inr 1, false)].formPerm
  refine ⟨⟨σ, fun v => ?_, fun x y hx _ => ?_, ?_⟩, fun s => ?_, fun v => ?_⟩
  · revert v
    decide
  · rcases x with ⟨(b | s), t⟩
    · exact b.elim
    · have h0 := hx 0
      have h1 := hx 1
      fin_cases s <;> cases t <;> simp [star] at h0 h1
  · have hV : Nat.card (Quot fun x y => σ x = y) = 2 :=
      card_orbits_eq σ 2 2 (fun e => if e.1 = Sum.inr 0 then 0 else 1)
        ![(Sum.inr 0, true), (Sum.inr 1, true)] (by decide) (by decide) (by decide)
    have hF : Nat.card (Quot fun x y => σ (twoLoops.flipEnd x) = y) = 4 :=
      card_orbits_eq (fun x => σ (twoLoops.flipEnd x)) 4 1
        (fun e => match e with
          | (Sum.inr 0, true) => 0
          | (Sum.inr 0, false) => 1
          | (Sum.inr 1, true) => 2
          | _ => 3)
        ![(Sum.inr 0, true), (Sum.inr 0, false), (Sum.inr 1, true), (Sum.inr 1, false)]
        (by decide) (by decide) (by decide)
    have hC : Nat.card (Quot fun x y => σ x = y ∨ twoLoops.flipEnd x = y) = 2 := by
      have h : ∀ x, σ x = twoLoops.flipEnd x := by decide
      simp only [← h, or_self]
      exact hV
    rw [hV, hF, hC, Nat.card_eq_fintype_card]
    rfl
  · rcases s with b | s
    · exact b.elim
    · exact Nat.one_pos
  · fin_cases v <;> simp [twoLoops]

/-- Two vertices joined by three edges of colours `2`, `1` and `1`: the theta web. -/
@[reducible] def theta : MarkedWeb Empty Empty.elim where
  Inner := Fin 3
  colInner := ![2, 1, 1]
  numVertices := 2
  outs := ![[Sum.inr 1, Sum.inr 2], [Sum.inr 0]]
  ins := ![[Sum.inr 0], [Sum.inr 1, Sum.inr 2]]
  outs_ne_nil v := by fin_cases v <;> simp
  ins_ne_nil v := by fin_cases v <;> simp
  balanced v := by fin_cases v <;> rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := by fin_cases s <;> simp
  boundary_mem b := b.elim

/-- The theta web is a closed web in the plane. -/
theorem isPlaneWeb_theta : theta.IsPlaneWeb := by
  let σ : Equiv.Perm ((Empty ⊕ Fin 3) × Bool) :=
    [(Sum.inr 2, true), (Sum.inr 1, true), (Sum.inr 0, false)].formPerm *
      [(Sum.inr 0, true), (Sum.inr 1, false), (Sum.inr 2, false)].formPerm
  refine ⟨⟨σ, fun v => ?_, fun x y hx _ => ?_, ?_⟩, fun s => ?_, fun v => ?_⟩
  · revert v
    decide
  · rcases x with ⟨(b | s), t⟩
    · exact b.elim
    · have h0 := hx 0
      have h1 := hx 1
      fin_cases s <;> cases t <;> simp [star] at h0 h1
  · have hV : Nat.card (Quot fun x y => σ x = y) = 2 :=
      card_orbits_eq σ 2 3
        (fun e => match e with
          | (Sum.inr 0, false) | (Sum.inr 1, true) | (Sum.inr 2, true) => 0
          | _ => 1)
        ![(Sum.inr 0, false), (Sum.inr 0, true)] (by decide) (by decide) (by decide)
    have hF : Nat.card (Quot fun x y => σ (theta.flipEnd x) = y) = 3 :=
      card_orbits_eq (fun x => σ (theta.flipEnd x)) 3 2
        (fun e => match e with
          | (Sum.inr 0, true) | (Sum.inr 2, true) => 0
          | (Sum.inr 1, true) | (Sum.inr 2, false) => 1
          | _ => 2)
        ![(Sum.inr 0, true), (Sum.inr 1, true), (Sum.inr 0, false)]
        (by decide) (by decide) (by decide)
    have hC : Nat.card (Quot fun x y => σ x = y ∨ theta.flipEnd x = y) = 1 :=
      card_components_eq_one σ theta.flipEnd (Sum.inr 0, true) 6 (by decide)
    rw [hV, hF, hC, Nat.card_eq_fintype_card]
    rfl
  · rcases s with b | s
    · exact b.elim
    · fin_cases s <;> simp [colour]
  · fin_cases v <;> simp [theta]

/-- A digon with two legs, the entering one drawn inside it: the segment `inr 1` returns from the
split on one side of the edge `inr 0` to the merge on the other side and so encloses it. -/
@[reducible] def trappedEnd : MarkedWeb (Fin 2) (fun _ => 1) where
  Inner := Fin 2
  colInner := ![2, 1]
  numVertices := 2
  outs := ![[Sum.inr 0], [Sum.inl 1, Sum.inr 1]]
  ins := ![[Sum.inr 1, Sum.inl 0], [Sum.inr 0]]
  outs_ne_nil v := by fin_cases v <;> simp
  ins_ne_nil v := by fin_cases v <;> simp
  balanced v := by fin_cases v <;> rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := by fin_cases s <;> simp
  boundary_mem b := by fin_cases b <;> simp

/-- The free ends must lie on one edge of the disc: a trivalent web with positive colours whose
free end is trapped inside a digon is no plane web, though it lies on the sphere. -/
theorem not_isPlane_trappedEnd :
    ¬ trappedEnd.IsPlane ∧ (∀ s, 0 < trappedEnd.colour s) ∧
      ∀ v, (trappedEnd.outs v).length + (trappedEnd.ins v).length ≤ 3 := by
  refine ⟨?_, fun s => ?_, fun v => ?_⟩
  · rintro ⟨σ, hσ, hfree, hE⟩
    let σ₀ : Equiv.Perm ((Fin 2 ⊕ Fin 2) × Bool) :=
      [(Sum.inr 0, true), (Sum.inr 1, false), (Sum.inl 0, false)].formPerm *
        [(Sum.inr 1, true), (Sum.inl 1, true), (Sum.inr 0, false)].formPerm *
        [(Sum.inl 0, true), (Sum.inl 1, false)].formPerm
    have h0 := hσ 0
    have h1 := hσ 1
    simp [star] at h0 h1
    have hc : σ.SameCycle (Sum.inl 0, true) (Sum.inl 1, false) :=
      hfree _ _ (fun v => by fin_cases v <;> simp [star]) fun v => by fin_cases v <;> simp [star]
    have hp : σ (Sum.inl 0, true) = (Sum.inl 1, false) := by
      have hne : σ (Sum.inl 0, true) ≠ (Sum.inl 0, true) := fun e => by
        obtain ⟨i, hi⟩ := hc
        rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self e] at hi
        simp at hi
      obtain ⟨⟨(b | s), t⟩, hz⟩ : ∃ z, σ (Sum.inl 0, true) = z := ⟨_, rfl⟩
      · fin_cases b <;> cases t
        · exact absurd (σ.injective (hz.trans h0.2.1.symm)) (by simp)
        · exact absurd hz hne
        · exact hz
        · exact absurd (σ.injective (hz.trans h1.1.symm)) (by simp)
      · fin_cases s <;> cases t
        · exact absurd (σ.injective (hz.trans h1.2.1.symm)) (by simp)
        · exact absurd (σ.injective (hz.trans h0.2.2.symm)) (by simp)
        · exact absurd (σ.injective (hz.trans h0.1.symm)) (by simp)
        · exact absurd (σ.injective (hz.trans h1.2.2.symm)) (by simp)
    have e : ∀ x, x ≠ (Sum.inl 1, false) → σ x = σ₀ x := by
      rintro ⟨(b | s), t⟩ hx
      · fin_cases b <;> cases t
        · exact h0.2.2.trans (by decide)
        · exact hp.trans (by decide)
        · exact absurd rfl hx
        · exact h1.2.1.trans (by decide)
      · fin_cases s <;> cases t
        · exact h1.2.2.trans (by decide)
        · exact h0.1.trans (by decide)
        · exact h0.2.1.trans (by decide)
        · exact h1.1.trans (by decide)
    obtain rfl : σ = σ₀ := by
      refine Equiv.ext fun x => ?_
      by_cases hx : x = (Sum.inl 1, false)
      · subst hx
        obtain ⟨y, hy⟩ := σ₀.surjective (σ (Sum.inl 1, false))
        by_cases hy' : y = (Sum.inl 1, false)
        · exact (hy' ▸ hy).symm
        · exact absurd (σ.injective ((e y hy').trans hy)) hy'
      · exact e x hx
    have hV : Nat.card (Quot fun x y => σ₀ x = y) = 3 :=
      card_orbits_eq σ₀ 3 3
        (fun e => match e with
          | (Sum.inr 0, true) | (Sum.inr 1, false) | (Sum.inl 0, false) => 0
          | (Sum.inr 0, false) | (Sum.inr 1, true) | (Sum.inl 1, true) => 1
          | _ => 2)
        ![(Sum.inr 0, true), (Sum.inr 0, false), (Sum.inl 0, true)]
        (by decide) (by decide) (by decide)
    have hF : Nat.card (Quot fun x y => σ₀ (trappedEnd.flipEnd x) = y) = 1 :=
      card_orbits_eq (fun x => σ₀ (trappedEnd.flipEnd x)) 1 8 (fun _ => 0)
        (fun _ => (Sum.inr 0, true)) (by decide) (by decide) (by decide)
    have hC : Nat.card (Quot fun x y => σ₀ x = y ∨ trappedEnd.flipEnd x = y) = 1 :=
      card_components_eq_one σ₀ trappedEnd.flipEnd (Sum.inr 0, true) 8 (by decide)
    rw [hV, hF, hC, Nat.card_eq_fintype_card] at hE
    simp at hE
  · rcases s with b | s
    · exact Nat.one_pos
    · fin_cases s <;> simp [colour]
  · fin_cases v <;> simp [trappedEnd]

/-- A loop of colour `0`, an erased one. -/
@[reducible] def erasedLoop : MarkedWeb Empty Empty.elim :=
  { loop with colInner := fun _ => 0, balanced := fun _ => rfl }

/-- The colours of a plane web are positive: an erased loop lies in the plane and is no plane
web. -/
theorem not_isPlaneWeb_erasedLoop : erasedLoop.IsPlane ∧ ¬ erasedLoop.IsPlaneWeb :=
  ⟨isPlaneWeb_loop.1, fun h => absurd (h.2.1 (Sum.inr ())) (by decide)⟩

/-- Two thin loops at one vertex, listed so that they cross. -/
@[reducible] def crossedLoops : MarkedWeb Empty Empty.elim where
  Inner := Fin 2
  colInner _ := 1
  numVertices := 1
  outs _ := [Sum.inr 0, Sum.inr 1]
  ins _ := [Sum.inr 1, Sum.inr 0]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced _ := rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := by fin_cases s <;> simp
  boundary_mem b := b.elim

/-- The orders at the vertices carry the embedding: two loops that cross at their vertex lie on
a torus, not in the plane. -/
theorem not_isPlane_crossedLoops : ¬ crossedLoops.IsPlane := by
  rintro ⟨σ, hσ, -, hE⟩
  let σ₀ : Equiv.Perm ((Empty ⊕ Fin 2) × Bool) :=
    [(Sum.inr 1, true), (Sum.inr 0, true), (Sum.inr 1, false), (Sum.inr 0, false)].formPerm
  have h := hσ ⟨0, Nat.one_pos⟩
  simp [star] at h
  have e : σ = σ₀ := by
    refine Equiv.ext fun x => ?_
    rcases x with ⟨(b | s), t⟩
    · exact b.elim
    · fin_cases s <;> cases t
      · exact h.2.2.2.trans (by decide)
      · exact h.2.1.trans (by decide)
      · exact h.2.2.1.trans (by decide)
      · exact h.1.trans (by decide)
  subst e
  have hV : Nat.card (Quot fun x y => σ₀ x = y) = 1 :=
    card_orbits_eq σ₀ 1 4 (fun _ => 0) (fun _ => (Sum.inr 0, true)) (by decide) (by decide)
      (by decide)
  have hF : Nat.card (Quot fun x y => σ₀ (crossedLoops.flipEnd x) = y) = 1 :=
    card_orbits_eq (fun x => σ₀ (crossedLoops.flipEnd x)) 1 4 (fun _ => 0)
      (fun _ => (Sum.inr 0, true)) (by decide) (by decide) (by decide)
  have hC : Nat.card (Quot fun x y => σ₀ x = y ∨ crossedLoops.flipEnd x = y) = 1 :=
    card_components_eq_one σ₀ crossedLoops.flipEnd (Sum.inr 0, true) 4 (by decide)
  rw [hV, hF, hC, Nat.card_eq_fintype_card] at hE
  simp [crossedLoops] at hE


/-- The numbering of the vertices and the orders at them do not matter for the factorization:
renumbering by `σ` and rearranging the lists gives an isomorphic differential and pieces. -/
theorem differential_renumber (σ : Equiv.Perm (Fin W.numVertices))
    (o i : Fin W.numVertices → List (B ⊕ W.Inner)) (ho : ∀ v, (o v).Perm (W.outs (σ v)))
    (hi : ∀ v, (i v).Perm (W.ins (σ v))) (N : ℕ) :
    ∃ φ : (Finset (Fin (FurtherTheory.MarkedWeb.renumber W σ o i ho hi).numRows) →₀
        MvPolynomial W.Var k) ≃ₗ[MvPolynomial W.Var k] W.Space k,
      (∀ x, φ ((FurtherTheory.MarkedWeb.renumber W σ o i ho hi).differential k N
          (A := MvPolynomial (FurtherTheory.MarkedWeb.renumber W σ o i ho hi).Var k) x) =
            W.differential k N (φ x)) ∧
        ∀ x ε j, x ∈ (FurtherTheory.MarkedWeb.renumber W σ o i ho hi).piece k N ε j ↔
          φ x ∈ W.piece k N ε j :=
  FurtherTheory.MarkedWeb.exists_equiv_renumber W σ o i ho hi k N

/-- The first entry at the position `i` of a vertex. -/
theorem rowLeft_rowAt (N : ℕ) (v : Fin W.numVertices) (i : Fin (W.size v)) :
    W.rowLeft k N (W.rowAt v i) = telescopingQuotient k (powerSumInElementary k (W.size v) N)
      (fun j => W.esymmUnion k (W.outs v) ((j : ℕ) + 1))
      (fun j => W.esymmUnion k (W.ins v) ((j : ℕ) + 1)) i := by
  have h : ∀ s : Σ v : Fin W.numVertices, Fin (W.size v), W.row (W.rowAt v i) = s →
      W.rowLeft k N (W.rowAt v i) = telescopingQuotient k (powerSumInElementary k (W.size s.1) N)
        (fun j => W.esymmUnion k (W.outs s.1) ((j : ℕ) + 1))
        (fun j => W.esymmUnion k (W.ins s.1) ((j : ℕ) + 1)) s.2 := by
    rintro s rfl
    rfl
  exact h ⟨v, i⟩ (W.row_rowAt v i)

/-- Symmetric polynomials of alphabets that vanish are zero. -/
theorem map_esymmUnion_eq_zero {A : Type*} [CommRing A] [Algebra k A]
    (θ : MvPolynomial W.Var k →ₐ[k] A) {l : List (B ⊕ W.Inner)}
    (h : ∀ s ∈ l, ∀ i, θ (X ⟨s, i⟩) = 0) (j : ℕ) : θ (W.esymmUnion k l (j + 1)) = 0 := by
  have e : (W.unionPoly k l).map θ.toRingHom = 1 := by
    rw [unionPoly, Polynomial.map_list_prod, List.map_map]
    refine List.prod_eq_one fun p hp => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    simp [segmentPoly, Polynomial.map_sum, h s hs]
  rw [esymmUnion_eq, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map]
  change ((W.unionPoly k l).map θ.toRingHom).coeff (j + 1) = 0
  rw [e, Polynomial.coeff_one, if_neg (Nat.succ_ne_zero j)]

/-- Khovanov and Rozansky's vertices with all edges out or all in: where the segments on one
side of a vertex have their variables at `0`, the rows are `± σ_j` of the other side and add up to
the power sum of the other side, positive if it leaves and negative if it enters. -/
theorem differential_allOut_allIn (N : ℕ) (v : Fin W.numVertices) {A : Type*} [CommRing A]
    [Algebra k A] (θ : MvPolynomial W.Var k →ₐ[k] A) :
    ((∀ s ∈ W.ins v, ∀ i, θ (X ⟨s, i⟩) = 0) →
      (∀ i, θ (W.rowRight k (W.rowAt v i)) = θ (W.esymmUnion k (W.outs v) ((i : ℕ) + 1))) ∧
        ∑ i, θ (W.rowLeft k N (W.rowAt v i)) * θ (W.esymmUnion k (W.outs v) ((i : ℕ) + 1)) =
          aeval (fun i : Fin (W.size v) => θ (W.esymmUnion k (W.outs v) ((i : ℕ) + 1)))
            (powerSumInElementary k (W.size v) N)) ∧
    ((∀ s ∈ W.outs v, ∀ i, θ (X ⟨s, i⟩) = 0) →
      (∀ i, θ (W.rowRight k (W.rowAt v i)) = -θ (W.esymmUnion k (W.ins v) ((i : ℕ) + 1))) ∧
        ∑ i, θ (W.rowLeft k N (W.rowAt v i)) * θ (W.esymmUnion k (W.ins v) ((i : ℕ) + 1)) =
          aeval (fun i : Fin (W.size v) => θ (W.esymmUnion k (W.ins v) ((i : ℕ) + 1)))
            (powerSumInElementary k (W.size v) N)) := by
  have hr : ∀ i : Fin (W.size v), W.rowRight k (W.rowAt v i) =
      W.esymmUnion k (W.outs v) ((i : ℕ) + 1) - W.esymmUnion k (W.ins v) ((i : ℕ) + 1) :=
    fun i => by rw [rowRight, W.row_rowAt]
  have hs := congrArg θ (sum_at_vertex W k N v)
  simp only [vertexPotential, map_sub, map_sum, map_mul, comp_aeval_apply,
    ← rowLeft_rowAt] at hs
  have h0 : ∀ f : Fin (W.size v) → A, (∀ i, f i = 0) →
      aeval f (powerSumInElementary k (W.size v) N) = 0 := fun f hf => by
    rw [show f = 0 from funext hf, aeval_zero, constantCoeff_eq,
      coeff_zero_powerSumInElementary, map_zero]
  constructor <;> intro h <;> have hz := map_esymmUnion_eq_zero W k θ h
  · refine ⟨fun i => by rw [hr, map_sub, hz, sub_zero], ?_⟩
    rw [h0 (fun i : Fin (W.size v) => θ (W.esymmUnion k (W.ins v) ((i : ℕ) + 1)))
      (fun i => hz i), sub_zero] at hs
    simpa only [hz, sub_zero] using hs
  · refine ⟨fun i => by rw [hr, map_sub, hz, zero_sub], ?_⟩
    rw [h0 (fun i : Fin (W.size v) => θ (W.esymmUnion k (W.outs v) ((i : ℕ) + 1)))
      (fun i => hz i), zero_sub] at hs
    simp only [hz, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_inj] at hs
    exact hs

/-- A vertex with three thin segments leaving and one of colour `3` entering. -/
def threeOut : MarkedWeb (Fin 4) ![1, 1, 1, 3] where
  Inner := Empty
  colInner := Empty.elim
  numVertices := 1
  outs _ := [Sum.inl 0, Sum.inl 1, Sum.inl 2]
  ins _ := [Sum.inl 3]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced _ := rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := s.elim
  boundary_mem b := by fin_cases b <;> simp

/-- Where the variables of its entering edge are `0`, the rows of the vertex `threeOut` add up to
`x₁⁴ + x₂⁴ + x₃⁴` for `sl₃`. -/
theorem sum_rows_threeOut {A : Type*} [CommRing A] [Algebra k A]
    (θ : MvPolynomial threeOut.Var k →ₐ[k] A) (hθ : ∀ i, θ (X ⟨Sum.inl 3, i⟩) = 0) :
    (∑ i : Fin (threeOut.size ⟨0, Nat.one_pos⟩),
      θ (threeOut.rowLeft k 3 (threeOut.rowAt _ i)) *
        θ (threeOut.rowRight k (threeOut.rowAt _ i))) = θ (X ⟨Sum.inl 0, ⟨0, Nat.one_pos⟩⟩) ^ 4 +
      θ (X ⟨Sum.inl 1, ⟨0, Nat.one_pos⟩⟩) ^ 4 + θ (X ⟨Sum.inl 2, ⟨0, Nat.one_pos⟩⟩) ^ 4 := by
  let x : Fin 3 → A := ![θ (X ⟨Sum.inl 0, ⟨0, Nat.one_pos⟩⟩),
    θ (X ⟨Sum.inl 1, ⟨0, Nat.one_pos⟩⟩), θ (X ⟨Sum.inl 2, ⟨0, Nat.one_pos⟩⟩)]
  have hv : ∀ s ∈ threeOut.ins ⟨0, Nat.one_pos⟩, ∀ i, θ (X ⟨s, i⟩) = 0 := by
    intro s hs
    obtain rfl := List.mem_singleton.1 hs
    exact hθ
  obtain ⟨hr, hs⟩ := (differential_allOut_allIn threeOut k 3 ⟨0, Nat.one_pos⟩ θ).1 hv
  simp only [hr, hs]
  have hfun : (fun i : Fin (threeOut.size ⟨0, Nat.one_pos⟩) =>
      θ (threeOut.esymmUnion k (threeOut.outs ⟨0, Nat.one_pos⟩) ((i : ℕ) + 1))) =
      fun i : Fin 3 => (∏ l : Fin 3,
        ((1 : Polynomial A) + Polynomial.C (x l) * Polynomial.X)).coeff ((i : ℕ) + 1) := by
    funext i
    rw [esymmUnion_eq, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, Fin.prod_univ_three]
    have h1 : ∀ s (h : threeOut.colour s = 1), segmentPoly threeOut.colour k s =
        1 + Polynomial.C (X ⟨s, ⟨0, by rw [h]; exact Nat.one_pos⟩⟩) * Polynomial.X := by
      intro s h
      rw [segmentPoly, ← Fin.sum_congr' _ h.symm, Fin.sum_univ_one]
      simp
      rfl
    have e : threeOut.unionPoly k (threeOut.outs ⟨0, Nat.one_pos⟩) =
        segmentPoly threeOut.colour k (Sum.inl 0) * (segmentPoly threeOut.colour k (Sum.inl 1) *
          segmentPoly threeOut.colour k (Sum.inl 2)) := by
      show (List.map _ [Sum.inl 0, Sum.inl 1, Sum.inl 2]).prod = _
      simp
    rw [e, h1 _ rfl, h1 _ rfl, h1 _ rfl]
    simp [x, mul_assoc]
  exact (congrArg (fun f => aeval (R := k) f (powerSumInElementary k 3 3)) hfun).trans
    ((aeval_powerSumInElementary_of_roots k 3 x).trans (Fin.sum_univ_three _))

/-- A vertex of `sl₃` with three thin edges out has the potential `x₁⁴ + x₂⁴ + x₃⁴`: it is the
vertex with an entering edge of colour `3`, over a ring in which the variables of that edge are
`0`. -/
theorem differential_threeOut_sl_three {A : Type} [CommRing A]
    [Algebra (MvPolynomial threeOut.Var k) A]
    (hA : ∀ i, algebraMap (MvPolynomial threeOut.Var k) A (X ⟨Sum.inl 3, i⟩) = 0)
    (p : Finset (Fin threeOut.numRows) →₀ A) :
    threeOut.differential k 3 (threeOut.differential k 3 p) =
      algebraMap (MvPolynomial threeOut.Var k) A (X ⟨Sum.inl 0, ⟨0, Nat.one_pos⟩⟩ ^ 4 +
        X ⟨Sum.inl 1, ⟨0, Nat.one_pos⟩⟩ ^ 4 + X ⟨Sum.inl 2, ⟨0, Nat.one_pos⟩⟩ ^ 4) • p := by
  let : Algebra k A :=
    ((algebraMap (MvPolynomial threeOut.Var k) A).comp (C (σ := threeOut.Var) (R := k))).toAlgebra
  let θ : MvPolynomial threeOut.Var k →ₐ[k] A :=
    { algebraMap (MvPolynomial threeOut.Var k) A with commutes' := fun _ => rfl }
  have h := sum_rows_threeOut k θ hA
  rw [differential_differential_algebra]
  refine congrArg (· • p) ?_
  have e : ∑ v, vertexPotential threeOut k 3 v = ∑ i : Fin (threeOut.size ⟨0, Nat.one_pos⟩),
      threeOut.rowLeft k 3 (threeOut.rowAt _ i) * threeOut.rowRight k (threeOut.rowAt _ i) := by
    refine (Fin.sum_univ_one fun v : Fin 1 => vertexPotential threeOut k 3 v).trans
      ((sum_at_vertex threeOut k 3 ⟨0, Nat.one_pos⟩).symm.trans
        (Finset.sum_congr rfl fun i _ => ?_))
    rw [rowLeft_rowAt, rowRight, threeOut.row_rowAt]
  rw [e, map_sum]
  simp only [map_mul, map_add, map_pow]
  exact h

/-- An odd or even generator lies in exactly one piece: that of the parity of its set and the
degree `shift + ∑ deg`. -/
theorem single_mem_piece_iff [Nontrivial k] (N : ℕ) (S : Finset (Fin W.numRows)) (ε : ZMod 2)
    (j : ℤ) : (Finsupp.single S 1 : W.Space k) ∈ W.piece k N ε j ↔
      (S.card : ZMod 2) = ε ∧ j = W.genDegree N S := by
  constructor
  · intro h
    have h' := h S
    rw [Finsupp.single_eq_same] at h'
    refine ⟨by_contra fun hc => one_ne_zero (h'.1 hc), ?_⟩
    have := h'.2.inj_right one_ne_zero (isWeightedHomogeneous_one k varDegree)
    omega
  · rintro ⟨hε, rfl⟩
    exact single_mem_piece hε (by simpa using isWeightedHomogeneous_one k varDegree)

/-- The first row of a wide edge. -/
def wideRow₀ : Fin wideEdge.numRows := ⟨0, by decide⟩

/-- The second row of a wide edge. -/
def wideRow₁ : Fin wideEdge.numRows := ⟨1, by decide⟩

/-- A wide edge has the graded module of Khovanov and Rozansky: `R{-1} ⊕ R{3 - 2 N}` in parity
`0` and `R{-N} ⊕ R{2 - N}` in parity `1`, each generator in no other piece. -/
theorem mem_piece_wideEdge (N : ℕ) (ε : ZMod 2) (j : ℤ) :
    ((Finsupp.single ∅ 1 : wideEdge.Space ℚ) ∈ wideEdge.piece ℚ N ε j ↔ ε = 0 ∧ j = -1) ∧
      ((Finsupp.single {wideRow₀, wideRow₁} 1 : wideEdge.Space ℚ) ∈ wideEdge.piece ℚ N ε j ↔
        ε = 0 ∧ j = 3 - 2 * (N : ℤ)) ∧
      ((Finsupp.single {wideRow₀} 1 : wideEdge.Space ℚ) ∈ wideEdge.piece ℚ N ε j ↔
        ε = 1 ∧ j = -(N : ℤ)) ∧
      ((Finsupp.single {wideRow₁} 1 : wideEdge.Space ℚ) ∈ wideEdge.piece ℚ N ε j ↔
        ε = 1 ∧ j = 2 - (N : ℤ)) := by
  obtain ⟨hs, -, -, -, hd₀, hd₁⟩ := rows_wideEdge ℚ N
  have hne : wideRow₀ ∉ ({wideRow₁} : Finset (Fin wideEdge.numRows)) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [single_mem_piece_iff, genDegree, hs]
  · simp [eq_comm]
  · rw [Finset.sum_insert hne, Finset.sum_singleton, Finset.card_insert_of_notMem hne,
      Finset.card_singleton]
    unfold wideRow₀ wideRow₁
    rw [hd₀, hd₁]
    refine and_congr ⟨fun h => h.symm.trans (by decide), fun h => h ▸ by decide⟩ ?_
    constructor <;> intro h <;> linarith
  · rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
    unfold wideRow₀
    rw [hd₀]
    exact and_congr eq_comm ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
    unfold wideRow₁
    rw [hd₁]
    exact and_congr eq_comm ⟨fun h => by linarith, fun h => by linarith⟩

/-- The differential at a single row. -/
theorem differential_single_of_eq {N : ℕ} (r : Fin W.numRows) (hr : ∀ s, s = r)
    (T : Finset (Fin W.numRows)) (q : MvPolynomial W.Var k) :
    W.differential k N (Finsupp.single T q) = Finsupp.single (symmDiff T {r})
      (q * if r ∈ T then W.rowRight k r else W.rowLeft k N r) := by
  rw [differential, Finsupp.linearCombination_single, Fintype.sum_eq_single r
    (fun s hs => absurd (hr s) hs), Finset.filter_false_of_mem
    (fun s _ => by rw [hr s]; exact lt_irrefl r), Finset.card_empty, pow_zero, one_mul,
    Finsupp.smul_single, smul_eq_mul]

/-- The first row of a loop. -/
def loopRow : Fin loop.numRows := ⟨0, by decide⟩

/-- A loop has one row. -/
theorem eq_loopRow (r : Fin loop.numRows) : r = loopRow :=
  Fin.ext (by
    have h : loop.numRows = 1 := rfl
    have h' : (loopRow : ℕ) = 0 := rfl
    omega)

/-- The variable of a loop. -/
noncomputable def loopVar : MvPolynomial loop.Var k :=
  X ⟨Sum.inr (), ⟨0, Nat.one_pos⟩⟩

/-- The values of the differential of a loop. -/
theorem differential_loop (N : ℕ) (p : MvPolynomial loop.Var k) :
    loop.differential k N (Finsupp.single ∅ p) =
        Finsupp.single {loopRow} (p * (((N : MvPolynomial loop.Var k) + 1) * loopVar k ^ N)) ∧
      loop.differential k N (Finsupp.single {loopRow} p) = 0 := by
  obtain ⟨hb, ha⟩ := rows_loop k N loopRow
  constructor
  · rw [differential_single_of_eq loop k loopRow eq_loopRow, if_neg (Finset.notMem_empty _), ha,
      show symmDiff (∅ : Finset (Fin loop.numRows)) {loopRow} = {loopRow} by decide]
    rfl
  · rw [differential_single_of_eq loop k loopRow eq_loopRow,
      if_pos (Finset.mem_singleton_self _), hb, mul_zero, Finsupp.single_zero]

/-- The homology of a loop is `ℚ[x] / (x^N)`, odd and in the symmetric degrees
`1 - N, 3 - N, …, N - 1`: no even element is a cycle, `x^i e` is a cycle of degree `1 - N + 2 i`,
a boundary exactly if `N ≤ i`. -/
theorem homology_loop (N i : ℕ) :
    (∀ p : MvPolynomial loop.Var ℚ,
        loop.differential ℚ N (Finsupp.single ∅ p) = 0 → p = 0) ∧
      (Finsupp.single {loopRow} (loopVar ℚ ^ i) : loop.Space ℚ) ∈
        loop.piece ℚ N 1 (1 - N + 2 * (i : ℤ)) ∧
      loop.differential ℚ N (Finsupp.single {loopRow} (loopVar ℚ ^ i)) = 0 ∧
      ((Finsupp.single {loopRow} (loopVar ℚ ^ i) : loop.Space ℚ) ∈
          LinearMap.range (loop.differential ℚ N) ↔ N ≤ i) := by
  have hC : ((N : MvPolynomial loop.Var ℚ) + 1) = C ((N : ℚ) + 1) := by simp
  have hne : (N : ℚ) + 1 ≠ 0 := by positivity
  refine ⟨fun p hp => ?_, ?_, (differential_loop ℚ N _).2, ⟨?_, fun h => ?_⟩⟩
  · rw [(differential_loop ℚ N p).1, Finsupp.single_eq_zero, hC] at hp
    exact (mul_eq_zero.1 hp).resolve_right
      (mul_ne_zero (C_ne_zero.2 hne) (pow_ne_zero _ (X_ne_zero _)))
  · refine single_mem_piece (by simp) ?_
    have hd : loop.genDegree N {loopRow} = 1 - (N : ℤ) := by
      have h0 : ((loop.row loopRow).2 : ℕ) = 0 := by decide
      rw [genDegree, Finset.sum_singleton, rowDegree, h0, show loop.shift = 0 by decide]
      push_cast
      ring
    rw [hd]
    simpa [loopVar, varDegree, mul_comm] using ((isWeightedHomogeneous_X ℚ varDegree
      (⟨Sum.inr (), ⟨0, Nat.one_pos⟩⟩ : loop.Var)).pow i)
  · rintro ⟨y, hy⟩
    have hy' : y = Finsupp.single ∅ (y ∅) + Finsupp.single {loopRow} (y {loopRow}) := by
      ext1 S
      rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      · obtain rfl : S = {loopRow} := Finset.ext fun b => by
          simp [eq_loopRow b, ← eq_loopRow a, ha]
        simp
    rw [hy', map_add, (differential_loop ℚ N _).1, (differential_loop ℚ N _).2, add_zero] at hy
    have h := Finsupp.single_injective _ hy
    by_contra hlt
    rcases eq_or_ne (y ∅) 0 with h0 | h0
    · rw [h0, zero_mul] at h
      exact pow_ne_zero i (X_ne_zero _) h.symm
    · have hd := congrArg MvPolynomial.totalDegree h
      simp only [hC, loopVar] at hd
      rw [totalDegree_mul_of_isDomain h0 (mul_ne_zero (C_ne_zero.2 hne)
        (pow_ne_zero _ (X_ne_zero _))), totalDegree_mul_of_isDomain (C_ne_zero.2 hne)
        (pow_ne_zero _ (X_ne_zero _))] at hd
      simp only [totalDegree_X_pow, totalDegree_C] at hd
      omega
  · refine ⟨Finsupp.single ∅ (C ((N : ℚ) + 1)⁻¹ * loopVar ℚ ^ (i - N)), ?_⟩
    rw [(differential_loop ℚ N _).1, hC, mul_mul_mul_comm, ← C_mul, inv_mul_cancel₀ hne, C_1,
      one_mul, ← pow_add, Nat.sub_add_cancel h]

/-- Taking the constant term of the odd coefficient to the even generator. -/
noncomputable def constantHomotopy {V : MarkedWeb B col} (S : Finset (Fin V.numRows)) :
    V.Space k →ₗ[k] V.Space k :=
  (Finsupp.lsingle ∅ : MvPolynomial V.Var k →ₗ[k] V.Space k) ∘ₗ
    (Algebra.linearMap k (MvPolynomial V.Var k)) ∘ₗ (MvPolynomial.lcoeff k 0) ∘ₗ Finsupp.lapply S

/-- The value of that map. -/
theorem constantHomotopy_apply {V : MarkedWeb B col} (S : Finset (Fin V.numRows))
    (x : V.Space k) :
    constantHomotopy k S x = Finsupp.single ∅ (C (constantCoeff (x S))) := by
  simp [constantHomotopy, constantCoeff_eq]

/-- That map is odd of degree `N - 1` at one row with an even generator in degree `0`. -/
theorem isHomogeneous_constantHomotopy {V : MarkedWeb B col} {N : ℕ} (r : Fin V.numRows)
    (h0 : V.genDegree N ∅ = 0) (h1 : V.genDegree N {r} = 1 - (N : ℤ)) :
    IsHomogeneous N (constantHomotopy k {r} : V.Space k →ₗ[k] V.Space k) 1 ((N : ℤ) - 1) := by
  intro ε j x hx
  rw [constantHomotopy_apply]
  obtain ⟨hx0, hx1⟩ := hx {r}
  by_cases hc : constantCoeff (x {r}) = 0
  · simp [hc]
  · have hε : ((({r} : Finset (Fin V.numRows))).card : ZMod 2) = ε :=
      by_contra fun h => hc (by rw [hx0 h, map_zero])
    refine single_mem_piece ?_ ?_
    · rw [← hε]; simp; decide
    · have hj : j - V.genDegree N {r} = 0 := by
        by_contra hne
        exact hc (hx1.coeff_eq_zero 0 (by rw [map_zero]; exact fun e => hne e.symm))
      rw [h0, h1] at *
      rw [show j + ((N : ℤ) - 1) - 0 = 0 by linarith]
      exact isWeightedHomogeneous_C varDegree _

/-- Linearity over the ring of the boundary is required of the homotopy: on an arc the same
formula gives a map `h d + d h` that is not null-homotopic, both segments being boundary ones. -/
theorem not_isNullHomotopic_of_not_boundaryLinear :
    ∃ h : thinMark.Space ℚ →ₗ[ℚ] thinMark.Space ℚ, IsHomogeneous 1 h 1 0 ∧
      ¬ IsNullHomotopic 1 (h ∘ₗ (thinMark.differential ℚ 1).restrictScalars ℚ +
        (thinMark.differential ℚ 1).restrictScalars ℚ ∘ₗ h) 2 := by
  let r : Fin thinMark.numRows := ⟨0, by decide⟩
  let h := constantHomotopy ℚ (V := thinMark) {r}
  refine ⟨h, ?_, fun hn => ?_⟩
  · convert isHomogeneous_constantHomotopy (N := 1) ℚ r (by decide) (by decide) using 2
    norm_num
  · have hl := FurtherTheory.MarkedWeb.isBoundaryLinear_of_isNullHomotopic hn
      (X ⟨0, ⟨0, Nat.one_pos⟩⟩) (Finsupp.single {r} 1)
    have hi : thinMark.boundaryInclusion ℚ (X ⟨0, ⟨0, Nat.one_pos⟩⟩) = thinVar ℚ 0 := by
      simp [boundaryInclusion, thinVar]
      rfl
    have hd : ∀ T q, thinMark.differential ℚ 1 (Finsupp.single T q) =
        Finsupp.single (symmDiff T {r})
          (q * if r ∈ T then thinVar ℚ 0 - thinVar ℚ 1 else thinVar ℚ 1 + thinVar ℚ 0) := by
      intro T q
      rw [differential_single_of_eq thinMark ℚ r (fun s => eq_of_row s r), rowRight_thinMark,
        rowLeft_thinMark]
      simp [Finset.sum_range_succ]
    simp only [hi, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Finsupp.smul_single, smul_eq_mul, mul_one, hd, Finset.mem_singleton_self, if_true,
      symmDiff_self, h, constantHomotopy_apply, Finsupp.single_eq_same] at hl
    have he : symmDiff (∅ : Finset (Fin thinMark.numRows)) {r} = {r} := by decide
    have e' := congrArg (fun z : thinMark.Space ℚ => z {r}) hl
    simp [thinVar, he] at e'
    have := congrArg (MvPolynomial.eval fun v : thinMark.Var => (1 : ℚ)) e'
    norm_num at this

/-- If both factorizations have one potential, the null-homotopic maps are morphisms, so they
form an ideal among the morphisms. -/
theorem isMorphism_of_isNullHomotopic {W' : MarkedWeb B col} (N : ℕ) {j : ℤ}
    {w : MvPolynomial W.BoundaryVar k}
    (hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w)
    (hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w)
    {f : W.Space k →ₗ[k] W'.Space k} (hf : IsNullHomotopic N f j) : IsMorphism N f j :=
  FurtherTheory.MarkedWeb.isMorphism_of_isNullHomotopic hW hW' hf

/-- Multiplication by `x₁ + x₂ - x₃ - x₄` is null-homotopic on a wide edge in its degree `2`,
as Khovanov and Rozansky remark, and not in the degree `0`. -/
theorem isNullHomotopic_wideEdge_linear (N : ℕ) :
    let f := (LinearMap.lsmul (MvPolynomial wideEdge.Var ℚ) (wideEdge.Space ℚ)
      (wideVar ℚ 0 + wideVar ℚ 1 - (wideVar ℚ 2 + wideVar ℚ 3))).restrictScalars ℚ
    IsNullHomotopic N f 2 ∧ ¬ IsNullHomotopic N f 0 := by
  intro f
  have h := (isNullHomotopic_mul_entries wideEdge ℚ N wideRow₀).1
  obtain ⟨-, -, hb, -⟩ := rows_wideEdge ℚ N
  have h0 : ((wideEdge.row wideRow₀).2 : ℕ) = 0 := by decide
  have h2 : IsNullHomotopic N f 2 := by
    convert h using 1
    · rw [show wideEdge.rowRight ℚ wideRow₀ = _ from hb]
    · rw [h0]; rfl
  refine ⟨h2, fun hz => ?_⟩
  have hx : (Finsupp.single ∅ 1 : wideEdge.Space ℚ) ∈ wideEdge.piece ℚ N 0 (-1) :=
    (mem_piece_wideEdge N 0 (-1)).1.2 ⟨rfl, rfl⟩
  have a2 := isHomogeneous_of_isNullHomotopic ℚ h2 0 (-1) _ hx ∅
  have a0 := isHomogeneous_of_isNullHomotopic ℚ hz 0 (-1) _ hx ∅
  have hp : wideVar ℚ 0 + wideVar ℚ 1 - (wideVar ℚ 2 + wideVar ℚ 3) ≠ 0 := fun e => by
    have := congrArg (MvPolynomial.eval fun v : wideEdge.Var =>
      if v.1 = Sum.inl 0 then (1 : ℚ) else 0) e
    simp [wideVar] at this
  have hval : f (Finsupp.single ∅ 1) ∅ =
      wideVar ℚ 0 + wideVar ℚ 1 - (wideVar ℚ 2 + wideVar ℚ 3) := by
    simp [f]
  rw [hval] at a2 a0
  have := a2.2.inj_right hp a0.2
  omega

/-- Two arcs, from the mark `3` to `0` and from `2` to `1`, over the four ends of a wide edge. -/
@[reducible] def parallelMarks : MarkedWeb (Fin 4) (fun _ => 1) where
  Inner := Empty
  colInner := Empty.elim
  numVertices := 2
  outs := ![[Sum.inl 0], [Sum.inl 1]]
  ins := ![[Sum.inl 3], [Sum.inl 2]]
  outs_ne_nil v := by fin_cases v <;> simp
  ins_ne_nil v := by fin_cases v <;> simp
  balanced v := by fin_cases v <;> rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := s.elim
  boundary_mem b := by fin_cases b <;> simp

/-- The first row of two arcs. -/
def parallelRow₀ : Fin parallelMarks.numRows := ⟨0, by decide⟩

/-- The second row of two arcs. -/
def parallelRow₁ : Fin parallelMarks.numRows := ⟨1, by decide⟩

/-- The rings of two arcs and of a wide edge are those of the four ends. -/
noncomputable def toWide : MvPolynomial parallelMarks.Var k →ₐ[k] MvPolynomial wideEdge.Var k :=
  rename fun v => ⟨v.1, v.2⟩

/-- The change of Khovanov and Rozansky's `χ₀` when `μ` grows by `1`, in the bases `e_∅`,
`e_a`, `e_b`, `e_{ab}`: `e_∅ ↦ (x₁ + x₂ - x₃ - x₄) e_∅ - u₂ e_{ab}`, `e_a ↦ (x₁ - x₄) e_a`,
`e_b ↦ (x₂ - x₃) e_a` and `e_{ab} ↦ 0`. -/
noncomputable def muChange (N : ℕ) : parallelMarks.Space k →ₗ[k] wideEdge.Space k :=
  (Finsupp.lsingle ∅).comp ((LinearMap.mulRight k
      (wideVar k 0 + wideVar k 1 - (wideVar k 2 + wideVar k 3))).comp
        ((toWide k).toLinearMap.comp (Finsupp.lapply ∅))) +
    (Finsupp.lsingle {wideRow₀, wideRow₁}).comp ((LinearMap.mulRight k
      (-(wideEdge.rowLeft k N wideRow₁))).comp
        ((toWide k).toLinearMap.comp (Finsupp.lapply ∅))) +
    (Finsupp.lsingle {wideRow₀}).comp ((LinearMap.mulRight k (wideVar k 0 - wideVar k 3)).comp
        ((toWide k).toLinearMap.comp (Finsupp.lapply {parallelRow₀}))) +
    (Finsupp.lsingle {wideRow₀}).comp ((LinearMap.mulRight k (wideVar k 1 - wideVar k 2)).comp
        ((toWide k).toLinearMap.comp (Finsupp.lapply {parallelRow₁})))

/-- Different choices of `μ` in `χ₀` give homotopic maps: their difference is null-homotopic of
degree `1`, which needs the shift `{-1}` of the wide edge. -/
theorem isNullHomotopic_muChange (N : ℕ) :
    IsNullHomotopic N (muChange ℚ N) 1 := by
  let h : parallelMarks.Space ℚ →ₗ[ℚ] wideEdge.Space ℚ :=
    (Finsupp.lsingle {wideRow₀}).comp ((toWide ℚ).toLinearMap.comp (Finsupp.lapply ∅))
  have hh : ∀ x, h x = Finsupp.single {wideRow₀} (toWide ℚ (x ∅)) := fun _ => rfl
  obtain ⟨hs, -, hb₀, -, hd₀, -⟩ := rows_wideEdge ℚ N
  refine ⟨h, fun p x => ?_, fun ε j x hx => ?_, ?_⟩
  · rw [hh, hh, Finsupp.smul_apply, smul_eq_mul, map_mul, Finsupp.smul_single, smul_eq_mul]
    simp [toWide, boundaryInclusion, rename_rename]
    rfl
  · rw [hh]
    obtain ⟨hx0, hx1⟩ := hx ∅
    rcases eq_or_ne ε 0 with rfl | hε
    · refine single_mem_piece (by simp) ?_
      have e : j + (1 - ((N : ℤ) + 1)) - wideEdge.genDegree N {wideRow₀} = j := by
        rw [genDegree, Finset.sum_singleton, hs]
        unfold wideRow₀
        rw [hd₀]
        ring
      have e' : parallelMarks.genDegree N ∅ = 0 := by
        rw [genDegree, Finset.sum_empty, show parallelMarks.shift = 0 by decide, add_zero]
      rw [e]
      rw [e', sub_zero] at hx1
      rw [show toWide ℚ = aeval (fun v : parallelMarks.Var =>
          (X ⟨v.1, v.2⟩ : MvPolynomial wideEdge.Var ℚ)) from algHom_ext fun v => by simp [toWide]]
      exact isWeightedHomogeneous_aeval (u := (varDegree : parallelMarks.Var → ℤ))
        (g := fun v : parallelMarks.Var => (X ⟨v.1, v.2⟩ : MvPolynomial wideEdge.Var ℚ))
        (fun v => isWeightedHomogeneous_X ℚ varDegree (⟨v.1, v.2⟩ : wideEdge.Var)) hx1
    · rw [hx0 (by simpa using hε.symm)]
      simp
  · refine LinearMap.ext fun x => ?_
    have hX : ∀ i : Fin 4, toWide ℚ (parallelMarks.esymmUnion ℚ [Sum.inl i] 1) = wideVar ℚ i := by
      intro i
      unfold esymmUnion
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [show (Finset.univ : Finset (Fin (parallelMarks.colour (Sum.inl i)))) =
        {⟨0, Nat.one_pos⟩} from rfl, Finset.sum_singleton]
      simp [toWide, wideVar, Polynomial.coeff_one]
      rfl
    have hR₀ : toWide ℚ (parallelMarks.rowRight ℚ parallelRow₀) =
        wideVar ℚ 0 - wideVar ℚ 3 := by
      rw [rowRight, show parallelMarks.row parallelRow₀ = ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ by
        decide, map_sub]
      exact congrArg₂ (· - ·) (hX 0) (hX 3)
    have hR₁ : toWide ℚ (parallelMarks.rowRight ℚ parallelRow₁) =
        wideVar ℚ 1 - wideVar ℚ 2 := by
      rw [rowRight, show parallelMarks.row parallelRow₁ = ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ by
        decide, map_sub]
      exact congrArg₂ (· - ·) (hX 1) (hX 2)
    have hd : (parallelMarks.differential ℚ N x) ∅ =
        parallelMarks.rowRight ℚ parallelRow₀ * x {parallelRow₀} +
          parallelMarks.rowRight ℚ parallelRow₁ * x {parallelRow₁} := by
      show FoamCat.Koszul.differential (parallelMarks.rowLeft ℚ N) (parallelMarks.rowRight ℚ) x ∅ =
        _
      rw [FoamCat.Koszul.differential_eq, LinearMap.add_apply, Finsupp.add_apply,
        FoamCat.Koszul.lowering_apply]
      simp only [FoamCat.Koszul.raising, LinearMap.sum_apply, Finsupp.finsetSum_apply,
        LinearMap.smul_apply, Finsupp.smul_apply, FoamCat.Koszul.wedge_apply,
        Finset.notMem_empty, if_false, smul_zero, Finset.sum_const_zero, zero_add,
        Finset.compl_empty, FoamCat.Koszul.placeSign, insert_empty_eq]
      rw [show (Finset.univ : Finset (Fin parallelMarks.numRows)) = {parallelRow₀, parallelRow₁} by
        decide, Finset.sum_pair (by decide)]
      simp [Finset.filter_singleton]
    have hq : ∀ q, wideEdge.differential ℚ N (Finsupp.single {wideRow₀} q) =
        Finsupp.single ∅ (q * (wideVar ℚ 0 + wideVar ℚ 1 - (wideVar ℚ 2 + wideVar ℚ 3))) +
          Finsupp.single {wideRow₀, wideRow₁} (q * -(wideEdge.rowLeft ℚ N wideRow₁)) := by
      intro q
      rw [differential, Finsupp.linearCombination_single, show (Finset.univ :
        Finset (Fin wideEdge.numRows)) = {wideRow₀, wideRow₁} by decide,
        Finset.sum_pair (by decide), smul_add, Finsupp.smul_single, Finsupp.smul_single,
        show symmDiff ({wideRow₀} : Finset (Fin wideEdge.numRows)) {wideRow₀} = ∅ by decide,
        show symmDiff ({wideRow₀} : Finset (Fin wideEdge.numRows)) {wideRow₁} =
          {wideRow₀, wideRow₁} by decide,
        show (({wideRow₀} : Finset (Fin wideEdge.numRows)).filter (· < wideRow₀)).card = 0 by
          decide,
        show (({wideRow₀} : Finset (Fin wideEdge.numRows)).filter (· < wideRow₁)).card = 1 by
          decide,
        if_pos (Finset.mem_singleton_self _), if_neg (by decide)]
      rw [show wideEdge.rowRight ℚ wideRow₀ = _ from hb₀]
      simp [smul_eq_mul]
    simp only [muChange, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, hh, hq, hd, map_add, map_mul, hR₀, hR₁, Finsupp.single_add,
      Finsupp.lsingle_apply, Finsupp.lapply_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply]
    rw [mul_comm (toWide ℚ (x {parallelRow₀})), mul_comm (toWide ℚ (x {parallelRow₁}))]
    abel

/-- In a closed web the homology of a parity and a degree is that of the `2`-periodic complex
`C(Γ)`: the elements of that parity and degree with differential `0`, modulo the differentials. -/
theorem exists_classMap_of_closed [IsEmpty B] (N : ℕ) (ε : ZMod 2) (j : ℤ) :
    ∃ f : ↥(W.piece k N ε j ⊓ LinearMap.ker ((W.differential k N).restrictScalars k)) →ₗ[k]
        (W.piece k N).homology ε j,
      Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ y, W.differential k N y = (x : W.Space k) := by
  have hc : W.cycles k N = LinearMap.ker ((W.differential k N).restrictScalars k) := by
    rw [cycles, FurtherTheory.MarkedWeb.boundaryMultiples_eq_bot]; rfl
  have hb : W.boundaries k N = LinearMap.range ((W.differential k N).restrictScalars k) := by
    rw [boundaries, FurtherTheory.MarkedWeb.boundaryMultiples_eq_bot, sup_bot_eq]
  rw [← hc]
  refine ⟨(W.boundaries k N).mkQ.submoduleMap _, LinearMap.submoduleMap_surjective _ _,
    fun x => Subtype.ext_iff.trans ((Submodule.Quotient.mk_eq_zero _).trans ?_)⟩
  rw [hb]
  rfl

/-- The homology of a closed web, the kernel of the differential modulo its range, is the direct sum
of its elements of the single parities and degrees. -/
theorem exists_directSum_classMap_of_closed [IsEmpty B] (N : ℕ) :
    ∃ f : ↥(LinearMap.ker ((W.differential k N).restrictScalars k) : Submodule k (W.Space k)) →ₗ[k]
        DirectSum (ZMod 2 × ℤ) fun p => (W.piece k N).homology p.1 p.2,
      Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ y, W.differential k N y = (x : W.Space k) := by
  have hc : W.cycles k N = LinearMap.ker ((W.differential k N).restrictScalars k) := by
    rw [cycles, FurtherTheory.MarkedWeb.boundaryMultiples_eq_bot]; rfl
  have hb : W.boundaries k N = LinearMap.range ((W.differential k N).restrictScalars k) := by
    rw [boundaries, FurtherTheory.MarkedWeb.boundaryMultiples_eq_bot, sup_bot_eq]
  obtain ⟨e⟩ := FurtherTheory.MarkedWeb.nonempty_directSum_equiv W k N
  rw [← hc]
  refine ⟨e.symm.toLinearMap ∘ₗ (W.boundaries k N).mkQ.submoduleMap _,
    e.symm.surjective.comp (LinearMap.submoduleMap_surjective _ _), fun x =>
      e.symm.map_eq_zero_iff.trans
        (Subtype.ext_iff.trans ((Submodule.Quotient.mk_eq_zero _).trans ?_))⟩
  rw [hb]
  rfl

/-- A homogeneous polynomial in the variable of a loop is a multiple of a power. -/
theorem eq_pow_of_isWeightedHomogeneous_loop {p : MvPolynomial loop.Var ℚ} {w : ℤ}
    (hp : IsWeightedHomogeneous varDegree p w) (h0 : p ≠ 0) :
    ∃ (c : ℚ) (i : ℕ), w = 2 * i ∧ p = c • loopVar ℚ ^ i := by
  let v : loop.Var := ⟨Sum.inr (), ⟨0, Nat.one_pos⟩⟩
  have hv : ∀ u : loop.Var, u = v := by
    rintro ⟨b | _, i⟩
    · exact b.elim
    · exact congrArg (Sigma.mk _) (Fin.ext (Nat.lt_one_iff.1 i.isLt))
  have hν : ∀ ν : loop.Var →₀ ℕ, ν = Finsupp.single v (ν v) := fun ν =>
    Finsupp.ext fun u => by rw [hv u, Finsupp.single_eq_same]
  have hw : ∀ ν : loop.Var →₀ ℕ, Finsupp.weight varDegree ν = 2 * (ν v : ℤ) := fun ν => by
    conv_lhs => rw [hν ν, Finsupp.weight_single]
    simp [varDegree, v, mul_comm]
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.1 h0
  refine ⟨p.coeff μ, μ v, (hp hμ).symm.trans (hw μ), ?_⟩
  ext ν
  rw [coeff_smul, loopVar, coeff_X_pow, smul_eq_mul, ← hν μ]
  split_ifs with h
  · rw [← h, mul_one]
  · rw [mul_zero]
    by_contra hne
    have := (hp hμ).trans (hp hne).symm
    rw [hw, hw] at this
    exact h (by rw [hν μ, hν ν, show μ v = ν v by omega])

/-- The class of `xⁱ e` in the homology of a loop. -/
noncomputable def loopClass (N i : ℕ) : loop.Space ℚ ⧸ loop.boundaries ℚ N :=
  Submodule.Quotient.mk (Finsupp.single {loopRow} (loopVar ℚ ^ i))

/-- The class of `xⁱ e` vanishes exactly if `N ≤ i`. -/
theorem loopClass_eq_zero_iff (N i : ℕ) : loopClass N i = 0 ↔ N ≤ i := by
  rw [loopClass, Submodule.Quotient.mk_eq_zero, boundaries,
    FurtherTheory.MarkedWeb.boundaryMultiples_eq_bot, sup_bot_eq, ← (homology_loop N i).2.2.2]
  rfl

/-- The cycles of a loop of one parity and degree. -/
theorem eq_loopClass {N : ℕ} {ε : ZMod 2} {j : ℤ} {x : loop.Space ℚ}
    (hx : x ∈ loop.piece ℚ N ε j ⊓ loop.cycles ℚ N) (h0 : x ≠ 0) :
    ε = 1 ∧ ∃ (c : ℚ) (i : ℕ), j = 1 - N + 2 * (i : ℤ) ∧
      x = c • Finsupp.single {loopRow} (loopVar ℚ ^ i) := by
  have hx' : x = Finsupp.single ∅ (x ∅) + Finsupp.single {loopRow} (x {loopRow}) := by
    ext1 S
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · obtain rfl : S = {loopRow} := Finset.ext fun b => by
        simp [eq_loopRow b, ← eq_loopRow a, ha]
      simp
  have hd : loop.differential ℚ N x = 0 := by
    have := hx.2
    rwa [cycles, FurtherTheory.MarkedWeb.boundaryMultiples_eq_bot] at this
  rw [hx', map_add, (differential_loop ℚ N _).2, add_zero] at hd
  rw [(homology_loop N 0).1 _ hd, Finsupp.single_zero, zero_add] at hx'
  have hne : x {loopRow} ≠ 0 := fun h => h0 (by rw [hx', h, Finsupp.single_zero])
  obtain ⟨h₁, h₂⟩ := hx.1 {loopRow}
  have hg : loop.genDegree N {loopRow} = 1 - (N : ℤ) := by
    have h0 : ((loop.row loopRow).2 : ℕ) = 0 := by decide
    rw [genDegree, Finset.sum_singleton, rowDegree, h0, show loop.shift = 0 by decide]
    push_cast
    ring
  obtain ⟨c, i, hw, hc⟩ := eq_pow_of_isWeightedHomogeneous_loop h₂ hne
  refine ⟨(by_contra fun h => hne (h₁ fun e => h (by simpa using e.symm))), c, i, by omega, ?_⟩
  rw [hx', hc, Finsupp.smul_single]

/-- **The graded dimension of a loop is the quantum integer `[N]`**: its homology has a basis of one
odd class in each of the degrees `1 - N, 3 - N, …, N - 1`. -/
theorem nonempty_homology_loop_equiv (N : ℕ) (ε : ZMod 2) (j : ℤ) :
    Nonempty ((loop.piece ℚ N).homology ε j ≃ₗ[ℚ]
      ({i : Fin N // ε = 1 ∧ j = 1 - N + 2 * (i : ℤ)} →₀ ℚ)) := by
  let P := (loop.piece ℚ N ε j ⊓ loop.cycles ℚ N).map (loop.boundaries ℚ N).mkQ
  let I := {i : Fin N // ε = 1 ∧ j = 1 - N + 2 * (i : ℤ)}
  have hP : ∀ z ∈ P, z ≠ 0 → ∃ (c : ℚ) (i : I), z = c • loopClass N i := by
    rintro _ ⟨x, hx, rfl⟩ h0
    obtain ⟨hε, c, i, hj, rfl⟩ := eq_loopClass hx fun h => h0 (by rw [h, map_zero])
    refine ⟨c, ⟨⟨i, not_le.1 fun hi => h0 ?_⟩, hε, hj⟩, map_smul _ _ _⟩
    rw [map_smul]
    exact (congrArg (c • ·) ((loopClass_eq_zero_iff N i).2 hi)).trans (smul_zero c)
  have hI : Subsingleton I :=
    ⟨fun a b => Subtype.ext (Fin.ext (by have := a.2.2; have := b.2.2; omega))⟩
  change Nonempty (↥P ≃ₗ[ℚ] (I →₀ ℚ))
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
  · have h : ∀ z : ↥P, z = 0 := fun z => Subtype.ext <| by_contra fun h => by
      obtain ⟨-, i, -⟩ := hP z z.2 h
      exact hI.false i
    have : Subsingleton ↥P := ⟨fun a b => (h a).trans (h b).symm⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · have h0 : loopClass N i ≠ 0 := fun h => absurd ((loopClass_eq_zero_iff N i).1 h) (by omega)
    have hspan : P = Submodule.span ℚ {loopClass N i} := by
      refine le_antisymm (fun z hz => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      · by_cases h0 : z = 0
        · rw [h0]; exact zero_mem _
        · obtain ⟨c, i', rfl⟩ := hP z hz h0
          rw [Subsingleton.elim i' i]
          exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
      · refine ⟨_, ⟨?_, ?_⟩, rfl⟩
        · have h : ∀ m : ℕ, ε = 1 → j = 1 - N + 2 * (m : ℤ) →
              (Finsupp.single {loopRow} (loopVar ℚ ^ m) : loop.Space ℚ) ∈ loop.piece ℚ N ε j := by
            rintro m rfl rfl
            exact (homology_loop N m).2.1
          exact h i i.2.1 i.2.2
        · rw [cycles, FurtherTheory.MarkedWeb.boundaryMultiples_eq_bot]
          exact (homology_loop N i).2.2.1
    exact ⟨(LinearEquiv.ofEq _ _ hspan).trans
      ((LinearEquiv.toSpanNonzeroSingleton ℚ _ _ h0).symm.trans
        (Finsupp.uniqueLinearEquiv ℚ ℚ i).symm)⟩

/-- **A loop labelled `a` contributes the cohomology of the Grassmannian `Gr(a, N)`**, in parity `a`
and with its lowest class in degree `-a (N - a)`. -/
theorem homology_colouredLoop (K : Type) [Field K] [CharZero K] (a N : ℕ) :
    (∀ ε j, ε ≠ (a : ZMod 2) →
        Subsingleton (((FurtherTheory.MarkedWeb.colouredLoop a).piece K N).homology ε j)) ∧
      ∀ j, Nonempty (((FurtherTheory.MarkedWeb.colouredLoop a).piece K N).homology a j ≃ₗ[K]
        ↥((evenGrading (symmetricSubalgebra (Fin a) K) (j + a * (N - a))).map
          (Ideal.Quotient.mkₐ K _ :
            symmetricSubalgebra (Fin a) K →ₐ[K] grassmannianCohomology K a N).toLinearMap)) :=
  FurtherTheory.MarkedWeb.homology_colouredLoop a K N

/-- Without inner segments, and with at most `N` strands at every vertex, the homology of a web has
the basis of the `e_S`, two for an arc and four for a wide edge. -/
theorem nonempty_homology_equiv_of_isEmpty [IsEmpty W.Inner] {N : ℕ} (hN : ∀ v, W.size v ≤ N)
    (ε : ZMod 2) (j : ℤ) : Nonempty ((W.piece k N).homology ε j ≃ₗ[k]
      ({S : Finset (Fin W.numRows) // (S.card : ZMod 2) = ε ∧ W.genDegree N S = j} →₀ k)) :=
  FurtherTheory.MarkedWeb.nonempty_homology_equiv_of_isEmpty W k hN ε j

/-- **The homology of every web has finite dimension**, as in Khovanov and Rozansky's
Proposition 26. -/
theorem finite_homology (K : Type) [Field K] [CharZero K] [Finite B] (N : ℕ) :
    Module.Finite K (DirectSum (ZMod 2 × ℤ) fun p => (W.piece K N).homology p.1 p.2) :=
  have := FurtherTheory.MarkedWeb.finite_homology W K N
  .equiv (FurtherTheory.MarkedWeb.nonempty_directSum_equiv W K N).some.symm

/-- **A further mark does not change the homology**, as in Khovanov and Rozansky's Proposition 27:
the inner segment `s` is cut into two. -/
theorem nonempty_homology_addMark_equiv (K : Type) [Field K] [CharZero K] (s : W.Inner) (N : ℕ)
    (ε : ZMod 2) (j : ℤ) :
    Nonempty (((FurtherTheory.MarkedWeb.addMark W s).piece K N).homology ε j ≃ₗ[K]
      (W.piece K N).homology ε j) :=
  FurtherTheory.MarkedWeb.nonempty_homology_addMark s N K ε j

/-- **The homology of a closed web is the homology `H(Γ)` of its MOY graph**, in degrees that differ
by the shift of the web and for every choice of the first entries. -/
theorem nonempty_homology_equiv_gradedHomology {n : ℕ} [Algebra ℚ k] [IsEmpty B]
    {W : MarkedWeb B col} {Γ : MOYGraph n} [IsEmpty Γ.O] {φ : W.Inner ≃ Γ.E}
    {ν : Fin W.numVertices ≃ Γ.V}
    (h : FurtherTheory.IsWebOfGraph W Γ φ ν)
    (g : {g : ∀ v, Fin (MOYGraph.vertexDuplex.length Γ v) → Γ.vertexRing k v //
      MOYGraph.gradedHomology.IsChoice g}) (ε : ZMod 2) (j : ℤ) :
    Nonempty ((W.piece k n).homology ε (j + W.shift) ≃ₗ[k] Γ.gradedHomology k g ε j) :=
  (h.nonempty_homology_equiv k ε j).map2 LinearEquiv.trans
    (MOYGraph.gradedHomology.nonempty_linearEquiv_of_isChoice Γ k _ g ε j)

/-- The homology is that of a homotopy class of factorizations: a homotopy equivalence of degree `i`
gives isomorphisms that raise degrees by `i`. -/
theorem nonempty_homology_equiv_of_homotopy {W W' : MarkedWeb B col} {N : ℕ} {i : ℤ}
    {f : W.Space k →ₗ[k] W'.Space k} {g : W'.Space k →ₗ[k] W.Space k} (hf : IsMorphism N f i)
    (hg : IsMorphism N g (-i)) (hgf : IsNullHomotopic N (g ∘ₗ f - LinearMap.id) 0)
    (hfg : IsNullHomotopic N (f ∘ₗ g - LinearMap.id) 0) (ε : ZMod 2) (j : ℤ) :
    Nonempty ((W.piece k N).homology ε j ≃ₗ[k] (W'.piece k N).homology ε (j + i)) :=
  FurtherTheory.MarkedWeb.nonempty_homology_equiv_of_homotopy hf hg hgf hfg ε j

end Sanity

end MarkedWeb

end FoamCat
