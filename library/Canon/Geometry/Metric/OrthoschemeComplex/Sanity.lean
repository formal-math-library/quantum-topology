import Canon.AlgebraicTopology.SimplicialComplex.Basic
import Canon.Geometry.Metric.OrthoschemeComplex
import Canon.Lemmas.FurtherTheory.OrthoschemeComplex.CubeComplex
import Canon.Lemmas.FurtherTheory.OrthoschemeComplex.Linear
import Canon.Lemmas.FurtherTheory.OrthoschemeComplex.Products
import Canon.Lemmas.Geometry.OrthoschemeComplex
import Canon.Lemmas.Geometry.OrthoschemeComplex.Cube
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Tests for orthoscheme complexes

The order complex of the lattice of subsets of a finite set: every segment in a simplex has the
length of the straight segment in the cube, the edge from `S` to `T ⊇ S` has length `√|T ∖ S|`,
the square is glued along its diagonal, and the whole complex is isometric to the unit cube. A
product of posets gives the product of the metric spaces, the face poset of a cube complex in the
cube of side `2` gives the cube complex, and in the lattice of subspaces the vertices of `U` and
`W` are `√(dim U + dim W - 2 dim (U ⊓ W))` apart. Without edges all distances are infinite.
-/

namespace Geometry.OrthoschemeComplexSanity

open Geometry.OrthoschemeComplex

open scoped ENNReal

variable {n : ℕ}

/-- The order complex of the subsets of `Fin n`. -/
def subsetChains (n : ℕ) : AbstractSimplicialComplex (Finset (Fin n)) where
  faces := {t | t.Nonempty ∧ ∀ S ∈ t, ∀ T ∈ t, S ⊆ T ∨ T ⊆ S}
  isRelLowerSet_faces := fun _ ht =>
    ⟨ht.1, fun _ hu hne => ⟨hne, fun S hS T hT => ht.2 S (hu hS) T (hu hT)⟩⟩
  singleton_mem S := ⟨Finset.singleton_nonempty S, by simp⟩

/-- The rank in the lattice of subsets. -/
def size (S : Finset (Fin n)) : ℤ := S.card

/-- The place of a point in the cube. -/
noncomputable def inCube (p : OrthoschemeComplex (subsetChains n) size) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => p.weight.sum fun S w => if j ∈ S then w else 0

/-- Value. In every simplex of the subdivided cube the orthoscheme length is the straight one. -/
theorem dist_inCube_eq {p q : OrthoschemeComplex (subsetChains n) size}
    {t : Finset (Finset (Fin n))}
    (ht : t ∈ (subsetChains n).faces) (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    dist (inCube p) (inCube q) = coordDist p q := by
  refine (sq_eq_sq₀ dist_nonneg (show 0 ≤ coordDist p q from Real.sqrt_nonneg _)).1 ?_
  have hb : ∀ r : OrthoschemeComplex (subsetChains n) size, ∀ S ∈ r.weight.support,
      (0 : ℤ) ≤ size S ∧ size S ≤ n := fun r S _ =>
    ⟨Nat.cast_nonneg _, Int.ofNat_le.2 (card_finset_fin_le S)⟩
  rw [sq_coordDist (hb p) (hb q), EuclideanSpace.dist_sq_eq]
  have hsum : ∀ r : OrthoschemeComplex (subsetChains n) size, r.weight.support ⊆ t →
      ∀ f : Finset (Fin n) → ℝ,
      (r.weight.sum fun S w => w * f S) = ∑ S ∈ t, r.weight S * f S := fun r hr f =>
    Finsupp.sum_of_support_subset _ hr _ fun _ _ => zero_mul _
  -- both sides are the same bilinear form in the weights
  set a : Finset (Fin n) → ℝ := fun S => p.weight S - q.weight S
  have hl : ∀ j, dist (inCube p j) (inCube q j) ^ 2 =
      ∑ S ∈ t, ∑ T ∈ t, a S * a T * (if j ∈ S ∩ T then 1 else 0) := by
    intro j
    have e : ∀ r : OrthoschemeComplex (subsetChains n) size,
        inCube r j = r.weight.sum fun S w => w * (if j ∈ S then 1 else 0) := fun r => by
      simp [inCube, mul_ite]
    rw [Real.dist_eq, sq_abs, e, e, hsum p hp, hsum q hq, ← Finset.sum_sub_distrib, sq,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    simp only [a, Finset.mem_inter]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  have hr : ∀ i : ℤ, (coord p i - coord q i) ^ 2 =
      ∑ S ∈ t, ∑ T ∈ t, a S * a T * (if i < size S ∧ i < size T then 1 else 0) := by
    intro i
    have e : ∀ r : OrthoschemeComplex (subsetChains n) size,
        coord r i = r.weight.sum fun S w => w * (if i < size S then 1 else 0) := fun r => by
      simp [coord, mul_ite]
    rw [e, e, hsum p hp, hsum q hq, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    simp only [a]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  simp only [hl, hr]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp only [← Finset.mul_sum, Finset.sum_boole, Finset.filter_univ_mem]
  congr 2
  have hc : ((S ∩ T).card : ℤ) = min (size S) (size T) := by
    simp only [size]
    rcases ht.2 S hS T hT with h | h
    · rw [Finset.inter_eq_left.2 h, min_eq_left (Int.ofNat_le.2 (Finset.card_le_card h))]
    · rw [Finset.inter_eq_right.2 h, min_eq_right (Int.ofNat_le.2 (Finset.card_le_card h))]
  have hf : (Finset.Ico (0 : ℤ) n).filter (fun i => i < size S ∧ i < size T) =
      Finset.Ico 0 (min (size S) (size T)) := by
    ext i
    have : (S.card : ℤ) ≤ n := Int.ofNat_le.2 (card_finset_fin_le S)
    rw [Finset.mem_filter]
    simp only [size, Finset.mem_Ico, lt_min_iff]
    omega
  rw [hf, Int.card_Ico, sub_zero, ← hc, Int.toNat_natCast]

/-- The metric is at least the straight distance in the cube. -/
theorem dist_inCube_le_edist (p q : OrthoschemeComplex (subsetChains n) size) :
    ENNReal.ofReal (dist (inCube p) (inCube q)) ≤ edist p q :=
  le_edist_of_forall_segment (fun p q => dist (inCube p) (inCube q))
    (fun _ _ _ => dist_triangle _ _ _) (fun _ _ _ ht hp hq => (dist_inCube_eq ht hp hq).le) p q

/-- Value. Straight segments in a simplex of the subdivided cube are shortest. -/
theorem edist_eq_coordDist {p q : OrthoschemeComplex (subsetChains n) size}
    {t : Finset (Finset (Fin n))} (ht : t ∈ (subsetChains n).faces)
    (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    edist p q = ENNReal.ofReal (coordDist p q) :=
  le_antisymm (edist_le_coordDist ht hp hq)
    (dist_inCube_eq ht hp hq ▸ dist_inCube_le_edist p q)

/-- Value. The edge from `S` to `T ⊇ S` has length exactly `√|T ∖ S|`. -/
theorem edist_vertex {S T : Finset (Fin n)} (h : S ⊆ T) :
    edist (vertex (subsetChains n) size S) (vertex (subsetChains n) size T) =
      ENNReal.ofReal √((T \ S).card : ℝ) := by
  have ht : ({S, T} : Finset (Finset (Fin n))) ∈ (subsetChains n).faces := by
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    simp [h]
  rw [edist_eq_coordDist ht (by simp) (by simp),
    coordDist_vertex (rank := size) (Int.ofNat_le.2 (Finset.card_le_card h))]
  congr 2
  rw [Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h)]
  simp [size]

/-- Value. In the square the corners `{0}` and `{1}` are `√2` apart, across the diagonal. -/
theorem edist_square_diagonal :
    edist (vertex (subsetChains 2) size {0}) (vertex (subsetChains 2) size {1}) =
      ENNReal.ofReal √2 := by
  let m : OrthoschemeComplex (subsetChains 2) size :=
    { weight := Finsupp.single ∅ (2⁻¹ : ℝ) + Finsupp.single Finset.univ 2⁻¹
      weight_nonneg := fun S => by
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> norm_num
      sum_weight := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        norm_num
      support_mem := by
        refine ((subsetChains 2).isRelLowerSet_faces (a := {∅, Finset.univ})
          ⟨Finset.insert_nonempty _ _, by simp⟩).2 ?_ ?_
        · exact Finsupp.support_add.trans (Finset.union_subset
            (Finsupp.support_single_subset.trans (by simp))
            (Finsupp.support_single_subset.trans (by simp)))
        · refine Finsupp.support_nonempty_iff.2 fun h => ?_
          have := DFunLike.congr_fun h (∅ : Finset (Fin 2))
          simp [Finset.univ_eq_empty_iff] at this }
  have hm : ∀ j, inCube m j = 2⁻¹ := fun j => by
    change (Finsupp.single (∅ : Finset (Fin 2)) (2⁻¹ : ℝ) +
      Finsupp.single Finset.univ 2⁻¹).sum (fun S w => if j ∈ S then w else 0) = _
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
    simp
  have hstep : ∀ j : Fin 2, edist (vertex (subsetChains 2) size {j}) m =
      ENNReal.ofReal √(1 / 2) := by
    intro j
    have ht : ({∅, {j}, Finset.univ} : Finset (Finset (Fin 2))) ∈ (subsetChains 2).faces :=
      ⟨Finset.insert_nonempty _ _, by simp⟩
    have hs : m.weight.support ⊆ ({∅, {j}, Finset.univ} : Finset (Finset (Fin 2))) :=
      Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_single_subset.trans (by simp))
        (Finsupp.support_single_subset.trans (by simp)))
    rw [edist_eq_coordDist ht (by simp) hs, ← dist_inCube_eq ht (by simp) hs,
      EuclideanSpace.dist_eq]
    congr 2
    simp only [hm]
    fin_cases j <;> simp [inCube, vertex, Real.dist_eq, sq_abs, Fin.sum_univ_two] <;> norm_num
  refine le_antisymm ?_ ((le_of_eq ?_).trans (dist_inCube_le_edist _ _))
  · refine (edist_triangle _ m _).trans (le_of_eq ?_)
    rw [hstep 0, edist_comm, hstep 1, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _), ← two_mul]
    congr 1
    rw [show √(1 / 2 : ℝ) = √2 / 2 by
      rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]]
    ring
  · congr 1
    simp [EuclideanSpace.dist_eq, inCube, vertex, Fin.sum_univ_two]
    norm_num

/-- Value. The orthoscheme complex of the subsets of an `n`-element set is the unit `n`-cube:
`inCube` is an isometry onto it. -/
theorem edist_eq_dist_inCube (p q : OrthoschemeComplex (subsetChains n) size) :
    edist p q = ENNReal.ofReal (dist (inCube p) (inCube q)) :=
  edist_eq_of_subsetChains (fun _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ _ _ ht hp hq => dist_inCube_eq ht hp hq) p q

/-- Value. `inCube` is a bijection onto the unit cube. -/
theorem injective_inCube_and_range :
    Function.Injective (inCube (n := n)) ∧
      Set.range (inCube (n := n)) = {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} :=
  ⟨injective_of_subsetChains (fun _ => Iff.rfl) (fun _ _ => rfl),
    range_of_subsetChains (fun _ => Iff.rfl) (fun _ _ => rfl)⟩

/-- Value. An edge whose ends have ranks `0` and `4` has length `2`. -/
theorem edist_edge_four :
    ∀ (K : AbstractSimplicialComplex Bool), ({false, true} : Finset Bool) ∈ K.faces →
      ∀ p q : OrthoschemeComplex K (fun b => if b then 4 else 0),
      p.weight = Finsupp.single false 1 → q.weight = Finsupp.single true 1 → edist p q = 2 := by
  intro K hK p q hp hq
  obtain rfl : p = vertex K _ false := OrthoschemeComplex.Point.ext hp
  obtain rfl : q = vertex K _ true := OrthoschemeComplex.Point.ext hq
  have h2 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  refine le_antisymm ?_ ?_
  · refine (edist_le_coordDist hK (by simp) (by simp)).trans (le_of_eq ?_)
    rw [coordDist_vertex (rank := fun b : Bool => if b then (4 : ℤ) else 0) (by simp)]
    simp [h2]
  · refine le_trans (le_of_eq ?_) (abs_height_sub_div_le_edist 4
      (fun t _ v _ w _ => by cases v <;> cases w <;> simp) _ _)
    simp [OrthoschemeComplex.height, vertex, h2]
    norm_num

/-- Non-example. Without an edge two vertices are infinitely far apart. -/
theorem edist_eq_top_of_noEdge :
    ∀ (K : AbstractSimplicialComplex Bool), ({false, true} : Finset Bool) ∉ K.faces →
      ∀ p q : OrthoschemeComplex K (fun b => if b then 4 else 0),
      p.weight = Finsupp.single false 1 → q.weight = Finsupp.single true 1 → edist p q = ⊤ := by
  classical
  intro K hK p q hp hq
  have h1 : ∀ t ∈ K.faces, ∀ u v : Bool, u ∈ t → v ∈ t → u = v := by
    intro t ht u v hu hv
    by_contra hne
    refine hK ((K.isRelLowerSet_faces ht).2 ?_ (Finset.insert_nonempty _ _))
    cases u <;> cases v <;> simp_all [Finset.insert_subset_iff]
  have hstep : ∀ a b : OrthoschemeComplex K (fun b => if b then 4 else 0), a.weight ≠ b.weight →
      stepLength a b = ⊤ := by
    intro a b hne
    refine if_neg fun ⟨t, ht, ha, hb⟩ => hne ?_
    obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces ht).1
    have key : ∀ r : OrthoschemeComplex K (fun b => if b then 4 else 0), r.weight.support ⊆ t →
        r.weight = Finsupp.single u 1 := fun r hr => by
      have hs : r.weight.support ⊆ {u} := fun v hv =>
        Finset.mem_singleton.2 (h1 t ht v u (hr hv) hu)
      have hw := r.sum_weight
      rw [Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl, Finset.sum_singleton] at hw
      rw [Finsupp.eq_single_iff]
      exact ⟨hs, hw⟩
    rw [key a ha, key b hb]
  refine iInf_eq_top.2 fun l => ?_
  have key : ∀ a b : OrthoschemeComplex K (fun b => if b then 4 else 0), a.weight ≠ b.weight →
      brokenLength a l b = ⊤ := by
    induction l with
    | nil => exact hstep
    | cons r l ih =>
      intro a b hne
      rw [brokenLength]
      rcases eq_or_ne a.weight r.weight with he | he
      · rw [ih r b (he ▸ hne), add_top]
      · rw [hstep a r he, top_add]
  exact key p q (by rw [hp, hq]; exact fun h => by simpa using DFunLike.congr_fun h false)

/-- Value. In the bundled space, as well, the edge with ends of ranks `0` and `4` has length `2`. -/
theorem bundled_edist_edge_four :
    ∀ (K : AbstractSimplicialComplex Bool), ({false, true} : Finset Bool) ∈ K.faces →
      ∀ p q : OrthoschemeComplex K (fun b => if b then 4 else 0),
      p.weight = Finsupp.single false 1 → q.weight = Finsupp.single true 1 →
        @edist _ (OrthoschemeComplex K fun b => if b then 4 else 0).str.toEDist p q = 2 :=
  edist_edge_four

/-- Non-example. In the bundled space, as well, two vertices without an edge between them are
infinitely far apart. -/
theorem bundled_edist_eq_top_of_noEdge :
    ∀ (K : AbstractSimplicialComplex Bool), ({false, true} : Finset Bool) ∉ K.faces →
      ∀ p q : OrthoschemeComplex K (fun b => if b then 4 else 0),
      p.weight = Finsupp.single false 1 → q.weight = Finsupp.single true 1 →
        @edist _ (OrthoschemeComplex K fun b => if b then 4 else 0).str.toEDist p q = ⊤ :=
  edist_eq_top_of_noEdge

/-- Example. Each vertex is a point. -/
theorem exists_weight_single :
    ∀ (K : AbstractSimplicialComplex Bool) (rk : Bool → ℤ) (v : Bool),
      ∃ p : OrthoschemeComplex K rk, p.weight = Finsupp.single v 1 :=
  fun K rk v => ⟨vertex K rk v, rfl⟩

/-- The order complex of a partial order. -/
def chains (P : Type) [PartialOrder P] : AbstractSimplicialComplex P where
  faces := {t | t.Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, a ≤ b ∨ b ≤ a}
  isRelLowerSet_faces := fun _ ht =>
    ⟨ht.1, fun _ hu hne => ⟨hne, fun a ha b hb => ht.2 a (hu ha) b (hu hb)⟩⟩
  singleton_mem a := ⟨Finset.singleton_nonempty a, by simp⟩

/-- Value. The source's case: in the order complex of a graded poset the simplex of a maximal
chain `x₀ < ⋯ < xₙ` is, in the metric of the whole complex, the standard orthoscheme with the
corner `(1, …, 1, 0, …, 0)`, having `j` ones, at `xⱼ`. -/
theorem edist_of_maximal_chain {P : Type} [PartialOrder P] [DecidableEq P] {grade : P → ℤ} {c : ℤ}
    {x : Fin (n + 1) → P} (hx : StrictMono x) (hgrade : ∀ j, grade (x j) = c + (j : ℕ))
    (p q : OrthoschemeComplex (chains P) grade)
    (hp : p.weight.support ⊆ Finset.univ.image x) (hq : q.weight.support ⊆ Finset.univ.image x) :
    edist p q = ENNReal.ofReal (dist
      (∑ j : Fin (n + 1), p.weight (x j) •
        WithLp.toLp 2 (fun i : Fin n => if (i : ℕ) < j then (1 : ℝ) else 0))
      (∑ j : Fin (n + 1), q.weight (x j) •
        WithLp.toLp 2 (fun i : Fin n => if (i : ℕ) < j then (1 : ℝ) else 0))) := by
  have ht : Finset.univ.image x ∈ (chains P).faces := by
    refine ⟨Finset.univ_nonempty.image x, ?_⟩
    simp only [Finset.forall_mem_image]
    exact fun i _ j _ => (le_total i j).imp (fun h => hx.monotone h) fun h => hx.monotone h
  have hb : ∀ r : OrthoschemeComplex (chains P) grade, r.weight.support ⊆ Finset.univ.image x →
      ∀ v ∈ r.weight.support, c ≤ grade v ∧ grade v ≤ c + n := fun r hr v hv => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hr hv)
    rw [hgrade]
    have := j.isLt
    omega
  have hc : ∀ r : OrthoschemeComplex (chains P) grade, r.weight.support ⊆ Finset.univ.image x →
      ∀ i : Fin n, coord r (c + (i : ℕ)) = (∑ j : Fin (n + 1), r.weight (x j) •
        WithLp.toLp 2 (fun i : Fin n => if (i : ℕ) < j then (1 : ℝ) else 0) :
          EuclideanSpace ℝ (Fin n)) i := fun r hr i => by
    rw [coord, Finsupp.sum_of_support_subset _ hr
      (fun v w => if c + (i : ℕ) < grade v then w else 0) fun _ _ => ite_self _,
      Finset.sum_image fun a _ b _ h => hx.injective h]
    simp [hgrade, mul_ite, WithLp.ofLp_sum]
  rw [edist_eq_coordDist_of_subset ht hp hq]
  congr 1
  refine (sq_eq_sq₀ (show 0 ≤ coordDist p q from Real.sqrt_nonneg _) dist_nonneg).1 ?_
  rw [sq_coordDist (hb p hp) (hb q hq), EuclideanSpace.dist_sq_eq]
  symm
  refine Finset.sum_bij (fun i _ => c + (i : ℕ)) (fun i _ => ?_) (fun a _ b _ h => ?_)
    (fun k hk => ?_) fun i _ => ?_
  · simp
  · exact Fin.ext (by omega)
  · simp only [Finset.mem_Ico] at hk
    exact ⟨⟨(k - c).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · rw [Real.dist_eq, sq_abs, hc p hp, hc q hq]

/-- Value. The points are the union over the faces of their geometric simplices: the non-negative
weights of total one that vanish off a face. -/
theorem mem_range_weight_iff {V : Type} {K : AbstractSimplicialComplex V} {rk : V → ℤ}
    {w : V →₀ ℝ} :
    (∃ p : OrthoschemeComplex K rk, p.weight = w) ↔
      ∃ t ∈ K.faces, (∀ v, v ∉ t → w v = 0) ∧ (∀ v ∈ t, 0 ≤ w v) ∧ ∑ v ∈ t, w v = 1 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, p.support_mem, fun v hv => Finsupp.notMem_support_iff.1 hv,
      fun v _ => p.weight_nonneg v, p.sum_weight⟩
  · rintro ⟨t, ht, hoff, hpos, hsum⟩
    have hsub : w.support ⊆ t := fun v hv => by
      by_contra h
      exact Finsupp.mem_support_iff.1 hv (hoff v h)
    have hsum' : (w.sum fun _ r => r) = 1 := by
      rw [Finsupp.sum_of_support_subset _ hsub _ fun _ _ => rfl, hsum]
    refine ⟨⟨w, fun v => ?_, hsum', (K.isRelLowerSet_faces ht).2 hsub ?_⟩, rfl⟩
    · by_cases hv : v ∈ t
      exacts [hpos v hv, (hoff v hv).ge]
    · exact Finsupp.support_nonempty_iff.2 fun h0 => by simp [h0] at hsum'

/-- Value. The source's case: for finitely many vertices the points are the union in `ℝ^V` of the
convex hulls of the basis vectors of the faces. -/
theorem range_weight_eq_iUnion_convexHull {V : Type} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {rk : V → ℤ} :
    Set.range (fun (p : OrthoschemeComplex K rk) (v : V) => p.weight v) =
      ⋃ t ∈ K.faces, convexHull ℝ ((fun v => Pi.single v (1 : ℝ)) '' (t : Set V)) := by
  ext x
  have hbary : ∀ (t : Finset V) (w : V → ℝ) (u : V),
      (∑ v ∈ t, w v • Pi.single (M := fun _ => ℝ) v 1) u =
      if u ∈ t then w u else 0 := fun t w u => by
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [Set.mem_range, Set.mem_iUnion, exists_prop, ← Finset.coe_image]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨_, p.support_mem, Finset.mem_convexHull'.2
      ⟨fun e => ∑ v ∈ p.weight.support, if Pi.single v 1 = e then p.weight v else 0, ?_, ?_, ?_⟩⟩
    · exact fun e _ => Finset.sum_nonneg fun v _ => by
        split_ifs
        exacts [p.weight_nonneg v, le_rfl]
    · rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun v hv => ?_) p.sum_weight
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ hv)]
    · simp only [Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun v hv => ?_) ?_
        (b := ∑ v ∈ p.weight.support, p.weight v • Pi.single (M := fun _ => ℝ) v 1)
      · rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ hv)]
      · funext u
        rw [hbary]
        split_ifs with h
        · rfl
        · exact (Finsupp.notMem_support_iff.1 h).symm
  · rintro ⟨t, ht, hx⟩
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
    have hinj : Set.InjOn (fun v : V => Pi.single (M := fun _ => ℝ) v 1) t := fun a _ b _ h => by
      by_contra hne
      simpa [Pi.single_apply, hne] using congrFun h a
    rw [Finset.sum_image hinj] at hw1 ⊢
    obtain ⟨p, hp⟩ := (mem_range_weight_iff (K := K) (rk := rk)
      (w := Finsupp.equivFunOnFinite.symm fun u => if u ∈ t then w (Pi.single u 1) else 0)).2
      ⟨t, ht, fun v hv => by simp [hv],
        fun v hv => by simpa [hv] using hw0 _ (Finset.mem_image_of_mem _ hv),
        Eq.trans (Finset.sum_congr rfl fun v hv => by simp [hv]) hw1⟩
    refine ⟨p, funext fun u => ?_⟩
    rw [hp, hbary]
    simp

/-- Value. The points are the space of Mathlib's simplicial complex on the basis vectors. -/
theorem range_weight_eq_space {V : Type} [DecidableEq V] {K : AbstractSimplicialComplex V}
    {rk : V → ℤ} :
    Set.range (fun p : OrthoschemeComplex K rk => p.weight) =
      (SimplicialComplex.onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space := by
  ext w
  have hinj : ∀ t : Finset V, Set.InjOn (fun v : V => Finsupp.single v (1 : ℝ)) t :=
    fun t => (Finsupp.single_left_injective one_ne_zero).injOn
  have hsum : ∀ (t : Finset V) (c : V → ℝ) (u : V),
      (∑ v ∈ t, c v • Finsupp.single v (1 : ℝ)) u = if u ∈ t then c u else 0 := fun t c u => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Set.mem_range, mem_range_weight_iff, SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨t, ht, hoff, hpos, hone⟩
    refine ⟨t.image fun v => Finsupp.single v 1, ⟨t, ht, rfl⟩, ?_⟩
    rw [Finset.mem_convexHull']
    refine ⟨fun e => ∑ v ∈ t, if Finsupp.single v 1 = e then w v else 0, fun e _ =>
      Finset.sum_nonneg fun v hv => ?_, ?_, ?_⟩
    · split_ifs
      exacts [hpos v hv, le_rfl]
    · rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun v hv => ?_).trans hone
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ hv)]
    · rw [Finset.sum_image (hinj t)]
      ext u
      rw [hsum]
      split_ifs with hu
      · refine (Finset.sum_eq_single u (fun v _ hv => if_neg fun h => hv ?_)
          (fun h => absurd hu h)).trans (if_pos rfl)
        exact Finsupp.single_left_injective one_ne_zero h
      · exact (hoff u hu).symm
  · rintro ⟨_, ⟨t, ht, rfl⟩, hw⟩
    obtain ⟨c, hc0, hc1, rfl⟩ := Finset.mem_convexHull'.1 hw
    rw [Finset.sum_image (hinj t)] at hc1 ⊢
    refine ⟨t, ht, fun v hv => ?_, fun v hv => ?_, ?_⟩
    · rw [hsum, if_neg hv]
    · rw [hsum, if_pos hv]
      exact hc0 _ (Finset.mem_image_of_mem _ hv)
    · exact (Finset.sum_congr rfl fun v hv => by rw [hsum, if_pos hv]).trans hc1

/-- Value. The points are those of the realisation as simplices glued along faces: a point goes to
its class in the simplex of its support. -/
theorem exists_bijective_realization {V : Type} {K : AbstractSimplicialComplex V} {rk : V → ℤ} :
    ∃ e : K.realization → OrthoschemeComplex K rk, Function.Bijective e ∧
      ∀ (a : K.SimplexSum) (v : a.1.1), (e (Quot.mk _ a)).weight v = a.2.1 v := by
  classical
  let w : K.SimplexSum → V →₀ ℝ := fun a => ∑ v : a.1.1, Finsupp.single (v : V) (a.2.1 v)
  have hw : ∀ (a : K.SimplexSum) (u : V), w a u = if h : u ∈ a.1.1 then a.2.1 ⟨u, h⟩ else 0 := by
    intro a u
    simp only [w, Finsupp.finsetSum_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨u, h⟩ : a.1.1) (fun v _ hv => if_neg fun e => hv (Subtype.ext e))
        (fun e => absurd (Finset.mem_univ _) e), if_pos rfl]
    · exact Finset.sum_eq_zero fun v _ => if_neg fun (e : (v : V) = u) => h (e ▸ v.2)
  have hp : ∀ a : K.SimplexSum, ∃ p : OrthoschemeComplex K rk, p.weight = w a := fun a => by
    refine mem_range_weight_iff.2 ⟨a.1.1, a.1.2, fun v hv => by rw [hw, dif_neg hv],
      fun v hv => by rw [hw, dif_pos hv]; exact a.2.2.1 _, ?_⟩
    rw [← Finset.sum_coe_sort]
    exact (Finset.sum_congr rfl fun v _ => by rw [hw, dif_pos v.2]).trans a.2.2.2
  choose f hf using hp
  have resp : ∀ a b, K.FaceRel a b → f a = f b := fun a b hab =>
    OrthoschemeComplex.Point.ext <| (hf a).trans <| (Finsupp.ext fun u => by
      rw [hw, hw]
      split_ifs with h₁ h₂ h₂
      · exact ((hab.2 ⟨u, h₂⟩).1 h₁).symm
      · exact absurd (hab.1 h₁) h₂
      · exact ((hab.2 ⟨u, h₂⟩).2 h₁).symm
      · rfl : w a = w b).trans (hf b).symm
  refine ⟨Quot.lift f resp, ⟨?_, fun p => ?_⟩, fun a v => ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ h
    change f a = f b at h
    have hab : ∀ u, w a u = w b u := fun u => by rw [← hf, ← hf, h]
    let c : K.SimplexSum := ⟨⟨(f a).weight.support, (f a).support_mem⟩,
      fun v => (f a).weight v, fun v => (f a).weight_nonneg v,
      (Finset.sum_coe_sort _ fun v => (f a).weight v).trans (f a).sum_weight⟩
    have hc : ∀ d : K.SimplexSum, (∀ u, w d u = w a u) → K.FaceRel c d := by
      intro d hd
      have e : ∀ u, (f a).weight u = w d u := fun u => by rw [hf, hd]
      refine ⟨fun u hu => ?_, fun u => ⟨fun _ => ?_, fun hu => ?_⟩⟩
      · by_contra hn
        exact Finsupp.mem_support_iff.1 hu (by rw [e, hw, dif_neg hn])
      · exact (by rw [e, hw, dif_pos u.2] : (f a).weight u = d.2.1 u).symm
      · have := Finsupp.notMem_support_iff.1 hu
        rwa [e, hw, dif_pos u.2] at this
    exact (Quot.sound (hc a fun _ => rfl)).symm.trans (Quot.sound (hc b fun u => (hab u).symm))
  · let c : K.SimplexSum := ⟨⟨p.weight.support, p.support_mem⟩, fun v => p.weight v,
      fun v => p.weight_nonneg v,
      (Finset.sum_coe_sort _ fun v => p.weight v).trans p.sum_weight⟩
    refine ⟨Quot.mk _ c, OrthoschemeComplex.Point.ext ((hf c).trans (Finsupp.ext fun u => ?_))⟩
    rw [hw]
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 h).symm
  · show (f a).weight v = _
    rw [hf, hw, dif_pos v.2]

/-- Property. No barycentric coordinate exceeds `1`. -/
theorem weight_le_one :
    ∀ (K : AbstractSimplicialComplex Bool) (rk : Bool → ℤ) (p : OrthoschemeComplex K rk) (v : Bool),
      p.weight v ≤ 1 := by
  intro K rk p v
  by_cases hv : v ∈ p.weight.support
  · conv_rhs => rw [← p.sum_weight]
    exact Finset.single_le_sum (f := fun u => p.weight u) (fun u _ => p.weight_nonneg u) hv
  · rw [Finsupp.notMem_support_iff.1 hv]
    exact zero_le_one

/-- Non-example. Signed weights of total one, such as `1, 1, -1`, are no point, even on a whole
triangle. -/
theorem not_exists_weight_signed :
    ∀ (K : AbstractSimplicialComplex (Fin 3)) (rk : Fin 3 → ℤ),
      ¬ ∃ p : OrthoschemeComplex K rk, p.weight 0 = 1 ∧ p.weight 1 = 1 ∧ p.weight 2 = -1 :=
  fun _ _ ⟨p, _, _, h⟩ => by linarith [p.weight_nonneg 2]

/-- Non-example. The boundary of a triangle has no point inside the triangle. -/
theorem exists_weight_eq_zero_of_hollow :
    ∀ (K : AbstractSimplicialComplex (Fin 3)), (Finset.univ : Finset (Fin 3)) ∉ K.faces →
      ∀ (rk : Fin 3 → ℤ) (p : OrthoschemeComplex K rk), ∃ v, p.weight v = 0 := by
  intro K hK rk p
  by_contra h
  push Not at h
  exact hK (Finset.eq_univ_of_forall (fun v => Finsupp.mem_support_iff.2 (h v)) ▸ p.support_mem)

/-- Property. An edge is one-dimensional: a point of it is known from one of its weights. -/
theorem eq_of_weight_false_eq :
    ∀ (K : AbstractSimplicialComplex Bool) (rk : Bool → ℤ) (p q : OrthoschemeComplex K rk),
      p.weight false = q.weight false → p = q := by
  intro K rk p q h
  have hsum : ∀ r : OrthoschemeComplex K rk, r.weight true + r.weight false = 1 := fun r => by
    have := r.sum_weight
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_bool] at this
  refine OrthoschemeComplex.Point.ext (Finsupp.ext fun b => ?_)
  cases b
  · exact h
  · linarith [hsum p, hsum q]

/-- Value. In the complex of any graded poset the edge from `x` to `y > x` has length `√k`, where
`k` is the difference of their ranks. -/
theorem edist_edge {P : Type} [PartialOrder P] {grade : P → ℤ} (hgrade : Monotone grade) {x y : P}
    (hxy : x ≤ y) : edist (vertex (chains P) grade x) (vertex (chains P) grade y) =
      ENNReal.ofReal √((grade y - grade x : ℤ) : ℝ) := by
  classical
  have ht : ({x, y} : Finset P) ∈ (chains P).faces := ⟨Finset.insert_nonempty _ _, by simp [hxy]⟩
  rw [edist_eq_coordDist_of_subset ht (by simp) (by simp), coordDist_vertex (hgrade hxy),
    Int.cast_sub]

/-- Property. A product of graded posets, ranked by the sum of the ranks, gives the product of
the metric spaces, by the projections of the barycentric coordinates. -/
theorem isometryEquiv_product {P Q : Type} [PartialOrder P] [PartialOrder Q] {g : P → ℤ}
    {h : Q → ℤ} (hg : Monotone g) (hh : Monotone h) :
    ∃ e : OrthoschemeComplex (chains (P × Q)) (fun x => g x.1 + h x.2) ≃ᵢ
        WithLp 2 (OrthoschemeComplex (chains P) g × OrthoschemeComplex (chains Q) h),
      ∀ x, (e x).fst.weight = x.weight.mapDomain Prod.fst ∧
        (e x).snd.weight = x.weight.mapDomain Prod.snd := by
  obtain ⟨e, he, hd⟩ := FurtherTheory.Orthoscheme.exists_isometryEquiv_prod
    (KP := chains P) (KQ := chains Q) (K := chains (P × Q))
    (r := fun x => g x.1 + h x.2) (g := g) (h := h)
    ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, hg, hh, fun _ _ => rfl⟩
  exact ⟨⟨e, hd⟩, he⟩

/-- The rank in the poset of linear subspaces. -/
noncomputable def dimension {F : Type} [Field F] {n : ℕ} (U : Submodule F (Fin n → F)) : ℤ :=
  Module.finrank F U

/-- Value. In the poset of subspaces of `F ^ n` the vertices of `U` and `W` are
`√(dim U + dim W - 2 dim (U ⊓ W))` apart. -/
theorem edist_subspace {F : Type} [Field F] {n : ℕ} (U W : Submodule F (Fin n → F)) :
    edist (vertex (chains (Submodule F (Fin n → F))) dimension U)
        (vertex (chains (Submodule F (Fin n → F))) dimension W) =
      ENNReal.ofReal √((dimension U + dimension W - 2 * dimension (U ⊓ W) : ℤ) : ℝ) := by
  classical
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hrk : dimension (U ⊔ W) - dimension (U ⊓ W) =
      dimension U + dimension W - 2 * dimension (U ⊓ W) := by
    simp only [dimension]
    omega
  refine le_antisymm ?_ ?_
  · rw [← hrk]
    have hm : Monotone (dimension (F := F) (n := n)) := fun A B hAB =>
      Int.ofNat_le.2 (Submodule.finrank_mono hAB)
    refine FurtherTheory.Orthoscheme.edist_vertex_le_diagonal ⟨Finset.insert_nonempty _ _, ?_⟩
      ⟨Finset.insert_nonempty _ _, ?_⟩ (hm inf_le_left) (hm le_sup_left) (hm inf_le_right)
      (hm le_sup_right) <;>
    simp
  · obtain ⟨e, he⟩ := FurtherTheory.Orthoscheme.exists_basis_card_inter_pivots_le U W
    have hf : ∀ t ∈ (chains (Submodule F (Fin n → F))).faces, ∃ u ∈ (subsetChains n).faces,
        ∀ A ∈ t, FurtherTheory.Orthoscheme.pivots e A ∈ u := fun t ht =>
      ⟨t.image (FurtherTheory.Orthoscheme.pivots e), ⟨ht.1.image _, by
        simp only [Finset.forall_mem_image]
        exact fun A hA B hB => (ht.2 A hA B hB).imp (FurtherTheory.Orthoscheme.pivots_mono e)
          (FurtherTheory.Orthoscheme.pivots_mono e)⟩, fun A hA => Finset.mem_image_of_mem _ hA⟩
    have hrank : ∀ A, size (FurtherTheory.Orthoscheme.pivots e A) = dimension A := fun A =>
      congrArg Nat.cast (FurtherTheory.Orthoscheme.card_pivots e A)
    refine le_trans ?_ (FurtherTheory.Orthoscheme.edist_map_le (L := subsetChains n)
      (rank' := size) hf hrank _ _)
    rw [edist_eq_dist_inCube, EuclideanSpace.dist_eq]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    set S := FurtherTheory.Orthoscheme.pivots e U with hS
    set T := FurtherTheory.Orthoscheme.pivots e W with hT
    have hv : ∀ A j, inCube (FurtherTheory.Orthoscheme.map (L := subsetChains n) (rank' := size)
        (FurtherTheory.Orthoscheme.pivots e) hf
        (vertex (chains (Submodule F (Fin n → F))) dimension A)) j =
          if j ∈ FurtherTheory.Orthoscheme.pivots e A then 1 else 0 := fun A j => by
      simp [inCube, FurtherTheory.Orthoscheme.map, vertex, Finsupp.mapDomain_single]
    simp only [hv, ← hS, ← hT, Real.dist_eq, sq_abs]
    calc ((dimension U + dimension W - 2 * dimension (U ⊓ W) : ℤ) : ℝ)
        ≤ (S.card : ℝ) + T.card - 2 * (S ∩ T).card := by
          push_cast [dimension, hS, hT, FurtherTheory.Orthoscheme.card_pivots]
          have := (Nat.cast_le (α := ℝ)).2 he
          linarith
      _ = ∑ j : Fin n, (((if j ∈ S then 1 else 0) - if j ∈ T then 1 else 0) ^ 2 : ℝ) := by
          rw [Finset.sum_congr rfl fun j _ => show (((if j ∈ S then 1 else 0) -
            if j ∈ T then 1 else 0) ^ 2 : ℝ) = (if j ∈ S then 1 else 0) +
              (if j ∈ T then 1 else 0) - 2 * (if j ∈ S ∩ T then 1 else 0) by
            simp only [Finset.mem_inter]; split_ifs <;> simp_all; norm_num,
            Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [Finset.sum_boole]
          congr 2
          ext j
          simp

/-- The linear subspaces of the three-dimensional space over the field with two elements. -/
abbrev FanoSubspace : Type :=
  Submodule (ZMod 2) (Fin 3 → ZMod 2)

/-- Value. Among the subspaces of the three-dimensional space over the field with two elements
the vertices of a point and a line are `1` apart if incident and `√3` apart if not, those of two
points are `√2` apart, and the diagonal from the zero space to the whole space has length `√3`. -/
theorem edist_fano :
    (∀ a l : FanoSubspace, dimension a = 1 → dimension l = 2 → a ≤ l →
      edist (vertex (chains FanoSubspace) dimension a) (vertex (chains FanoSubspace) dimension l) =
        1) ∧
    (∀ a l : FanoSubspace, dimension a = 1 → dimension l = 2 → ¬ a ≤ l →
      edist (vertex (chains FanoSubspace) dimension a) (vertex (chains FanoSubspace) dimension l) =
        ENNReal.ofReal √3) ∧
    (∀ a b : FanoSubspace, dimension a = 1 → dimension b = 1 → a ≠ b →
      edist (vertex (chains FanoSubspace) dimension a) (vertex (chains FanoSubspace) dimension b) =
        ENNReal.ofReal √2) ∧
    ∀ z w : FanoSubspace, dimension z = 0 → dimension w = 3 →
      edist (vertex (chains FanoSubspace) dimension z) (vertex (chains FanoSubspace) dimension w) =
        ENNReal.ofReal √3 := by
  have key : ∀ a b : FanoSubspace, dimension a = 1 → ¬ a ≤ b → dimension (a ⊓ b) = 0 :=
    fun a b ha hab => by
      have := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 hab)
      simp only [dimension] at ha ⊢
      omega
  refine ⟨fun a l ha hl h => ?_, fun a l ha hl h => ?_, fun a b ha hb hab => ?_,
    fun z w hz hw => ?_⟩
  · rw [edist_subspace, inf_eq_left.2 h, ha, hl]
    norm_num
  · rw [edist_subspace, key a l ha h, ha, hl]
    norm_num
  · have h : ¬ a ≤ b := fun h => hab (Submodule.eq_of_le_of_finrank_eq h (by
      simp only [dimension] at ha hb
      omega))
    rw [edist_subspace, key a b ha h, ha, hb]
    norm_num
  · have h : z ≤ w := by
      have : Module.finrank (ZMod 2) z = 0 := by
        simp only [dimension] at hz
        omega
      rw [Submodule.finrank_eq_zero.1 this]
      exact bot_le
    rw [edist_subspace, inf_eq_left.2 h, hz, hw]
    norm_num

/-- A face of the cube `[-1, 1]ⁿ` in the family `F`, named by its centre. -/
structure CubeFace (F : Set (Fin n → SignType)) where
  /-- The centre of the face. -/
  sign : Fin n → SignType
  mem : sign ∈ F

/-- Inclusion of faces. -/
local instance cubeFaceOrder (F : Set (Fin n → SignType)) : PartialOrder (CubeFace F) where
  le f g := ∀ j, g.sign j = 0 ∨ g.sign j = f.sign j
  le_refl _ _ := Or.inr rfl
  le_trans f g h hfg hgh j := (hgh j).elim Or.inl fun e =>
    (hfg j).elim (fun h0 => Or.inl (e.trans h0)) fun e' => Or.inr (e.trans e')
  le_antisymm f g hfg hgf := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    congr 1
    funext j
    rcases hfg j with h | h
    · rcases hgf j with h' | h'
      exacts [h'.trans h.symm, h']
    · exact h.symm

/-- The dimension of a face. -/
def faceDim {F : Set (Fin n → SignType)} (f : CubeFace F) : ℤ :=
  (Finset.univ.filter fun j => f.sign j = 0).card

/-- The centre of a face in `ℝⁿ`. -/
def faceCentre {F : Set (Fin n → SignType)} (f : CubeFace F) (j : Fin n) : ℝ :=
  (f.sign j : ℝ)

/-- The length of a broken line in the union of the faces in `F`, with each segment in one face,
where the face with centre `g` is the set of vectors of the cube that agree with `g` where it is
not zero. -/
noncomputable def cubeLength (F : Set (Fin n → SignType)) :
    EuclideanSpace ℝ (Fin n) → List (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞
  | x, [], y =>
    open Classical in
    if ∃ g ∈ F, ∀ j, (|x j| ≤ 1 ∧ (g j ≠ 0 → x j = g j)) ∧ |y j| ≤ 1 ∧ (g j ≠ 0 → y j = g j) then
      ENNReal.ofReal (dist x y)
    else ⊤
  | x, z :: l, y =>
    open Classical in
    (if ∃ g ∈ F, ∀ j, (|x j| ≤ 1 ∧ (g j ≠ 0 → x j = g j)) ∧ |z j| ≤ 1 ∧ (g j ≠ 0 → z j = g j) then
      ENNReal.ofReal (dist x z)
    else ⊤) + cubeLength F z l y

/-- Example. The orthoscheme complex of the face poset of a cube complex in the cube of side `2`
is isometric to the cube complex with its length metric. -/
theorem isometry_cubeComplex (F : Set (Fin n → SignType))
    (hF : ∀ g ∈ F, ∀ f, (∀ j, g j = 0 ∨ g j = f j) → f ∈ F) :
    ∃ Φ : OrthoschemeComplex (chains (CubeFace F)) faceDim → EuclideanSpace ℝ (Fin n),
      (∀ p j, Φ p j = p.weight.sum fun f w => w * faceCentre f j) ∧ Function.Injective Φ ∧
      (∀ x, x ∈ Set.range Φ ↔ ∃ g ∈ F, ∀ j, |x j| ≤ 1 ∧ (g j ≠ 0 → x j = g j)) ∧
      ∀ p q, edist p q = ⨅ l, cubeLength F (Φ p) l (Φ q) := by
  classical
  have H : FurtherTheory.Orthoscheme.IsCubeFaces (K := chains (CubeFace F)) (rank := faceDim)
      faceCentre :=
    { sign := fun g j => by
        simp only [faceCentre]
        rcases g.sign j with _ | _ | _ <;> simp
      le_iff := fun f g => forall_congr' fun j => by
        simp only [faceCentre]
        rcases f.sign j with _ | _ | _ <;> rcases g.sign j with _ | _ | _ <;> norm_num
      lower := fun g j s hj hs => by
        obtain ⟨a, ha⟩ : ∃ a : SignType, (a : ℝ) = s := by
          rcases hs with rfl | rfl
          exacts [⟨-1, by simp⟩, ⟨1, by simp⟩]
        refine ⟨⟨Function.update g.sign j a, hF _ g.mem _ fun i => ?_⟩, funext fun i => ?_⟩
        · rcases eq_or_ne i j with rfl | h
          · left
            simp only [faceCentre] at hj
            rcases hs' : g.sign i with _ | _ | _ <;> simp_all
          · exact Or.inr (by rw [Function.update_of_ne h])
        · rcases eq_or_ne i j with rfl | h
          · simp [faceCentre, ha]
          · simp [faceCentre, Function.update_of_ne h]
      faces := fun _ => Iff.rfl
      rank_eq := fun g => by
        refine congrArg (fun s : Finset (Fin n) => (s.card : ℤ)) (Finset.filter_congr fun j _ => ?_)
        simp only [faceCentre]
        rcases g.sign j with _ | _ | _ <;> simp }
  have hin : ∀ (g : CubeFace F) (x : EuclideanSpace ℝ (Fin n)),
      FurtherTheory.Orthoscheme.InFace faceCentre g x ↔
        ∀ j, |x j| ≤ 1 ∧ (g.sign j ≠ 0 → x j = g.sign j) := fun g x =>
    forall_congr' fun j => and_congr_right fun _ => by
      simp only [faceCentre]
      rcases g.sign j with _ | _ | _ <;> simp
  set Φ := FurtherTheory.Orthoscheme.centre (K := chains (CubeFace F)) (rank := faceDim) faceCentre
  refine ⟨Φ, fun _ _ => rfl, FurtherTheory.Orthoscheme.injective_centre H, fun x => ⟨?_, ?_⟩,
    fun p q => ?_⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨g, hg⟩ := FurtherTheory.Orthoscheme.exists_inFace_of_face H p.support_mem
    exact ⟨g.sign, g.mem, (hin g _).1 (hg p subset_rfl)⟩
  · rintro ⟨g, hg, hx⟩
    obtain ⟨p, hp, -⟩ :=
      FurtherTheory.Orthoscheme.exists_centre_eq H ⟨g, hg⟩ x ((hin ⟨g, hg⟩ x).2 hx)
    exact ⟨p, hp⟩
  have step : ∀ a b : OrthoschemeComplex (chains (CubeFace F)) faceDim,
      cubeLength F (Φ a) [] (Φ b) ≤ stepLength a b := fun a b => by
    simp only [stepLength]
    split_ifs with h
    · obtain ⟨t, ht, ha, hb⟩ := h
      obtain ⟨g, hg⟩ := FurtherTheory.Orthoscheme.exists_inFace_of_face H ht
      rw [cubeLength, if_pos ⟨g.sign, g.mem, fun j =>
        ⟨(hin g _).1 (hg a ha) j, (hin g _).1 (hg b hb) j⟩⟩,
        FurtherTheory.Orthoscheme.dist_centre_eq H ht ha hb]
    · exact le_top
  have lift : ∀ (a : OrthoschemeComplex (chains (CubeFace F)) faceDim)
      (z : EuclideanSpace ℝ (Fin n)),
      cubeLength F (Φ a) [] z ≠ ⊤ → ∃ b, Φ b = z ∧ edist a b ≤ cubeLength F (Φ a) [] z := by
    intro a z hz
    rw [cubeLength] at hz ⊢
    split_ifs at hz ⊢ with h
    · obtain ⟨g, hg, hgj⟩ := h
      have ha := (hin ⟨g, hg⟩ _).2 fun j => (hgj j).1
      have hb := (hin ⟨g, hg⟩ _).2 fun j => (hgj j).2
      obtain ⟨b, rfl, -⟩ := FurtherTheory.Orthoscheme.exists_centre_eq H ⟨g, hg⟩ z hb
      exact ⟨b, rfl, FurtherTheory.Orthoscheme.edist_le_dist_centre H ha hb⟩
    · exact absurd rfl hz
  refine le_antisymm (le_iInf fun l => ?_) (le_iInf fun l => iInf_le_of_le (l.map Φ) ?_)
  · induction l generalizing p with
    | nil =>
      rcases eq_or_ne (cubeLength F (Φ p) [] (Φ q)) ⊤ with h | h
      · rw [h]
        exact le_top
      · obtain ⟨b, hb, hle⟩ := lift p (Φ q) h
        rwa [FurtherTheory.Orthoscheme.injective_centre H hb] at hle
    | cons z l ih =>
      rw [cubeLength]
      rcases eq_or_ne (cubeLength F (Φ p) [] z) ⊤ with h | h
      · rw [cubeLength] at h
        rw [h, top_add]
        exact le_top
      · obtain ⟨b, rfl, hle⟩ := lift p z h
        rw [cubeLength] at hle
        exact (edist_triangle p b q).trans (add_le_add hle (ih b))
  · induction l generalizing p with
    | nil => exact step p q
    | cons z l ih =>
      have h := step p z
      rw [cubeLength] at h
      simp only [List.map_cons, cubeLength, brokenLength]
      exact add_le_add h (ih z)

/-- Value. On the boundary of the square of side `2` opposite corners are `4` apart, farther than
in the square. -/
theorem edist_square_boundary :
    ∀ F : Set (Fin 2 → SignType), F = {g | g ≠ fun _ => 0} →
      ∀ p q : OrthoschemeComplex (chains (CubeFace F)) faceDim,
      (∀ f ∈ p.weight.support, ∀ j, f.sign j = 1) → (∀ f ∈ q.weight.support, ∀ j, f.sign j = -1) →
        edist p q = 4 := by
  classical
  rintro F rfl p q hp hq
  obtain ⟨Φ, hΦ, -, -, hd⟩ := isometry_cubeComplex {g : Fin 2 → SignType | g ≠ fun _ => 0}
    fun g hg f hfg hf => hg (funext fun j => by
      rcases hfg j with h | h
      exacts [h, h.trans (congrFun hf j)])
  have hp' : ∀ j, Φ p j = 1 := fun j => by
    rw [hΦ]
    exact (Finset.sum_congr rfl fun f hf => by simp [faceCentre, hp f hf j]).trans p.sum_weight
  have hq' : ∀ j, Φ q j = -1 := fun j => by
    rw [hΦ]
    have e : (q.weight.sum fun f w => w * faceCentre f j) = q.weight.sum fun _ w => -w :=
      Finset.sum_congr rfl fun f hf => by simp [faceCentre, hq f hf j]
    rw [e, Finsupp.sum_neg, q.sum_weight]
  rw [hd]
  refine le_antisymm (iInf_le_of_le [WithLp.toLp 2 ![1, -1]] ?_) (le_iInf fun l => ?_)
  · have e1 : dist (Φ p) (WithLp.toLp 2 ![1, -1]) = 2 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      simp [hp']
      norm_num
    have e2 : dist (WithLp.toLp 2 ![1, -1]) (Φ q) = 2 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      simp [hq']
      norm_num
    simp only [cubeLength]
    rw [if_pos ⟨![1, 0], fun h => by simpa using congrFun h 0,
        fun j => by fin_cases j <;> simp [hp']⟩,
      if_pos ⟨![0, -1], fun h => by simpa using congrFun h 1,
        fun j => by fin_cases j <;> simp [hq']⟩, e1, e2,
      ← ENNReal.ofReal_add zero_le_two zero_le_two]
    norm_num
  · have key : ∀ (l : List (EuclideanSpace ℝ (Fin 2))) (x y : EuclideanSpace ℝ (Fin 2)),
        ENNReal.ofReal (|x 0 - y 0| + |x 1 - y 1|) ≤
          cubeLength {g : Fin 2 → SignType | g ≠ fun _ => 0} x l y := by
      have seg : ∀ x z : EuclideanSpace ℝ (Fin 2), (∃ g : Fin 2 → SignType, (g ≠ fun _ => 0) ∧
          ∀ j, (|x j| ≤ 1 ∧ (g j ≠ 0 → x j = g j)) ∧ |z j| ≤ 1 ∧ (g j ≠ 0 → z j = g j)) →
          |x 0 - z 0| + |x 1 - z 1| ≤ dist x z := by
        rintro x z ⟨g, hg, hgj⟩
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
        obtain ⟨j, hj⟩ : ∃ j, g j ≠ 0 := by
          by_contra h
          push Not at h
          exact hg (funext h)
        have hj' : x j - z j = 0 := by rw [(hgj j).1.2 hj, (hgj j).2.2 hj, sub_self]
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hj' <;>
          simp [hj', Real.sqrt_sq_eq_abs]
      intro l
      induction l with
      | nil =>
        intro x y
        rw [cubeLength]
        split_ifs with h
        · obtain ⟨g, hg, hgj⟩ := h
          exact ENNReal.ofReal_le_ofReal (seg x y ⟨g, hg, hgj⟩)
        · exact le_top
      | cons z l ih =>
        intro x y
        rw [cubeLength]
        refine (ENNReal.ofReal_le_ofReal (q := (|x 0 - z 0| + |x 1 - z 1|) +
          (|z 0 - y 0| + |z 1 - y 1|)) ?_).trans
            (ENNReal.ofReal_add_le.trans (add_le_add ?_ (ih z y)))
        · linarith [abs_sub_le (x 0) (z 0) (y 0), abs_sub_le (x 1) (z 1) (y 1)]
        · split_ifs with h
          · obtain ⟨g, hg, hgj⟩ := h
            exact ENNReal.ofReal_le_ofReal (seg x z ⟨g, hg, hgj⟩)
          · exact le_top
    refine le_trans (le_of_eq ?_) (key l (Φ p) (Φ q))
    rw [hp', hp', hq', hq']
    norm_num

/-- Value. The orthoscheme of the chain `0 < ⋯ < n` is the region `1 ≥ y₀ ≥ ⋯ ≥ yₙ₋₁ ≥ 0`. -/
theorem range_chain_eq_region :
    Set.range (fun (p : OrthoschemeComplex (chains (Fin (n + 1))) fun j => ((j : ℕ) : ℤ))
        (i : Fin n) => ∑ j : Fin (n + 1), if (i : ℕ) < j then p.weight j else 0) =
      {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ Antitone y} := by
  classical
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨fun i => ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩, fun a b hab =>
      Finset.sum_le_sum fun j _ => ?_⟩
    · split_ifs
      exacts [p.weight_nonneg j, le_rfl]
    · refine le_of_le_of_eq (Finset.sum_le_sum fun j _ => ?_)
        ((Finsupp.sum_fintype p.weight (fun _ r => r) fun _ => rfl).symm.trans p.sum_weight)
      split_ifs
      exacts [le_rfl, p.weight_nonneg j]
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_le_of_lt (Fin.le_def.1 hab) h1) h2
      · exact p.weight_nonneg j
      · exact le_rfl
  · rintro ⟨hy, hmono⟩
    let e : ℕ → ℝ := fun k => if k = 0 then 1 else if h : k - 1 < n then y ⟨k - 1, h⟩ else 0
    have he : Antitone e := antitone_nat_of_succ_le fun k => by
      simp only [e, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [if_pos rfl]
        split_ifs with h
        exacts [(hy _).2, zero_le_one]
      · rw [if_neg hk.ne']
        split_ifs with h1 h2 h2
        · exact hmono (show k - 1 ≤ k from k.sub_le 1)
        · omega
        · exact (hy _).1
        · exact le_rfl
    have htel : ∀ i, i ≤ n → ∑ k ∈ Finset.Ico i (n + 1), (e k - e (k + 1)) = e i := fun i hi => by
      rw [Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_sub' e, Finset.sum_range_sub' e]
      simp [e]
    have hsum : ∀ i, i ≤ n →
        (∑ j : Fin (n + 1), if i ≤ (j : ℕ) then e j - e (j + 1) else 0) = e i := fun i hi => by
      rw [Fin.sum_univ_eq_sum_range (fun k => if i ≤ k then e k - e (k + 1) else 0),
        ← Finset.sum_filter, ← htel i hi]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    obtain ⟨p, hp⟩ := (mem_range_weight_iff (K := chains (Fin (n + 1)))
      (rk := fun j : Fin (n + 1) => ((j : ℕ) : ℤ))
      (w := Finsupp.equivFunOnFinite.symm fun j : Fin (n + 1) => e j - e (j + 1))).2
      ⟨Finset.univ, ⟨Finset.univ_nonempty, fun a _ b _ => le_total a b⟩,
        fun v hv => absurd (Finset.mem_univ v) hv,
        fun v _ => by simpa using he (Nat.le_succ (v : ℕ)),
        by simpa [e] using hsum 0 (Nat.zero_le n)⟩
    refine ⟨p, funext fun i => ?_⟩
    dsimp only
    rw [hp]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans ((hsum ((i : ℕ) + 1) i.isLt).trans ?_)
    · rfl
    · simp [e, i.isLt]

end Geometry.OrthoschemeComplexSanity
