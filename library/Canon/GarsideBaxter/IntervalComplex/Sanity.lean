import Canon.Coxeter.ArtinTypes.Sanity
import Canon.GarsideBaxter.CoxeterInterval.Sanity
import Canon.GarsideBaxter.DualArtin.Sanity
import Canon.GarsideBaxter.IntervalComplex
import Canon.Lemmas.GarsideBaxter.Polyhedron.IntervalFundamentalGroup
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for interval complexes

The faces drop an outer entry or multiply two neighbours, there is one vertex and the complex is
path connected, with the quotient topology of its simplices, and each of its points lies in
exactly one open simplex. Below the identity it is a point and below a reflection a circle. In
the infinite dihedral group the two-dimensional simplices are the pairs of neighbouring
reflections and there are no higher ones. The simple reflections in the order of a Coxeter
element span a simplex of the largest possible dimension, and in irreducible affine type the
fundamental group is the dual Artin group, so for the infinite dihedral group it is free of rank
two.
-/

namespace GarsideBaxter.IntervalComplexSanity

open CategoryTheory Opposite Simplicial DihedralGroup CoxeterIntervalSanity

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem eq_vertex_zero (t : stdSimplex ℝ (Fin 1)) : t = stdSimplex.vertex 0 := by
  refine Subtype.ext (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  simpa [Fin.sum_univ_one] using t.2.2

/-- A point of the complex, given by a simplex and barycentric coordinates. -/
def point (w : W) {d : ℕ} (x : (intervalSimplices cs w).obj (op ⦋d⦌ₛ))
    (t : stdSimplex ℝ (Fin (d + 1))) : IntervalComplex cs w :=
  Quot.mk _ ⟨⟨d, x⟩, t⟩

theorem exists_point (w : W) (p : IntervalComplex cs w) :
    ∃ (d : ℕ) (x : (intervalSimplices cs w).obj (op ⦋d⦌ₛ)) (t : stdSimplex ℝ (Fin (d + 1))),
      p = point cs w x t :=
  Quot.inductionOn p fun a => ⟨a.1.1, a.1.2, a.2, rfl⟩

/-- A simplex is a tuple of non-trivial elements of the interval whose product lies in the
interval with additive reflection length. -/
theorem exists_simplex_iff (w : W) {d : ℕ} (x : Fin d → W) :
    (∃ a : (intervalSimplices cs w).obj (op ⦋d⦌ₛ), a.1 = x) ↔
      (∀ i, x i ≠ 1 ∧ x i ∈ reflectionInterval cs w) ∧
        (List.ofFn x).prod ∈ reflectionInterval cs w ∧
          reflectionLength cs (List.ofFn x).prod = ∑ i, reflectionLength cs (x i) :=
  ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- The entries of a face. -/
theorem face_apply (w : W) {d : ℕ} (x : (intervalSimplices cs w).obj (op ⦋d + 1⦌ₛ))
    (i : Fin (d + 2)) (j : Fin d) :
    ((intervalSimplices cs w).δ i x).1 j =
      (Fin.partialProd x.1 (i.succAbove j.castSucc))⁻¹ *
        Fin.partialProd x.1 (i.succAbove j.succ) :=
  rfl

/-- The first face drops the first entry. -/
theorem face_zero (w : W) {d : ℕ} (x : (intervalSimplices cs w).obj (op ⦋d + 1⦌ₛ)) (j : Fin d) :
    ((intervalSimplices cs w).δ 0 x).1 j = x.1 j.succ := by
  rw [face_apply, Fin.succAbove_zero]
  exact Fin.partialProd_right_inv x.1 j.succ

/-- The last face drops the last entry. -/
theorem face_last (w : W) {d : ℕ} (x : (intervalSimplices cs w).obj (op ⦋d + 1⦌ₛ)) (j : Fin d) :
    ((intervalSimplices cs w).δ (Fin.last (d + 1)) x).1 j = x.1 j.castSucc := by
  rw [face_apply, Fin.succAbove_last]
  exact Fin.partialProd_right_inv x.1 j.castSucc

/-- An inner face multiplies two neighbours. -/
theorem face_inner (w : W) {d : ℕ} (x : (intervalSimplices cs w).obj (op ⦋d + 1⦌ₛ))
    (i j : Fin d) :
    ((intervalSimplices cs w).δ i.castSucc.succ x).1 j =
      Fin.contractNth i.castSucc (· * ·) x.1 j := by
  rw [face_apply, ← Fin.inv_partialProd_mul_eq_contractNth, Fin.succ_succAbove_succ]

/-- The middle face of a triangle `(a, b)` is `a b`, and the outer ones are `b` and `a`. -/
theorem faces_triangle (w : W) (x : (intervalSimplices cs w).obj (op ⦋2⦌ₛ)) :
    ((intervalSimplices cs w).δ 0 x).1 0 = x.1 1 ∧
      ((intervalSimplices cs w).δ 1 x).1 0 = x.1 0 * x.1 1 ∧
      ((intervalSimplices cs w).δ 2 x).1 0 = x.1 0 := by
  refine ⟨face_zero cs w (d := 1) x 0, ?_, face_last cs w (d := 1) x 0⟩
  exact (face_inner cs w (d := 1) x 0 0).trans (by simp [Fin.contractNth])

/-- A face of a simplex is glued to it. -/
theorem point_face (w : W) {d : ℕ} (x : (intervalSimplices cs w).obj (op ⦋d + 1⦌ₛ))
    (i : Fin (d + 2)) (t : stdSimplex ℝ (Fin (d + 1))) :
    point cs w ((intervalSimplices cs w).δ i x) t =
      point cs w x (stdSimplex.map (Fin.succAbove i) t) :=
  Quot.sound ⟨d, x, i, t, rfl, rfl⟩

/-- A set is open exactly when it meets every simplex in an open set. -/
theorem isOpen_iff (w : W) (U : Set (IntervalComplex cs w)) :
    IsOpen U ↔ ∀ (d : ℕ) (x : (intervalSimplices cs w).obj (op ⦋d⦌ₛ)),
      IsOpen (point cs w x ⁻¹' U) := by
  refine (Iff.trans ?_ (isOpen_sigma_iff
    (s := (fun a => (Quot.mk _ a : IntervalComplex cs w)) ⁻¹' U))).trans Sigma.forall
  exact Iff.rfl

theorem continuous_point (w : W) {d : ℕ} (x : (intervalSimplices cs w).obj (op ⦋d⦌ₛ)) :
    Continuous (point cs w x) :=
  continuous_def.2 fun _ hU => (isOpen_iff cs w _).1 hU d x

/-- The only vertex. -/
def base (w : W) : IntervalComplex cs w :=
  point cs w (d := 0) ⟨Fin.elim0, Fin.rec0, by simp [one_mem_reflectionInterval], by simp⟩
    (stdSimplex.vertex 0)

/-- Every corner of every simplex is the vertex. -/
theorem point_vertex (w : W) {d : ℕ} (x : (intervalSimplices cs w).obj (op ⦋d⦌ₛ))
    (j : Fin (d + 1)) : point cs w x (stdSimplex.vertex j) = base cs w := by
  induction d with
  | zero =>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rw [base]
    congr 1
    exact Subtype.ext (funext fun i => i.elim0)
  | succ d ih =>
    obtain ⟨i, hi⟩ := exists_ne j
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi.symm
    rw [← stdSimplex.map_vertex, ← point_face]
    exact ih _ _

/-- The interval complex is path connected. -/
theorem pathConnectedSpace (w : W) : PathConnectedSpace (IntervalComplex cs w) := by
  refine pathConnectedSpace_iff_univ.2 ⟨base cs w, Set.mem_univ _, fun {p} _ => ?_⟩
  obtain ⟨d, x, t, rfl⟩ := exists_point cs w p
  rw [joinedIn_univ]
  have : PathConnectedSpace (stdSimplex ℝ (Fin (d + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_stdSimplex ℝ _).isPathConnected ⟨_, (stdSimplex.vertex 0).2⟩)
  rw [← point_vertex cs w x 0]
  exact (PathConnectedSpace.joined _ _).map (continuous_point cs w x)

/-- Below the identity the complex is a point. -/
theorem subsingleton_one : Subsingleton (IntervalComplex cs 1) := by
  refine ⟨fun p q => ?_⟩
  suffices ∀ p, p = base cs 1 from (this p).trans (this q).symm
  intro p
  obtain ⟨d, x, t, rfl⟩ := exists_point cs 1 p
  rcases d with - | d
  · rw [eq_vertex_zero t]
    exact point_vertex cs 1 x 0
  · exact absurd ((mem_interval_one cs _).1 (x.2.1 0).2) (x.2.1 0).1

/-- Every point lies in exactly one open simplex, with one set of coordinates there: no points are
identified but by the faces. -/
theorem existsUnique_point (w : W) (p : IntervalComplex cs w) :
    ∃! a : Σ d : ℕ, (intervalSimplices cs w).obj (op ⦋d⦌ₛ) × stdSimplex ℝ (Fin (d + 1)),
      (∀ j, 0 < a.2.2 j) ∧ point cs w a.2.1 a.2.2 = p := by
  obtain ⟨d, x, t, ht, rfl⟩ := Polyhedron.exists_pos_rep p
  refine ⟨⟨d, x, t⟩, ⟨ht, rfl⟩, ?_⟩
  rintro ⟨m, y, s⟩ ⟨hs, h⟩
  exact congrArg
    (fun a : Σ q : Σ k : ℕ, (intervalSimplices cs w).obj (op ⦋k⦌ₛ),
        stdSimplex ℝ (Fin (q.1 + 1)) =>
      (⟨a.1.1, a.1.2, a.2⟩ : Σ k : ℕ,
        (intervalSimplices cs w).obj (op ⦋k⦌ₛ) × stdSimplex ℝ (Fin (k + 1))))
    (Polyhedron.eq_of_mk_eq hs ht h)

/-- The position along the edges, modulo one. -/
noncomputable def toCircle (w : W) :
    (Σ p : Σ n : ℕ, (intervalSimplices cs w).obj (op ⦋n⦌ₛ), stdSimplex ℝ (Fin (p.1 + 1))) →
      AddCircle (1 : ℝ) :=
  fun a => ((∑ j : Fin (a.1.1 + 1), (j.val : ℝ) * a.2 j : ℝ) : AddCircle (1 : ℝ))

theorem dimension_le_one {w : W} (hw : cs.IsReflection w) {d : ℕ}
    (x : (intervalSimplices cs w).obj (op ⦋d⦌ₛ)) : d ≤ 1 ∧ ∀ i, x.1 i = w := by
  have hi : ∀ i, x.1 i = w := fun i =>
    ((mem_interval_reflection cs hw _).1 (x.2.1 i).2).resolve_left (x.2.1 i).1
  refine ⟨?_, hi⟩
  have h := x.2.2.2
  rw [Finset.sum_congr rfl fun i _ => by
    rw [hi i, CoxeterIntervalSanity.reflectionLength_of_isReflection cs hw]] at h
  rcases (mem_interval_reflection cs hw _).1 x.2.2.1 with h' | h' <;>
    simp [h', CoxeterIntervalSanity.reflectionLength_of_isReflection cs hw] at h <;>
    omega

/-- Below a reflection the complex is a circle: the two ends of its one edge are glued. -/
theorem homeomorph_circle {w : W} (hw : cs.IsReflection w) :
    Nonempty (IntervalComplex cs w ≃ₜ AddCircle (1 : ℝ)) := by
  have hresp : ∀ (n : ℕ) (α : (intervalSimplices cs w).obj (op ⦋n + 1⦌ₛ)) (i : Fin (n + 2))
      (t : stdSimplex ℝ (Fin (n + 1))),
      toCircle cs w ⟨⟨n, (intervalSimplices cs w).δ i α⟩, t⟩ =
        toCircle cs w ⟨⟨n + 1, α⟩, stdSimplex.map (Fin.succAbove i) t⟩ := by
    intro n α i t
    obtain rfl : n = 0 := by have := (dimension_le_one cs hw α).1; omega
    obtain rfl : t = stdSimplex.vertex 0 := eq_vertex_zero t
    rw [stdSimplex.map_vertex]
    fin_cases i <;> simp [toCircle, Fin.sum_univ_two, AddCircle.coe_period]
  let f : IntervalComplex cs w → AddCircle (1 : ℝ) := Quot.lift (toCircle cs w) fun a b h => by
    obtain ⟨n, α, i, t, rfl, rfl⟩ := h
    exact hresp n α i t
  let e : (intervalSimplices cs w).obj (op ⦋1⦌ₛ) := ⟨fun _ => w,
    fun _ => ⟨fun h => by
      have := CoxeterIntervalSanity.reflectionLength_of_isReflection cs hw
      simp [h] at this, self_mem_reflectionInterval cs w⟩,
    by simp [self_mem_reflectionInterval], by simp⟩
  have hedge : ∀ t : stdSimplex ℝ (Fin 2), f (point cs w e t) = ((t 1 : ℝ) : AddCircle (1 : ℝ)) :=
    fun t => by simp [f, point, toCircle, Fin.sum_univ_two]
  have hsurj : ∀ p, ∃ t, p = point cs w e t := by
    intro p
    obtain ⟨d, x, t, rfl⟩ := exists_point cs w p
    obtain ⟨hd, hx⟩ := dimension_le_one cs hw x
    rcases d with - | _ | d
    · refine ⟨stdSimplex.vertex 0, ?_⟩
      rw [point_vertex, eq_vertex_zero t, point_vertex]
    · exact ⟨t, congrArg (fun y => point cs w y t) (Subtype.ext (funext hx))⟩
    · omega
  have hcomp : CompactSpace (IntervalComplex cs w) := by
    have : (Set.univ : Set (IntervalComplex cs w)) = Set.range (point cs w e) :=
      Set.ext fun p => iff_of_true trivial ((hsurj p).imp fun t ht => ht.symm)
    rw [← isCompact_univ_iff, this]
    exact isCompact_range (continuous_point cs w e)
  have hcont : Continuous f := continuous_quot_lift _ (continuous_sigma fun a => by
    have h : Continuous fun t : stdSimplex ℝ (Fin (a.1 + 1)) =>
        ∑ j : Fin (a.1 + 1), (j.val : ℝ) * t.1 j :=
      continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
    exact (AddCircle.continuous_mk' 1).comp h)
  have hbij : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun z => ?_⟩
    · obtain ⟨s, rfl⟩ := hsurj p
      obtain ⟨t, rfl⟩ := hsurj q
      rw [hedge, hedge] at hpq
      have hs := stdSimplex.le_one s 1
      have ht := stdSimplex.le_one t 1
      have hs' : 0 ≤ s 1 := s.2.1 1
      have ht' : 0 ≤ t 1 := t.2.1 1
      have hext : ∀ u v : stdSimplex ℝ (Fin 2), u 1 = v 1 → u = v := fun u v h => by
        have hu : u 0 + u 1 = 1 := by
          have := stdSimplex.sum_eq_one u
          rwa [Fin.sum_univ_two] at this
        have hv : v 0 + v 1 = 1 := by
          have := stdSimplex.sum_eq_one v
          rwa [Fin.sum_univ_two] at this
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i
        · show u 0 = v 0
          linarith
        · exact h
      have hend : ∀ u : stdSimplex ℝ (Fin 2), u 1 = 0 ∨ u 1 = 1 →
          point cs w e u = base cs w := by
        rintro u (h | h)
        · rw [hext u (stdSimplex.vertex 0) (by simpa using h), point_vertex]
        · rw [hext u (stdSimplex.vertex 1) (by simpa using h), point_vertex]
      obtain ⟨m, hm⟩ :=
        (QuotientAddGroup.eq.1 hpq : -(s 1) + t 1 ∈ AddSubgroup.zmultiples (1 : ℝ))
      simp only [zsmul_eq_mul, mul_one] at hm
      have hm1 : (m : ℝ) ≤ 1 := by linarith
      have hm2 : (-1 : ℝ) ≤ m := by linarith
      have h1 : m ≤ 1 := by exact_mod_cast hm1
      have h2 : -1 ≤ m := by exact_mod_cast hm2
      obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by omega
      · rw [hext s t (by push_cast at hm; linarith)]
      · rw [hend s (Or.inl (by push_cast at hm; linarith)),
          hend t (Or.inr (by push_cast at hm; linarith))]
      · rw [hend s (Or.inr (by push_cast at hm; linarith)),
          hend t (Or.inl (by push_cast at hm; linarith))]
    · induction z using QuotientAddGroup.induction_on with
      | H r =>
        refine ⟨point cs w e ⟨![1 - Int.fract r, Int.fract r], ⟨fun i => ?_, by
          simp [Fin.sum_univ_two]⟩⟩, ?_⟩
        · fin_cases i
          · simp [(Int.fract_lt_one r).le]
          · simp [Int.fract_nonneg r]
        · rw [hedge]
          refine QuotientAddGroup.eq.2 ⟨⌊r⌋, ?_⟩
          change (⌊r⌋ • (1 : ℝ)) = -(Int.fract r) + r
          rw [Int.fract, zsmul_eq_mul, mul_one]
          ring
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hcont⟩

/-- The pair of neighbouring reflections `(sr i, sr (i + 1))` spans a triangle below `r 1`. -/
theorem triangle_infiniteDihedral (i : ZMod 0) :
    ∃ a : (intervalSimplices infiniteDihedral (r (1 : ZMod 0))).obj (op ⦋2⦌ₛ),
      a.1 = ![sr i, sr (i + 1)] := by
  refine (exists_simplex_iff _ _ _).2 ⟨fun j => ?_, ?_, ?_⟩
  · fin_cases j <;> exact ⟨by rintro ⟨⟩, (mem_interval_infiniteDihedral _).2
      (Or.inr (Or.inr ⟨_, rfl⟩))⟩
  · simp [self_mem_reflectionInterval]
  · simp [Fin.sum_univ_two, reflectionLength_sr,
      reflectionLength_r (show (1 : ZMod 0) ≠ 0 by decide)]

/-- These are all the triangles below `r 1`. -/
theorem triangles_infiniteDihedral
    (a : (intervalSimplices infiniteDihedral (r (1 : ZMod 0))).obj (op ⦋2⦌ₛ)) :
    ∃ i, a.1 = ![sr i, sr (i + 1)] := by
  have h := a.2.2.2
  have hm := a.2.2.1
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one] at h hm
  rw [Fin.sum_univ_two] at h
  have hle : reflectionLength infiniteDihedral (a.1 0 * a.1 1) ≤ 2 := by
    have := (mem_reflectionInterval _).1 hm
    rw [reflectionLength_r (show (1 : ZMod 0) ≠ 0 by decide)] at this
    omega
  have hne : ∀ j, 1 ≤ reflectionLength infiniteDihedral (a.1 j) := fun j =>
    Nat.one_le_iff_ne_zero.2 fun h0 => (a.2.1 j).1 (eq_one_of_reflectionLength_eq_zero _ h0)
  have h0 := hne 0
  have h1 := hne 1
  obtain ⟨i, hi⟩ := (CoxeterIntervalSanity.isReflection_iff _).1
    ((reflectionLength_eq_one_iff infiniteDihedral (a.1 0)).1 (by omega))
  obtain ⟨j, hj⟩ := (CoxeterIntervalSanity.isReflection_iff _).1
    ((reflectionLength_eq_one_iff infiniteDihedral (a.1 1)).1 (by omega))
  rcases (mem_interval_infiniteDihedral _).1 hm with e | e | ⟨p, e⟩
  · rw [e, reflectionLength_one] at h; omega
  · simp [hi, hj] at e
    refine ⟨i, funext fun m => ?_⟩
    fin_cases m
    · simpa using hi
    · simp [hj, ← e]
  · rw [e, reflectionLength_sr] at h; omega

/-- The edges of the complex are the non-trivial elements of the interval. -/
theorem edge_iff (w u : W) :
    (∃ a : (intervalSimplices cs w).obj (op ⦋1⦌ₛ), a.1 = fun _ => u) ↔
      u ≠ 1 ∧ u ∈ reflectionInterval cs w := by
  rw [exists_simplex_iff]
  exact ⟨fun h => h.1 0, fun h => ⟨fun _ => h, by simpa using h.2, by simp⟩⟩

/-- Two reflections that are not neighbours do not span a triangle. -/
theorem not_triangle_infiniteDihedral :
    ¬ ∃ a : (intervalSimplices infiniteDihedral (r (1 : ZMod 0))).obj (op ⦋2⦌ₛ),
      a.1 = ![sr 0, sr 2] := by
  rw [exists_simplex_iff]
  rintro ⟨-, h, -⟩
  simp at h
  exact sq_not_mem_interval h

/-- The dimension of a simplex is at most the reflection length of the top. -/
theorem dimension_le_reflectionLength {w : W} {d : ℕ}
    (x : (intervalSimplices cs w).obj (op ⦋d⦌ₛ)) : d ≤ reflectionLength cs w := by
  have h : (∑ _i : Fin d, 1) ≤ ∑ i, reflectionLength cs (x.1 i) := Finset.sum_le_sum fun i _ =>
    Nat.one_le_iff_ne_zero.2 fun h0 => (x.2.1 i).1 (eq_one_of_reflectionLength_eq_zero _ h0)
  rw [Fin.sum_const, smul_eq_mul, mul_one] at h
  have h₁ := x.2.2.2
  have h₂ := (mem_reflectionInterval cs).1 x.2.2.1
  omega

/-- The simple reflections, in the order of a Coxeter element, span a simplex of dimension the
rank. -/
theorem exists_simplex_coxeterElement [Finite B] {l : List B} (hl : l.Nodup) :
    ∃ a : (intervalSimplices cs (cs.wordProd l)).obj (op ⦋l.length⦌ₛ),
      ∀ i, a.1 i = cs.simple (l.get i) := by
  have hprod : (List.ofFn fun i => cs.simple (l.get i)).prod = cs.wordProd l := by
    rw [CoxeterSystem.wordProd, ← List.ofFn_getElem_eq_map]
    simp
  have hone : ∀ i, reflectionLength cs (cs.simple i) = 1 := fun i =>
    CoxeterIntervalSanity.reflectionLength_of_isReflection cs (cs.isReflection_simple i)
  refine ⟨⟨fun i => cs.simple (l.get i), fun i => ⟨fun h => ?_, ?_⟩, ?_, ?_⟩, fun _ => rfl⟩
  · have := hone (l.get i)
    rw [show cs.simple (l.get i) = 1 from h, reflectionLength_one] at this
    exact zero_ne_one this
  · obtain ⟨p, q, hpq⟩ := List.append_of_mem (List.get_mem l i)
    refine mem_reflectionInterval_of_mul cs (a := cs.wordProd p) (c := cs.wordProd q) ?_ ?_
    · rw [mul_assoc, ← cs.wordProd_cons, ← cs.wordProd_append, ← hpq]
      exact self_mem_reflectionInterval cs _
    · have hs := hpq ▸ hl
      rw [mul_assoc, ← cs.wordProd_cons, ← cs.wordProd_append, ← hpq,
        reflectionLength_wordProd cs hl,
        reflectionLength_wordProd cs hs.of_append_left,
        reflectionLength_wordProd cs hs.of_append_right.of_cons, hone, hpq]
      simp [add_assoc, add_comm 1]
  · rw [hprod]
    exact self_mem_reflectionInterval cs _
  · rw [hprod, reflectionLength_wordProd cs hl]
    simp [hone]

/-- In irreducible affine type the fundamental group at every point is the dual Artin group. -/
theorem fundamentalGroup_equiv_dualArtinGroup [Finite B] (hM : M.IsIrreducibleAffine) {w : W}
    (hw : IsCoxeterElement cs w) (x : IntervalComplex cs w) :
    Nonempty (FundamentalGroup (IntervalComplex cs w) x ≃* DualArtinGroup cs w) :=
  nonempty_fundamentalGroup_intervalComplex_equiv_of_affine cs hM hw x

/-- The infinite dihedral group is of irreducible affine type. -/
theorem isIrreducibleAffine_matrix : CoxeterIntervalSanity.matrix.IsIrreducibleAffine := by
  convert CoxeterMatrix.ArtinTypesSanity.isIrreducibleAffine_infiniteDihedral using 2
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The fundamental group of the complex of the infinite dihedral group is free of rank two. -/
theorem fundamentalGroup_infiniteDihedral
    (x : IntervalComplex infiniteDihedral (r (1 : ZMod 0))) :
    Nonempty (FundamentalGroup _ x ≃* FreeGroup (Fin 2)) := by
  obtain ⟨e⟩ := fundamentalGroup_equiv_dualArtinGroup infiniteDihedral isIrreducibleAffine_matrix
    ((isCoxeterElement_infiniteDihedral (r (1 : ZMod 0))).2 (Or.inl rfl)) x
  obtain ⟨φ, -⟩ := DualArtinSanity.freeGroup_equiv
  exact ⟨e.trans φ.symm⟩

/-- There are no simplices of dimension three below `r 1`. -/
theorem no_tetrahedron_infiniteDihedral :
    IsEmpty ((intervalSimplices infiniteDihedral (r (1 : ZMod 0))).obj (op ⦋3⦌ₛ)) := by
  refine ⟨fun x => ?_⟩
  have h := dimension_le_reflectionLength infiniteDihedral x
  rw [reflectionLength_r (show (1 : ZMod 0) ≠ 0 by decide)] at h
  omega

end GarsideBaxter.IntervalComplexSanity
