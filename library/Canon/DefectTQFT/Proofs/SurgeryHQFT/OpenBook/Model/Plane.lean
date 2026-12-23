/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Positive triangles with a given boundary triangulate

Triangles of the plane, positively oriented, whose edges add up to a cycle that winds once about
the points of a region, cover the region and meet only in common faces: off the lines of the edges
the number of triangles at a point is the crossing number of the cycle with a ray.  Nothing else
about the places of the vertices is needed, so moving the vertices keeps a triangulation as long
as all triangles stay positive.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.cross`, `crossing`: the area form and the crossing number
  of an edge with the horizontal ray.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.IsPositive`: the hypotheses.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.IsPositive.exists_point_eq`: the triangles cover.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.IsPositive.weight_eq`: they meet in common faces.
-/

open Set Filter Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Model

/-- Twice the signed area of the triangle `a b x`. -/
def cross (a b x : ℂ) : ℝ :=
  (b.re - a.re) * (x.im - a.im) - (b.im - a.im) * (x.re - a.re)

theorem cross_swap (a b x : ℂ) : cross b a x = -cross a b x := by
  unfold cross
  ring

theorem continuous_cross (a b : ℂ) : Continuous (cross a b) := by
  unfold cross
  fun_prop

/-- The crossing number of the edge `a b` with the ray from `x` to the right. -/
def crossing (a b x : ℂ) : ℤ :=
  (if a.im ≤ x.im ∧ x.im < b.im ∧ 0 < cross a b x then 1 else 0) -
    (if b.im ≤ x.im ∧ x.im < a.im ∧ cross a b x < 0 then 1 else 0)

theorem crossing_swap (a b x : ℂ) : crossing b a x = -crossing a b x := by
  rw [crossing, crossing, cross_swap]
  simp only [neg_pos, neg_lt_zero, neg_sub]

/-- The crossing number of an edge whose line avoids the point, by the sides of its ends. -/
theorem crossing_eq {a b x : ℂ} (h : cross a b x ≠ 0) : crossing a b x =
    if x.im < b.im then (if x.im < a.im then 0 else if 0 < cross a b x then 1 else 0)
    else if x.im < a.im then (if 0 < cross a b x then 0 else -1) else 0 := by
  unfold crossing
  rcases lt_or_gt_of_ne h with hc | hc <;> by_cases ha : x.im < a.im <;>
    by_cases hb : x.im < b.im <;>
    simp [ha, hb, hc, hc.not_gt, not_le.2, not_lt.1]

/-- A positive triangle has crossing number one about its interior and zero outside. -/
theorem crossing_triangle {a b c x : ℂ} (hD : 0 < cross a b c) (h₁ : cross b c x ≠ 0)
    (h₂ : cross c a x ≠ 0) (h₃ : cross a b x ≠ 0) :
    crossing a b x + crossing b c x + crossing c a x =
      if 0 < cross b c x ∧ 0 < cross c a x ∧ 0 < cross a b x then 1 else 0 := by
  have hs : cross b c x + cross c a x + cross a b x = cross a b c := by unfold cross; ring
  have hy : cross b c x * (a.im - x.im) + cross c a x * (b.im - x.im) +
      cross a b x * (c.im - x.im) = 0 := by unfold cross; ring
  have hflat : a.im = x.im → b.im = x.im → c.im = x.im → False := fun e₁ e₂ e₃ => by
    simp [cross, e₁, e₂, e₃] at hD
  rw [crossing_eq h₁, crossing_eq h₂, crossing_eq h₃]
  generalize cross b c x = u at *
  generalize cross c a x = v at *
  generalize cross a b x = t at *
  rcases lt_or_gt_of_ne h₁ with h₁ | h₁ <;> rcases lt_or_gt_of_ne h₂ with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne h₃ with h₃ | h₃ <;>
    simp only [h₁, h₂, h₃, h₁.not_gt, h₂.not_gt, h₃.not_gt, if_true, if_false, and_true,
      and_false] <;>
    split_ifs <;> first | (norm_num; done) | (exfalso; nlinarith) |
      (exfalso; refine hflat ?_ ?_ ?_ <;> nlinarith)

/-! ### Triangles -/

variable {V : Type*} {N : ℕ} (p : V → ℂ) (tri : Fin N → Fin 3 → V)

/-- The point with the barycentric coordinates `q` in a triangle. -/
def point (i : Fin N) (q : stdSimplex ℝ (Fin 3)) : ℂ :=
  ∑ l, (q l : ℝ) • p (tri i l)

/-- The area form of the edge opposite to a corner. -/
def edgeCross (i : Fin N) (l : Fin 3) (x : ℂ) : ℝ :=
  cross (p (tri i (l + 1))) (p (tri i (l + 2))) x

/-- The weight of a vertex in a point of a triangle. -/
def weight [DecidableEq V] (i : Fin N) (q : stdSimplex ℝ (Fin 3)) (v : V) : ℝ :=
  ∑ l, if tri i l = v then q l else 0

/-- Twice the area of a triangle. -/
def area (i : Fin N) : ℝ :=
  cross (p (tri i 0)) (p (tri i 1)) (p (tri i 2))

/-- Off the lines of all edges. -/
def IsGeneric (x : ℂ) : Prop :=
  ∀ i l, edgeCross p tri i l x ≠ 0

theorem continuous_edgeCross (i : Fin N) (l : Fin 3) : Continuous (edgeCross p tri i l) :=
  continuous_cross _ _

theorem sum_simplex (q : stdSimplex ℝ (Fin 3)) : q 0 + q 1 + q 2 = 1 := by
  have h := q.2.2
  rwa [Fin.sum_univ_three] at h

theorem edgeCross_point (i : Fin N) (l : Fin 3) (q : stdSimplex ℝ (Fin 3)) :
    edgeCross p tri i l (point p tri i q) = q l * area p tri i := by
  have h : q 0 = 1 - q 1 - q 2 := by linarith [sum_simplex q]
  fin_cases l <;>
    simp [edgeCross, area, cross, point, Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;>
    simp only [h] <;> ring

theorem edgeCross_centre (i : Fin N) : ∃ c, ∀ l, edgeCross p tri i l c = area p tri i / 3 :=
  ⟨point p tri i ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩, fun l => by
    rw [edgeCross_point]
    show (1 / 3 : ℝ) * _ = _
    ring⟩

theorem exists_point_eq_of_nonneg {i : Fin N} (hi : 0 < area p tri i) {x : ℂ}
    (h : ∀ l, 0 ≤ edgeCross p tri i l x) : ∃ q, point p tri i q = x := by
  refine ⟨⟨fun l => edgeCross p tri i l x / area p tri i, fun l => div_nonneg (h l) hi.le, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_three, ← add_div, ← add_div, div_eq_one_iff_eq hi.ne']
    simp [edgeCross, area, cross, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    ring
  · show ∑ l, (edgeCross p tri i l x / area p tri i) • p (tri i l) = x
    have hne := hi.ne'
    apply Complex.ext <;>
      simp [Fin.sum_univ_three, edgeCross, show (1 : Fin 3) + 1 = 2 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl] <;>
      field_simp <;> simp [area, cross] <;> ring

theorem eq_of_point_eq {i : Fin N} (hi : area p tri i ≠ 0) {q q' : stdSimplex ℝ (Fin 3)}
    (h : point p tri i q = point p tri i q') : q = q' :=
  Subtype.ext (funext fun l => mul_right_cancel₀ hi
    ((edgeCross_point p tri i l q).symm.trans ((congrArg (edgeCross p tri i l) h).trans
      (edgeCross_point p tri i l q'))))

/-- A point of a triangle moves into the interior. -/
theorem mem_closure_interior {i : Fin N} (hi : 0 < area p tri i) {x : ℂ}
    (h : ∀ l, 0 ≤ edgeCross p tri i l x) :
    x ∈ closure {y | ∀ l, 0 < edgeCross p tri i l y} := by
  obtain ⟨c, hc⟩ := edgeCross_centre p tri i
  refine mem_closure_of_tendsto (f := fun m : ℕ => x + ((1 / (m + 1 : ℝ)) : ℝ) • (c - x))
    (b := atTop) ?_ (Eventually.of_forall fun m l => ?_)
  · simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (c - x))
  · set u : ℝ := 1 / (m + 1 : ℝ) with hu
    have hu₀ : 0 < u := by positivity
    have hu₁ : u ≤ 1 := (div_le_one (by positivity)).2 (by
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have e : edgeCross p tri i l (x + u • (c - x)) =
        (1 - u) * edgeCross p tri i l x + u * edgeCross p tri i l c := by
      simp [edgeCross, cross]
      ring
    rw [e, hc]
    nlinarith [h l]

/-- The lines of the edges leave a dense set. -/
theorem dense_isGeneric (hp : ∀ i, 0 < area p tri i) : Dense {x | IsGeneric p tri x} := by
  have key : ∀ il : Fin N × Fin 3, Dense {x | edgeCross p tri il.1 il.2 x ≠ 0} := by
    rintro ⟨i, l⟩ x
    by_cases hx : edgeCross p tri i l x ≠ 0
    · exact subset_closure hx
    push Not at hx
    obtain ⟨c, hc⟩ := edgeCross_centre p tri i
    refine mem_closure_of_tendsto (f := fun m : ℕ => x + ((1 / (m + 1 : ℝ)) : ℝ) • (c - x))
      (b := atTop) ?_ (Eventually.of_forall fun m => ?_)
    · simpa using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (c - x))
    · set u : ℝ := 1 / (m + 1 : ℝ) with hu
      have e : edgeCross p tri i l (x + u • (c - x)) =
          (1 - u) * edgeCross p tri i l x + u * edgeCross p tri i l c := by
        simp [edgeCross, cross]
        ring
      show edgeCross p tri i l (x + u • (c - x)) ≠ 0
      rw [e, hx, hc, mul_zero, zero_add]
      exact mul_ne_zero (by positivity) (by linarith [hp i])
  have := dense_iInter_of_isOpen
    (fun il : Fin N × Fin 3 => isOpen_ne_fun (continuous_edgeCross p tri il.1 il.2) continuous_const)
    key
  convert this using 1
  ext x
  simp [IsGeneric]

/-- **Positive triangles whose edges add up to a boundary cycle** that winds once about the points
of the region `R`, each edge of the cycle having the region on its left. -/
structure IsPositive (R : Set ℂ) (rim : List (V × V)) : Prop where
  /-- The vertices are distinct. -/
  injective : Function.Injective p
  /-- The triangles are positive. -/
  area_pos : ∀ i, 0 < area p tri i
  /-- The edges add up to the cycle. -/
  chain : ∀ f : V → V → ℤ, (∀ u v, f v u = -f u v) →
    ∑ i, (f (tri i 0) (tri i 1) + f (tri i 1) (tri i 2) + f (tri i 2) (tri i 0)) =
      (rim.map fun e => f e.1 e.2).sum
  /-- The region is closed. -/
  isClosed : IsClosed R
  /-- The region is the closure of its interior. -/
  subset_closure : R ⊆ closure (interior R)
  /-- The cycle winds once about the points of the region. -/
  winding : ∀ x, IsGeneric p tri x →
    (rim.map fun e => crossing (p e.1) (p e.2) x).sum = (R.indicator (fun _ => (1 : ℤ)) x)
  /-- The region is on the left of the cycle. -/
  left : ∀ e ∈ rim, ∀ x ∈ R, 0 ≤ cross (p e.1) (p e.2) x

namespace IsPositive

variable {p tri} {R : Set ℂ} {rim : List (V × V)} (h : IsPositive p tri R rim)
include h

theorem corner_ne (i : Fin N) (l : Fin 3) : tri i (l + 1) ≠ tri i (l + 2) := fun e => by
  have := h.area_pos i
  fin_cases l <;> simp_all [area, cross, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl] <;> linarith

/-- The number of triangles at a generic point. -/
theorem count {x : ℂ} (hx : IsGeneric p tri x) :
    (∑ i, if ∀ l, 0 < edgeCross p tri i l x then (1 : ℤ) else 0) =
      R.indicator (fun _ => (1 : ℤ)) x := by
  classical
  rw [← h.winding x hx, ← h.chain (fun u v => crossing (p u) (p v) x) fun u v => crossing_swap _ _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have g := hx i
  simp only [edgeCross, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at g ⊢
  rw [crossing_triangle (h.area_pos i) g.1 g.2.1 g.2.2]
  rfl

theorem mem_of_interior {x : ℂ} (hx : IsGeneric p tri x) {i : Fin N}
    (hi : ∀ l, 0 < edgeCross p tri i l x) : x ∈ R := by
  classical
  by_contra hR
  have hc := h.count hx
  rw [indicator_of_notMem hR] at hc
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by split <;> norm_num).1 hc i
    (Finset.mem_univ i)
  rw [if_pos hi] at this
  exact one_ne_zero this

theorem eq_of_interior {x : ℂ} (hx : IsGeneric p tri x) {i j : Fin N}
    (hi : ∀ l, 0 < edgeCross p tri i l x) (hj : ∀ l, 0 < edgeCross p tri j l x) : i = j := by
  classical
  by_contra hne
  have hc := h.count hx
  rw [indicator_of_mem (h.mem_of_interior hx hi)] at hc
  have h₂ : (2 : ℤ) ≤ ∑ i, if ∀ l, 0 < edgeCross p tri i l x then (1 : ℤ) else 0 := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
      fun k _ _ => by split <;> norm_num)
    rw [Finset.sum_pair hne, if_pos hi, if_pos hj]
    norm_num
  omega

/-- The triangles lie in the region. -/
theorem point_mem (i : Fin N) (q : stdSimplex ℝ (Fin 3)) : point p tri i q ∈ R := by
  rw [← h.isClosed.closure_eq]
  refine closure_minimal ?_ isClosed_closure (mem_closure_interior p tri (h.area_pos i)
    fun l => by rw [edgeCross_point]; exact mul_nonneg (q.2.1 l) (h.area_pos i).le)
  intro y hy
  have hopen : IsOpen {y | ∀ l, 0 < edgeCross p tri i l y} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_edgeCross _ _ _ _)
  refine closure_mono ?_ ((dense_isGeneric p tri h.area_pos).open_subset_closure_inter hopen hy)
  exact fun z hz => h.mem_of_interior hz.2 hz.1

/-- **The triangles cover the region.** -/
theorem exists_point_eq {x : ℂ} (hx : x ∈ R) : ∃ i q, point p tri i q = x := by
  classical
  set C : Set ℂ := ⋃ i, {y | ∀ l, 0 ≤ edgeCross p tri i l y}
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i => by
    simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le continuous_const (continuous_edgeCross _ _ _ _)
  have hsub : interior R ∩ {y | IsGeneric p tri y} ⊆ C := fun y hy => by
    have hc := h.count hy.2
    rw [indicator_of_mem (interior_subset hy.1)] at hc
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc.trans_ne one_ne_zero)
    exact mem_iUnion.2 ⟨i, fun l => ((ite_ne_right_iff.1 hi).1 l).le⟩
  have hxC : x ∈ C := by
    rw [← hC.closure_eq]
    refine closure_minimal ?_ isClosed_closure (h.subset_closure hx)
    exact ((dense_isGeneric p tri h.area_pos).open_subset_closure_inter isOpen_interior).trans
      (closure_mono hsub)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxC
  exact ⟨i, exists_point_eq_of_nonneg p tri (h.area_pos i) hi⟩

/-- Near a point covered by some triangles there is nothing else. -/
theorem mem_of_near {O : Set ℂ} (hO : IsOpen O) {S : Finset (Fin N)}
    (hS : ∀ y ∈ O, IsGeneric p tri y → y ∈ R → ∃ i ∈ S, ∀ l, 0 < edgeCross p tri i l y)
    {j : Fin N} {q : stdSimplex ℝ (Fin 3)} (hj : point p tri j q ∈ O) : j ∈ S := by
  have hopen : IsOpen {y | ∀ l, 0 < edgeCross p tri j l y} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_edgeCross _ _ _ _)
  obtain ⟨y₀, hy₀O, hy₀⟩ := mem_closure_iff.1 (mem_closure_interior p tri (h.area_pos j)
    fun l => by rw [edgeCross_point]; exact mul_nonneg (q.2.1 l) (h.area_pos j).le) O hO hj
  obtain ⟨y, ⟨hyO, hyj⟩, hy⟩ := (dense_isGeneric p tri h.area_pos).inter_open_nonempty
    (O ∩ {y | ∀ l, 0 < edgeCross p tri j l y}) (hO.inter hopen) ⟨y₀, hy₀O, hy₀⟩
  obtain ⟨i, hiS, hi⟩ := hS y hyO hy (h.mem_of_interior hy hyj)
  exact h.eq_of_interior hy hi hyj ▸ hiS

/-- An edge of a triangle is in the cycle, or another triangle runs along it backwards. -/
theorem exists_twin (i : Fin N) (l : Fin 3) :
    (tri i (l + 1), tri i (l + 2)) ∈ rim ∨
      ∃ k l', tri k (l' + 1) = tri i (l + 2) ∧ tri k (l' + 2) = tri i (l + 1) := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨hr, hk⟩ := hne
  set u := tri i (l + 1)
  set v := tri i (l + 2)
  let f : V → V → ℤ := fun a b =>
    (if a = u ∧ b = v then 1 else 0) - if b = u ∧ a = v then 1 else 0
  have hf := h.chain f fun a b => (neg_sub _ _).symm
  have hneg : ∀ e ∈ rim, f e.1 e.2 ≤ 0 := fun e he => by
    simp only [f]
    rw [if_neg fun hh : e.1 = u ∧ e.2 = v =>
      hr (by rw [show (u, v) = e from Prod.ext hh.1.symm hh.2.symm]; exact he)]
    split <;> norm_num
  have hlist : ∀ r : List (V × V), (∀ e ∈ r, f e.1 e.2 ≤ 0) →
      (r.map fun e => f e.1 e.2).sum ≤ 0 := fun r => by
    induction r with
    | nil => simp
    | cons a r ih =>
      intro hr'
      rw [List.map_cons, List.sum_cons]
      linarith [hr' a (List.mem_cons_self ..), ih fun e he => hr' e (List.mem_cons_of_mem _ he)]
  have hle : (rim.map fun e => f e.1 e.2).sum ≤ 0 := hlist rim hneg
  have hterm : ∀ j m, 0 ≤ f (tri j (m + 1)) (tri j (m + 2)) := fun j m => by
    simp only [f]
    rw [if_neg fun hh : tri j (m + 2) = u ∧ tri j (m + 1) = v => hk j m hh.2 hh.1]
    split <;> norm_num
  have hcyc : ∀ j, f (tri j 0) (tri j 1) + f (tri j 1) (tri j 2) + f (tri j 2) (tri j 0) =
      ∑ m, f (tri j (m + 1)) (tri j (m + 2)) := fun j => by
    simp [Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    ring
  simp only [hcyc] at hf
  have h1 : 1 ≤ ∑ j, ∑ m, f (tri j (m + 1)) (tri j (m + 2)) :=
    calc (1 : ℤ) = f u v := by simp [f, show u ≠ v from h.corner_ne i l]
      _ ≤ ∑ m, f (tri i (m + 1)) (tri i (m + 2)) :=
        Finset.single_le_sum (fun m _ => hterm i m) (Finset.mem_univ l)
      _ ≤ _ := Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun m _ => hterm j m)
        (Finset.mem_univ i)
  omega

variable [DecidableEq V]

theorem weight_eq_of_two {i j : Fin N} {q q' : stdSimplex ℝ (Fin 3)}
    (he : point p tri i q = point p tri j q') {l : Fin 3} (h₁ : q (l + 1) ≠ 0)
    (h₂ : q (l + 2) ≠ 0) : weight tri i q = weight tri j q' := by
  classical
  set x := point p tri i q with hx
  have h₁' : 0 < q (l + 1) := lt_of_le_of_ne (q.2.1 _) h₁.symm
  have h₂' : 0 < q (l + 2) := lt_of_le_of_ne (q.2.1 _) h₂.symm
  have hd₁ : 0 < edgeCross p tri i (l + 1) x := by
    rw [edgeCross_point]; exact mul_pos h₁' (h.area_pos i)
  have hd₂ : 0 < edgeCross p tri i (l + 2) x := by
    rw [edgeCross_point]; exact mul_pos h₂' (h.area_pos i)
  have hall : ∀ (i : Fin N) (l : Fin 3) (y : ℂ), 0 < edgeCross p tri i l y →
      0 < edgeCross p tri i (l + 1) y → 0 < edgeCross p tri i (l + 2) y →
      ∀ m, 0 < edgeCross p tri i m y := fun i l y a b c m => by
    have : ∀ l m : Fin 3, m = l ∨ m = l + 1 ∨ m = l + 2 := by decide
    rcases this l m with rfl | rfl | rfl <;> assumption
  have same : j = i → weight tri i q = weight tri j q' := by
    rintro rfl
    rw [eq_of_point_eq p tri (h.area_pos j).ne' he]
  rcases lt_or_eq_of_le (show 0 ≤ q l from q.2.1 l) with hl | hl
  · refine same (Finset.mem_singleton.1 (h.mem_of_near (O := {y | ∀ m, 0 < edgeCross p tri i m y})
      ?_ (S := {i}) (fun y hy _ _ => ⟨i, by simp, hy⟩) (j := j) (q := q') ?_))
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun m => isOpen_lt continuous_const
        (continuous_edgeCross _ _ _ _)
    · rw [← he]
      refine hall i l x ?_ hd₁ hd₂
      rw [edgeCross_point]
      exact mul_pos hl (h.area_pos i)
  rcases h.exists_twin i l with hrim | ⟨k, l', hk₁, hk₂⟩
  · refine same (Finset.mem_singleton.1 (h.mem_of_near
      (O := {y | 0 < edgeCross p tri i (l + 1) y ∧ 0 < edgeCross p tri i (l + 2) y}) ?_ (S := {i})
      (fun y hy hg hR => ⟨i, by simp, hall i l y ?_ hy.1 hy.2⟩) (j := j) (q := q') ?_))
    · exact (isOpen_lt continuous_const (continuous_edgeCross _ _ _ _)).inter
        (isOpen_lt continuous_const (continuous_edgeCross _ _ _ _))
    · exact lt_of_le_of_ne (h.left _ hrim y hR) (hg i l).symm
    · rw [← he]
      exact ⟨hd₁, hd₂⟩
  have hperm : ∀ l : Fin 3, l + 1 ≠ l ∧ l + 2 ≠ l ∧ l + 1 ≠ l + 2 := by decide
  obtain ⟨n₁, n₂, n₃⟩ := hperm l'
  have three' : ∀ (l : Fin 3) (F : Fin 3 → ℝ), ∑ m, F m = F l + F (l + 1) + F (l + 2) :=
    fun l F => by
    fin_cases l <;> simp [Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> ring
  have hsum : q (l + 1) + q (l + 2) = 1 := by
    have := (three' l fun m => q m).symm.trans q.2.2
    linarith
  obtain ⟨q'', hq''⟩ : ∃ q'' : stdSimplex ℝ (Fin 3), ∀ m, q'' m =
      if m = l' + 1 then q (l + 2) else if m = l' + 2 then q (l + 1) else 0 :=
    ⟨⟨fun m => if m = l' + 1 then q (l + 2) else if m = l' + 2 then q (l + 1) else 0, fun m => by
      dsimp only
      split_ifs <;> linarith, by
      rw [Finset.sum_eq_add_of_mem (l' + 1) (l' + 2) (Finset.mem_univ _) (Finset.mem_univ _) n₃
        fun m _ hm => by simp [hm.1, hm.2]]
      simp [n₃.symm]
      linarith⟩, fun m => rfl⟩
  have three : ∀ (l : Fin 3) (F : Fin 3 → ℂ), ∑ m, F m = F l + F (l + 1) + F (l + 2) := fun l F => by
    fin_cases l <;> simp [Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> ring
  have hxk : point p tri k q'' = x := by
    rw [hx, point, point, three l', three l]
    simp only [hq'', n₁.symm, n₂.symm, n₃.symm, if_true, if_false, hk₁, hk₂, ← hl, zero_smul,
      zero_add]
    abel
  have hk₁' : 0 < edgeCross p tri k (l' + 1) x := by
    rw [← hxk, edgeCross_point, hq'', if_pos rfl]; exact mul_pos h₂' (h.area_pos k)
  have hk₂' : 0 < edgeCross p tri k (l' + 2) x := by
    rw [← hxk, edgeCross_point, hq'', if_neg n₃.symm, if_pos rfl]; exact mul_pos h₁' (h.area_pos k)
  have hmem := h.mem_of_near
    (O := {y | (0 < edgeCross p tri i (l + 1) y ∧ 0 < edgeCross p tri i (l + 2) y) ∧
      0 < edgeCross p tri k (l' + 1) y ∧ 0 < edgeCross p tri k (l' + 2) y}) ?_ (S := {i, k})
    (fun y hy hg _ => ?_) (j := j) (q := q') ?_
  · rcases Finset.mem_insert.1 hmem with hji | hjk
    · exact same hji
    obtain rfl : j = k := Finset.mem_singleton.1 hjk
    rw [← eq_of_point_eq p tri (h.area_pos j).ne' (hxk.trans he)]
    funext v
    rw [weight, weight, three' l, three' l']
    simp only [hq'', n₁.symm, n₂.symm, n₃.symm, if_true, if_false, hk₁, hk₂, ← hl, ite_self,
      zero_add]
    ring
  · exact ((isOpen_lt continuous_const (continuous_edgeCross _ _ _ _)).inter
      (isOpen_lt continuous_const (continuous_edgeCross _ _ _ _))).inter
      ((isOpen_lt continuous_const (continuous_edgeCross _ _ _ _)).inter
      (isOpen_lt continuous_const (continuous_edgeCross _ _ _ _)))
  · have hopp : edgeCross p tri k l' y = -edgeCross p tri i l y := by
      rw [edgeCross, edgeCross, hk₁, hk₂, cross_swap]
    rcases lt_or_gt_of_ne (hg i l) with hlt | hgt
    · exact ⟨k, by simp, hall k l' y (by rw [hopp]; linarith) hy.2.1 hy.2.2⟩
    · exact ⟨i, by simp, hall i l y hgt hy.1.1 hy.1.2⟩
  · rw [← he]
    exact ⟨⟨hd₁, hd₂⟩, hk₁', hk₂'⟩

/-- **The triangles meet only in common faces**: a point has the same weights at the vertices in
every triangle through it. -/
theorem weight_eq {i j : Fin N} {q q' : stdSimplex ℝ (Fin 3)}
    (he : point p tri i q = point p tri j q') : weight tri i q = weight tri j q' := by
  classical
  have hone : ∀ q : stdSimplex ℝ (Fin 3), (∀ l : Fin 3, q (l + 1) = 0 ∨ q (l + 2) = 0) →
      ∃ m, q m = 1 ∧ ∀ m', m' ≠ m → q m' = 0 := fun q hq => by
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (q.2.2.trans_ne one_ne_zero)
    have hz : ∀ m', m' ≠ m → q m' = 0 := fun m' hm' => by
      have key : ∀ a b : Fin 3, a ≠ b →
          ∃ l : Fin 3, (l + 1 = a ∧ l + 2 = b) ∨ (l + 1 = b ∧ l + 2 = a) := by decide
      obtain ⟨l, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := key m' m hm' <;>
        · rcases hq l with e | e <;> simp only [ha, hb] at e <;> first | exact e | exact absurd e hm
    exact ⟨m, (Fintype.sum_eq_single m hz).symm.trans q.2.2, hz⟩
  by_cases hi : ∃ l : Fin 3, q (l + 1) ≠ 0 ∧ q (l + 2) ≠ 0
  · obtain ⟨l, h₁, h₂⟩ := hi
    exact h.weight_eq_of_two he h₁ h₂
  by_cases hj : ∃ l : Fin 3, q' (l + 1) ≠ 0 ∧ q' (l + 2) ≠ 0
  · obtain ⟨l, h₁, h₂⟩ := hj
    exact (h.weight_eq_of_two he.symm h₁ h₂).symm
  push Not at hi hj
  obtain ⟨m, hm, hz⟩ := hone q fun l => or_iff_not_imp_left.2 (hi l)
  obtain ⟨m', hm', hz'⟩ := hone q' fun l => or_iff_not_imp_left.2 (hj l)
  have hp : tri i m = tri j m' := h.injective <| by
    rwa [point, point, Fintype.sum_eq_single m fun a ha => by rw [hz a ha, zero_smul],
      Fintype.sum_eq_single m' fun a ha => by rw [hz' a ha, zero_smul], hm, hm', one_smul,
      one_smul] at he
  funext v
  rw [weight, weight, Fintype.sum_eq_single m fun a ha => by rw [hz a ha, ite_self],
    Fintype.sum_eq_single m' fun a ha => by rw [hz' a ha, ite_self], hm, hm', hp]

end IsPositive

end DefectTQFT.SurgeryHQFT.OpenBook.Model

end
