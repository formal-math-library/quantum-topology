/-
Noncrossing partitions and the convex hulls of the blocks in a regular polygon.
-/
import Canon.Combinatorics.NoncrossingPartition
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Setoid.Partition

/-!
# Noncrossing partitions of the vertices of a regular polygon

Brady and McCammond (p. 26) draw a partition of `{1, …, n}` in a regular `n`-gon: each block becomes
the polygon spanned by its vertices, and the partition is noncrossing if no two of these polygons
meet.  The library asks that two elements of one block never separate two elements of another one.
The two agree.

## Main statements

* `Checks.NoncrossingHulls.isNoncrossing_iff`
-/

open Set
open scoped Real

noncomputable section

namespace Checks.NoncrossingHulls

variable {n : ℕ}

/-- The angle of the vertex with number `k` of the regular `n`-gon. -/
def angle (k : Fin n) : ℝ :=
  2 * π * k / n

/-- The vertices of the regular `n`-gon, numbered counterclockwise. -/
def vertex (k : Fin n) : ℂ :=
  ⟨Real.cos (angle k), Real.sin (angle k)⟩

/-- The angles of the vertices increase. -/
theorem angle_lt {j k : Fin n} (h : j < k) : angle j < angle k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have h' : (j : ℝ) < k := by exact_mod_cast h
  unfold angle
  gcongr

/-- The angles of the vertices lie within one turn. -/
theorem angle_sub_lt (j k : Fin n) : angle k - angle j < 2 * π := by
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hk : (k : ℝ) < n := by exact_mod_cast k.2
  have hj : (0 : ℝ) ≤ j := by positivity
  unfold angle
  rw [← sub_div, div_lt_iff₀ hn]
  nlinarith [Real.pi_pos]

/-- Twice the area of the triangle of three points of the plane, with its sign. -/
def area (p q r : ℂ) : ℝ :=
  (q.re - p.re) * (r.im - p.im) - (r.re - p.re) * (q.im - p.im)

/-- Three vertices in their order form a positive triangle. -/
theorem area_pos {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    0 < area (vertex i) (vertex j) (vertex k) := by
  have h1 := angle_lt hij
  have h2 := angle_lt hjk
  have h3 := angle_sub_lt i k
  have e : area (vertex i) (vertex j) (vertex k) = 4 * Real.sin ((angle j - angle i) / 2) *
      Real.sin ((angle k - angle j) / 2) * Real.sin ((angle k - angle i) / 2) := by
    have h : (angle k - angle j) / 2 = (angle k + angle i) / 2 - (angle j + angle i) / 2 := by ring
    simp only [area, vertex]
    rw [Real.cos_sub_cos, Real.cos_sub_cos, Real.sin_sub_sin, Real.sin_sub_sin, h, Real.sin_sub]
    ring
  rw [e]
  have s1 := Real.sin_pos_of_pos_of_lt_pi (x := (angle j - angle i) / 2) (by linarith) (by linarith)
  have s2 := Real.sin_pos_of_pos_of_lt_pi (x := (angle k - angle j) / 2) (by linarith) (by linarith)
  have s3 := Real.sin_pos_of_pos_of_lt_pi (x := (angle k - angle i) / 2) (by linarith) (by linarith)
  positivity

/-- Two chords with alternating ends meet. -/
theorem exists_mem_segment {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ p, p ∈ segment ℝ (vertex a) (vertex c) ∧ p ∈ segment ℝ (vertex b) (vertex d) := by
  have h1 := area_pos hbc hcd
  have h2 := area_pos hab (hbc.trans hcd)
  have h3 := area_pos (hab.trans hbc) hcd
  have h4 := area_pos hab hbc
  have e : area (vertex b) (vertex c) (vertex d) + area (vertex a) (vertex b) (vertex d) =
      area (vertex a) (vertex c) (vertex d) + area (vertex a) (vertex b) (vertex c) := by
    simp only [area]
    ring
  set s := area (vertex b) (vertex c) (vertex d) + area (vertex a) (vertex b) (vertex d) with hs
  have hs0 : 0 < s := by positivity
  refine ⟨s⁻¹ • (area (vertex b) (vertex c) (vertex d) • vertex a +
      area (vertex a) (vertex b) (vertex d) • vertex c),
    ⟨s⁻¹ * area (vertex b) (vertex c) (vertex d), s⁻¹ * area (vertex a) (vertex b) (vertex d),
      by positivity, by positivity, ?_, ?_⟩,
    ⟨s⁻¹ * area (vertex a) (vertex c) (vertex d), s⁻¹ * area (vertex a) (vertex b) (vertex c),
      by positivity, by positivity, ?_, ?_⟩⟩
  · rw [← mul_add, ← hs, inv_mul_cancel₀ hs0.ne']
  · rw [smul_add, mul_smul, mul_smul]
  · rw [← mul_add, ← e, inv_mul_cancel₀ hs0.ne']
  · rw [mul_smul, mul_smul, ← smul_add]
    congr 1
    refine Complex.ext ?_ ?_
    · simp only [area, Complex.add_re, Complex.smul_re, smul_eq_mul]
      ring
    · simp only [area, Complex.add_im, Complex.smul_im, smul_eq_mul]
      ring

/-- Two sets of vertices that a chord separates have disjoint convex hulls. -/
theorem disjoint_convexHull {A B : Set (Fin n)} {b₀ b₁ : Fin n} (h : b₀ ≤ b₁)
    (hB : ∀ x ∈ B, b₀ ≤ x ∧ x ≤ b₁) (hA : ∀ x ∈ A, x < b₀ ∨ b₁ < x) :
    Disjoint (convexHull ℝ (vertex '' A)) (convexHull ℝ (vertex '' B)) := by
  have hle {j k : Fin n} (h : j ≤ k) : angle j ≤ angle k := by
    rcases h.eq_or_lt with rfl | h
    exacts [le_rfl, (angle_lt h).le]
  set φ := (angle b₀ + angle b₁) / 2 with hφ
  set α := (angle b₁ - angle b₀) / 2 with hα
  have hα0 : 0 ≤ α := by linarith [hle h]
  have hα1 : α < π := by linarith [angle_sub_lt b₀ b₁]
  let l (z : ℂ) : ℝ := z.re * Real.cos φ + z.im * Real.sin φ
  have hl : IsLinearMap ℝ l :=
    ⟨fun x y => by simp only [l, Complex.add_re, Complex.add_im]; ring,
      fun c x => by simp only [l, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring⟩
  have hv (k : Fin n) : l (vertex k) = Real.cos |angle k - φ| := by
    rw [Real.cos_abs, Real.cos_sub]
    rfl
  have h1 : convexHull ℝ (vertex '' B) ⊆ {z | Real.cos α ≤ l z} := by
    refine convexHull_min ?_ (convex_halfSpace_ge hl _)
    rintro _ ⟨x, hx, rfl⟩
    change _ ≤ l (vertex x)
    rw [hv]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hα1.le (abs_le.2 ⟨?_, ?_⟩)
    · linarith [hle (hB x hx).1]
    · linarith [hle (hB x hx).2]
  have h2 : convexHull ℝ (vertex '' A) ⊆ {z | l z < Real.cos α} := by
    refine convexHull_min ?_ (convex_halfSpace_lt hl _)
    rintro _ ⟨x, hx, rfl⟩
    change l (vertex x) < _
    have hx' : α < |angle x - φ| ∧ |angle x - φ| < 2 * π - α := by
      rcases hA x hx with hx | hx
      · have h3 := angle_lt hx
        rw [abs_of_neg (by linarith [hle h])]
        exact ⟨by linarith, by linarith [angle_sub_lt x b₁]⟩
      · have h3 := angle_lt hx
        rw [abs_of_pos (by linarith [hle h])]
        exact ⟨by linarith, by linarith [angle_sub_lt b₀ x]⟩
    rw [hv]
    rcases le_or_gt |angle x - φ| π with h3 | h3
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi hα0 h3 hx'.1
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hα0 (by linarith) (by linarith)
  exact Set.disjoint_left.2 fun z hz hz' => not_le.2 (mem_ofPred.1 (h2 hz)) (mem_ofPred.1 (h1 hz'))

/-- **Noncrossing partitions** are those for which the polygons spanned by the blocks, drawn in the
regular `n`-gon, do not meet. -/
theorem isNoncrossing_iff (r : Setoid (Fin n)) :
    r.IsNoncrossing ↔ r.classes.PairwiseDisjoint fun A => convexHull ℝ (vertex '' A) := by
  constructor
  · rintro h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    have hab : ¬ r a b := fun hab => hne (Set.ext fun x =>
      ⟨fun hx => r.trans hx hab, fun hx => r.trans hx (r.symm hab)⟩)
    have key (a b : Fin n) (hab : ¬ r a b) (a₀ : Fin n) (ha₀ : r a₀ a) (b₀ : Fin n) (hb₀ : r b₀ b)
        (hmin : ∀ x, r x b → b₀ ≤ x) (hlt : a₀ < b₀) :
        Disjoint (convexHull ℝ (vertex '' {x | r x a})) (convexHull ℝ (vertex '' {x | r x b})) := by
      obtain ⟨b₁, hb₁, hmax⟩ := Set.exists_max_image {x | r x b} id (Set.toFinite _) ⟨b, r.refl b⟩
      refine disjoint_convexHull (hmin b₁ hb₁) (fun x hx => ⟨hmin x hx, hmax x hx⟩) fun x hx => ?_
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      have hxb (y : Fin n) (hy : r y b) : x ≠ y := by
        rintro rfl
        exact hab (r.trans (r.symm hx) hy)
      exact hab (r.trans (r.symm ha₀) (r.trans (h a₀ b₀ x b₁ hlt (hc.1.lt_of_ne (hxb b₀ hb₀).symm)
        (hc.2.lt_of_ne (hxb b₁ hb₁)) (r.trans ha₀ (r.symm hx)) (r.trans hb₀ (r.symm hb₁))) hb₀))
    obtain ⟨a₀, ha₀, hmina⟩ := Set.exists_min_image {x | r x a} id (Set.toFinite _) ⟨a, r.refl a⟩
    obtain ⟨b₀, hb₀, hminb⟩ := Set.exists_min_image {x | r x b} id (Set.toFinite _) ⟨b, r.refl b⟩
    rcases lt_trichotomy a₀ b₀ with hlt | rfl | hlt
    · exact key a b hab a₀ ha₀ b₀ hb₀ hminb hlt
    · exact (hab (r.trans (r.symm ha₀) hb₀)).elim
    · exact (key b a (fun h => hab (r.symm h)) b₀ hb₀ a₀ ha₀ hmina hlt).symm
  · intro h a b c d hab hbc hcd hac hbd
    by_contra hne
    obtain ⟨p, hp, hp'⟩ := exists_mem_segment hab hbc hcd
    have hmem {x y : Fin n} (hxy : r x y) :
        segment ℝ (vertex x) (vertex y) ⊆ convexHull ℝ (vertex '' {z | r z x}) :=
      segment_subset_convexHull (mem_image_of_mem _ (r.refl x)) (mem_image_of_mem _ (r.symm hxy))
    exact Set.disjoint_left.1 (h ⟨a, rfl⟩ ⟨b, rfl⟩ fun e => hne ((Set.ext_iff.1 e a).1 (r.refl a)))
      (hmem hac hp) (hmem hbd hp')

end Checks.NoncrossingHulls
