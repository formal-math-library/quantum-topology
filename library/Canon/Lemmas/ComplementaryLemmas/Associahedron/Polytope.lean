import Canon.Lemmas.ComplementaryLemmas.Associahedron.FacetCube
import Canon.Lemmas.ComplementaryLemmas.Associahedron.Slack
import Mathlib.Analysis.Convex.Combination

/-!
# The facets of Loday's associahedron

The associahedron is the set of the points of a hyperplane at which no `slack d` is negative, for
the diagonals `d` of the polygon, and the facet of `d` is the part where `slack d` is `0`.

* `ComplementaryLemmas.Triangulation.isFacetSystem`: the facets of two diagonals meet exactly if the
  diagonals do not cross.
* `ComplementaryLemmas.Triangulation.mem_polytope_iff`: the polytope is cut out by the inequalities.
* `ComplementaryLemmas.Triangulation.treeHomeomorph`: the homeomorphism of the space of trees with lengths
  on their edges with the polytope. It takes the trees with an edge of length `1` to the facet of
  this edge (`treeHomeomorph_mem_facet_iff`).
-/

open Associahedron

namespace ComplementaryLemmas.Triangulation

variable {n : ℕ}

/-- The hyperplane of the polytope. -/
def hyperplane (n : ℕ) : Set (Fin (n - 1) → ℝ) :=
  {x | between n 0 n x = pairs n}

/-- The function that is `0` on the facet of the diagonal `d` and positive at the other points. -/
noncomputable def slack (d : Diagonal n) (x : Fin (n - 1) → ℝ) : ℝ :=
  between n d.1.1 d.1.2 x - pairs ((d.1.2 : ℕ) - (d.1.1 : ℕ))

/-- Loday's point as a vector. -/
def vertex (F : Face n) (i : Fin (n - 1)) : ℝ :=
  lodayVertex F i

/-- The triangulations with the diagonals `S`. -/
def triangulations (S : Finset (Diagonal n)) : Finset (Face n) :=
  {F | IsMin F ∧ S ⊆ F.diagonals}

theorem mem_triangulations {S : Finset (Diagonal n)} {F : Face n} :
    F ∈ triangulations S ↔ IsMin F ∧ S ⊆ F.diagonals := by
  simp [triangulations]

/-- The mean value of the points of the triangulations with the diagonals `S`. -/
noncomputable def center (S : Finset (Diagonal n)) : Fin (n - 1) → ℝ :=
  (triangulations S).centerMass (fun _ => (1 : ℝ)) vertex

theorem side_diagonal (F : Face n) (d : Diagonal n) : Side F d.1.1 d.1.2 ↔ d ∈ F.diagonals := by
  refine ⟨?_, fun h => ⟨by have := d.2.1; omega, by omega, .inr (.inr ⟨d, h, rfl, rfl⟩)⟩⟩
  rintro ⟨-, -, h | h | ⟨e, he, h₁, h₂⟩⟩
  · have := d.2.1
    omega
  · exact absurd h d.2.2
  · rwa [← show e = d from Subtype.ext (Prod.ext (Fin.ext h₁) (Fin.ext h₂))]

theorem vertex_mem_hyperplane {F : Face n} (hF : IsMin F) : vertex F ∈ hyperplane n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hyperplane, between, pairs]
  · have h := (between_lodayVertex hF hn le_rfl).2.2 ⟨hn, le_rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
    rwa [Nat.cast_zero, sub_zero] at h

theorem slack_vertex {F : Face n} (hF : IsMin F) (d : Diagonal n) :
    0 ≤ slack d (vertex F) ∧ (slack d (vertex F) = 0 ↔ d ∈ F.diagonals) := by
  have h := between_lodayVertex hF (p := d.1.1) (q := d.1.2) (by have := d.2.1; omega) (by omega)
  rw [side_diagonal] at h
  exact ⟨sub_nonneg.2 h.1, sub_eq_zero.trans h.2⟩

/-- The inequalities for all pairs of vertices of the polygon. -/
theorem pairs_le_between {x : Fin (n - 1) → ℝ} (hx : x ∈ hyperplane n) (h : ∀ d, 0 ≤ slack d x)
    {p q : ℕ} (hpq : p < q) (hq : q ≤ n) : pairs ((q : ℝ) - p) ≤ between n p q x := by
  by_cases h₁ : q = p + 1
  · subst h₁
    simp [between, pairs]
  by_cases h₀ : p = 0 ∧ q = n
  · rw [h₀.1, h₀.2, Nat.cast_zero, sub_zero]
    exact hx.ge
  · exact sub_nonneg.1 (h ⟨(⟨p, by omega⟩, ⟨q, by omega⟩), by dsimp only; omega⟩)

/-- Crossing diagonals have disjoint facets. -/
theorem between_ne {x : Fin (n - 1) → ℝ} (hx : x ∈ hyperplane n) (h : ∀ d, 0 ≤ slack d x)
    {p q r s : ℕ} (h₁ : p < r) (h₂ : r < q) (h₃ : q < s) (hs : s ≤ n)
    (hpq : between n p q x = pairs ((q : ℝ) - p)) : between n r s x ≠ pairs ((s : ℝ) - r) := by
  intro hrs
  have k₁ := pairs_le_between hx h (h₁.trans (h₂.trans h₃)) hs
  have k₂ := pairs_le_between hx h h₂ (h₃.le.trans hs)
  have e : between n p s x + between n r q x = between n p q x + between n r s x := by
    simp only [between, LinearMap.sub_apply]
    ring
  have c₁ : (p : ℝ) < r := Nat.cast_lt.2 h₁
  have c₃ : (q : ℝ) < s := Nat.cast_lt.2 h₃
  simp only [pairs] at *
  nlinarith [mul_pos (sub_pos.2 c₁) (sub_pos.2 c₃)]

theorem slack_ne_zero {x : Fin (n - 1) → ℝ} (hx : x ∈ hyperplane n) (h : ∀ d, 0 ≤ slack d x)
    {d e : Diagonal n} (hde : d.Crosses e) (hd : slack d x = 0) : slack e x ≠ 0 := by
  intro he
  rcases hde with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact between_ne hx h h₁ h₂ h₃ (by omega) (sub_eq_zero.1 hd) (sub_eq_zero.1 he)
  · exact between_ne hx h h₁ h₂ h₃ (by omega) (sub_eq_zero.1 he) (sub_eq_zero.1 hd)

theorem sum_eq {x : Fin (n - 1) → ℝ} (hx : x ∈ hyperplane n) : ∑ i, x i = pairs n := by
  rw [← hx]
  simp [between, partialSum]

/-- The functions `slack d` separate the points of the hyperplane. -/
theorem eq_of_slack_le {x y : Fin (n - 1) → ℝ} (hx : x ∈ hyperplane n) (hy : y ∈ hyperplane n)
    (h : ∀ d, slack d y ≤ slack d x) : x = y := by
  have hs := (sum_eq hx).trans (sum_eq hy).symm
  have key (i : Fin (n - 1)) : y i ≤ x i := by
    by_cases hn : n = 2
    · subst hn
      have : Subsingleton (Fin (2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
      rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i] at hs
      exact hs.ge
    · have e (z : Fin (n - 1) → ℝ) : between n i (i + 2) z = z i := by
        simp [between, partialSum_succ i.2]
      have := h ⟨(⟨i, by omega⟩, ⟨i + 2, by omega⟩), by dsimp only; omega⟩
      simp only [slack, e] at this
      linarith
  exact (funext fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => key i).1 hs.symm i
    (Finset.mem_univ i)).symm

theorem combination_mem_hyperplane (s : ℝ) {x y : Fin (n - 1) → ℝ} (hx : x ∈ hyperplane n)
    (hy : y ∈ hyperplane n) : s • x + (1 - s) • y ∈ hyperplane n := by
  simp only [hyperplane, Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at *
  rw [hx, hy]
  ring

theorem slack_combination (d : Diagonal n) (s : ℝ) (x y : Fin (n - 1) → ℝ) :
    slack d (s • x + (1 - s) • y) = s * slack d x + (1 - s) * slack d y := by
  simp only [slack, map_add, map_smul, smul_eq_mul]
  ring

theorem triangulations_nonempty {S : Finset (Diagonal n)} (hS : ∀ d ∈ S, ∀ e ∈ S, ¬d.Crosses e) :
    (triangulations S).Nonempty := by
  obtain ⟨F, hF⟩ := exists_isMin S hS
  exact ⟨F, mem_triangulations.2 hF⟩

theorem center_mem {S : Finset (Diagonal n)} (hS : ∀ d ∈ S, ∀ e ∈ S, ¬d.Crosses e)
    {K : Set (Fin (n - 1) → ℝ)} (hK : Convex ℝ K)
    (h : ∀ F, IsMin F → S ⊆ F.diagonals → vertex F ∈ K) : center S ∈ K :=
  hK.centerMass_mem (fun _ _ => zero_le_one) (by simpa using triangulations_nonempty hS)
    fun F hF => h F (mem_triangulations.1 hF).1 (mem_triangulations.1 hF).2

theorem slack_center {S : Finset (Diagonal n)} (hS : ∀ d ∈ S, ∀ e ∈ S, ¬d.Crosses e)
    (d : Diagonal n) : slack d (center S) =
      ((triangulations S).card : ℝ)⁻¹ * ∑ F ∈ triangulations S, slack d (vertex F) := by
  have h : ((triangulations S).card : ℝ) ≠ 0 := by
    simpa using (triangulations_nonempty hS).ne_empty
  simp only [slack, center, Finset.centerMass, one_smul, map_smul, map_sum, Finset.sum_const,
    Finset.sum_sub_distrib, smul_eq_mul, mul_sub, nsmul_eq_mul, mul_one, inv_mul_cancel_left₀ h]

/-- The facets of diagonals have a common point exactly if no two of them cross. -/
theorem isFacetSystem (n : ℕ) :
    IsFacetSystem (hyperplane n) Diagonal.Crosses slack center where
  combination_mem s _ _ := combination_mem_hyperplane s
  map_combination := slack_combination
  mem hS := center_mem hS (fun x hx y hy a b _ _ hab => by
    obtain rfl : b = 1 - a := by linarith
    exact combination_mem_hyperplane a hx hy) fun F hF _ => vertex_mem_hyperplane hF
  nonneg hS d := by
    rw [slack_center hS]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun F hF =>
      (slack_vertex (mem_triangulations.1 hF).1 d).1)
  eq_zero_iff {S} hS d := by
    have h : ((triangulations S).card : ℝ) ≠ 0 := by
      simpa using (triangulations_nonempty hS).ne_empty
    rw [slack_center hS, mul_eq_zero_iff_left (inv_ne_zero h), Finset.sum_eq_zero_iff_of_nonneg
      fun F hF => (slack_vertex (mem_triangulations.1 hF).1 d).1]
    refine ⟨fun h => ?_, fun h F hF => ?_⟩
    · by_contra hd
      obtain ⟨F, hF, hSF, hdF⟩ := exists_isMin_notMem hS hd
      exact hdF ((slack_vertex hF d).2.1 (h F (mem_triangulations.2 ⟨hF, hSF⟩)))
    · obtain ⟨hF, hSF⟩ := mem_triangulations.1 hF
      exact (slack_vertex hF d).2.2 (hSF h)
  ne_zero hx h _ _ := slack_ne_zero hx h
  eq_of_le := eq_of_slack_le

/-- The associahedron is cut out by the inequalities of the diagonals. -/
theorem mem_polytope_iff {x : Fin (n - 1) → ℝ} :
    x ∈ polytope n ↔ x ∈ hyperplane n ∧ ∀ d, 0 ≤ slack d x := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · refine convexHull_min (t := {x | x ∈ hyperplane n ∧ ∀ d, 0 ≤ slack d x}) ?_ ?_ hx
    · rintro _ ⟨F, hF, rfl⟩
      exact ⟨vertex_mem_hyperplane hF, fun d => (slack_vertex hF d).1⟩
    · intro x hx y hy a b ha hb hab
      obtain rfl : b = 1 - a := by linarith
      refine ⟨combination_mem_hyperplane a hx.1 hy.1, fun d => ?_⟩
      rw [slack_combination]
      exact add_nonneg (mul_nonneg ha (hx.2 d)) (mul_nonneg hb (hy.2 d))
  · obtain ⟨ℓ, hℓ, rfl⟩ := (isFacetSystem n).exists_point_eq hx.1 hx.2
    exact IsFacetSystem.point_mem (R := Diagonal.Crosses) (convex_convexHull ℝ _)
      (fun S hS => center_mem hS (convex_convexHull ℝ _) fun F hF _ =>
        subset_convexHull ℝ _ (show ∃ F' : Face n, _ from ⟨F, hF, rfl⟩)) ℓ hℓ

/-- The points of the triangulations with the diagonal `d` span the facet where `slack d` is `0`. -/
theorem mem_facet_iff {x : Fin (n - 1) → ℝ} (d : Diagonal n) :
    x ∈ convexHull ℝ {x | ∃ F : Face n, IsMin F ∧ d ∈ F.diagonals ∧
      x = fun i => (lodayVertex F i : ℝ)} ↔ x ∈ polytope n ∧ slack d x = 0 := by
  obtain ⟨V, hV⟩ : ∃ V : Set (Fin (n - 1) → ℝ), V = {x | ∃ F : Face n, IsMin F ∧
    d ∈ F.diagonals ∧ x = fun i => (lodayVertex F i : ℝ)} := ⟨_, rfl⟩
  rw [← hV]
  have h₀ : ∀ x ∈ convexHull ℝ V, slack d x = 0 := by
    refine convexHull_min (t := {x | slack d x = 0}) ?_ ?_
    · rw [hV]
      rintro _ ⟨F, hF, hd, rfl⟩
      exact (slack_vertex hF d).2.2 hd
    · intro x hx y hy a b _ _ hab
      obtain rfl : b = 1 - a := by linarith
      rw [Set.mem_ofPred_eq] at *
      rw [slack_combination, hx, hy, mul_zero, mul_zero, add_zero]
  refine ⟨fun hx => ⟨convexHull_mono (fun y hy => ?_) hx, h₀ x hx⟩, fun hx => ?_⟩
  · rw [hV] at hy
    obtain ⟨F, hF, -, h⟩ := hy
    exact ⟨F, hF, h⟩
  -- the points of the polytope outside the facet form a convex set with the facet
  have hT : ∀ x ∈ {x | 0 < slack d x} ∪ convexHull ℝ V, 0 ≤ slack d x := by
    rintro x (hx | hx)
    · exact hx.le
    · exact (h₀ x hx).ge
  refine (convexHull_min (t := {x | 0 < slack d x} ∪ convexHull ℝ V) ?_ ?_ hx.1).resolve_left
    hx.2.not_gt
  · rintro _ ⟨F, hF, rfl⟩
    by_cases hd : d ∈ F.diagonals
    · exact .inr (subset_convexHull ℝ _ (hV ▸ ⟨F, hF, hd, rfl⟩))
    · exact .inl (lt_of_le_of_ne (slack_vertex hF d).1 fun h => hd ((slack_vertex hF d).2.1 h.symm))
  · rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    by_cases h : x ∈ convexHull ℝ V ∧ y ∈ convexHull ℝ V
    · exact .inr (convex_convexHull ℝ V h.1 h.2 ha.le hb.le hab)
    · refine .inl ?_
      rw [Set.mem_ofPred_eq, slack_combination]
      have hx' := hT x hx
      have hy' := hT y hy
      rcases not_and_or.1 h with h | h
      · have := mul_pos ha (hx.resolve_right h)
        positivity
      · have := mul_pos hb (hy.resolve_right h)
        positivity

/-- The planar trees with lengths between `0` and `1` on their inner edges form a space homeomorphic
to the associahedron. The edges are the diagonals with a length other than `0`, so no two of these
cross. -/
noncomputable def treeHomeomorph (n : ℕ) :
    {ℓ : Diagonal n → unitInterval // ∀ d e, d.Crosses e → ℓ d = 0 ∨ ℓ e = 0} ≃ₜ polytope n :=
  (isFacetSystem n).homeomorph.trans
    ((Homeomorph.refl _).subtype fun _ => mem_polytope_iff.symm)

/-- The trees with an edge of length `1` form the facet of its diagonal. -/
theorem treeHomeomorph_mem_facet_iff
    (ℓ : {ℓ : Diagonal n → unitInterval // ∀ d e, d.Crosses e → ℓ d = 0 ∨ ℓ e = 0})
    (d : Diagonal n) : (treeHomeomorph n ℓ : Fin (n - 1) → ℝ) ∈ convexHull ℝ {x | ∃ F : Face n,
      IsMin F ∧ d ∈ F.diagonals ∧ x = fun i => (lodayVertex F i : ℝ)} ↔ ℓ.1 d = 1 :=
  (mem_facet_iff d).trans ((and_iff_right (treeHomeomorph n ℓ).2).trans
    (((isFacetSystem n).point_mem_and ℓ.1 ℓ.2).2.2 d))

end ComplementaryLemmas.Triangulation
