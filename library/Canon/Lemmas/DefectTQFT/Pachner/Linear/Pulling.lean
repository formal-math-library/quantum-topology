/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Pieces
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Triangulate
import Mathlib.Data.Set.Countable

/-!
# Polyhedral complexes are divided into simplices without new vertices

A polyhedral complex in the positive orthant is given by linear equations and by the sets of
coordinates that may be positive together.  It is divided into simplices by pulling its vertices:
they have an order, and a simplex contains the first vertex of the cell that it spans, as each of
its faces does.

* `DefectTQFT.Linear.IsPolyhedral`: polyhedral complexes in the positive orthant.
* `DefectTQFT.Linear.IsPolyhedral.exists_dividesCells`: the simplices.
-/

open Finset Function

namespace DefectTQFT.Linear

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]

/-- The points of `P` have nonnegative coordinates and solve an equation `f x = b`, and every
solution whose positive coordinates are such of a point of `P` belongs to `P`. -/
structure IsPolyhedral (f : (ι → ℝ) →ₗ[ℝ] M) (P : Set (ι → ℝ)) : Prop where
  nonneg : ∀ x ∈ P, 0 ≤ x
  map_eq : ∀ x ∈ P, ∀ y ∈ P, f x = f y
  mem : ∀ x ∈ P, ∀ y, 0 ≤ y → f y = f x → support y ⊆ support x → y ∈ P
  eq_zero : ∀ d, f d = 0 → 0 ≤ d → d = 0
  zero_notMem : 0 ∉ P

variable {f : (ι → ℝ) →ₗ[ℝ] M} {P : Set (ι → ℝ)} {x y : ι → ℝ}

namespace IsPolyhedral

/-- A segment to another point of the cell of `x` is prolonged until a coordinate vanishes. -/
theorem exists_mem_openSegment (h : IsPolyhedral f P) (hx : x ∈ P) (hy : y ∈ P)
    (hyx : support y ⊆ support x) (hne : y ≠ x) :
    ∃ z ∈ P, support z ⊂ support x ∧ x ∈ openSegment ℝ y z := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, d = x - y := ⟨_, rfl⟩
  have hfd : f d = 0 := by rw [hd, map_sub, h.map_eq x hx y hy, sub_self]
  have hneg : (univ.filter fun i => d i < 0).Nonempty := by
    by_contra h'
    refine hne (sub_eq_zero.1 (hd ▸ h.eq_zero d hfd fun i => ?_)).symm
    by_contra h''
    exact h' ⟨i, mem_filter.2 ⟨mem_univ i, not_le.1 h''⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ (fun i => x i / -d i) hneg
  have hdi := (mem_filter.1 hi).2
  have hpos : ∀ j, d j < 0 → 0 < x j := fun j hj => by
    refine (h.nonneg x hx j).lt_of_ne' (hyx (?_ : y j ≠ 0))
    have : d j = x j - y j := congrFun hd j
    have := h.nonneg x hx j
    simp only [Pi.zero_apply] at this
    linarith
  set t := x i / -d i with ht
  have ht₀ : 0 < t := div_pos (hpos i hdi) (neg_pos.2 hdi)
  have hz : ∀ j, 0 ≤ x j + t * d j := fun j => by
    rcases lt_or_ge (d j) 0 with hj | hj
    · have := hmin j (mem_filter.2 ⟨mem_univ j, hj⟩)
      rw [le_div_iff₀ (neg_pos.2 hj)] at this
      linarith
    · exact add_nonneg (h.nonneg x hx j) (mul_nonneg ht₀.le hj)
  have hzi : x i + t * d i = 0 := by
    rw [ht, div_neg, neg_mul, div_mul_cancel₀ _ hdi.ne, add_neg_cancel]
  have hsub : support (x + t • d) ⊆ support x := fun j hj hxj => hj <| by
    have hyj : y j = 0 := not_not.1 fun h' => hyx h' hxj
    have : d j = x j - y j := congrFun hd j
    simp [this, hxj, hyj]
  refine ⟨x + t • d, h.mem x hx _ hz (by rw [map_add, map_smul, hfd, smul_zero, add_zero]) hsub,
    ⟨hsub, fun h' => h' (hpos i hdi).ne' hzi⟩, t / (1 + t), 1 / (1 + t), by positivity,
    by positivity, by field_simp; ring, ?_⟩
  rw [hd]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- The vertices of a polyhedral complex. -/
def vertices (P : Set (ι → ℝ)) : Set (ι → ℝ) := {x ∈ P | ∀ y ∈ P, support y ⊆ support x → y = x}

omit [Fintype ι] in
theorem finite_vertices [Finite ι] (P : Set (ι → ℝ)) : (vertices P).Finite :=
  Set.Finite.of_injOn (f := support) (t := Set.univ) (fun _ _ => trivial)
    (fun x hx _ hy h => hy.2 x hx.1 h.le) Set.finite_univ

/-- Every cell has a vertex. -/
theorem exists_mem_vertices (h : IsPolyhedral f P) (hx : x ∈ P) :
    ∃ v ∈ vertices P, support v ⊆ support x := by
  induction hs : support x using WellFoundedLT.induction generalizing x with
  | ind s ih =>
    subst hs
    by_cases hx' : ∀ y ∈ P, support y ⊆ support x → y = x
    · exact ⟨x, ⟨hx, hx'⟩, subset_rfl⟩
    · push Not at hx'
      obtain ⟨y, hy, hyx, hne⟩ := hx'
      obtain ⟨z, hz, hzx, -⟩ := h.exists_mem_openSegment hx hy hyx hne
      obtain ⟨v, hv, hvz⟩ := ih _ hzx hz rfl
      exact ⟨v, hv, hvz.trans hzx.subset⟩

omit [Fintype ι] in
/-- The positive coordinates of a combination are those of its points. -/
theorem support_point {x : (ι → ℝ) →₀ ℝ} (hx : ∀ v, 0 ≤ x v) (h : ∀ g ∈ x.support, 0 ≤ g) :
    support (point x) = ⋃ g ∈ x.support, support g := by
  ext i
  rw [mem_support, point_eq_sum Subset.rfl, Finset.sum_apply, Set.mem_iUnion₂, ne_eq]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_zero_iff_of_nonneg fun g hg => mul_nonneg (hx g) (h g hg i)]
  push Not
  refine exists_congr fun g => ⟨fun ⟨hg, h⟩ => ⟨hg, right_ne_zero_of_mul h⟩, fun ⟨hg, h⟩ =>
    ⟨hg, mul_ne_zero (Finsupp.mem_support_iff.1 hg) h⟩⟩

end IsPolyhedral

/-- The simplices of `X` in a cell of the polyhedral complex `P` divide it. -/
structure DividesCells (P : Set (ι → ℝ)) (X : Finset (Finset (ι → ℝ))) : Prop where
  isLowerSet : IsLowerSet (X : Set (Finset (ι → ℝ)))
  mem : ∀ G ∈ X, ∀ g ∈ G, g ∈ P
  exists_cell : ∀ G ∈ X, ∃ x ∈ P, ∀ g ∈ G, support g ⊆ support x
  injOn : Set.InjOn point (weights (∑ F ∈ X, simplex F))
  exists_mem : ∀ x ∈ P, ∃ G ∈ X, (∀ g ∈ G, support g ⊆ support x) ∧
    x ∈ convexHull ℝ (G : Set (ι → ℝ))

namespace IsPolyhedral

open Classical in
/-- **Polyhedral complexes are divided into simplices.**  Cells that are simplices are not
divided. -/
theorem exists_dividesCells (h : IsPolyhedral f P) : ∃ X, DividesCells P X ∧
    ∀ G : Finset (ι → ℝ), (∀ g ∈ G, g ∈ P) → (∃ x ∈ P, ∀ g ∈ G, support g ⊆ support x) →
      (∀ g ∈ G, ∀ u ∈ P, support u ⊆ ⋃ g ∈ G, support g → (support g ∩ support u).Nonempty →
        support g ⊆ support u) → G ∈ X := by
  obtain ⟨r, hr⟩ := Set.countable_iff_exists_injOn.1 (finite_vertices P).countable
  have hne {x} (hx : x ∈ P) : (support x).Nonempty :=
    support_nonempty_iff.2 fun h' => h.zero_notMem (h' ▸ hx)
  -- the simplices whose faces contain the first vertices of their cells
  let X := (finite_vertices P).toFinset.powerset.filter fun G : Finset (ι → ℝ) =>
    (∃ x ∈ P, ∀ g ∈ G, support g ⊆ support x) ∧ ∀ G' ⊆ G, G'.Nonempty → ∃ v ∈ G',
      ∀ u ∈ vertices P, support u ⊆ ⋃ g ∈ G', support g → r v ≤ r u
  have hX {G : Finset (ι → ℝ)} : G ∈ X ↔ (∀ g ∈ G, g ∈ vertices P) ∧
      (∃ x ∈ P, ∀ g ∈ G, support g ⊆ support x) ∧ ∀ G' ⊆ G, G'.Nonempty → ∃ v ∈ G',
        ∀ u ∈ vertices P, support u ⊆ ⋃ g ∈ G', support g → r v ≤ r u := by
    simp only [X, mem_filter, mem_powerset, subset_iff, Set.Finite.mem_toFinset]
  have hlow : IsLowerSet (X : Set (Finset (ι → ℝ))) := fun G H hHG hG => by
    obtain ⟨h₁, ⟨x, hx, h₂⟩, h₃⟩ := hX.1 hG
    exact hX.2 ⟨fun g hg => h₁ g (hHG hg), ⟨x, hx, fun g hg => h₂ g (hHG hg)⟩,
      fun G' hG' => h₃ G' (hG'.trans hHG)⟩
  refine ⟨X, ⟨hlow, fun G hG g hg => ((hX.1 hG).1 g hg).1, fun G hG => (hX.1 hG).2.1, ?_, ?_⟩, ?_⟩
  · -- subtract the first vertex of a cell
    have key : ∀ (n : ℕ) (x y : (ι → ℝ) →₀ ℝ), x.support.card + y.support.card = n →
        (∀ v, 0 ≤ x v) → (∀ v, 0 ≤ y v) → x.support ∈ X → y.support ∈ X → point x = point y →
          x = y := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
      intro x y hn hx hy hxX hyX hxy
      have hx' : ∀ g ∈ x.support, g ∈ vertices P := (hX.1 hxX).1
      have hy' : ∀ g ∈ y.support, g ∈ vertices P := (hX.1 hyX).1
      have hc : ⋃ g ∈ x.support, support g = ⋃ g ∈ y.support, support g := by
        rw [← support_point hx fun g hg => h.nonneg g (hx' g hg).1, hxy,
          support_point hy fun g hg => h.nonneg g (hy' g hg).1]
      have hmem {x : (ι → ℝ) →₀ ℝ} {g : ι → ℝ} (hg : g ∈ x.support) :
          support g ⊆ ⋃ g ∈ x.support, support g := Set.subset_biUnion_of_mem (u := support) hg
      have hem {x y : (ι → ℝ) →₀ ℝ} (hx : x.support = ∅) (hy : ∀ g ∈ y.support, g ∈ vertices P)
          (hc : ⋃ g ∈ x.support, support g = ⋃ g ∈ y.support, support g) : y.support = ∅ := by
        by_contra hne'
        obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.2 hne'
        obtain ⟨i, hi⟩ := hne (hy g hg).1
        have := hc.symm ▸ hmem hg hi
        simp [hx] at this
      obtain hx₀ | hx₀ := x.support.eq_empty_or_nonempty
      · rw [Finsupp.support_eq_empty.1 hx₀, Finsupp.support_eq_empty.1 (hem hx₀ hy' hc)]
      have hy₀ : y.support.Nonempty := by
        by_contra hy₀
        exact hx₀.ne_empty (hem (not_nonempty_iff_eq_empty.1 hy₀) hx' hc.symm)
      obtain ⟨v, hv, hvx⟩ := (hX.1 hxX).2.2 _ Subset.rfl hx₀
      obtain ⟨v', hv', hvy⟩ := (hX.1 hyX).2.2 _ Subset.rfl hy₀
      obtain rfl : v = v' := hr (hx' v hv) (hy' v' hv')
        ((hvx v' (hy' v' hv') (hc ▸ hmem hv')).antisymm (hvy v (hx' v hv) (hc ▸ hmem hv)))
      set t := min (x v) (y v) with ht
      have hsub {x : (ι → ℝ) →₀ ℝ} (hv : v ∈ x.support) :
          (x - Finsupp.single v t).support ⊆ x.support :=
        Finsupp.support_sub.trans (union_subset Subset.rfl
          (Finsupp.support_single_subset.trans (singleton_subset_iff.2 hv)))
      have hnn {x : (ι → ℝ) →₀ ℝ} (hx : ∀ v, 0 ≤ x v) (htx : t ≤ x v) (u : ι → ℝ) :
          0 ≤ (x - Finsupp.single v t) u := by
        rw [Finsupp.sub_apply, Finsupp.single_apply]
        split_ifs with hvu
        · exact sub_nonneg.2 (hvu ▸ htx)
        · rw [sub_zero]
          exact hx u
      have hlt : (x - Finsupp.single v t).support.card + (y - Finsupp.single v t).support.card <
          n := by
        rw [← hn]
        rcases le_total (x v) (y v) with hle | hle
        · refine add_lt_add_of_lt_of_le (card_lt_card ⟨hsub hv, fun h' => ?_⟩)
            (card_le_card (hsub hv'))
          have := Finsupp.mem_support_iff.1 (h' hv)
          simp [ht, hle] at this
        · refine add_lt_add_of_le_of_lt (card_le_card (hsub hv))
            (card_lt_card ⟨hsub hv', fun h' => ?_⟩)
          have := Finsupp.mem_support_iff.1 (h' hv')
          simp [ht, hle] at this
      exact sub_left_inj.1 (ih _ hlt _ _ rfl (hnn hx (min_le_left _ _)) (hnn hy (min_le_right _ _))
        (hlow (hsub hv) hxX) (hlow (hsub hv') hyX) (by rw [map_sub, map_sub, hxy]))
    rintro x ⟨hx, -, F, hF, hxF⟩ y ⟨hy, -, G, hG, hyG⟩ hxy
    exact key _ x y rfl hx hy (hlow hxF (mem_support_sum_simplex.1 hF))
      (hlow hyG (mem_support_sum_simplex.1 hG)) hxy
  · intro x hx
    induction hs : support x using WellFoundedLT.induction generalizing x with
    | ind s ih =>
      subst hs
      obtain ⟨v, hv, hmin⟩ := exists_min_image
        ((finite_vertices P).toFinset.filter fun v => support v ⊆ support x) r (by
          obtain ⟨v, hv, hvx⟩ := h.exists_mem_vertices hx
          exact ⟨v, mem_filter.2 ⟨(finite_vertices P).mem_toFinset.2 hv, hvx⟩⟩)
      rw [mem_filter, Set.Finite.mem_toFinset] at hv
      replace hmin : ∀ u ∈ vertices P, support u ⊆ support x → r v ≤ r u := fun u hu hux =>
        hmin u (mem_filter.2 ⟨(finite_vertices P).mem_toFinset.2 hu, hux⟩)
      -- a simplex in a face together with the first vertex
      have key : ∀ G ∈ X, (∀ g ∈ G, support g ⊆ support x) → insert v G ∈ X := fun G hG hGx => by
        have hx' : ∀ g ∈ insert v G, support g ⊆ support x := fun g hg =>
          (mem_insert.1 hg).elim (fun h' => h' ▸ hv.2) (hGx g)
        refine hX.2 ⟨fun g hg => (mem_insert.1 hg).elim (fun h' => h' ▸ hv.1) ((hX.1 hG).1 g),
          ⟨x, hx, hx'⟩, fun G' hG' hne' => ?_⟩
        by_cases hvG' : v ∈ G'
        · exact ⟨v, hvG', fun u hu huG => hmin u hu (huG.trans
            (Set.iUnion₂_subset fun g hg => hx' g (hG' hg)))⟩
        · exact (hX.1 hG).2.2 G' (fun g hg => (mem_insert.1 (hG' hg)).resolve_left fun h' =>
            hvG' (h' ▸ hg)) hne'
      by_cases hvx : v = x
      · refine ⟨{v}, ?_, fun g hg => mem_singleton.1 hg ▸ hv.2, by simp [hvx]⟩
        have h₀ : ∅ ∈ X := hX.2 ⟨by simp, ⟨x, hx, by simp⟩, fun G' hG' hne' =>
          (hne'.ne_empty (subset_empty.1 hG')).elim⟩
        simpa using key ∅ h₀ (by simp)
      · obtain ⟨z, hz, hzx, hxz⟩ := h.exists_mem_openSegment hx hv.1.1 hv.2 hvx
        obtain ⟨G, hG, hGz, hzG⟩ := ih _ hzx z hz rfl
        have hGx : ∀ g ∈ G, support g ⊆ support x := fun g hg => (hGz g hg).trans hzx.subset
        refine ⟨insert v G, key G hG hGx, fun g hg =>
          (mem_insert.1 hg).elim (fun h' => h' ▸ hv.2) (hGx g), ?_⟩
        exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
          (convexHull_mono (by simp) hzG) (openSegment_subset_segment ℝ v z hxz)
  · intro G hGP hG hsupp
    have hv : ∀ g ∈ G, g ∈ vertices P := fun g hg => ⟨hGP g hg, fun y hy hyg => by
      by_contra hne'
      obtain ⟨z, hz, hzg, -⟩ := h.exists_mem_openSegment (hGP g hg) hy hyg hne'
      obtain ⟨i, hi⟩ := hne hz
      exact hzg.not_subset (hsupp g hg z hz
        (hzg.subset.trans (Set.subset_biUnion_of_mem (u := support) (mem_coe.2 hg)))
          ⟨i, hzg.subset hi, hi⟩)⟩
    refine hX.2 ⟨hv, hG, fun G' hG' hne' => ?_⟩
    obtain ⟨v, hvG', hmin⟩ := exists_min_image G' r hne'
    refine ⟨v, hvG', fun u hu huG' => ?_⟩
    obtain ⟨i, hi⟩ := hne hu.1
    obtain ⟨g, hg, hig⟩ := Set.mem_iUnion₂.1 (huG' hi)
    have := hsupp g (hG' hg) u hu.1 (huG'.trans (Set.biUnion_subset_biUnion_left hG')) ⟨i, hig, hi⟩
    exact hu.2 g (hGP g (hG' hg)) this ▸ hmin g hg

end IsPolyhedral

end DefectTQFT.Linear
