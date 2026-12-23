/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.GeneralPosition
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Rename
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Subdivision

/-!
# Subdivisions with convex pieces are joined to the complex

Each simplex outside `B` is replaced by a cone over its boundary, in the order of the dimensions.
In the end the chain consists of joins of simplices of `B`, or vertices, with flags of the simplices
above them, and does not depend on the subdivision.

* `DefectTQFT.Linear.flags`, `DefectTQFT.Linear.level`.
* `DefectTQFT.Linear.stellar_level`.
-/

open Finset Module Topology

namespace DefectTQFT.Linear

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The joins of the points `w c₁`, …, `w cₖ` of flags `c ⊂ c₁ ⊂ … ⊂ cₖ` of simplices outside `B`,
each with one vertex more. -/
def flags (K B : Finset (Finset V)) (w : Finset V → V → ℝ) : ℕ → Finset V → Chain (V → ℝ)
  | 0, _ => simplex ∅
  | k + 1, c => ∑ c' ∈ K with c' ∉ B ∧ c ⊆ c' ∧ c'.card = c.card + 1,
      join (simplex {w c'}) (flags K B w k c')

variable (n : ℕ) (K B : Finset (Finset V)) (w : Finset V → V → ℝ) (C : Finset V → Chain (V → ℝ))

/-- The part of the complex that stays when the simplices with at least `n + 2 - k` vertices are
replaced by cones. -/
def lower (k : ℕ) : Chain (V → ℝ) :=
  ∑ i ∈ range k, ∑ c ∈ B with c.card + i = n + 1, join (C c) (flags K B w i c)

/-- The complex in which the simplices with at least `n + 2 - k` vertices are replaced by cones. -/
def level (k : ℕ) : Chain (V → ℝ) :=
  lower n K B w C k + ∑ c ∈ K with c.card + k = n + 1, join (C c) (flags K B w k c)

variable {n K B w C}

omit [Fintype V] in
/-- The faces of a simplex `c` of `K` with one vertex less. -/
theorem sum_erase_eq {M : Type*} [AddCommMonoid M] (hK : IsLowerSet (K : Set (Finset V)))
    {c : Finset V} (hc : c ∈ K) (g : Finset V → M) :
    ∑ v ∈ c, g (c.erase v) = ∑ d ∈ K with d ⊆ c ∧ d.card + 1 = c.card, g d := by
  rw [← sum_image (f := g) (erase_injOn c)]
  refine sum_congr (ext fun d => ?_) fun _ _ => rfl
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hK (erase_subset v c) hc, erase_subset v c, card_erase_add_one hv⟩
  · rintro ⟨-, hd⟩
    obtain ⟨v, hv, rfl⟩ := exists_eq_insert_iff.2 hd
    exact ⟨v, mem_insert_self v d, erase_insert hv⟩

theorem join_empty {V : Type*} [DecidableEq V] (x : Chain V) : join x (simplex ∅) = x := by
  have : join.flip (simplex (∅ : Finset V)) = LinearMap.id :=
    Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by simp [join_simplex])
  exact congrArg (fun f => f x) this

theorem level_zero : level n K B w C 0 = total n K C := by
  simp [level, lower, total, flags, join_empty]

/-- The next part that stays. -/
theorem level_eq (hB : B ⊆ K) (k : ℕ) : level n K B w C k = lower n K B w C (k + 1) +
    ∑ c ∈ K with c ∉ B ∧ c.card + k = n + 1, join (C c) (flags K B w k c) := by
  have h₁ : {c ∈ K | c.card + k = n + 1 ∧ c ∈ B} = {c ∈ B | c.card + k = n + 1} := by
    ext c
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hB h.1, h.2, h.1⟩⟩
  rw [level, lower, lower, sum_range_succ, add_assoc,
    ← sum_filter_add_sum_filter_not {c ∈ K | c.card + k = n + 1} (· ∈ B), filter_filter,
    filter_filter, h₁]
  simp only [and_comm]

/-- Cones over the boundaries give the next level. -/
theorem level_succ (hK : IsLowerSet (K : Set (Finset V))) (hC : IsSubdivision K C) (k : ℕ) :
    level n K B w C (k + 1) = lower n K B w C (k + 1) + ∑ c ∈ K with c ∉ B ∧ c.card + k = n + 1,
      join (join (simplex {w c}) (bd (C c))) (flags K B w k c) := by
  rw [level]
  congr 1
  simp only [flags, map_sum]
  have h₁ : ∀ c ∈ {c ∈ K | c ∉ B ∧ c.card + k = n + 1},
      join (join (simplex {w c}) (bd (C c))) (flags K B w k c) =
        ∑ d ∈ K with d ⊆ c ∧ d.card + 1 = c.card,
          join (C d) (join (simplex {w c}) (flags K B w k c)) := fun c hc => by
    have hc := (mem_filter.1 hc).1
    rw [hC.bd_eq c hc, ← sum_erase_eq hK hc fun d =>
      join (C d) (join (simplex {w c}) (flags K B w k c)), map_sum, map_sum, LinearMap.sum_apply]
    exact sum_congr rfl fun v _ => by rw [join_comm (simplex {w c}), join_assoc]
  rw [sum_congr rfl h₁]
  refine sum_comm' fun d c => ?_
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hd, hk⟩, hc, hcB, hdc, hcard⟩
    exact ⟨⟨hd, hdc, hcard.symm⟩, hc, hcB, by omega⟩
  · rintro ⟨⟨hd, hdc, hcard⟩, hc, hcB, hk⟩
    exact ⟨⟨hd, by omega⟩, hc, hcB, hdc, hcard.symm⟩

/-- The vertices of flags above `c`. -/
theorem exists_of_mem_support_flags {k : ℕ} {c : Finset V} {F : Finset (V → ℝ)}
    (hF : F ∈ (flags K B w k c).support) {x : V → ℝ} (hx : x ∈ F) :
    ∃ c' ∈ K, c' ∉ B ∧ c ⊂ c' ∧ x = w c' := by
  induction k generalizing c F with
  | zero => simp_all [flags]
  | succ k ih =>
    obtain ⟨c', hc', hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
    obtain ⟨hc', hc'B, hcc', hcard⟩ := mem_filter.1 hc'
    have hlt : c ⊂ c' := hcc'.ssubset_of_ne (by rintro rfl; omega)
    obtain ⟨s, hs, t, ht, -, rfl⟩ := exists_of_mem_join hF
    rcases mem_union.1 hx with hx | hx
    · obtain rfl := mem_singleton.1 (Finsupp.support_single_subset hs)
      exact ⟨c', hc', hc'B, hlt, mem_singleton.1 hx⟩
    · obtain ⟨d, hd, hdB, hcd, rfl⟩ := ih ht hx
      exact ⟨d, hd, hdB, hlt.trans hcd, rfl⟩

/-- The vertices of the joins of a subdivided simplex `c` with the flags above it. -/
theorem mem_or_exists_of_mem_support {X : Chain (V → ℝ)} {c : Finset V}
    (hX : ∀ F ∈ X.support, (F : Set (V → ℝ)) ⊆ closedFace c) {k : ℕ} {F : Finset (V → ℝ)}
    (hF : F ∈ (join X (flags K B w k c)).support) {x : V → ℝ} (hx : x ∈ F) :
    x ∈ closedFace c ∨ ∃ c' ∈ K, c' ∉ B ∧ c ⊂ c' ∧ x = w c' := by
  obtain ⟨s, hs, t, ht, -, rfl⟩ := exists_of_mem_join hF
  exact (mem_union.1 hx).imp (fun hx => hX s hs hx) fun hx => exists_of_mem_support_flags ht hx

/-- The boundary of the subdivided complex consists of pieces of simplices of `B`. -/
theorem exists_of_mem_support_bd_total (hK : IsRelative n K B) (hC : IsSubdivision K C)
    {F : Finset (V → ℝ)} (hF : F ∈ (bd (total n K C)).support) :
    ∃ d ∈ B, (F : Set (V → ℝ)) ⊆ closedFace d := by
  have h : bd (total n K C) = Finsupp.linearCombination (ZMod 2) C
      (bd (∑ c ∈ K with c.card = n + 1, simplex c)) := by
    simp only [total, map_sum, bd_simplex, Finsupp.linearCombination_single, one_smul]
    exact sum_congr rfl fun c hc => hC.bd_eq c (mem_filter.1 hc).1
  rw [h, Finsupp.linearCombination_apply, Finsupp.sum] at hF
  obtain ⟨d, hd, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
  have hd := hK.boundary d hd
  exact ⟨d, hd, hC.subset d (hK.subset hd) F (Finsupp.support_smul hF)⟩

/-- Points inside the simplices outside `B`, in general position to their subdivisions. -/
structure IsCentre (K B : Finset (Finset V)) (C : Finset V → Chain (V → ℝ))
    (w : Finset V → V → ℝ) : Prop where
  mem : ∀ c ∈ K, c ∉ B → w c ∈ closedFace c
  pos : ∀ c ∈ K, c ∉ B → ∀ v ∈ c, 0 < w c v
  notMem : ∀ c ∈ K, c ∉ B → ∀ F ∈ (C c).support, ∀ q ∈ F,
    w c ∉ affineSpan ℝ (F.erase q : Set (V → ℝ))

theorem IsCentre.subset (hw : IsCentre K B C w) {c d : Finset V} (hc : c ∈ K) (hcB : c ∉ B)
    (h : w c ∈ closedFace d) : c ⊆ d := fun v hv => by
  by_contra hvd
  exact (hw.pos c hc hcB v hv).ne' (h.2.2 v hvd)

/-- The complex in which the simplices of `D` are replaced by cones, too. -/
def coned (n : ℕ) (K B : Finset (Finset V)) (w : Finset V → V → ℝ) (C : Finset V → Chain (V → ℝ))
    (k : ℕ) (D : Finset (Finset V)) : Chain (V → ℝ) :=
  lower n K B w C (k + 1) + ∑ c ∈ {c ∈ K | c ∉ B ∧ c.card + k = n + 1} \ D,
    join (C c) (flags K B w k c) + ∑ c ∈ D, join (join (simplex {w c}) (bd (C c))) (flags K B w k c)

/-- The vertices of a simplex in a later piece `c'` of the complex are no inner points of `c`. -/
def IsApart (K B : Finset (Finset V)) (w : Finset V → V → ℝ) (c : Finset V)
    (F : Finset (V → ℝ)) : Prop :=
  ∃ c', ¬c ⊆ c' ∧ ∀ x ∈ F, x ∈ closedFace c' ∨
    ∃ c'' ∈ K, c'' ∉ B ∧ c'' ≠ c ∧ c.card ≤ c''.card ∧ x = w c''

theorem isApart_of_mem_support {X : Chain (V → ℝ)} {c c' : Finset V}
    (hX : ∀ F ∈ X.support, (F : Set (V → ℝ)) ⊆ closedFace c') (hcc' : ¬c ⊆ c')
    (hcard : c.card ≤ c'.card) {k : ℕ} {F : Finset (V → ℝ)}
    (hF : F ∈ (join X (flags K B w k c')).support) : IsApart K B w c F := by
  refine ⟨c', hcc', fun x hx => (mem_or_exists_of_mem_support hX hF hx).imp_right ?_⟩
  rintro ⟨d, hd, hdB, hcd, rfl⟩
  have := card_lt_card hcd
  exact ⟨d, hd, hdB, by rintro rfl; omega, by omega, rfl⟩

theorem IsApart.exists_eq_zero {c : Finset V} {F : Finset (V → ℝ)} (h : IsApart K B w c F)
    (hw : IsCentre K B C w) : ∃ v ∈ c, ∀ x ∈ F, x ∈ closedFace c → x v = 0 := by
  obtain ⟨c', hcc', h⟩ := h
  obtain ⟨v, hv, hvc'⟩ := not_subset.1 hcc'
  refine ⟨v, hv, fun x hx hxc => (h x hx).elim (fun hx => hx.2.2 v hvc') ?_⟩
  rintro ⟨d, hd, hdB, hdc, hcard, rfl⟩
  exact absurd (eq_of_subset_of_card_le (hw.subset hd hdB hxc) hcard) hdc

/-- One more simplex is replaced by a cone. -/
theorem stellar_coned_insert (hK : IsRelative n K B) (hC : IsSubdivision K C)
    (hw : IsCentre K B C w) (hi : Set.InjOn point (weights (total n K C)))
    (hconv : IsConvexOn K B C) {k : ℕ} {D : Finset (Finset V)} {c : Finset V}
    (hD : D ⊆ {c ∈ K | c ∉ B ∧ c.card + k = n + 1})
    (hc : c ∈ K) (hcB : c ∉ B) (hck : c.card + k = n + 1) (hcD : c ∉ D)
    (h : Stellar (polyhedron B) (total n K C) (coned n K B w C k D)) :
    Stellar (polyhedron B) (total n K C) (coned n K B w C k (insert c D)) := by
  set S := {c ∈ K | c ∉ B ∧ c.card + k = n + 1} with hS
  let R := lower n K B w C (k + 1) + ∑ c ∈ S \ insert c D, join (C c) (flags K B w k c) +
    ∑ c ∈ D, join (join (simplex {w c}) (bd (C c))) (flags K B w k c)
  have hT : coned n K B w C k D = R + join (C c) (flags K B w k c) := by
    rw [coned, ← hS, ← add_sum_erase (S \ D) _
      (mem_sdiff.2 ⟨mem_filter.2 ⟨hc, hcB, hck⟩, hcD⟩), ← sdiff_insert]
    simp only [R]
    abel
  have hT' : coned n K B w C k (insert c D) =
      R + join (join (simplex {w c}) (bd (C c))) (flags K B w k c) := by
    rw [coned, ← hS, sum_insert hcD]
    simp only [R]
    abel
  have hR : ∀ F ∈ R.support, IsApart K B w c F := by
    have hS' {c' : Finset V} (hc' : c' ∈ S) (hne : c' ≠ c) : c' ∈ K ∧ ¬c ⊆ c' ∧
        c.card ≤ c'.card := by
      obtain ⟨hc'K, -, hc'k⟩ := mem_filter.1 hc'
      exact ⟨hc'K, fun h => hne (eq_of_subset_of_card_le h (by omega)).symm, by omega⟩
    intro F hF
    rcases mem_union.1 (Finsupp.support_add hF) with hF | hF
    · rcases mem_union.1 (Finsupp.support_add hF) with hF | hF
      · obtain ⟨i, hi, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
        obtain ⟨d, hd, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
        obtain ⟨hd, hdi⟩ := mem_filter.1 hd
        have := mem_range.1 hi
        exact isApart_of_mem_support (hC.subset d (hK.subset hd))
          (fun h => hcB (hK.isLowerSet' h hd)) (by omega) hF
      · obtain ⟨d, hd, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
        obtain ⟨hdS, hd⟩ := mem_sdiff.1 hd
        obtain ⟨hdK, hcd, hcard⟩ := hS' hdS fun h => hd (h ▸ mem_insert_self _ _)
        exact isApart_of_mem_support (hC.subset d hdK) hcd hcard hF
    · obtain ⟨d, hd, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
      obtain ⟨hdK, hcd, hcard⟩ := hS' (hD hd) (ne_of_mem_of_not_mem hd hcD)
      refine isApart_of_mem_support (fun G hG x hx => ?_) hcd hcard hF
      obtain ⟨s, hs, t, ht, -, rfl⟩ := exists_of_mem_join hG
      rcases mem_union.1 hx with hx | hx
      · obtain rfl := mem_singleton.1 (Finsupp.support_single_subset hs)
        exact mem_singleton.1 hx ▸ hw.mem d hdK (mem_filter.1 (hD hd)).2.1
      · obtain ⟨u, hu, q, -, rfl⟩ := exists_of_mem_support_bd ht
        exact hC.subset d hdK u hu (mem_of_mem_erase hx)
  have hbd : ∀ F ∈ (bd (R + join (C c) (flags K B w k c))).support, IsApart K B w c F := by
    intro F hF
    rw [← hT, h.bd_eq] at hF
    obtain ⟨d, hd, hF⟩ := exists_of_mem_support_bd_total hK hC hF
    exact ⟨d, fun hcd => hcB (hK.isLowerSet' hcd hd), fun x hx => .inl (hF hx)⟩
  obtain ⟨a, ha⟩ := hconv c hc hcB
  rw [hT']
  refine h.trans _ _ _ (hT ▸ stellar_cone hK.isLowerSet hC hc ha (hT ▸ h.injOn_iff.2 hi) ?_ ?_
    (hw.mem c hc hcB) (hw.pos c hc hcB) (hw.notMem c hc hcB) fun x hx hxB => ?_)
  · intro F hF x hx hxc
    obtain ⟨d, hd, hdB, hcd, rfl⟩ := exists_of_mem_support_flags hF hx
    exact hcd.not_subset (hw.subset hd hdB hxc)
  · exact fun F hF => (hF.elim (hR F) (hbd F)).exists_eq_zero hw
  · obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.1 hxB
    exact hcB (hK.isLowerSet' (fun v hv => by_contra fun hvd => (hx v hv).ne' (hxd.2.2 v hvd)) hd)

/-- A subdivided complex with convex pieces is joined to each level. -/
theorem stellar_level (hK : IsRelative n K B) (hC : IsSubdivision K C) (hw : IsCentre K B C w)
    (hi : Set.InjOn point (weights (total n K C))) (hconv : IsConvexOn K B C) {k : ℕ} (hk : k ≤ n) :
    Stellar (polyhedron B) (total n K C) (level n K B w C k) := by
  induction k with
  | zero => exact level_zero (K := K) ▸ .refl _
  | succ k ih =>
    have key : ∀ D ⊆ {c ∈ K | c ∉ B ∧ c.card + k = n + 1},
        Stellar (polyhedron B) (total n K C) (coned n K B w C k D) := by
      intro D
      induction D using Finset.induction_on with
      | empty =>
        intro _
        simpa [coned, level_eq hK.subset] using ih (by omega)
      | insert c D hcD ihD =>
        intro hD
        obtain ⟨hc, hD⟩ := insert_subset_iff.1 hD
        obtain ⟨hc, hcB, hck⟩ := mem_filter.1 hc
        exact stellar_coned_insert hK hC hw hi hconv hD hc hcB hck hcD (ihD hD)
    simpa [coned, level_succ hK.isLowerSet hC] using key _ subset_rfl

/-- The last level depends on the vertices and the pieces of `B` only. -/
theorem level_congr {C' : Finset V → Chain (V → ℝ)} (hB : ∀ c ∈ B, C c = C' c)
    (hv : ∀ c ∈ K, c.card = 1 → C c = C' c) : level n K B w C n = level n K B w C' n := by
  rw [level, level, lower, lower]
  refine congrArg₂ _ (sum_congr rfl fun i _ => sum_congr rfl fun c hc => ?_)
    (sum_congr rfl fun c hc => ?_)
  · rw [hB c (mem_filter.1 hc).1]
  · rw [hv c (mem_filter.1 hc).1 (by have := (mem_filter.1 hc).2; omega)]

omit [Fintype V] in
theorem corner_injective : Function.Injective fun v : V => (Pi.single v 1 : V → ℝ) := by
  intro v v' h
  by_contra hne
  simpa [Pi.single_apply, hne] using congrFun h v

/-- The complex is a subdivision of itself. -/
theorem isSubdivision_corners (K : Finset (Finset V)) :
    IsSubdivision K fun c => simplex (corners c) where
  empty := by simp [corners]
  bd_eq c _ := by
    rw [bd_simplex, corners, sum_image corner_injective.injOn]
    exact sum_congr rfl fun v _ => by rw [corners, image_erase corner_injective]
  card_eq c _ F hF := by
    obtain rfl := mem_singleton.1 (Finsupp.support_single_subset hF)
    exact card_image_of_injective c corner_injective
  subset c _ F hF := by
    obtain rfl := mem_singleton.1 (Finsupp.support_single_subset hF)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    refine ⟨fun u => ?_, by simp, fun u hu => ?_⟩
    · simp only [Pi.single_apply]
      split_ifs <;> simp
    · simp [ne_of_mem_of_not_mem hv hu |>.symm]
  affineIndependent c _ F hF := by
    obtain rfl := mem_singleton.1 (Finsupp.support_single_subset hF)
    refine affineIndependent_iff_weights.2 fun a _ h => forall_mem_image.2 fun v hv => ?_
    rw [corners, sum_image corner_injective.injOn] at h
    simpa [Finset.sum_apply, Pi.single_apply, hv] using congrFun h v

theorem isConvexOn_corners (K B : Finset (Finset V)) :
    IsConvexOn K B fun c => simplex (corners c) := by
  refine fun c _ _ => ⟨0, fun F hF F' hF' q hq q' hq' he hne => absurd ?_ hne⟩
  obtain rfl := mem_singleton.1 (Finsupp.support_single_subset hF)
  obtain rfl := mem_singleton.1 (Finsupp.support_single_subset hF')
  exact erase_injOn _ hq hq' he

theorem injOn_point_corners (K : Finset (Finset V)) (n : ℕ) :
    Set.InjOn point (weights (total n K fun c => simplex (corners c))) := by
  have hsupp {x} (hx : x ∈ weights (total n K fun c => simplex (corners c))) :
      x.support ⊆ corners univ := by
    obtain ⟨-, -, F, hF, hx⟩ := hx
    obtain ⟨c, -, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
    obtain rfl := mem_singleton.1 (Finsupp.support_single_subset hF)
    exact hx.trans (image_subset_image (subset_univ c))
  have hpoint {x} (hx : x ∈ weights (total n K fun c => simplex (corners c))) (v : V) :
      x (Pi.single v 1) = point x v := by
    rw [point_eq_sum (hsupp hx), corners, sum_image corner_injective.injOn]
    simp [Finset.sum_apply, Pi.single_apply]
  intro x hx y hy hxy
  ext q
  by_cases hq : q ∈ corners univ
  · obtain ⟨v, -, rfl⟩ := mem_image.1 hq
    rw [hpoint hx, hpoint hy, hxy]
  · rw [Finsupp.notMem_support_iff.1 fun h => hq (hsupp hx h),
      Finsupp.notMem_support_iff.1 fun h => hq (hsupp hy h)]

/-- An inner point of a simplex in general position to sets with fewer points than vertices. -/
theorem exists_inner_notMem {c : Finset V} (hc : c.Nonempty) (S : Finset (Finset (V → ℝ)))
    (hS : ∀ G ∈ S, G.card < c.card) : ∃ w ∈ closedFace c, (∀ v ∈ c, 0 < w v) ∧
      ∀ G ∈ S, w ∉ affineSpan ℝ (G : Set (V → ℝ)) := by
  let f : (c → ℝ) →ₗ[ℝ] V → ℝ := Function.ExtendByZero.linearMap ℝ (Subtype.val : c → V)
  have hf : Function.Injective f := Function.extend_injective Subtype.val_injective _
  have hfc (y : c → ℝ) (v : V) (hv : v ∈ c) : f y v = y ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply y 0 ⟨v, hv⟩
  have hfc' (y : c → ℝ) (v : V) (hv : v ∉ c) : f y v = 0 :=
    Function.extend_apply' _ _ _ (by simpa using hv)
  have hG : ∀ G ∈ S, ((Submodule.span ℝ (G : Set (V → ℝ))).comap f).toAffineSubspace ≠ ⊤ := by
    intro G hGS h
    have hspan (y : c → ℝ) : f y ∈ Submodule.span ℝ (G : Set (V → ℝ)) := by
      have : y ∈ ((Submodule.span ℝ (G : Set (V → ℝ))).comap f).toAffineSubspace :=
        h ▸ AffineSubspace.mem_top ℝ _ y
      exact this
    have h₁ := LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hspan)
      fun y y' h => hf (congrArg Subtype.val h)
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h₁
    exact (hS G hGS).not_ge (h₁.trans (finrank_span_finset_le_card G))
  have hpos : ∀ᶠ y in 𝓝 (1 : c → ℝ), ∀ i, 0 < y i :=
    Filter.eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually_const_lt one_pos
  have hres : ∀ᶠ y in residual (c → ℝ), ∀ G ∈ S,
      y ∉ ((Submodule.span ℝ (G : Set (V → ℝ))).comap f).toAffineSubspace :=
    (Filter.eventually_all_finset _).2 fun G hGS => eventually_notMem_residual (hG G hGS)
  obtain ⟨y, hy, hyG⟩ := ((hpos.filter_mono inf_le_left).and (hres.filter_mono inf_le_right)).exists
  have hsum : 0 < ∑ i, y i := sum_pos (fun i _ => hy i) (univ_nonempty_iff.2 hc.to_subtype)
  refine ⟨(∑ i, y i)⁻¹ • f y, ⟨fun v => ?_, ?_, fun v hv => ?_⟩, fun v hv => ?_, fun G hGS h => ?_⟩
  · by_cases hv : v ∈ c
    · exact mul_nonneg (inv_nonneg.2 hsum.le) ((hy ⟨v, hv⟩).le.trans_eq (hfc y v hv).symm)
    · simp [hfc' y v hv]
  · have : ∑ v, f y v = ∑ i, y i := by
      rw [← sum_subset (subset_univ c) fun v _ hv => hfc' y v hv, ← sum_coe_sort]
      exact sum_congr rfl fun v _ => hfc y v v.2
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, this, inv_mul_cancel₀ hsum.ne']
  · simp [hfc' y v hv]
  · exact mul_pos (inv_pos.2 hsum) ((hy ⟨v, hv⟩).trans_eq (hfc y v hv).symm)
  · have := Submodule.smul_mem _ (∑ i, y i) (affineSpan_le_toAffineSubspace_span h)
    rw [smul_inv_smul₀ hsum.ne'] at this
    exact hyG G hGS this

/-- There are points in general position to two subdivisions. -/
theorem exists_isCentre {C' : Finset V → Chain (V → ℝ)} (hC : IsSubdivision K C)
    (hC' : IsSubdivision K C') (hB : ∅ ∈ B) : ∃ w, IsCentre K B C w ∧ IsCentre K B C' w := by
  have key (c : Finset V) (hc : c ∈ K) (hcB : c ∉ B) : ∃ w ∈ closedFace c, (∀ v ∈ c, 0 < w v) ∧
      ∀ F, F ∈ (C c).support ∨ F ∈ (C' c).support → ∀ q ∈ F,
        w ∉ affineSpan ℝ (F.erase q : Set (V → ℝ)) := by
    have hne : c.Nonempty := nonempty_iff_ne_empty.2 (by rintro rfl; exact hcB hB)
    obtain ⟨w, hw, hw', hS⟩ := exists_inner_notMem hne
      (((C c).support ∪ (C' c).support).biUnion fun F => F.image F.erase) fun G hG => by
        obtain ⟨F, hF, hG⟩ := mem_biUnion.1 hG
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hG
        exact (card_erase_lt_of_mem hq).trans_eq
          ((mem_union.1 hF).elim (hC.card_eq c hc F) (hC'.card_eq c hc F))
    exact ⟨w, hw, hw', fun F hF q hq => hS _ (mem_biUnion.2 ⟨F, mem_union.2 hF,
      mem_image_of_mem _ hq⟩)⟩
  choose! w hw hpos hS using key
  exact ⟨w, ⟨hw, hpos, fun c hc hcB F hF => hS c hc hcB F (.inl hF)⟩,
    hw, hpos, fun c hc hcB F hF => hS c hc hcB F (.inr hF)⟩

/-- A vertex is not divided. -/
theorem IsSubdivision.eq_corners (hC : IsSubdivision K C) {c : Finset V} (hc : c ∈ K)
    (hcard : c.card = 1) : C c = simplex (corners c) := by
  obtain ⟨v, rfl⟩ := card_eq_one.1 hcard
  have hv : ∀ F ∈ (C {v}).support, F = corners {v} := fun F hF => by
    obtain ⟨x, rfl⟩ := card_eq_one.1 ((hC.card_eq _ hc F hF).trans hcard)
    have hx := hC.subset _ hc _ hF (mem_coe.2 (mem_singleton_self x))
    rw [corners, image_singleton, singleton_inj]
    ext u
    rcases eq_or_ne u v with rfl | hu
    · rw [Pi.single_eq_same, ← hx.2.1]
      exact (sum_eq_single_of_mem u (mem_univ u) fun u' _ hu' =>
        hx.2.2 u' (by simpa using hu')).symm
    · rw [Pi.single_eq_of_ne hu, hx.2.2 u (by simpa using hu)]
  rcases subset_singleton_iff.1 fun F hF => mem_singleton.2 (hv F hF) with h | h
  · have := hC.bd_eq _ hc
    rw [Finsupp.support_eq_empty.1 h, map_zero, sum_singleton, erase_singleton, hC.empty] at this
    exact absurd this.symm (Finsupp.single_ne_zero.2 one_ne_zero)
  · rw [← sum_support (C {v}), h, sum_singleton]

/-- Subdivisions with convex pieces are joined to the complex. -/
theorem stellar_of_isConvexOn (hK : IsRelative n K B) (hC : IsSubdivision K C)
    (hB : ∀ c ∈ B, C c = simplex (corners c)) (hi : Set.InjOn point (weights (total n K C)))
    (hc : IsConvexOn K B C) :
    Stellar (polyhedron B) (total n K C) (total n K fun c => simplex (corners c)) := by
  obtain ⟨w, hw, hw'⟩ := exists_isCentre hC (isSubdivision_corners K) hK.empty_mem
  have h := stellar_level hK hC hw hi hc le_rfl
  rw [level_congr (C' := fun c => simplex (corners c)) hB fun c hc hcard => ?_] at h
  · exact h.trans _ _ _ (stellar_level hK (isSubdivision_corners K) hw' (injOn_point_corners K n)
      (isConvexOn_corners K B) le_rfl).symm
  · exact hC.eq_corners hc hcard

end

end DefectTQFT.Linear
