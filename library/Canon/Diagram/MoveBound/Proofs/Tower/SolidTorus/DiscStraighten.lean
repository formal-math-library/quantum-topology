/-
Discs of triangles straightened to a triangle.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.DiscPolygon
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.FanMap
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.Straightened

/-!
# Straightened discs

A disc of `t` triangles realised in a normed space of dimension `w`, with the union of its boundary
edges as rim, is straightened to a triangle with `3 ^ ((w + 20) * 16 ^ t)` pieces: the polygon of
its rim parametrises it with `4 ^ t` pieces, the fan carries the polygon onto a triangle, and
inverses have exponentially many pieces.

## Main results

* `LowDimensionalTopology.Tower.IsCellMap.exists_inverse`: inverses of cell maps of convex sets.
* `LowDimensionalTopology.Tower.exists_isStraightened_disc`: **straightened discs**.
-/

open Set
open Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A cell map of a compact convex set has a continuous inverse with `3 ^ (w K ^ 2)` pieces. -/
theorem IsCellMap.exists_inverse [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {K : ℕ}
    {f : E → F} {X : Set E} {Y : Set F} (hf : IsCellMap K f X Y) (hX : IsCompact X)
    (hconv : Convex ℝ X) :
    ∃ fi, InvOn fi f X Y ∧ IsCellMap (3 ^ (Module.finrank ℝ F * K ^ 2)) fi Y X := by
  obtain ⟨hK, hc, hb⟩ := hf
  have hinv : InvOn (Function.invFunOn f X) f X Y := hb.invOn_invFunOn
  have hbij : BijOn (Function.invFunOn f X) Y X :=
    hinv.symm.bijOn hb.surjOn.mapsTo_invFunOn hb.mapsTo
  refine ⟨Function.invFunOn f X, hinv, ?_, ?_, hbij⟩
  · have h := HasPiecesOn.invFunOn (P := fun _ : Fin 1 => X) (fun _ => hconv)
      (by rwa [iUnion_const]) (fun _ => hc) (by simpa [iUnion_const] using hb.injOn)
    rw [iUnion_const, hb.image_eq, one_mul] at h
    exact h
  · refine continuousOn_iff_isClosed.2 fun C hC => ?_
    refine ⟨f '' (C ∩ X), ((hX.inter_left hC).image_of_continuousOn
      (hc.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    refine ⟨fun ⟨hy, hyY⟩ => ⟨⟨_, ⟨hy, hbij.mapsTo hyY⟩, hinv.2 hyY⟩, hyY⟩,
      fun ⟨⟨x, hx, hxy⟩, hyY⟩ => ⟨?_, hyY⟩⟩
    rw [mem_preimage, ← hxy, hinv.1 hx.2]
    exact hx.1

/-- The rim of the triangle of a fan. -/
theorem frontier_fan {a b : ℝ} (hab : a ≠ b) :
    frontier (convexHull ℝ (range (fanBasis hab))) =
      segment ℝ (fanPoint a) (fanPoint b) ∪ segment ℝ (fanPoint b) 0 ∪
        segment ℝ (fanPoint a) 0 := by
  set B := fanBasis hab
  have hB : B 0 = fanPoint a ∧ B 1 = fanPoint b ∧ B 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hfr : ∀ x, x ∈ frontier (convexHull ℝ (range B)) ↔
      (∀ i, 0 ≤ B.coord i x) ∧ ∃ i, B.coord i x = 0 := fun x => by
    rw [frontier, ((finite_range B).isCompact_convexHull ℝ).isClosed.closure_eq,
      B.interior_convexHull, B.convexHull_eq_nonneg_coord]
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_forall, not_lt]
    exact and_congr_right fun h => exists_congr fun i => ⟨fun h' => h'.antisymm (h i), le_of_eq⟩
  have hsum : ∀ x, B.coord 0 x + B.coord 1 x + B.coord 2 x = 1 := fun x => by
    rw [← B.sum_coord_apply_eq_one x, Fin.sum_univ_three]
  have heq : ∀ x, B.coord 0 x • B 0 + B.coord 1 x • B 1 + B.coord 2 x • B 2 = x := fun x => by
    rw [← Fin.sum_univ_three (fun i => B.coord i x • B i)]
    exact B.linear_combination_coord_eq_self x
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨h0, i, hi⟩ := (hfr x).1 hx
    have hs := hsum x
    have hx' := heq x
    rw [hB.1, hB.2.1, hB.2.2] at hx'
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    all_goals rw [hi] at hs hx'
    · exact Or.inl (Or.inr ⟨B.coord 1 x, B.coord 2 x, h0 1, h0 2, by simpa using hs,
        by simpa using hx'⟩)
    · exact Or.inr ⟨B.coord 0 x, B.coord 2 x, h0 0, h0 2, by simpa using hs, by simpa using hx'⟩
    · exact Or.inl (Or.inl ⟨B.coord 0 x, B.coord 1 x, h0 0, h0 1, by simpa using hs,
        by simpa using hx'⟩)
  · have key : ∀ i j k : Fin 3, k ≠ i → k ≠ j →
        segment ℝ (B i) (B j) ⊆ frontier (convexHull ℝ (range B)) := by
      rintro i j k hki hkj x ⟨r, s, hr, hs, hrs, rfl⟩
      have hc : ∀ l, B.coord l (r • B i + s • B j) = r * B.coord l (B i) + s * B.coord l (B j) :=
        fun l => by simpa using Convex.combo_affine_apply hrs (f := B.coord l)
      refine (hfr _).2 ⟨fun l => ?_, k, ?_⟩
      · rw [hc, B.coord_apply, B.coord_apply]
        split_ifs <;> positivity
      · rw [hc, B.coord_apply_ne hki, B.coord_apply_ne hkj]
        ring
    rw [← hB.1, ← hB.2.1, ← hB.2.2]
    exact union_subset (union_subset (key 0 1 2 (by decide) (by decide))
      (key 1 2 0 (by decide) (by decide))) (key 0 2 1 (by decide) (by decide))

/-- The two counts fit below the bound. -/
theorem straightenedDisc_bounds {t n w : ℕ} (hn : n ≤ 3 * t) :
    n * 3 ^ (w * (4 ^ t) ^ 2) ≤ 3 ^ ((w + 20) * 16 ^ t) ∧
      4 ^ t * 3 ^ (2 * n ^ 2) ≤ 3 ^ ((w + 20) * 16 ^ t) := by
  have h16 : (4 ^ t) ^ 2 = 16 ^ t := by rw [← pow_mul, mul_comm t 2, pow_mul]; norm_num
  have ht : t ≤ 4 ^ t := (Nat.lt_pow_self (by norm_num)).le
  have ht2 : t ^ 2 ≤ 16 ^ t := h16 ▸ Nat.pow_le_pow_left ht 2
  have ht1 : t ≤ 16 ^ t := (Nat.lt_pow_self (by norm_num)).le
  have hn3 : n ≤ 3 ^ n := (Nat.lt_pow_self (by norm_num)).le
  constructor
  · rw [h16]
    refine (Nat.mul_le_mul_right _ hn3).trans ?_
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    nlinarith
  · have h4 : 4 ^ t ≤ 3 ^ (2 * t) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) t
    refine (Nat.mul_le_mul_right _ h4).trans ?_
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    nlinarith [Nat.pow_le_pow_left hn 2]

/-- **Straightened discs.**  A disc of triangles realised by affinely independent triangles which
meet only in common faces, with the union of its boundary edges as rim, is straightened to a
triangle. -/
theorem exists_isStraightened_disc [FiniteDimensional ℝ E] {α : Type*} [DecidableEq α]
    {T : Finset (Finset α)} (hT : IsDisc T) {g : α → E}
    (hind : ∀ t ∈ T, AffineIndependent ℝ fun x : t => g x)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) ⊆
      convexHull ℝ (g '' ↑(s ∩ t))) :
    ∃ b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ),
      IsStraightened (3 ^ ((Module.finrank ℝ E + 20) * 16 ^ T.card)) b
        (⋃ t ∈ T, convexHull ℝ (g '' t)) (⋃ e ∈ boundary T, convexHull ℝ (g '' e)) := by
  obtain ⟨S, v, hl⟩ := hT.exists_labelledRim
  obtain ⟨j, hj, hjs⟩ := exists_cellMap_modelPolygon hT hl hind hint
  have hne : S.Nonempty := Finset.card_pos.1 (by have := hl.three_le; omega)
  set a := S.min' hne
  set o := S.max' hne
  obtain ⟨p, hp, hpo, hsecond⟩ := exists_second (o := o) (fun x hx => S.le_max' x hx)
    (by have := hl.three_le; omega)
  have hap : a < p := by
    refine lt_of_le_of_ne (S.min'_le p hp) fun e => ?_
    have hsub : S ⊆ {p, o} := fun x hx => by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_right.2 fun h => (hsecond x hx h).antisymm (e ▸ S.min'_le x hx)
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    have := hl.three_le
    omega
  have hS : ∀ x ∈ S, a ≤ x ∧ (x ≤ p ∨ x = o) := fun x hx =>
    ⟨S.min'_le x hx, or_iff_not_imp_right.2 (hsecond x hx)⟩
  obtain ⟨f, hf, hfs⟩ := exists_cellMap_fan S.card rfl (S.min'_mem hne) hp (S.max'_mem hne) hap
    hpo hS
  have hrange : convexHull ℝ (range (fanBasis hap.ne)) =
      convexHull ℝ {fanPoint a, fanPoint p, (0 : Fin 2 → ℝ)} := congrArg _ (range_fan a p)
  rw [← hrange] at hf
  have hpoly : IsCompact (modelPolygon (S : Set ℝ)) :=
    (S.finite_toSet.image _).isCompact_convexHull ℝ
  obtain ⟨ji, hji, hjc⟩ := hj.exists_inverse hpoly (convex_convexHull ℝ _)
  obtain ⟨fi, hfi, hfc⟩ := hf.exists_inverse hpoly (convex_convexHull ℝ _)
  obtain ⟨hb₁, hb₂⟩ := straightenedDisc_bounds (t := T.card) (n := S.card)
    (w := Module.finrank ℝ E) (by
      have h₁ : (S.image v).card = S.card := Finset.card_image_of_injOn hl.injOn
      have h₂ : (vertices T).card ≤ T.card * 3 :=
        Finset.card_biUnion_le_card_mul _ _ _ fun t ht => (hT.card_eq t ht).le
      rw [← hl.vertices_boundary] at h₁
      have h₃ := Finset.card_le_card (vertices_boundary_subset (T := T))
      omega)
  have hX := hf.comp hjc
  have hY := hj.comp hfc
  rw [show Module.finrank ℝ (Fin 2 → ℝ) = 2 by simp] at hY
  refine ⟨fanBasis hap.ne, ?_, f ∘ ji, j ∘ fi, ⟨fun x hx => ?_, fun y hy => ?_⟩, hX.2.2, ?_,
    hX.2.1, hY.2.1, hX.1.mono hb₁, hY.1.mono hb₂⟩
  · refine iUnion₂_subset fun e he => ?_
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    exact (convexHull_mono (image_mono (Finset.coe_subset.2 het))).trans
      (subset_biUnion_of_mem (u := fun t : Finset α => convexHull ℝ (g '' t)) ht)
  · simp only [Function.comp_apply]
    rw [hfi.1 (hjc.2.2.mapsTo hx), hji.2 hx]
  · simp only [Function.comp_apply]
    rw [hji.1 (hfc.2.2.mapsTo hy), hfi.2 hy]
  · rw [frontier_fan, ← iUnion_fanSides (S.min'_mem hne) hp (S.max'_mem hne) hap hpo hS]
    have hjside : ∀ x y, IsCyclicSide S x y →
        j '' segment ℝ (parabolaVertex x) (parabolaVertex y) =
          convexHull ℝ (g '' ↑({v x, v y} : Finset α)) := fun x y h => by
      rw [image_segment_of_lineMap (hjs x y h), Finset.coe_pair, image_pair, convexHull_pair]
    have himg : ∀ x y, IsCyclicSide S x y →
        (f ∘ ji) '' convexHull ℝ (g '' ↑({v x, v y} : Finset α)) =
          segment ℝ (fanPoint x) (if y = o then 0 else fanPoint y) := fun x y h => by
      have hsub : segment ℝ (parabolaVertex x) (parabolaVertex y) ⊆ modelPolygon (S : Set ℝ) :=
        segment_subset_convexHull (mem_image_of_mem _ h.1) (mem_image_of_mem _ h.2.1)
      rw [← hjside x y h, image_comp, ← image_comp ji,
        (LeftInvOn.mono hji.1 hsub : LeftInvOn ji j _).eqOn.image_eq, image_id]
      exact image_segment_of_lineMap (hfs x y h)
    refine Subset.antisymm ?_ (iUnion₂_subset fun x y => iUnion_subset fun h => ?_)
    · rw [image_iUnion₂]
      refine iUnion₂_subset fun e he => ?_
      obtain ⟨x, y, h, rfl⟩ := (hl.boundary_iff e).1 he
      rw [himg x y h]
      intro z hz
      exact mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨h, hz⟩⟩⟩
    · rw [← himg x y h]
      exact image_mono (subset_biUnion_of_mem (u := fun e : Finset α => convexHull ℝ (g '' e))
        ((hl.boundary_iff _).2 ⟨x, y, h, rfl⟩))

end LowDimensionalTopology.Tower
