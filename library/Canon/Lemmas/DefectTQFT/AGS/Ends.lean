import Canon.DefectTQFT.AGS.FatGraph

/-!
# The ends of the surface of a gluing pattern

The surface of a gluing pattern is spread over the plane, and near its ends it consists of finitely
many thin pieces: one along the upper edge of the strip, one in each gap between the feet, and one
along each of the two sides of each band.

## Main definitions

* `DefectTQFT.AGS.plate P l C`: the part of the surface over a part of the plane.
* `DefectTQFT.AGS.depth P i`: how far a point is across the band `i`.
* `DefectTQFT.AGS.thin P ε`: the points that are near the ends.

## Main results

* `DefectTQFT.AGS.exists_disjoint_thin`: the thin part leaves every compact set.
* `DefectTQFT.AGS.exists_ends`: the surface has finitely many ends.
-/

open Set Topology

noncomputable section

namespace DefectTQFT.AGS

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- The points of the surface of `P` that lie over the part `C` of the plane, in the sheet with the
slope `l` below the strip. -/
def plate (l : ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))) : Set (GluingPattern.Carrier.{0} P) :=
  {t | t.down.1.1 ∈ C ∧ t.down.1.2 = l * min (t.down.1.1 1) 0}

/-- How far the point `q` below the upper edge of the strip is across the band `i`: the band is made
of the points where this is between `0`, its value at the inner side, and `1`. -/
def depth (i : Fin n) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (|2 * q 0 - ((P.toEquiv (.inl i) : ℕ) + (P.toEquiv (.inr i) : ℕ) + 1)| -
    ((P.toEquiv (.inr i) : ℕ) - (P.toEquiv (.inl i) : ℕ) - 1 / 2)) (-1 - q 1)

variable {P}

theorem succ_le_foot (i : Fin n) :
    ((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 ≤ ((P.toEquiv (.inr i) : ℕ) : ℝ) := by
  exact_mod_cast Fin.lt_def.1 (P.lt' i)

theorem mem_band_iff_depth {i : Fin n} {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 < 1) :
    q ∈ GluingPattern.markedInterval.band P i ↔ 0 < depth P i q ∧ depth P i q < 1 := by
  have h := succ_le_foot (P := P) i
  simp only [GluingPattern.markedInterval.band, depth, mem_ofPred_eq, mem_Ioo, lt_max_iff,
    max_lt_iff, sub_pos, lt_abs, sub_lt_iff_lt_add, abs_lt]
  constructor
  · rintro ⟨h1, ⟨-, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h2, h3, h4⟩⟩
    · exact ⟨Or.inl (Or.inr (by linarith)), ⟨by linarith, by linarith⟩, by linarith⟩
    · exact ⟨Or.inl (Or.inl (by linarith)), ⟨by linarith, by linarith⟩, by linarith⟩
    · exact ⟨Or.inr (by linarith), ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨(h1 | h1) | h1, ⟨h2, h3⟩, h4⟩
    · exact ⟨by linarith, Or.inl ⟨hq, Or.inr ⟨by linarith, by linarith⟩⟩⟩
    · exact ⟨by linarith, Or.inl ⟨hq, Or.inl ⟨by linarith, by linarith⟩⟩⟩
    · exact ⟨by linarith, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩

/-- The surface is the strip with the bands under it. -/
theorem mem_points_iff {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ} :
    (q, z) ∈ GluingPattern.points P ↔ (0 < q 1 ∧ q 1 < 1 ∧ z = 0) ∨
      ∃ i : Fin n, q 1 ≤ 0 ∧ (0 < depth P i q ∧ depth P i q < 1) ∧ z = ((i : ℕ) + 1 : ℝ) * q 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | ⟨i, hi, hz⟩
    · exact Or.inl h
    · simp only at hi hz
      have h1 : q 1 < 1 := by
        rcases hi.2 with h | h
        · exact h.1
        · linarith [h.1]
      rcases le_or_gt (q 1) 0 with h0 | h0
      · exact Or.inr ⟨i, h0, (mem_band_iff_depth h1).1 hi, by rw [hz, min_eq_left h0]⟩
      · exact Or.inl ⟨h0, h1, by rw [hz, min_eq_right h0.le, mul_zero]⟩
  · rcases h with h | ⟨i, h0, hi, hz⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, (mem_band_iff_depth (by linarith)).2 hi, by simp only [min_eq_left h0, hz]⟩

theorem continuous_planeCoord (j : Fin 2) :
    Continuous fun t : GluingPattern.Carrier.{0} P => t.down.1.1 j :=
  (PiLp.continuous_apply 2 _ j).comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))

theorem continuous_depth (i : Fin n) : Continuous (depth P i) := by
  unfold depth
  fun_prop

variable (P) in
/-- The points of the surface near its ends: near the upper edge of the strip or far out in it, near
the lower edge in a gap between the feet, or near a side of a band. -/
def thin (ε : ℝ) : Set (GluingPattern.Carrier.{0} P) :=
  {t | 1 - ε ≤ t.down.1.1 1 ∨ 1 ≤ ε * |t.down.1.1 0| ∨
    (0 ≤ t.down.1.1 1 ∧ t.down.1.1 1 ≤ ε ∧
      ∀ k : Fin (2 * n), t.down.1.1 0 ≤ (k : ℕ) + 1 / 4 ∨ ((k : ℕ) : ℝ) + 3 / 4 ≤ t.down.1.1 0) ∨
    ∃ i : Fin n, t.down.1.2 = ((i : ℕ) + 1 : ℝ) * min (t.down.1.1 1) 0 ∧ t.down.1.1 1 ≤ ε ∧
      0 ≤ depth P i t.down.1.1 ∧ depth P i t.down.1.1 ≤ 1 ∧
        (depth P i t.down.1.1 ≤ ε ∨ 1 - ε ≤ depth P i t.down.1.1)}

theorem thin_mono {ε ε' : ℝ} (h : ε ≤ ε') : thin P ε ⊆ thin P ε' := by
  rintro t (ht | ht | ⟨h1, h2, h3⟩ | ⟨i, h1, h2, h3, h4, h5⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (ht.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.trans h, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, h1, h2.trans h, h3, h4, h5.imp (fun h' => h'.trans h)
      fun h' => by linarith⟩))

theorem isClosed_thin (ε : ℝ) : IsClosed (thin P ε) := by
  have h0 := continuous_planeCoord (P := P) 0
  have h1 := continuous_planeCoord (P := P) 1
  have hz : Continuous fun t : GluingPattern.Carrier.{0} P => t.down.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown)
  have hd : ∀ i, Continuous fun t : GluingPattern.Carrier.{0} P => depth P i t.down.1.1 := fun i =>
    (continuous_depth i).comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))
  simp only [thin, ofPred_or, ofPred_and, ofPred_forall, ofPred_exists]
  refine (isClosed_le continuous_const h1).union ((isClosed_le continuous_const
    (continuous_const.mul h0.abs)).union (IsClosed.union ((isClosed_le continuous_const h1).inter
      ((isClosed_le h1 continuous_const).inter (isClosed_iInter fun k =>
        (isClosed_le h0 continuous_const).union (isClosed_le continuous_const h0)))) ?_))
  exact isClosed_iUnion_of_finite fun i => (isClosed_eq hz (continuous_const.mul
    (h1.min continuous_const))).inter ((isClosed_le h1 continuous_const).inter
      ((isClosed_le continuous_const (hd i)).inter ((isClosed_le (hd i) continuous_const).inter
        ((isClosed_le (hd i) continuous_const).union (isClosed_le continuous_const (hd i))))))

/-- Above the bars a point of a band is under one of its two feet. -/
theorem exists_foot {i : Fin n} {q : EuclideanSpace ℝ (Fin 2)} (hq : -1 < q 1)
    (h0 : 0 ≤ depth P i q) (h1 : depth P i q ≤ 1) :
    ∃ e : Fin n ⊕ Fin n, Sum.elim id id e = i ∧
      |2 * q 0 - (2 * (P.toEquiv e : ℕ) + 1)| ≤ 1 / 2 ∧
      (0 < depth P i q → depth P i q < 1 → |2 * q 0 - (2 * (P.toEquiv e : ℕ) + 1)| < 1 / 2) := by
  have h := succ_le_foot (P := P) i
  simp only [depth, le_max_iff, max_le_iff, max_lt_iff, lt_max_iff, sub_nonneg, sub_pos, le_abs,
    lt_abs, sub_le_iff_le_add, sub_lt_iff_lt_add, abs_le, abs_lt] at h0 h1 ⊢
  rcases h0 with (h0 | h0) | h0
  · refine ⟨.inr i, rfl, ⟨by linarith, by linarith⟩, ?_⟩
    rintro ((h2 | h2) | h2) ⟨⟨h3, h4⟩, h5⟩
    exacts [⟨by linarith, by linarith⟩, by linarith, by linarith]
  · refine ⟨.inl i, rfl, ⟨by linarith, by linarith⟩, ?_⟩
    rintro ((h2 | h2) | h2) ⟨⟨h3, h4⟩, h5⟩
    exacts [by linarith, ⟨by linarith, by linarith⟩, by linarith]
  · linarith

/-- No point is near the ends for all radii. -/
theorem exists_notMem_thin (t : GluingPattern.Carrier.{0} P) : ∃ ε, 0 < ε ∧ t ∉ thin P ε := by
  have hx : ∀ {ε : ℝ}, ε ≤ 1 / (2 * (|t.down.1.1 0| + 1)) → ¬1 ≤ ε * |t.down.1.1 0| := by
    intro ε h
    have h0 := abs_nonneg (t.down.1.1 0)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hx0 : 0 < 1 / (2 * (|t.down.1.1 0| + 1)) := by positivity
  rcases mem_points_iff.1 t.down.2 with ⟨h0, h1, -⟩ | ⟨j, h0, ⟨h1, h2⟩, hz⟩
  · obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (lt_min h0 (sub_pos.2 h1)) hx0)
    rw [lt_min_iff, lt_min_iff] at hε'
    refine ⟨ε, hε, ?_⟩
    rintro (h | h | ⟨-, h, -⟩ | ⟨i, -, h, -⟩)
    · linarith [hε'.1.2]
    · exact hx hε'.2.le h
    · exact h.not_gt hε'.1.1
    · exact h.not_gt hε'.1.1
  · obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (lt_min h1 (sub_pos.2 h2)) hx0)
    rw [lt_min_iff, lt_min_iff] at hε'
    refine ⟨ε, hε, ?_⟩
    rintro (h | h | ⟨h, -, h'⟩ | ⟨i, hz', -, h3, h4, h5⟩)
    · linarith [hε'.1.2]
    · exact hx hε'.2.le h
    · obtain ⟨e, -, -, he⟩ := exists_foot (by linarith) h1.le h2.le
      have he := abs_lt.1 (he h1 h2)
      rcases h' (P.toEquiv e) with h' | h' <;> linarith [he.1, he.2]
    · have hij : i = j := by
        rcases h0.lt_or_eq with h | h
        · rw [min_eq_left h0, hz] at hz'
          have := mul_right_cancel₀ h.ne hz'
          exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel this.symm))
        · obtain ⟨e, rfl, he, -⟩ := exists_foot (by linarith) h3 h4
          obtain ⟨e', rfl, -, he'⟩ := exists_foot (by linarith) h1.le h2.le
          have he := abs_le.1 he
          have he' := abs_lt.1 (he' h1 h2)
          have k1 : ((P.toEquiv e : ℕ) : ℝ) < (P.toEquiv e' : ℕ) + 1 := by linarith [he.1, he'.2]
          have k2 : ((P.toEquiv e' : ℕ) : ℝ) < (P.toEquiv e : ℕ) + 1 := by linarith [he.2, he'.1]
          have k1 : (P.toEquiv e : ℕ) < (P.toEquiv e' : ℕ) + 1 := by exact_mod_cast k1
          have k2 : (P.toEquiv e' : ℕ) < (P.toEquiv e : ℕ) + 1 := by exact_mod_cast k2
          rw [P.toEquiv.injective (Fin.ext (by omega) : P.toEquiv e = P.toEquiv e')]
      subst hij
      rcases h5 with h5 | h5 <;> linarith [hε'.1.1, hε'.1.2]

/-- **The thin part leaves every compact set.** -/
theorem exists_disjoint_thin {Q : Set (GluingPattern.Carrier.{0} P)} (hQ : IsCompact Q) :
    ∃ ε, 0 < ε ∧ Disjoint (thin P ε) Q := by
  obtain ⟨⟨ε, hε⟩, h⟩ := hQ.elim_directed_family_closed (fun ε : Ioi (0 : ℝ) => thin P ε)
    (fun ε => isClosed_thin _) (eq_empty_iff_forall_notMem.2 fun t ht => by
      obtain ⟨ε, hε, h⟩ := exists_notMem_thin t
      exact h (mem_iInter.1 ht.2 ⟨ε, hε⟩)) fun ε ε' =>
        ⟨⟨min ε ε', mem_Ioi.2 (lt_min ε.2 ε'.2)⟩, thin_mono (min_le_left _ _),
          thin_mono (min_le_right _ _)⟩
  exact ⟨ε, hε, disjoint_iff_inter_eq_empty.2 (by rwa [inter_comm])⟩

/-- The map of a part of the plane to the part of the surface over it. -/
def plateMap {l : ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ q ∈ C, (q, l * min (q 1) 0) ∈ GluingPattern.points P) :
    C(C, GluingPattern.Carrier.{0} P) :=
  ⟨fun q => ULift.up ⟨(q.1, l * min (q.1 1) 0), h q q.2⟩,
    continuous_uliftUp.comp (Continuous.subtype_mk (by fun_prop) _)⟩

theorem range_plateMap {l : ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ q ∈ C, (q, l * min (q 1) 0) ∈ GluingPattern.points P) :
    range (plateMap h) = plate P l C := by
  ext t
  refine ⟨?_, fun ht => ⟨⟨t.down.1.1, ht.1⟩, ULift.ext _ _ (Subtype.ext (Prod.ext rfl ht.2.symm))⟩⟩
  rintro ⟨q, rfl⟩
  exact ⟨q.2, rfl⟩

theorem isPreconnected_plate {l : ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPreconnected C)
    (h : ∀ q ∈ C, (q, l * min (q 1) 0) ∈ GluingPattern.points P) :
    IsPreconnected (plate P l C) := by
  have := isPreconnected_iff_preconnectedSpace.1 hC
  exact range_plateMap h ▸ isPreconnected_range (plateMap h).continuous

theorem isCompact_plate {l : ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    (h : ∀ q ∈ C, (q, l * min (q 1) 0) ∈ GluingPattern.points P) :
    IsCompact (plate P l C) := by
  have := isCompact_iff_compactSpace.1 hC
  exact range_plateMap h ▸ isCompact_range (plateMap h).continuous

/-- A set whose points are joined to a convex part by segments is connected. -/
theorem isPreconnected_of_segment {A C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (hCA : C ⊆ A) (h : ∀ q ∈ A, ∃ q' ∈ C, segment ℝ q q' ⊆ A) : IsPreconnected A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact isPreconnected_empty
  · obtain ⟨c, hc, -⟩ := h q₀ hq₀
    refine isPreconnected_of_forall c fun q hq => ?_
    obtain ⟨q', hq', hs⟩ := h q hq
    exact ⟨C ∪ segment ℝ q q', union_subset hCA hs, Or.inl hc, Or.inr (left_mem_segment ℝ _ _),
      hC.isPreconnected.union q' hq' (right_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected⟩

theorem convex_lt (a b c : ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | a * q 0 + b * q 1 < c} :=
  convex_halfSpace_lt (IsLinearMap.mk (fun _ _ => by simp; ring) fun _ _ => by simp; ring) c

theorem convex_le (a b c : ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | a * q 0 + b * q 1 ≤ c} :=
  convex_halfSpace_le (IsLinearMap.mk (fun _ _ => by simp; ring) fun _ _ => by simp; ring) c

theorem mem_vertical {q x : EuclideanSpace ℝ (Fin 2)} {y : ℝ}
    (hx : x ∈ segment ℝ q !₂[q 0, y]) : x 0 = q 0 ∧ x 1 ∈ uIcc (q 1) y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  refine ⟨?_, segment_eq_uIcc (q 1) y ▸ ⟨a, b, ha, hb, hab, by simp⟩⟩
  simp [← add_mul, hab]

theorem isPreconnected_top {ε : ℝ} (hε : 0 < ε) (h1 : ε < 1) :
    IsPreconnected {q : EuclideanSpace ℝ (Fin 2) |
      0 < q 1 ∧ q 1 < 1 ∧ (1 - ε < q 1 ∨ 1 < ε * |q 0|)} := by
  refine isPreconnected_of_segment ((convex_lt 0 1 1).inter (convex_lt 0 (-1) (ε - 1)))
    (fun q hq => ?_) fun q hq => ?_
  · have h2 : 0 * q 0 + 1 * q 1 < 1 := hq.1
    have h3 : 0 * q 0 + -1 * q 1 < ε - 1 := hq.2
    exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · rcases hq.2.2 with h | h
    · refine ⟨q, ⟨show 0 * q 0 + 1 * q 1 < 1 by linarith [hq.2.1],
        show 0 * q 0 + -1 * q 1 < ε - 1 by linarith⟩, ?_⟩
      rw [segment_same]
      exact singleton_subset_iff.2 hq
    · refine ⟨!₂[q 0, 1 - ε / 2], ⟨show 0 * q 0 + 1 * (1 - ε / 2) < 1 by linarith,
        show 0 * q 0 + -1 * (1 - ε / 2) < ε - 1 by linarith⟩, fun x hx => ?_⟩
      obtain ⟨h0, h2⟩ := mem_vertical hx
      rw [mem_uIcc] at h2
      refine ⟨?_, ?_, Or.inr (by rwa [h0])⟩ <;> rcases h2 with h2 | h2 <;> linarith [hq.1, hq.2.1]

/-- A side of a band, without the strip above a small height, is connected. -/
theorem isPreconnected_side (i : Fin n) {a b c : ℝ} (ha : -1 ≤ a) (hc : 0 ≤ c) :
    IsPreconnected {q : EuclideanSpace ℝ (Fin 2) |
      q 1 < c ∧ a < depth P i q ∧ depth P i q < b} := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (P.toEquiv (.inl i) : ℕ) + (P.toEquiv (.inr i) : ℕ) + 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (P.toEquiv (.inr i) : ℕ) - (P.toEquiv (.inl i) : ℕ) - 1 / 2 :=
    ⟨_, rfl⟩
  have hd : ∀ q, depth P i q = max (|2 * q 0 - m| - w) (-1 - q 1) := fun q => by rw [depth, hm, hw]
  simp only [hd]
  refine isPreconnected_of_segment (((convex_lt 0 1 (-1 - a)).inter
    (convex_lt 0 (-1) (b + 1))).inter ((convex_le 2 1 (m + w - 1)).inter
      (convex_le (-2) 1 (w - m - 1)))) (fun q hq => ?_) fun q hq => ?_
  · have h1 : 0 * q 0 + 1 * q 1 < -1 - a := hq.1.1
    have h2 : 0 * q 0 + -1 * q 1 < b + 1 := hq.1.2
    have h3 : 2 * q 0 + 1 * q 1 ≤ m + w - 1 := hq.2.1
    have h4 : -2 * q 0 + 1 * q 1 ≤ w - m - 1 := hq.2.2
    have h5 : max (|2 * q 0 - m| - w) (-1 - q 1) = -1 - q 1 := max_eq_right (by
      rw [sub_le_iff_le_add, abs_le]
      constructor <;> linarith)
    show _ ∧ _ ∧ _
    rw [h5]
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨s, hs⟩ : ∃ s, s = max (|2 * q 0 - m| - w) (-1 - q 1) := ⟨_, rfl⟩
    have h1 : |2 * q 0 - m| - w ≤ s := hs ▸ le_max_left _ _
    have h2 : -1 - q 1 ≤ s := hs ▸ le_max_right _ _
    obtain ⟨hq1, hq2, hq3⟩ : q 1 < c ∧ a < s ∧ s < b := hs ▸ hq
    have h1' := abs_le.1 (sub_le_iff_le_add.1 h1)
    refine ⟨!₂[q 0, -1 - s], ⟨⟨show 0 * q 0 + 1 * (-1 - s) < -1 - a by linarith,
      show 0 * q 0 + -1 * (-1 - s) < b + 1 by linarith⟩,
        show 2 * q 0 + 1 * (-1 - s) ≤ m + w - 1 by linarith,
        show -2 * q 0 + 1 * (-1 - s) ≤ w - m - 1 by linarith⟩, fun x hx => ?_⟩
    obtain ⟨h3, h4⟩ := mem_vertical hx
    rw [uIcc_of_ge (by linarith)] at h4
    have h5 : max (|2 * x 0 - m| - w) (-1 - x 1) = s := by
      rw [h3]
      refine le_antisymm (max_le h1 (by linarith [h4.1])) ?_
      rcases max_choice (|2 * q 0 - m| - w) (-1 - q 1) with h | h
      · exact (hs.trans h).le.trans (le_max_left _ _)
      · exact le_trans (by linarith [h4.2, hs.trans h]) (le_max_right _ _)
    show _ ∧ _ ∧ _
    rw [h5]
    exact ⟨by linarith [h4.2], hq2, hq3⟩

theorem isCompact_box (a b : ℝ) :
    IsCompact {q : EuclideanSpace ℝ (Fin 2) | |q 0| ≤ a ∧ |q 1| ≤ b} := by
  have h : {q : EuclideanSpace ℝ (Fin 2) | |q 0| ≤ a ∧ |q 1| ≤ b} =
      (fun p : ℝ × ℝ => !₂[p.1, p.2]) '' (Icc (-a) a ×ˢ Icc (-b) b) := by
    ext q
    refine ⟨fun hq => ⟨(q 0, q 1), ⟨abs_le.1 hq.1, abs_le.1 hq.2⟩, PiLp.ext fun j => ?_⟩, ?_⟩
    · fin_cases j <;> rfl
    · rintro ⟨p, hp, rfl⟩
      exact ⟨abs_le.2 hp.1, abs_le.2 hp.2⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-- The part of the plane under a piece of the surface near its ends: the upper edge of the strip,
the gaps between the feet, and the two sides of the bands. -/
def endSet (P : Surface.GluingPattern n) (ε : ℝ) :
    Option (Fin (2 * n + 1) ⊕ Fin n × Bool) → Set (EuclideanSpace ℝ (Fin 2))
  | none => {q | 0 < q 1 ∧ q 1 < 1 ∧ (1 - ε < q 1 ∨ 1 < ε * |q 0|)}
  | some (.inl g) => {q | (0 < q 1 ∧ q 1 < ε) ∧
      (∀ k : Fin (2 * n), (k : ℕ) < g → ((k : ℕ) : ℝ) + 3 / 4 ≤ q 0) ∧
        ∀ k : Fin (2 * n), (g : ℕ) ≤ k → q 0 ≤ (k : ℕ) + 1 / 4}
  | some (.inr (i, b)) => {q | q 1 < ε ∧ bif b then 1 - ε < depth P i q ∧ depth P i q < 1 else
      0 < depth P i q ∧ depth P i q < ε}

/-- The slope of the sheet of a piece of the surface near its ends. -/
def endSlope : Option (Fin (2 * n + 1) ⊕ Fin n × Bool) → ℝ
  | some (.inr (i, _)) => (i : ℕ) + 1
  | _ => 0

theorem mem_points_of_mem_endSet {ε : ℝ} (hε : ε < 1 / 2)
    (p : Option (Fin (2 * n + 1) ⊕ Fin n × Bool)) :
    ∀ q ∈ endSet P ε p, (q, endSlope p * min (q 1) 0) ∈ GluingPattern.points P := by
  rcases p with _ | g | ⟨i, b⟩ <;> intro q hq
  · exact Or.inl ⟨hq.1, hq.2.1, by simp [endSlope]⟩
  · exact Or.inl ⟨hq.1.1, by linarith [hq.1.2], by simp [endSlope]⟩
  · refine Or.inr ⟨i, (mem_band_iff_depth (by linarith [hq.1])).2 ?_, rfl⟩
    cases b
    · exact ⟨hq.2.1, by linarith [hq.2.2]⟩
    · exact ⟨by linarith [hq.2.1], hq.2.2⟩

theorem endSet_mono {ε ε' : ℝ} (h : ε ≤ ε') (p : Option (Fin (2 * n + 1) ⊕ Fin n × Bool)) :
    endSet P ε p ⊆ endSet P ε' p := by
  rcases p with _ | g | ⟨i, b⟩ <;> intro q hq
  · exact ⟨hq.1, hq.2.1, hq.2.2.imp (fun h' => by linarith) fun h' =>
      h'.trans_le (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩
  · exact ⟨⟨hq.1.1, hq.1.2.trans_le h⟩, hq.2⟩
  · refine ⟨hq.1.trans_le h, ?_⟩
    cases b
    · exact ⟨hq.2.1, hq.2.2.trans_le h⟩
    · exact ⟨by linarith [hq.2.1], hq.2.2⟩

theorem isPreconnected_endSet {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
    (p : Option (Fin (2 * n + 1) ⊕ Fin n × Bool)) : IsPreconnected (endSet P ε p) := by
  rcases p with _ | g | ⟨i, b⟩
  · exact isPreconnected_top h0 (by linarith)
  · refine Convex.isPreconnected ?_
    have hlin : ∀ j : Fin 2, IsLinearMap ℝ fun q : EuclideanSpace ℝ (Fin 2) => q j := fun j =>
      IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [endSet, ofPred_and, ofPred_forall]
    exact ((convex_halfSpace_gt (hlin 1) _).inter (convex_halfSpace_lt (hlin 1) _)).inter
      ((convex_iInter fun k => convex_iInter fun _ => convex_halfSpace_ge (hlin 0) _).inter
        (convex_iInter fun k => convex_iInter fun _ => convex_halfSpace_le (hlin 0) _))
  · cases b
    · exact isPreconnected_side i (by norm_num) h0.le
    · exact isPreconnected_side i (by linarith) h0.le

theorem nonempty_endSet {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
    (p : Option (Fin (2 * n + 1) ⊕ Fin n × Bool)) : (endSet P ε p).Nonempty := by
  rcases p with _ | g | ⟨i, b⟩
  · exact ⟨!₂[0, 1 - ε / 2], show 0 < 1 - ε / 2 by linarith, show 1 - ε / 2 < 1 by linarith,
      Or.inl (show 1 - ε < 1 - ε / 2 by linarith)⟩
  · refine ⟨!₂[(g : ℕ), ε / 2], ⟨half_pos h0, half_lt_self h0⟩, fun k hk => ?_, fun k hk => ?_⟩
    · have : ((k : ℕ) : ℝ) + 1 ≤ (g : ℕ) := by exact_mod_cast hk
      show ((k : ℕ) : ℝ) + 3 / 4 ≤ (g : ℕ)
      linarith
    · have : ((g : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk
      show ((g : ℕ) : ℝ) ≤ (k : ℕ) + 1 / 4
      linarith
  · have h := succ_le_foot (P := P) i
    have hd : ∀ s : ℝ, 0 < s → ∃ q : EuclideanSpace ℝ (Fin 2), q 1 = -1 - s ∧ depth P i q = s :=
      fun s hs => by
        refine ⟨!₂[((P.toEquiv (.inl i) : ℕ) + (P.toEquiv (.inr i) : ℕ) + 1) / 2, -1 - s], rfl, ?_⟩
        show max (|2 * (_ / 2) - _| - _) (-1 - (-1 - s)) = s
        rw [mul_div_cancel₀ _ two_ne_zero, sub_self, abs_zero, sub_sub_cancel]
        exact max_eq_right (by linarith)
    cases b
    · obtain ⟨q, h2, h3⟩ := hd (ε / 2) (half_pos h0)
      exact ⟨q, by linarith, by rw [h3]; exact half_pos h0, by rw [h3]; exact half_lt_self h0⟩
    · obtain ⟨q, h2, h3⟩ := hd (1 - ε / 2) (by linarith)
      exact ⟨q, by linarith, by rw [h3]; linarith, by rw [h3]; linarith⟩

theorem plate_endSet_subset_thin {ε : ℝ} (h1 : ε < 1 / 2)
    (p : Option (Fin (2 * n + 1) ⊕ Fin n × Bool)) :
    plate P (endSlope p) (endSet P ε p) ⊆ thin P ε := by
  rcases p with _ | g | ⟨i, b⟩ <;> rintro t ⟨ht, hz⟩
  · rcases ht.2.2 with h | h
    · exact Or.inl h.le
    · exact Or.inr (Or.inl h.le)
  · refine Or.inr (Or.inr (Or.inl ⟨ht.1.1.le, ht.1.2.le, fun k => ?_⟩))
    rcases lt_or_ge (k : ℕ) g with h | h
    exacts [Or.inr (ht.2.1 k h), Or.inl (ht.2.2 k h)]
  · refine Or.inr (Or.inr (Or.inr ⟨i, hz, ht.1.le, ?_⟩))
    cases b
    · exact ⟨ht.2.1.le, by linarith [ht.2.2], Or.inl ht.2.2.le⟩
    · exact ⟨by linarith [ht.2.1], ht.2.2.le, Or.inr ht.2.1.le⟩

/-- The surface is a compact set with the pieces near the ends. -/
theorem exists_isCompact_union {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    ∃ Q, IsCompact Q ∧ (⋃ p, plate P (endSlope p) (endSet P ε p)) ∪ Q = univ := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {q | ε * |q 0| ≤ 1 ∧ ε ≤ q 1 ∧ q 1 ≤ 1 - ε}
  let B : Fin n → Set (EuclideanSpace ℝ (Fin 2)) := fun i =>
    {q | q 1 ≤ ε ∧ ε ≤ depth P i q ∧ depth P i q ≤ 1 - ε}
  have hAc : IsClosed A :=
    (isClosed_le (f := fun q : EuclideanSpace ℝ (Fin 2) => ε * |q 0|) (by fun_prop)
      continuous_const).inter ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const))
  have hA : IsCompact (plate P 0 A) := by
    refine isCompact_plate ((isCompact_box (1 / ε) 1).of_isClosed_subset hAc fun q hq => ?_)
      fun q hq => Or.inl ⟨by linarith [hq.2.1], by linarith [hq.2.2], by simp⟩
    refine ⟨(le_div_iff₀' h0).2 hq.1, abs_le.2 ?_⟩
    constructor <;> linarith [hq.2.1, hq.2.2]
  have hB : ∀ i : Fin n, IsCompact (plate P ((i : ℕ) + 1) (B i)) := fun i => by
    refine isCompact_plate ((isCompact_box (2 * n + 1) 2).of_isClosed_subset
      ((isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const).inter
        ((isClosed_le continuous_const (continuous_depth i)).inter
          (isClosed_le (continuous_depth i) continuous_const))) fun q hq => ?_)
      fun q hq => Or.inr ⟨i, (mem_band_iff_depth (by linarith [hq.1])).2
        ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, rfl⟩
    have h2 : depth P i q ≤ 1 := by linarith [hq.2.2]
    rw [depth, max_le_iff, sub_le_iff_le_add, abs_le] at h2
    have h3 : (0 : ℝ) ≤ (P.toEquiv (.inl i) : ℕ) := Nat.cast_nonneg _
    have h4 : ((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (P.toEquiv (.inr i)).2
    exact ⟨abs_le.2 ⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩, abs_le.2 ⟨by linarith [h2.2],
      by linarith [hq.1]⟩⟩
  refine ⟨plate P 0 A ∪ ⋃ i : Fin n, plate P ((i : ℕ) + 1) (B i), hA.union (isCompact_iUnion hB),
    eq_univ_of_forall fun t => ?_⟩
  -- a point of a band
  have hband : ∀ i : Fin n, t.down.1.1 1 < ε → 0 < depth P i t.down.1.1 → depth P i t.down.1.1 < 1 →
      t.down.1.2 = ((i : ℕ) + 1 : ℝ) * min (t.down.1.1 1) 0 →
      t ∈ (⋃ p, plate P (endSlope p) (endSet P ε p)) ∪
        (plate P 0 A ∪ ⋃ i : Fin n, plate P ((i : ℕ) + 1) (B i)) := by
    intro i hy h2 h3 hz
    rcases lt_or_ge (depth P i t.down.1.1) ε with h4 | h4
    · exact Or.inl (mem_iUnion.2 ⟨some (.inr (i, false)), ⟨hy, h2, h4⟩, hz⟩)
    · rcases lt_or_ge (1 - ε) (depth P i t.down.1.1) with h5 | h5
      · exact Or.inl (mem_iUnion.2 ⟨some (.inr (i, true)), ⟨hy, h5, h3⟩, hz⟩)
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, ⟨hy.le, h4, h5⟩, hz⟩))
  rcases mem_points_iff.1 t.down.2 with ⟨h2, h3, hz⟩ | ⟨i, h2, ⟨h3, h4⟩, hz⟩
  · have hz' : ∀ l : ℝ, t.down.1.2 = l * min (t.down.1.1 1) 0 := fun l => by
      rw [hz, min_eq_right h2.le, mul_zero]
    by_cases h4 : 1 - ε < t.down.1.1 1 ∨ 1 < ε * |t.down.1.1 0|
    · exact Or.inl (mem_iUnion.2 ⟨none, ⟨h2, h3, h4⟩, hz' _⟩)
    · rw [not_or, not_lt, not_lt] at h4
      rcases le_or_gt ε (t.down.1.1 1) with h5 | h5
      · exact Or.inr (Or.inl ⟨⟨h4.2, h5, h4.1⟩, hz' _⟩)
      · by_cases h6 : ∃ i, 0 < depth P i t.down.1.1 ∧ depth P i t.down.1.1 < 1
        · obtain ⟨i, h6, h7⟩ := h6
          exact hband i h5 h6 h7 (hz' _)
        · -- in a gap between the feet
          have h7 : ∃ g, 2 * n ≤ g ∨ t.down.1.1 0 < g + 3 / 4 := ⟨2 * n, Or.inl le_rfl⟩
          classical
          refine Or.inl (mem_iUnion.2 ⟨some (.inl ⟨Nat.find h7, Nat.lt_succ_of_le
            (Nat.find_min' h7 (Or.inl le_rfl))⟩), ⟨⟨h2, h5⟩, fun k hk => ?_, fun k hk => ?_⟩,
              hz' _⟩)
          · have := Nat.find_min h7 hk
            rw [not_or, not_lt] at this
            exact this.2
          · have h8 : t.down.1.1 0 < (k : ℕ) + 3 / 4 := by
              rcases Nat.find_spec h7 with h8 | h8
              · exact absurd (h8.trans hk) (not_le.2 k.2)
              · have : ((Nat.find h7 : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk
                linarith
            by_contra h9
            rw [not_le] at h9
            refine h6 ⟨Sum.elim id id (P.toEquiv.symm k), (mem_band_iff_depth h3).1 ⟨by linarith,
              Or.inl ⟨h3, ?_⟩⟩⟩
            obtain ⟨i | i, rfl⟩ := P.toEquiv.surjective k
            · rw [Equiv.symm_apply_apply]
              exact Or.inl ⟨h9, h8⟩
            · rw [Equiv.symm_apply_apply]
              exact Or.inr ⟨h9, h8⟩
  · exact hband i (by linarith) h3 h4 (by rw [min_eq_left h2, hz])

/-- **The surface of a gluing pattern has finitely many ends**: outside large compact sets it
consists of a fixed number of connected pieces. -/
theorem exists_ends {n : ℕ} (P : Surface.GluingPattern n) :
    ∃ (N : ℕ) (B : Fin N → ℕ → Set (GluingPattern.Carrier.{0} P)),
      (∀ p, Antitone (B p)) ∧ (∀ p k, IsConnected (B p k)) ∧
      (∀ Q, IsCompact Q → ∃ k, ∀ p, Disjoint (B p k) Q) ∧
      ∀ k, ∃ Q, IsCompact Q ∧ (⋃ p, B p k) ∪ Q = univ := by
  have h0 : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 3) := fun k => by positivity
  have h1 : ∀ k : ℕ, 1 / ((k : ℝ) + 3) < 1 / 2 := fun k =>
    one_div_lt_one_div_of_lt two_pos (by linarith [k.cast_nonneg (α := ℝ)])
  let e := Fintype.equivFin (Option (Fin (2 * n + 1) ⊕ Fin n × Bool))
  refine ⟨_, fun p k => plate P (endSlope (e.symm p)) (endSet P (1 / ((k : ℝ) + 3)) (e.symm p)),
    fun p k l hkl t ht => ⟨endSet_mono (one_div_le_one_div_of_le (by positivity)
      (by simpa using hkl)) _ ht.1, ht.2⟩, fun p k => ?_, fun Q hQ => ?_, fun k => ?_⟩
  · obtain ⟨q, hq⟩ := nonempty_endSet (P := P) (h0 k) (h1 k) (e.symm p)
    exact ⟨⟨_, (range_plateMap (mem_points_of_mem_endSet (h1 k) _)).subset ⟨⟨q, hq⟩, rfl⟩⟩,
      isPreconnected_plate (isPreconnected_endSet (h0 k) (h1 k) _)
        (mem_points_of_mem_endSet (h1 k) _)⟩
  · obtain ⟨ε, hε, h⟩ := exists_disjoint_thin hQ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun p => h.mono_left ((plate_endSet_subset_thin (h1 k) _).trans (thin_mono ?_))⟩
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hk.le
  · obtain ⟨Q, hQ, h⟩ := exists_isCompact_union (P := P) (h0 k) (h1 k)
    refine ⟨Q, hQ, ?_⟩
    rw [← h, ← e.symm.surjective.iUnion_comp]

end DefectTQFT.AGS
