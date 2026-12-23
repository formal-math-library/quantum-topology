/-
The thin families of the surgery triangle approach the cores, the meridian and the longitude.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles

/-!
# The coarse picture of the surgery triangle

The cores, the meridian and the longitude make the coarse picture.  The circles of the middle and
of the third family lie in the thin bands and in the thin cross, so that they miss any given
compact set off the coarse picture as soon as they are thin enough.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.coarseSystem`: the cores, the meridian and the longitude.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.circleSet_coarseSystem` and its companions: the points of
  the families.
* `FloerAnalysis.Surgery.TriangleFrame.exists_disjoint_thin`: thin families miss compact sets off
  the coarse picture.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

/-- The points of a system extended by one circle. -/
theorem circleSet_snoc {X : Type*} {n : ℕ} (c : Fin n → Circle → X) (γ : Circle → X) :
    circleSet (Fin.snoc (α := fun _ => Circle → X) c γ) = (⋃ i, range (c i)) ∪ range γ := by
  ext x
  simp only [circleSet, mem_iUnion, mem_union, Fin.exists_fin_succ', Fin.snoc_last,
    Fin.snoc_castSucc]

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The cores, the meridian and the longitude. -/
def coarseSystem : Fin (t + 1 + 1) → Circle → S :=
  Fin.snoc (α := fun _ => Circle → S) F.meridianSystem (graphCircle F.longitudeChart 0)

/-- The points of a graph in a tunnel. -/
theorem range_band_graph (i : Fin t) {h : ℝ → ℝ} (hper : Periodic h (2 * Real.pi)) :
    range (graphCircle (F.band i) h) = range fun s => F.band i (s, h s) :=
  range_graphCircle ((F.isBand i).periodic_graph hper)

/-- The points of a graph over the longitude. -/
theorem range_longitude_graph {h : ℝ → ℝ} (hh : ∀ u : ℝ, ∃ m : ℤ, h (u + 1) = h u + m) :
    range (graphCircle F.longitudeChart fun s => h (s / (2 * Real.pi))) =
      range fun u => F.torus (u, h u) := by
  rw [range_graphCircle (F.periodic_longitudeChart hh)]
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨s / (2 * Real.pi), rfl⟩)
    (range_subset_iff.2 fun u => ⟨u * (2 * Real.pi), ?_⟩)
  simp [longitudeChart, Real.two_pi_pos.ne']

/-- The meridian repeats with the period. -/
theorem periodic_meridianChart :
    Periodic (fun s => F.meridianChart (s, (0 : ℝ → ℝ) s)) (2 * Real.pi) := fun s => by
  simp only [meridianChart, Pi.zero_apply, add_div, div_self Real.two_pi_pos.ne']
  simpa using F.torus_periodic ((0 : ℝ), s / (2 * Real.pi)) 0 1

/-- The points of the meridian. -/
theorem range_meridian :
    range (graphCircle F.meridianChart 0) = range fun v => F.torus (0, v) := by
  rw [range_graphCircle F.periodic_meridianChart]
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨s / (2 * Real.pi), rfl⟩)
    (range_subset_iff.2 fun u => ⟨u * (2 * Real.pi), ?_⟩)
  simp [meridianChart, Real.two_pi_pos.ne']

/-- The points of the longitude. -/
theorem range_longitude :
    range (graphCircle F.longitudeChart 0) = range fun u => F.torus (u, 0) :=
  F.range_longitude_graph (h := fun _ => 0) fun _ => ⟨0, by simp⟩

/-- The points of the cores and the meridian. -/
theorem circleSet_meridianSystem :
    circleSet F.meridianSystem =
      (⋃ i, range fun s => F.band i (s, 0)) ∪ range fun v => F.torus (0, v) := by
  rw [meridianSystem, circleSet_snoc, range_meridian]
  exact congrArg (· ∪ _) (iUnion_congr fun i => F.range_band_graph i (h := 0) fun _ => rfl)

/-- The points of the cores and the longitude. -/
theorem circleSet_coreLongitude :
    circleSet F.coreLongitude =
      (⋃ i, range fun s => F.band i (s, 0)) ∪ range fun u => F.torus (u, 0) := by
  rw [coreLongitude, circleSet_snoc, range_longitude]
  exact congrArg (· ∪ _) (iUnion_congr fun i => F.range_band_graph i (h := 0) fun _ => rfl)

/-- The points of the coarse picture are those of its two families. -/
theorem circleSet_coarseSystem :
    circleSet F.coarseSystem = circleSet F.meridianSystem ∪ circleSet F.coreLongitude := by
  rw [coarseSystem, circleSet_snoc, show (⋃ i, range (F.meridianSystem i)) =
    circleSet F.meridianSystem from rfl, circleSet_meridianSystem, circleSet_coreLongitude,
    range_longitude]
  ext x
  simp only [mem_union]
  tauto

/-- The points of the middle family. -/
theorem circleSet_middleSystem {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    circleSet (F.middleSystem hε hε') = (⋃ i, range fun s => F.band i (s, ε * Real.sin s)) ∪
      range fun u => F.torus (u, diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
        (3 / 10) u) := by
  rw [middleSystem, circleSet_snoc, F.range_longitude_graph fun u => ⟨-1, by
    have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u 1
    push_cast at this ⊢
    linarith⟩]
  exact congrArg (· ∪ _) (iUnion_congr fun i => F.range_band_graph i fun s => by simp)

/-- The points of the third family. -/
theorem circleSet_longitudeSystem (ε : ℝ) :
    circleSet (F.longitudeSystem ε) =
      (⋃ i, range fun s => F.band i (s, 2 * ε * Real.sin (s - Real.pi / 3))) ∪
        range fun u => F.torus (u, 0) := by
  rw [longitudeSystem, circleSet_snoc, range_longitude]
  exact congrArg (· ∪ _) (iUnion_congr fun i => F.range_band_graph i fun s => by
    rw [show s + 2 * Real.pi - Real.pi / 3 = s - Real.pi / 3 + 2 * Real.pi by ring,
      Real.sin_add_two_pi])

/-- The middle family lies in the bands of width `ε` and in the cross of width `2 ε`. -/
theorem middleSystem_subset {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    circleSet (F.middleSystem hε hε') ⊆
      (⋃ i, F.band i '' {p | |p.2| ≤ 2 * ε}) ∪ F.torus '' cross (2 * ε) := by
  rw [circleSet_middleSystem]
  refine union_subset_union (iUnion_mono fun i => range_subset_iff.2 fun s => ⟨(s, _), ?_, rfl⟩)
    (range_subset_iff.2 fun u => ⟨_, diagonalHeight_mem_cross _ _ hε hε' (by norm_num)
      (by norm_num) (by linarith) u, rfl⟩)
  show |ε * Real.sin s| ≤ 2 * ε
  rw [abs_mul, abs_of_pos hε]
  nlinarith [Real.abs_sin_le_one s, abs_nonneg (Real.sin s)]

/-- The third family lies in the bands of width `2 ε` and in the cross of width `2 ε`. -/
theorem longitudeSystem_subset {ε : ℝ} (hε : 0 < ε) :
    circleSet (F.longitudeSystem ε) ⊆
      (⋃ i, F.band i '' {p | |p.2| ≤ 2 * ε}) ∪ F.torus '' cross (2 * ε) := by
  rw [circleSet_longitudeSystem]
  refine union_subset_union (iUnion_mono fun i => range_subset_iff.2 fun s => ⟨(s, _), ?_, rfl⟩)
    (range_subset_iff.2 fun u => ⟨(u, 0), mem_cross.2 (Or.inr ⟨0, by simp [hε]⟩), rfl⟩)
  show |2 * ε * Real.sin (s - Real.pi / 3)| ≤ 2 * ε
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)]
  nlinarith [Real.abs_sin_le_one (s - Real.pi / 3), abs_nonneg (Real.sin (s - Real.pi / 3))]

/-- **Thin families miss compact sets.**  A compact set off the coarse picture is missed by the
thin bands and the thin cross. -/
theorem exists_disjoint_thin [T2Space S] {C : Set S} (hC : IsCompact C)
    (hCA : Disjoint C (circleSet F.coarseSystem)) :
    ∃ δ > 0, δ < F.radius ∧ δ < 1 ∧
      Disjoint C ((⋃ i, F.band i '' {p | |p.2| ≤ δ}) ∪ F.torus '' cross δ) := by
  rw [circleSet_coarseSystem, circleSet_meridianSystem, circleSet_coreLongitude] at hCA
  simp only [disjoint_union_right, disjoint_iUnion_right] at hCA
  obtain ⟨⟨hcore, hmer⟩, -, hlon⟩ := hCA
  have hband : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℝ, |p.2| ≤ δ → F.band i p ∉ C := by
    intro i
    set P : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc (-1) 1 ∩ F.band i ⁻¹' C with hP
    have hPc : IsCompact P := (isCompact_Icc.prod isCompact_Icc).inter_right
      (hC.isClosed.preimage (F.isBand i).contMDiff.continuous)
    obtain ⟨m, hm, hmP⟩ := hPc.exists_forall_le' (f := fun p : ℝ × ℝ => |p.2|)
      continuous_snd.abs.continuousOn (a := 0) fun p hp => abs_pos.2 fun h0 =>
        disjoint_left.1 (hcore i) hp.2 ⟨p.1, by simp only [← h0]⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min hm one_pos)] with δ hδ p hp hpC
    obtain ⟨y, hy, hys⟩ := Periodic.exists_mem_Ico₀ (f := fun s => F.band i (s, p.2))
      (fun s => (F.isBand i).periodic s p.2) Real.two_pi_pos p.1
    have h1 : δ < 1 := hδ.2.trans_le (min_le_right _ _)
    refine (hδ.2.trans_le (min_le_left _ _)).not_ge ((hmP (y, p.2) ⟨⟨Ico_subset_Icc_self hy,
      ?_⟩, ?_⟩).trans hp)
    · exact ⟨by linarith [(abs_le.1 hp).1], by linarith [(abs_le.1 hp).2]⟩
    · show F.band i (y, p.2) ∈ C
      rw [← hys]
      exact hpC
  have htorus : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ cross δ, F.torus x ∉ C := by
    set r := F.radius / 2 with hr
    have hr0 : 0 < r := half_pos F.radius_pos
    set R : Set (ℝ × ℝ) := Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-(1 / 2)) (1 / 2) ∩
      {x | min |x.1| |x.2| ≤ r} with hR
    have hRc : IsCompact R := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.abs.min continuous_snd.abs) continuous_const)
    have hcont : ContinuousOn F.torus R := fun x hx =>
      (F.torus_isLocalDiffeomorphAt x (mem_cross.2 (by
        rcases min_le_iff.1 (show min |x.1| |x.2| ≤ r from hx.2) with h | h
        · exact Or.inl ⟨0, by simp; linarith [F.radius_pos]⟩
        · exact Or.inr ⟨0, by simp; linarith [F.radius_pos]⟩))).contMDiffAt.continuousAt
        |>.continuousWithinAt
    have hQc : IsCompact (R ∩ F.torus ⁻¹' C) :=
      hRc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hRc.isClosed hC.isClosed)
        inter_subset_left
    obtain ⟨m, hm, hmP⟩ := hQc.exists_forall_le' (f := fun x : ℝ × ℝ => min |x.1| |x.2|)
      (continuous_fst.abs.min continuous_snd.abs).continuousOn (a := 0) fun x hx => by
      refine lt_min (abs_pos.2 fun h0 => ?_) (abs_pos.2 fun h0 => ?_)
      · exact disjoint_left.1 hmer hx.2 ⟨x.2, by simp only [← h0]⟩
      · exact disjoint_left.1 hlon hx.2 ⟨x.1, by simp only [← h0]⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min hm hr0)] with δ hδ x hx hxC
    have he : F.torus (x.1 - round x.1, x.2 - round x.2) = F.torus x := by
      simpa [sub_eq_add_neg] using F.torus_periodic x (-round x.1) (-round x.2)
    have hlt : min |x.1 - round x.1| |x.2 - round x.2| < δ := by
      rcases mem_cross.1 hx with ⟨m', h⟩ | ⟨m', h⟩
      · exact (min_le_left _ _).trans_lt ((round_le x.1 m').trans_lt h)
      · exact (min_le_right _ _).trans_lt ((round_le x.2 m').trans_lt h)
    refine (hlt.trans (hδ.2.trans_le (min_le_left _ _))).not_ge
      (hmP (x.1 - round x.1, x.2 - round x.2)
      ⟨⟨⟨abs_le.1 (abs_sub_round _), abs_le.1 (abs_sub_round _)⟩, ?_⟩, ?_⟩)
    · exact (hlt.trans (hδ.2.trans_le (min_le_right _ _))).le
    · rwa [mem_preimage, he]
  obtain ⟨δ, hb, ht, hδ⟩ := (Filter.eventually_all.2 hband |>.and (htorus.and
    (Ioo_mem_nhdsGT (lt_min F.radius_pos one_pos)))).exists
  refine ⟨δ, hδ.1, hδ.2.trans_le (min_le_left _ _), hδ.2.trans_le (min_le_right _ _), ?_⟩
  rw [disjoint_left]
  rintro x hxC (h | ⟨y, hy, rfl⟩)
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    exact hb i p hp hxC
  · exact ht y hy hxC

end TriangleFrame

end FloerAnalysis.Surgery
