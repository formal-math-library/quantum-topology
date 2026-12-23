/-
The two sides of the disc of a cut in a tetrahedron of a target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings

/-!
# Sides of a cut of a target

The weight of a point on the labels that are not crossed with a label is one half on the surface
and, where the open bands leave a point, at least five eighths or at most three eighths.  So what
is left of a tetrahedron is covered by convex sides, one for each corner, and two points left on a
segment that stays left are on one side.

## Main definitions

* `LowDimensionalTopology.Tower.sideWeight`: the weight on the labels not marked with a label.
* `LowDimensionalTopology.Tower.cornerSide`: the side of a corner.

## Main results

* `LowDimensionalTopology.Tower.IsTargetCut.exists_cornerSide`: the sides cover what is left.
* `LowDimensionalTopology.Tower.IsTargetCut.mem_cornerSide_of_forall`: a segment stays on one side.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

open Classical in
/-- The weight on the labels not marked with a label. -/
def sideWeight {N : ℕ} (X : Fin N → Fin N → Prop) (i : Fin N) : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k, if X i k then 0 else LinearMap.proj k

open Classical in
/-- The side weight of a placed point. -/
theorem sideWeight_placeMap {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N}
    (X : Fin N → Fin N → Prop) (i : Fin N) (t : τ) (w : Fin 4 → ℝ) :
    sideWeight X i (placeMap V t w) = ∑ b, if X i (V t b) then 0 else w b := by
  have h : placeMap V t w = ∑ b, w b • Pi.single (V t b) (1 : ℝ) := by simp [placeMap]
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, sideWeight, LinearMap.sum_apply, Finset.sum_eq_single (V t b)]
  · split_ifs <;> simp
  · intro k _ hk
    split_ifs <;> simp [hk]
  · simp

/-- The side of a corner in what the bands leave of a tetrahedron. -/
def cornerSide {τ : Type} {N : ℕ} (V : τ → Fin 4 → Fin N) (y : τ × Fin 10 → ℕ) (t : τ)
    (a : Fin 4) : Set (Fin N → ℝ) :=
  placeMap V t '' stdSimplex ℝ (Fin 4) ∩ {z | 5 / 8 ≤ sideWeight (IsCrossed V y) (V t a) z}

/-- A side is convex. -/
theorem convex_cornerSide {τ : Type} {N : ℕ} (V : τ → Fin 4 → Fin N) (y : τ × Fin 10 → ℕ) (t : τ)
    (a : Fin 4) : Convex ℝ (cornerSide V y t a) :=
  ((convex_stdSimplex ℝ _).linear_image _).inter
    (convex_halfSpace_ge (sideWeight _ _).isLinear _)

namespace IsTargetCut

variable {s j : ℕ} {d : ℕ × List (List ℕ)}
  {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsTargetCut s j d V y)
  {t : Fin (tetraList d).length} {a b : Fin 4} {w : Fin 4 → ℝ}
include hy

/-- The side weights of two corners on one side, or on two. -/
theorem sideWeight_rel (hd : IsTetrahedronList d) (hw : w ∈ stdSimplex ℝ (Fin 4)) :
    (¬IsCrossed V y (V t a) (V t b) → sideWeight (IsCrossed V y) (V t a) (placeMap V t w) =
      sideWeight (IsCrossed V y) (V t b) (placeMap V t w)) ∧
    (IsCrossed V y (V t a) (V t b) → sideWeight (IsCrossed V y) (V t a) (placeMap V t w) +
      sideWeight (IsCrossed V y) (V t b) (placeMap V t w) = 1) := by
  classical
  have h : ∀ c, (IsCrossed V y (V t a) (V t c) ↔
      (IsCrossed V y (V t a) (V t b) ↔ ¬IsCrossed V y (V t b) (V t c))) := fun c =>
    (hy.isMarking hd).even ((listFace_iff_exists hd hy.label).2
      ⟨t, mem_range_self _, mem_range_self _, mem_range_self _⟩)
  simp only [sideWeight_placeMap]
  refine ⟨fun hab => Finset.sum_congr rfl fun c _ => ?_, fun hab => ?_⟩
  · have := h c
    split_ifs <;> tauto
  · rw [← Finset.sum_add_distrib, ← hw.2]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := h c
    split_ifs with h₁ h₂ h₂
    · exact absurd ((this.1 h₁).1 hab) (not_not.2 h₂)
    · simp
    · simp
    · exact absurd (this.2 (iff_of_true hab h₂)) h₁

/-- The side weight at a disc. -/
theorem sideWeight_disc {k : Fin 7} (hk : y (t, k.castLE (by norm_num)) ≠ 0) (a : Fin 4)
    (w : Fin 4 → ℝ) : sideWeight (IsCrossed V y) (V t a) (placeMap V t w) =
      if a ∈ separatedCorners k then ∑ b ∈ separatedCorners k, w b
      else ∑ b ∈ (separatedCorners k)ᶜ, w b := by
  classical
  rw [sideWeight_placeMap]
  simp only [hy.isCrossed_disc_iff hk]
  split_ifs with ha <;> rw [← Finset.sum_filter_not_add_sum_filter Finset.univ
    (· ∈ separatedCorners k)] <;> simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  · rw [show (separatedCorners k) = Finset.univ.filter fun b => ¬(a ∈ separatedCorners k ↔
      b ∉ separatedCorners k) by ext b; simp [ha]]
    simp [Finset.filter_filter, ha]
  · rw [show (separatedCorners k)ᶜ = Finset.univ.filter fun b => ¬(a ∈ separatedCorners k ↔
      b ∉ separatedCorners k) by ext b; simp [ha]]
    simp [Finset.filter_filter, ha]

omit hy in
/-- The level of a band at a point on a side. -/
theorem abs_two_mul_sub_one_lt_iff (c : ℝ) : |2 * c - 1| < 1 / 4 ↔ 3 / 8 < c ∧ c < 5 / 8 := by
  rw [abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The band of half width one quarter at a disc. -/
theorem mem_band_iff {k : Fin 7} (hk : y (t, k.castLE (by norm_num)) ≠ 0)
    (w : stdSimplex ℝ (Fin 4)) : w ∈ flatBand y t {r | |r| < 1 / 4} ↔
      3 / 8 < ∑ b ∈ (separatedCorners k)ᶜ, w.1 b ∧
        ∑ b ∈ (separatedCorners k)ᶜ, w.1 b < 5 / 8 := by
  rw [← abs_two_mul_sub_one_lt_iff, ← hy.discLevel_eq hk]
  change _ ↔ |discLevel y t k ⇑w - 1| < 1 / 4
  constructor
  · rintro ⟨k', i, hi, h⟩
    obtain rfl := hy.eq_of_ne_zero hk (Nat.ne_zero_of_lt hi)
    obtain rfl : i = 0 := by have := hy.eq_one hk; omega
    simpa using h
  · exact fun h => ⟨k, 0, Nat.pos_of_ne_zero hk, by simpa using h⟩

/-- Without a disc all weight is on the side of a corner. -/
theorem sideWeight_eq_one (hw : w ∈ stdSimplex ℝ (Fin 4))
    (h : ¬∃ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0) :
    sideWeight (IsCrossed V y) (V t a) (placeMap V t w) = 1 := by
  classical
  rw [sideWeight_placeMap, ← hw.2]
  exact Finset.sum_congr rfl fun b _ => if_neg fun hc =>
    h ((hy.isCrossed_iff.1 hc).imp fun _ hk => hk.1)

/-- A side is left by the bands. -/
theorem cornerSide_subset : cornerSide V y t a ⊆ cutComplement V y := by
  rintro z ⟨⟨w, hw, rfl⟩, h⟩
  refine mem_iUnion.2 ⟨t, ⟨w, hw⟩, fun hband => ?_, rfl⟩
  obtain ⟨k, i, hi, -⟩ := id hband
  have hk := Nat.ne_zero_of_lt hi
  rw [hy.mem_band_iff hk] at hband
  rw [mem_ofPred_eq, hy.sideWeight_disc hk] at h
  have := (Finset.sum_add_sum_compl (separatedCorners k) w).trans hw.2
  split_ifs at h <;> linarith [hband.1, hband.2]

variable (hd : IsTetrahedronList d)
include hd

/-- Left by the bands, the side weight is away from one half. -/
theorem sideWeight_cases (hw : w ∈ stdSimplex ℝ (Fin 4))
    (hz : placeMap V t w ∈ cutComplement V y) (a : Fin 4) :
    5 / 8 ≤ sideWeight (IsCrossed V y) (V t a) (placeMap V t w) ∨
      sideWeight (IsCrossed V y) (V t a) (placeMap V t w) ≤ 3 / 8 := by
  obtain ⟨u, w', hw', e⟩ := mem_iUnion.1 hz
  obtain ⟨b', -, hb'⟩ : ∃ b ∈ Finset.univ, w'.1 b ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (w'.2.2.trans_ne one_ne_zero)
  obtain ⟨b, hb, -⟩ := exists_label_of_ne_zero hy.numbers.label_injective e hb'
  have hu : 5 / 8 ≤ sideWeight (IsCrossed V y) (V u b') (placeMap V u w'.1) ∨
      sideWeight (IsCrossed V y) (V u b') (placeMap V u w'.1) ≤ 3 / 8 := by
    by_cases hex : ∃ k : Fin 7, y (u, k.castLE (by norm_num)) ≠ 0
    · obtain ⟨k, hk⟩ := hex
      have hband := mt (hy.mem_band_iff hk w').2 hw'
      have := (Finset.sum_add_sum_compl (separatedCorners k) w'.1).trans w'.2.2
      rw [hy.sideWeight_disc hk]
      by_contra! hcon
      apply hband
      split_ifs at hcon <;> constructor <;> linarith [hcon.1, hcon.2]
    · exact .inl (by rw [hy.sideWeight_eq_one w'.2 hex]; norm_num)
  change placeMap V u w'.1 = _ at e
  rw [e, ← hb] at hu
  obtain ⟨heq, hadd⟩ := hy.sideWeight_rel (t := t) (a := a) (b := b) hd hw
  by_cases hab : IsCrossed V y (V t a) (V t b)
  · exact hu.elim (fun h => .inr (by linarith [hadd hab])) fun h => .inl (by linarith [hadd hab])
  · rwa [heq hab]

/-- **The sides cover what is left**, each point by the side of a corner of its carrier. -/
theorem exists_cornerSide (hw : w ∈ stdSimplex ℝ (Fin 4))
    (hz : placeMap V t w ∈ cutComplement V y) :
    ∃ b, w b ≠ 0 ∧ placeMap V t w ∈ cornerSide V y t b := by
  classical
  obtain ⟨a, -, ha⟩ : ∃ b ∈ Finset.univ, w b ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (hw.2.trans_ne one_ne_zero)
  rcases hy.sideWeight_cases hd hw hz a with h | h
  · exact ⟨a, ha, ⟨w, hw, rfl⟩, h⟩
  obtain ⟨b, hb, hab⟩ : ∃ b, w b ≠ 0 ∧ IsCrossed V y (V t a) (V t b) := by
    by_contra! hcon
    rw [sideWeight_placeMap, Finset.sum_congr rfl (g := w) fun b _ => ?_, hw.2] at h
    · norm_num at h
    · by_cases hb : w b = 0
      · simp [hb]
      · exact if_neg (hcon b hb)
  exact ⟨b, hb, ⟨w, hw, rfl⟩, by
    rw [mem_ofPred_eq]; linarith [(hy.sideWeight_rel (t := t) (a := a) (b := b) hd hw).2 hab]⟩

omit hy hd in
/-- The corners of a side. -/
theorem single_mem_cornerSide (h : ¬IsCrossed V y (V t a) (V t b)) :
    Pi.single (V t b) 1 ∈ cornerSide V y t a := by
  classical
  have e : placeMap V t (Pi.single b 1) = Pi.single (V t b) 1 := by
    simp [placeMap, Pi.single_apply, ite_smul]
  refine ⟨⟨_, single_mem_stdSimplex ℝ b, e⟩, ?_⟩
  rw [mem_ofPred_eq, ← e, sideWeight_placeMap, Finset.sum_eq_single b (fun c _ hc => by simp [hc])
    (by simp), if_neg h]
  norm_num

/-- Corners of one side are not crossed. -/
theorem not_isCrossed_of_mem {z : Fin (d.1 + 1) → ℝ} (h : z ∈ cornerSide V y t a)
    (h' : z ∈ cornerSide V y t b) : ¬IsCrossed V y (V t a) (V t b) := by
  obtain ⟨⟨w, hw, rfl⟩, ha⟩ := h
  intro hab
  have := (hy.sideWeight_rel (t := t) (a := a) (b := b) hd hw).2 hab
  have hb : 5 / 8 ≤ sideWeight (IsCrossed V y) (V t b) (placeMap V t w) := h'.2
  rw [mem_ofPred_eq] at ha
  linarith

omit hd in
/-- One half on the side is the surface. -/
theorem mem_placedBand_of_sideWeight (hw : w ∈ stdSimplex ℝ (Fin 4))
    (h : sideWeight (IsCrossed V y) (V t a) (placeMap V t w) = 1 / 2) :
    placeMap V t w ∈ placedBand V y {0} := by
  by_cases hex : ∃ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0
  · obtain ⟨k, hk⟩ := hex
    rw [hy.sideWeight_disc hk] at h
    refine hy.mem_placedBand_zero.2 ⟨t, k, hk, w, hw, ?_, rfl⟩
    have := (Finset.sum_add_sum_compl (separatedCorners k) w).trans hw.2
    split_ifs at h <;> linarith
  · rw [hy.sideWeight_eq_one hw hex] at h
    norm_num at h

/-- **A segment that stays left stays on one side.** -/
theorem mem_cornerSide_of_forall {z z' : Fin (d.1 + 1) → ℝ} (hz : z ∈ cornerSide V y t a)
    (hz' : z' ∈ placeMap V t '' stdSimplex ℝ (Fin 4))
    (hleft : ∀ r ∈ Icc (0 : ℝ) 1, AffineMap.lineMap z z' r ∈ cutComplement V y) :
    z' ∈ cornerSide V y t a := by
  set f := sideWeight (IsCrossed V y) (V t a)
  have h0 : 5 / 8 ≤ f z := hz.2
  have hend : z' ∈ cutComplement V y := by simpa using hleft 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨w', hw', rfl⟩ := hz'
  refine ⟨⟨w', hw', rfl⟩, (hy.sideWeight_cases hd hw' hend a).resolve_right fun h1 => ?_⟩
  change f (placeMap V t w') ≤ _ at h1
  have hr : (f z - 1 / 2) / (f z - f (placeMap V t w')) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hmem := hleft _ hr
  obtain ⟨wr, hwr, ewr⟩ :=
    ((convex_stdSimplex ℝ (Fin 4)).linear_image (placeMap V t)).lineMap_mem hz.1
      ⟨w', hw', rfl⟩ hr
  rw [← ewr] at hmem
  have hf : f (placeMap V t wr) = 1 / 2 := by
    rw [ewr, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    have : f z - f (placeMap V t w') ≠ 0 := by linarith
    field_simp
    ring
  rcases hy.sideWeight_cases hd hwr hmem a with h | h <;> · change _ ≤ _ at h; linarith

/-- A corner across which the segment misses the surface is on the side. -/
theorem mem_cornerSide_of_miss {z : Fin (d.1 + 1) → ℝ}
    (hz : z ∈ placeMap V t '' stdSimplex ℝ (Fin 4)) (hleft : z ∈ cutComplement V y)
    (hmiss : ∀ r ∈ Ioo (0 : ℝ) 1, (1 - r) • z + r • Pi.single (V t b) 1 ∉ placedBand V y {0}) :
    z ∈ cornerSide V y t b := by
  classical
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨⟨w, hw, rfl⟩, (hy.sideWeight_cases hd hw hleft b).resolve_right fun h => ?_⟩
  set f := sideWeight (IsCrossed V y) (V t b)
  have hcorner := single_mem_cornerSide (V := V) (y := y) (t := t) (a := b) (b := b)
    ((hy.isMarking hd).irrefl _)
  obtain ⟨⟨w₁, hw₁, e₁⟩, -⟩ := hcorner
  have h1 : f (placeMap V t w₁) = 1 := by
    have hb : ¬IsCrossed V y (V t b) (V t b) := (hy.isMarking hd).irrefl _
    rw [e₁]
    simp [f, sideWeight, LinearMap.sum_apply, Pi.single_apply, hb, apply_ite, ite_apply]
  have hne : 1 - f (placeMap V t w) ≠ 0 := by linarith
  set r := (1 / 2 - f (placeMap V t w)) / (1 - f (placeMap V t w)) with hrdef
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  refine hmiss r hr ?_
  rw [← e₁, ← map_smul, ← map_smul, ← map_add]
  refine hy.mem_placedBand_of_sideWeight (a := b)
    ((convex_stdSimplex ℝ (Fin 4)) hw hw₁ (by linarith [hr.2]) hr.1.le (by ring)) ?_
  change f _ = _
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul,
    hrdef]
  field_simp
  ring

end IsTargetCut

end LowDimensionalTopology.Tower
