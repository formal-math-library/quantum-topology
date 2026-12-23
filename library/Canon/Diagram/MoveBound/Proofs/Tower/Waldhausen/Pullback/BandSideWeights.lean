/-
Bands and sides in a simplex whose edges are crossed at most once.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutTargetMap
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CollapseLift

/-!
# Bands in weights on the crossed edges

In a simplex whose edges meet the surface at most once the bands and the sides are read off the
weights on the ends of the crossed edges.

## Main results

* `LowDimensionalTopology.Tower.mem_placedBand_iff_sideWeight`: bands in a simplex crossed once.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

open Classical in
/-- The side weight in coordinates. -/
theorem sideWeight_apply {N : ℕ} (X : Fin N → Fin N → Prop) (i : Fin N) (z : Fin N → ℝ) :
    sideWeight X i z = ∑ k, if X i k then 0 else z k := by
  simp [sideWeight, LinearMap.sum_apply, apply_ite, ite_apply]

/-- The side weight along a map of labels. -/
theorem sideWeight_map {N M : ℕ} (X : Fin N → Fin N → Prop) (φ : Fin M → Fin N) (i : Fin M)
    (v : Fin M → ℝ) :
    sideWeight X (φ i) (∑ k, v k • Pi.single (φ k) 1) =
      sideWeight (fun a b => X (φ a) (φ b)) i v := by
  classical
  simp only [map_sum, map_smul]
  rw [sideWeight_apply (fun a b => X (φ a) (φ b))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sideWeight_apply, Finset.sum_eq_single (φ k) (fun l _ hl => by simp [hl]) (by simp),
    Pi.single_eq_same]
  split_ifs <;> simp

/-- Two divisions of a set in two separate a common pair. -/
theorem exists_pair_separated {α : Type*} {S P Q : α → Prop} {a b a' b' : α} (ha : S a)
    (hb : S b) (h : P a ↔ ¬P b) (ha' : S a') (hb' : S b') (h' : Q a' ↔ ¬Q b') :
    ∃ c e, S c ∧ S e ∧ (P c ↔ ¬P e) ∧ (Q c ↔ ¬Q e) := by
  by_cases hQ : Q a ↔ ¬Q b
  · exact ⟨a, b, ha, hb, h, hQ⟩
  obtain ⟨c, hc, hcQ⟩ : ∃ c, S c ∧ (Q a ↔ ¬Q c) := by
    by_cases h₁ : Q a ↔ ¬Q a'
    · exact ⟨a', ha', h₁⟩
    · exact ⟨b', hb', by tauto⟩
  by_cases hP : P a ↔ ¬P c
  · exact ⟨a, c, ha, hc, hP, hcQ⟩
  · exact ⟨b, c, hb, hc, by tauto, by tauto⟩

section Once

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}
  {X : Fin N → Fin N → Prop} {t : τ} {w : stdSimplex ℝ (Fin 4)} {k k' : Fin 7} {a b a' b' : Fin 4}
  (hx : IsLabelledNumbers V x)
  (hX : ∀ a b, w.1 a ≠ 0 → w.1 b ≠ 0 →
    edgeGaps x t a b ≤ 2 ∧ (edgeGaps x t a b = 2 ↔ X (V t a) (V t b)))
include hx hX

omit hX in
/-- The discs of one edge, two and one. -/
theorem le_edgeGaps_of_separates (hab : a ≠ b) (h : a ∈ separatedCorners k ↔ b ∉ separatedCorners k)
    (h' : a ∈ separatedCorners k' ↔ b ∉ separatedCorners k') :
    x (t, k.castLE (by norm_num)) + 1 ≤ edgeGaps x t a b ∧
      (k ≠ k' → x (t, k.castLE (by norm_num)) + x (t, k'.castLE (by norm_num)) + 1 ≤
        edgeGaps x t a b) := by
  rw [edgeGaps_eq_sum_separating hx.numbers hab]
  refine ⟨?_, fun hne => ?_⟩
  · have := Finset.single_le_sum (f := fun i : Fin 7 => if (a ∈ separatedCorners i ↔
      b ∉ separatedCorners i) then x (t, i.castLE (by norm_num)) else 0)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
    simp only [if_pos h] at this
    omega
  · have := Finset.add_le_sum (f := fun i : Fin 7 => if (a ∈ separatedCorners i ↔
      b ∉ separatedCorners i) then x (t, i.castLE (by norm_num)) else 0)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ k) (Finset.mem_univ k') hne
    simp only [if_pos h, if_pos h'] at this
    omega

/-- A disc through the simplex occurs once and is the only one. -/
theorem eq_one_of_separates (ha : w.1 a ≠ 0) (hb : w.1 b ≠ 0)
    (hk : x (t, k.castLE (by norm_num)) ≠ 0)
    (h : a ∈ separatedCorners k ↔ b ∉ separatedCorners k) :
    x (t, k.castLE (by norm_num)) = 1 ∧
      ∀ (k' : Fin 7) (a' b' : Fin 4), w.1 a' ≠ 0 → w.1 b' ≠ 0 →
        x (t, k'.castLE (by norm_num)) ≠ 0 →
        (a' ∈ separatedCorners k' ↔ b' ∉ separatedCorners k') → k' = k := by
  have hab : a ≠ b := fun e => by subst e; tauto
  have h1 := (le_edgeGaps_of_separates hx (t := t) hab h h).1
  have h2 := (hX a b ha hb).1
  refine ⟨by omega, fun k' a' b' ha' hb' hk' h' => ?_⟩
  by_contra hne
  -- a pair that both discs separate
  obtain ⟨c, e, hc, he, hsep, hsep'⟩ := exists_pair_separated (S := fun c => w.1 c ≠ 0)
    (P := (· ∈ separatedCorners k)) (Q := (· ∈ separatedCorners k')) ha hb h ha' hb' h'
  have hce : c ≠ e := fun e' => by subst e'; tauto
  have := (le_edgeGaps_of_separates hx (t := t) hce hsep' hsep).2 hne
  have := (hX c e hc he).1
  omega

/-- The marked edges of the simplex are those that a disc separates. -/
theorem crossed_iff_exists_disc (ha : w.1 a ≠ 0) (hb : w.1 b ≠ 0) :
    X (V t a) (V t b) ↔ ∃ k : Fin 7, x (t, k.castLE (by norm_num)) ≠ 0 ∧
      (a ∈ separatedCorners k ↔ b ∉ separatedCorners k) := by
  obtain ⟨hle, hiff⟩ := hX a b ha hb
  rw [← hiff]
  constructor
  · intro h2
    have hab : a ≠ b := fun e => by simp [e, edgeGaps_self] at h2
    by_contra hno
    push Not at hno
    rw [edgeGaps_eq_sum_separating hx.numbers hab, Finset.sum_eq_zero fun k _ => ?_] at h2
    · omega
    · split_ifs with h
      · by_contra hk
        have := hno k hk
        tauto
      · rfl
  · rintro ⟨k, hk, h⟩
    have hab : a ≠ b := fun e => by subst e; tauto
    have := (le_edgeGaps_of_separates hx (t := t) hab h h).1
    omega

/-- The weights of the level of a disc through the simplex. -/
theorem discWeight_of_separates (ha : w.1 a ≠ 0) (hb : w.1 b ≠ 0)
    (hk : x (t, k.castLE (by norm_num)) ≠ 0)
    (h : a ∈ separatedCorners k ↔ b ∉ separatedCorners k) {c : Fin 4} (hc : w.1 c ≠ 0) :
    discWeight x t k c = if c ∈ separatedCorners k then 0 else 2 := by
  obtain ⟨hone, huniq⟩ := eq_one_of_separates hx hX ha hb hk h
  unfold discWeight
  by_cases h4 : k.val < 4
  · rw [dif_pos h4]
    have hsep : separatedCorners k = {⟨k.val, h4⟩} :=
      (by decide : ∀ (i : Fin 7) (h : i.val < 4), separatedCorners i = {⟨i.val, h⟩}) k h4
    set o : Fin 4 := ⟨k.val, h4⟩
    simp only [hsep, Finset.mem_singleton]
    by_cases hco : c = o
    · simp [hco, edgeGaps_self]
    · have ho : w.1 o ≠ 0 := by
        rw [hsep, Finset.mem_singleton, Finset.mem_singleton] at h
        by_cases hao : a = o
        · exact hao ▸ ha
        · exact (not_not.1 fun hbo => hao (h.2 hbo)) ▸ hb
      rw [if_neg hco]
      have h1 := (le_edgeGaps_of_separates hx (t := t) (k := k) (k' := k) (Ne.symm hco)
        (by simp [hsep, hco]) (by simp [hsep, hco])).1
      have h2 := (hX o c ho hc).1
      exact_mod_cast (by omega : edgeGaps x t o c = 2)
  · rw [dif_neg h4]
    have hnear : ∀ c, c ∈ separatedCorners k ↔ IsNearSide ⟨k.val - 4, by omega⟩ c := fun c => by
      rw [← mem_separatedCorners_square]
      have : (⟨k.val - 4 + 4, by omega⟩ : Fin 7) = k := Fin.ext (by simp; omega)
      rw [this]
    have htri : triangles x t c = 0 := by
      by_contra hne
      have hne' : x (t, (c.castLE (by norm_num) : Fin 7).castLE (by norm_num)) ≠ 0 := hne
      obtain ⟨e, he, hec⟩ : ∃ e, w.1 e ≠ 0 ∧ e ≠ c := by
        by_cases hac : a = c
        · exact ⟨b, hb, fun e => by subst hac; subst e; tauto⟩
        · exact ⟨a, ha, hac⟩
      have hsep : separatedCorners (c.castLE (by norm_num) : Fin 7) = {c} :=
        (by decide : ∀ c : Fin 4,
          separatedCorners (c.castLE (Nat.le_add_right 4 3) : Fin 7) = {c}) c
      have := huniq _ c e hc he hne' (by simp [hsep, hec])
      exact h4 (by rw [← this]; exact c.isLt)
    have hsq : squares x t ⟨k.val - 4, by omega⟩ = 1 := by
      rw [← hone]
      exact congrArg (fun i => x (t, i)) (Fin.ext (by simp; omega))
    rw [htri, hsq]
    by_cases hn : IsNearSide ⟨k.val - 4, by omega⟩ c
    · rw [if_pos hn, if_pos ((hnear c).2 hn)]
      simp
    · rw [if_neg hn, if_neg fun h => hn ((hnear c).1 h)]
      norm_num

/-- The side weight at a disc through the simplex, and its level. -/
theorem sideWeight_of_separates (ha : w.1 a ≠ 0) (hb : w.1 b ≠ 0)
    (hk : x (t, k.castLE (by norm_num)) ≠ 0)
    (h : a ∈ separatedCorners k ↔ b ∉ separatedCorners k) :
    discLevel x t k w.1 = 2 * ∑ c ∈ (separatedCorners k)ᶜ, w.1 c ∧
      ∀ c, w.1 c ≠ 0 → sideWeight X (V t c) (placeMap V t w.1) =
        if c ∈ separatedCorners k then 1 - ∑ c ∈ (separatedCorners k)ᶜ, w.1 c
        else ∑ c ∈ (separatedCorners k)ᶜ, w.1 c := by
  classical
  obtain ⟨-, huniq⟩ := eq_one_of_separates hx hX ha hb hk h
  refine ⟨?_, fun c hc => ?_⟩
  · rw [discLevel_eq_sum, Finset.mul_sum, ← Finset.sum_add_sum_compl (separatedCorners k),
      Finset.sum_eq_zero fun e he => ?_, zero_add]
    · refine Finset.sum_congr rfl fun e he => ?_
      by_cases h0 : w.1 e = 0
      · simp [h0]
      · rw [discWeight_of_separates hx hX ha hb hk h h0, if_neg (Finset.mem_compl.1 he), mul_comm]
    · by_cases h0 : w.1 e = 0
      · simp [h0]
      · rw [discWeight_of_separates hx hX ha hb hk h h0, if_pos he, mul_zero]
  · have hXe : ∀ e, w.1 e ≠ 0 → (X (V t c) (V t e) ↔
        (c ∈ separatedCorners k ↔ e ∉ separatedCorners k)) := fun e he => by
      rw [crossed_iff_exists_disc hx hX hc he]
      exact ⟨fun ⟨k', hk', h'⟩ => huniq k' c e hc he hk' h' ▸ h', fun h' => ⟨k, hk, h'⟩⟩
    have hsum := (Finset.sum_add_sum_compl (separatedCorners k) w.1).trans w.2.2
    rw [sideWeight_placeMap]
    split_ifs with hcs
    · rw [show 1 - ∑ c ∈ (separatedCorners k)ᶜ, w.1 c = ∑ c ∈ separatedCorners k, w.1 c by
        linarith, ← Finset.sum_add_sum_compl (separatedCorners k),
        Finset.sum_eq_zero (s := (separatedCorners k)ᶜ) fun e he => ?_, add_zero]
      · refine Finset.sum_congr rfl fun e he => ?_
        by_cases h0 : w.1 e = 0
        · simp [h0]
        · rw [if_neg fun hx' => ((hXe e h0).1 hx').1 hcs he]
      · by_cases h0 : w.1 e = 0
        · simp [h0]
        · rw [if_pos ((hXe e h0).2 (iff_of_true hcs (Finset.mem_compl.1 he)))]
    · rw [← Finset.sum_add_sum_compl (separatedCorners k),
        Finset.sum_eq_zero (s := separatedCorners k) fun e he => ?_, zero_add]
      · refine Finset.sum_congr rfl fun e he => ?_
        by_cases h0 : w.1 e = 0
        · simp [h0]
        · rw [if_neg fun hx' => hcs (((hXe e h0).1 hx').2 (Finset.mem_compl.1 he))]
      · by_cases h0 : w.1 e = 0
        · simp [h0]
        · rw [if_pos ((hXe e h0).2 (iff_of_false hcs (not_not.2 he)))]

/-- **The bands in a simplex whose edges are crossed once**, read off its side weights. -/
theorem mem_placedBand_iff_sideWeight {R : Set ℝ} (hneg : ∀ r ∈ R, -r ∈ R)
    (hsmall : ∀ r ∈ R, |r| < 1 / 2) : placeMap V t w.1 ∈ placedBand V x R ↔
      ∃ c, w.1 c ≠ 0 ∧ 1 - 2 * sideWeight X (V t c) (placeMap V t w.1) ∈ R := by
  classical
  constructor
  · intro hband
    obtain ⟨u, w', hw', e⟩ := mem_iUnion.1 hband
    obtain ⟨k, i, hi, hr⟩ := (hx.mem_flatBand_iff hneg hsmall e).2 hw'
    have hk := Nat.ne_zero_of_lt hi
    have hs := hx.numbers.isFlatCoordinates.isLevelSplit (t, false) k
    change discLevel x t k w.1 - (i + 1) ∈ R at hr
    have hr' := abs_lt.1 (hsmall _ hr)
    have hi' : (i : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hi
    obtain ⟨a, ha, hak⟩ : ∃ a, w.1 a ≠ 0 ∧ a ∈ separatedCorners k := by
      by_contra! hcon
      have : (x (t, k.castLE (by norm_num)) : ℝ) + 1 ≤ discLevel x t k w.1 := by
        rw [discLevel_eq_sum]
        calc (x (t, k.castLE (by norm_num)) : ℝ) + 1
            = ∑ b, w.1 b * ((x (t, k.castLE (by norm_num)) : ℝ) + 1) := by
              rw [← Finset.sum_mul, w.2.2, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun b _ => by
              by_cases hb : w.1 b = 0
              · simp [hb]
              · exact mul_le_mul_of_nonneg_left (hs.le b (hcon b hb)) (w.2.1 b)
      linarith [hr'.2]
    obtain ⟨b, hb, hbk⟩ : ∃ b, w.1 b ≠ 0 ∧ b ∉ separatedCorners k := by
      by_contra! hcon
      have : discLevel x t k w.1 ≤ 0 := by
        rw [discLevel_eq_sum]
        refine Finset.sum_nonpos fun b _ => ?_
        by_cases hb : w.1 b = 0
        · simp [hb]
        · exact mul_nonpos_of_nonneg_of_nonpos (w.2.1 b) (hs.nonpos b (hcon b hb))
      linarith [hr'.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hsep := iff_of_true hak hbk
    obtain ⟨hlev, hside⟩ := sideWeight_of_separates hx hX ha hb hk hsep
    obtain rfl : i = 0 := by have := (eq_one_of_separates hx hX ha hb hk hsep).1; omega
    refine ⟨a, ha, ?_⟩
    rw [hside a ha, if_pos hak]
    rw [hlev] at hr
    convert hr using 1
    simp
    ring
  · rintro ⟨c, hc, hr⟩
    by_cases hex : ∃ e, w.1 e ≠ 0 ∧ X (V t c) (V t e)
    · obtain ⟨e, he, hce⟩ := hex
      obtain ⟨k, hk, hsep⟩ := (crossed_iff_exists_disc hx hX hc he).1 hce
      obtain ⟨hlev, hside⟩ := sideWeight_of_separates hx hX hc he hk hsep
      refine mem_iUnion.2 ⟨t, w, ⟨k, 0, Nat.pos_of_ne_zero hk, ?_⟩, rfl⟩
      show discLevel x t k w.1 - _ ∈ R
      rw [hside c hc] at hr
      rw [hlev]
      split_ifs at hr
      · convert hr using 1
        simp
        ring
      · convert hneg _ hr using 1
        simp
    · push Not at hex
      have h1 : sideWeight X (V t c) (placeMap V t w.1) = 1 := by
        rw [sideWeight_placeMap, ← w.2.2]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : w.1 e = 0
        · simp [he]
        · exact if_neg (hex e he)
      rw [h1] at hr
      norm_num at hr
      exact absurd (hsmall _ hr) (by norm_num)

end Once

namespace IsTargetCut

variable {s j : ℕ} {d : ℕ × List (List ℕ)}
  {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ}

/-- **The bands of a target in weights.** -/
theorem mem_band_iff_sideWeight (hy : IsTargetCut s j d V y) (hd : IsTetrahedronList d)
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ tetrahedraSpace d) {R : Set ℝ} (hneg : ∀ r ∈ R, -r ∈ R)
    (hsmall : ∀ r ∈ R, |r| < 1 / 2) :
    z ∈ placedBand V y R ↔ ∃ i, z i ≠ 0 ∧ 1 - 2 * sideWeight (IsCrossed V y) i z ∈ R := by
  obtain ⟨l, hl, -, h0⟩ := mem_tetrahedraSpace.1 hz
  obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hd hy.label hl
  obtain ⟨w, -, hwz⟩ := exists_coordinates hy hz fun i hi =>
    (ht i).2 (by_contra fun hn => hi (h0 i hn))
  have hat : ∀ b, z (V t b) = w.1 b := fun b => by
    rw [← hwz]; exact placeMap_apply_label hy.numbers.label_injective t _ b
  change placeMap V t w.1 = z at hwz
  rw [← hwz, mem_placedBand_iff_sideWeight (X := IsCrossed V y) hy.numbers
    (fun a b _ _ => ⟨hy.once t a b, fun h2 => ⟨t, a, b, rfl, rfl, h2⟩,
      fun ⟨u, i, i', hi, hi', h2⟩ => hy.numbers.edgeGaps_eq u t i i' a b hi hi' ▸ h2⟩)
    hneg hsmall]
  rw [hwz]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨V t c, hat c ▸ hc, h⟩
  · rintro ⟨i, hi, h⟩
    obtain ⟨c, rfl⟩ := (ht i).2 (by_contra fun hn => hi (h0 i hn))
    exact ⟨c, hat c ▸ hi, h⟩

/-- Two labels of a simplex: on one side or on two. -/
theorem sideWeight_rel_of_mem (hy : IsTargetCut s j d V y) (hd : IsTetrahedronList d)
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ tetrahedraSpace d) {i i' : Fin (d.1 + 1)} (hi : z i ≠ 0)
    (hi' : z i' ≠ 0) :
    (¬IsCrossed V y i i' →
      sideWeight (IsCrossed V y) i z = sideWeight (IsCrossed V y) i' z) ∧
    (IsCrossed V y i i' →
      sideWeight (IsCrossed V y) i z + sideWeight (IsCrossed V y) i' z = 1) := by
  obtain ⟨l, hl, -, h0⟩ := mem_tetrahedraSpace.1 hz
  obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hd hy.label hl
  obtain ⟨w, -, hwz⟩ := exists_coordinates hy hz fun i hi =>
    (ht i).2 (by_contra fun hn => hi (h0 i hn))
  obtain ⟨a, rfl⟩ := (ht i).2 (by_contra fun hn => hi (h0 i hn))
  obtain ⟨b, rfl⟩ := (ht i').2 (by_contra fun hn => hi' (h0 i' hn))
  rw [← hwz]
  exact hy.sideWeight_rel hd w.2

end IsTargetCut

end LowDimensionalTopology.Tower
