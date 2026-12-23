import Canon.CobordismSingularities.Structured.Proofs.Extend.Bands
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Retractions compatible with product bands

Given smooth retractions of neighbourhoods onto the strata of a family that projects, in its
bands, onto the deeper strata, there are retractions which in narrower bands change only the
component in the coordinates of the deeper stratum, as its retraction does, wherever this gives a
point of the stratum.

The correction is one formula: a point is moved by a convex combination of the corrections of the
deeper retractions, the shallower bands first, and then retracted.

## Main definitions

* `CobordismSingularities.Extend.BandCoords.IsBandedRetraction`: such retractions.

## Main results

* `CobordismSingularities.Extend.BandCoords.exists_isBandedRetraction`: they exist.
-/

open scoped ContDiff

namespace CobordismSingularities.Extend.BandCoords

variable {F Q : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {i : ℕ} (B : BandCoords F i)

/-- Smooth retractions `R j` of the open sets `O j` onto the strata `S j` which, in the bands of
relative width `c'`, change only the component in the coordinates of the deeper stratum, as its
retraction does, where this gives a point of the stratum in the band of width `c`. -/
structure IsBandedRetraction (w : Fin i → F × Q → ℝ) (c c' : ℝ) (S O : Fin (i + 1) → Set (F × Q))
    (R : Fin (i + 1) → F × Q → F) : Prop where
  isOpen : ∀ j, IsOpen (O j)
  subset : ∀ j, S j ⊆ O j
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (R j) (O j)
  eq_self : ∀ j, ∀ q ∈ S j, R j q = q.1
  mem : ∀ j, ∀ q ∈ O j, (R j q, q.2) ∈ S j
  compat : ∀ (m : Fin i) (j : Fin (i + 1)), j ≤ m.castSucc → ∀ q ∈ O j, q ∈ B.band w c' m →
    (B.proj m q.1, q.2) ∈ O m.succ ∧
      ((B.replace m q.1 (R m.succ (B.proj m q.1, q.2)), q.2) ∈ S j ∩ B.band w c m →
        R j q = B.replace m q.1 (R m.succ (B.proj m q.1, q.2)))

/-- The cutoff of the band: one within relative width `a`, zero outside relative width `b`. -/
noncomputable def bandCutoff (w : Fin i → F × Q → ℝ) (a b : ℝ) (m : Fin i) (q : F × Q) : ℝ :=
  Real.smoothTransition ((b ^ 2 * w m q ^ 2 - B.radial m q.1 ^ 2) /
    ((b ^ 2 - a ^ 2) * w m q ^ 2))

/-- The weight of the band `m` for the stratum `j`: the cutoff, where no shallower band takes
the point whole. -/
noncomputable def bandWeight (w : Fin i → F × Q → ℝ) (a b : ℝ) (j : Fin (i + 1)) (m : Fin i)
    (q : F × Q) : ℝ :=
  if j ≤ m.castSucc then B.bandCutoff w a b m q *
    ∏ m' ∈ Finset.univ.filter (fun m' : Fin i => j ≤ m'.castSucc ∧ m' < m),
      (1 - B.bandCutoff w a b m' q)
  else 0

variable {B} {w : Fin i → F × Q → ℝ} {a b c : ℝ} {S : Fin (i + 1) → Set (F × Q)}

/-- The cutoff is smooth. -/
theorem contDiff_bandCutoff (hw : B.IsWidth w) (hab : a ^ 2 < b ^ 2) (m : Fin i) :
    ContDiff ℝ ∞ (B.bandCutoff w a b m) := by
  refine Real.smoothTransition.contDiff.comp (ContDiff.div ?_ ?_ fun q => ?_)
  · exact (contDiff_const.mul ((hw.contDiff m).pow 2)).sub
      (((B.radial m).contDiff.comp contDiff_fst).pow 2)
  · exact contDiff_const.mul ((hw.contDiff m).pow 2)
  · exact mul_ne_zero (by linarith) (pow_ne_zero _ (hw.pos m q).ne')

/-- The cutoff is one well inside the band. -/
theorem bandCutoff_eq_one (hw : B.IsWidth w) (hab : a ^ 2 < b ^ 2) {m : Fin i} {q : F × Q}
    (h : q ∈ B.band w a m) : B.bandCutoff w a b m q = 1 := by
  have hp := hw.pos m q
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (mul_pos (by linarith) (pow_pos hp 2))]
  have h2 : B.radial m q.1 ^ 2 ≤ (a * w m q) ^ 2 := by
    rw [← sq_abs (B.radial m q.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt h) 2
  nlinarith

/-- The cutoff vanishes outside the band. -/
theorem bandCutoff_eq_zero (hw : B.IsWidth w) (hb : 0 ≤ b) (hab : a ^ 2 < b ^ 2) {m : Fin i}
    {q : F × Q} (h : q ∉ B.band w b m) : B.bandCutoff w a b m q = 0 := by
  have hp := hw.pos m q
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · have h2 : (b * w m q) ^ 2 ≤ B.radial m q.1 ^ 2 := by
      rw [← sq_abs (B.radial m q.1)]
      exact pow_le_pow_left₀ (mul_nonneg hb hp.le) (not_lt.1 h) 2
    nlinarith
  · exact mul_nonneg (by linarith) (sq_nonneg _)

/-- The weights are smooth. -/
theorem contDiff_bandWeight (hw : B.IsWidth w) (hab : a ^ 2 < b ^ 2) (j : Fin (i + 1))
    (m : Fin i) : ContDiff ℝ ∞ (B.bandWeight w a b j m) := by
  unfold bandWeight
  by_cases h : j ≤ m.castSucc
  · simp only [h, if_true]
    exact (contDiff_bandCutoff hw hab m).mul
      (contDiff_prod fun m' _ => contDiff_const.sub (contDiff_bandCutoff hw hab m'))
  · simp only [h, if_false]
    exact contDiff_const

/-- A weight vanishes outside its band and for the bands above the stratum. -/
theorem bandWeight_eq_zero (hw : B.IsWidth w) (hb : 0 ≤ b) (hab : a ^ 2 < b ^ 2)
    {j : Fin (i + 1)} {m : Fin i} {q : F × Q} (h : ¬(j ≤ m.castSucc ∧ q ∈ B.band w b m)) :
    B.bandWeight w a b j m q = 0 := by
  unfold bandWeight
  split_ifs with hj
  · rw [bandCutoff_eq_zero hw hb hab fun hq => h ⟨hj, hq⟩, zero_mul]
  · rfl

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- Where one band takes the point whole the deeper weights vanish and the others sum to one. -/
theorem sum_bandWeight_smul {j : Fin (i + 1)} {m₀ : Fin i} (hj : j ≤ m₀.castSucc) {q : F × Q}
    (h : B.bandCutoff w a b m₀ q = 1) (δ : Fin i → F) (δ₀ : F) (hδ₀ : δ m₀ = δ₀)
    (hδ : ∀ m < m₀, B.bandWeight w a b j m q ≠ 0 → δ m = δ₀) :
    ∑ m, B.bandWeight w a b j m q • δ m = δ₀ := by
  have hzero : ∀ m, m₀ < m → B.bandWeight w a b j m q = 0 := fun m hm => by
    unfold bandWeight
    split_ifs
    · rw [Finset.prod_eq_zero (i := m₀) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hm⟩)
        (by rw [h, sub_self]), mul_zero]
    · rfl
  have hsum : ∀ m, B.bandWeight w a b j m q • δ m = B.bandWeight w a b j m q • δ₀ := fun m => by
    rcases lt_trichotomy m m₀ with hm | rfl | hm
    · by_cases h0 : B.bandWeight w a b j m q = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hδ m hm h0]
    · rw [hδ₀]
    · rw [hzero m hm, zero_smul, zero_smul]
  rw [Finset.sum_congr rfl fun m _ => hsum m, ← Finset.sum_smul]
  have hone : ∑ m, B.bandWeight w a b j m q = 1 := by
    let f : Fin i → ℝ := fun m => if j ≤ m.castSucc then B.bandCutoff w a b m q else 0
    have hw' : ∀ m, B.bandWeight w a b j m q =
        f m * ∏ m' ∈ Finset.univ.filter (· < m), (1 - f m') := fun m => by
      unfold bandWeight
      by_cases hm : j ≤ m.castSucc
      · simp only [f, if_pos hm, Finset.prod_filter]
        refine congrArg (_ * ·) (Finset.prod_congr rfl fun m' _ => ?_)
        by_cases h1 : j ≤ m'.castSucc <;> simp [h1]
      · simp [f, hm]
    have := Finset.prod_one_sub_ordered (Finset.univ : Finset (Fin i)) f
    rw [Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [f, hj, h])] at this
    simp only [hw']
    linarith
  rw [hone, one_smul]

/-- **Banded retractions exist.** -/
theorem exists_isBandedRetraction (hw : B.IsWidth w) {c' : ℝ} (hc' : 0 ≤ c') (hc : c' < c)
    (hS : B.IsProduct w c S S) {O : Fin (i + 1) → Set (F × Q)} {R : Fin (i + 1) → F × Q → F}
    (hO : ∀ j, IsOpen (O j)) (hsub : ∀ j, S j ⊆ O j) (hR : ∀ j, ContDiffOn ℝ ∞ (R j) (O j))
    (hfix : ∀ j, ∀ q ∈ S j, R j q = q.1) (hmem : ∀ j, ∀ q ∈ O j, (R j q, q.2) ∈ S j) :
    ∃ O' R', B.IsBandedRetraction w c c' S O' R' := by
  obtain ⟨b, hcb, hbc⟩ := exists_between hc
  have hb : 0 ≤ b := hc'.trans hcb.le
  have hab : c' ^ 2 < b ^ 2 := pow_lt_pow_left₀ hcb hc' two_ne_zero
  have hwc : ∀ m, Continuous (w m) := fun m => (hw.contDiff m).continuous
  let Good (j : Fin (i + 1)) (O' : Fin (i + 1) → Set (F × Q))
      (R' : Fin (i + 1) → F × Q → F) : Prop :=
    IsOpen (O' j) ∧ S j ⊆ O' j ∧ ContDiffOn ℝ ∞ (R' j) (O' j) ∧ (∀ q ∈ S j, R' j q = q.1) ∧
      (∀ q ∈ O' j, (R' j q, q.2) ∈ S j) ∧
      ∀ m : Fin i, j ≤ m.castSucc → ∀ q ∈ O' j, q ∈ B.band w c' m →
        (B.proj m q.1, q.2) ∈ O' m.succ ∧
          ((B.replace m q.1 (R' m.succ (B.proj m q.1, q.2)), q.2) ∈ S j ∩ B.band w c m →
            R' j q = B.replace m q.1 (R' m.succ (B.proj m q.1, q.2)))
  suffices h : ∀ t : ℕ, ∃ O' R', ∀ j : Fin (i + 1), i < (j : ℕ) + t → Good j O' R' by
    obtain ⟨O', R', h⟩ := h (i + 1)
    have g := fun j => h j (by omega)
    exact ⟨O', R', fun j => (g j).1, fun j => (g j).2.1, fun j => (g j).2.2.1,
      fun j => (g j).2.2.2.1, fun j => (g j).2.2.2.2.1, fun m j hj => (g j).2.2.2.2.2 m hj⟩
  intro t
  induction t with
  | zero => exact ⟨O, R, fun j hj => absurd hj (by omega)⟩
  | succ t ih =>
    obtain ⟨O', R', hg⟩ := ih
    by_cases ht : i < t
    · exact ⟨O', R', fun j _ => hg j (by omega)⟩
    let j₀ : Fin (i + 1) := ⟨i - t, by omega⟩
    have hdeep : ∀ m : Fin i, j₀ ≤ m.castSucc → Good m.succ O' R' := fun m hm => hg _ (by
      rw [Fin.le_def, Fin.val_castSucc] at hm
      simp only [Fin.val_succ, j₀] at hm ⊢
      omega)
    -- the corrections and the set where all is defined
    let π : Fin i → F × Q → F × Q := fun m q => (B.proj m q.1, q.2)
    have hπ : ∀ m, Continuous (π m) := fun m => by fun_prop
    let δ : Fin i → F × Q → F := fun m q => R' m.succ (π m q) - B.proj m q.1
    let Ω : Fin i → Set (F × Q) := fun m => π m ⁻¹' O' m.succ
    have hΩ : ∀ m, j₀ ≤ m.castSucc → IsOpen (Ω m) := fun m hm => (hdeep m hm).1.preimage (hπ m)
    have hδ : ∀ m, j₀ ≤ m.castSucc → ContDiffOn ℝ ∞ (δ m) (Ω m) := fun m hm =>
      ((hdeep m hm).2.2.1.comp (((B.proj m).contDiff.comp contDiff_fst).prodMk
        contDiff_snd).contDiffOn fun q hq => hq).sub
        ((B.proj m).contDiff.comp contDiff_fst).contDiffOn
    let off : Fin i → Set (F × Q) := fun m => {q | b * w m q < |B.radial m q.1|}
    have hoff : ∀ m, IsOpen (off m) := fun m => isOpen_lt (by fun_prop) (by fun_prop)
    let fits : Fin i → Fin i → Set (F × Q) := fun m m' =>
      {q | q ∈ Ω m ∧ |B.radial m' q.1| < c * w m' (q.1 + δ m q, q.2)}
    let U : Set (F × Q) := ⋂ m : Fin i, ⋂ m' : Fin i, if j₀ ≤ m.castSucc ∧ j₀ ≤ m'.castSucc
      then off m ∪ off m' ∪ (Ω m' ∩ fits m m') else Set.univ
    have hfits : ∀ m m', j₀ ≤ m.castSucc → IsOpen (fits m m') := fun m m' hm => by
      have hcont : ContinuousOn (fun q : F × Q => c * w m' (q.1 + δ m q, q.2) -
          |B.radial m' q.1|) (Ω m) :=
        (continuousOn_const.mul ((hwc m').comp_continuousOn
          ((continuous_fst.continuousOn.add (hδ m hm).continuousOn).prodMk
            continuous_snd.continuousOn))).sub (by fun_prop)
      have := hcont.isOpen_inter_preimage (hΩ m hm) isOpen_Ioi (t := Set.Ioi (0 : ℝ))
      convert this using 1
      ext q
      simp [fits, sub_pos]
    have hU : IsOpen U := isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun m' => by
      split_ifs with h
      · exact ((hoff m).union (hoff m')).union ((hΩ m' h.2).inter (hfits m m' h.1))
      · exact isOpen_univ
    have hUΩ : ∀ q ∈ U, ∀ m, j₀ ≤ m.castSucc → q ∉ off m → q ∈ Ω m := fun q hq m hm ho => by
      have := Set.mem_iInter.1 (Set.mem_iInter.1 hq m) m
      rw [if_pos ⟨hm, hm⟩] at this
      rcases this with (h | h) | h
      exacts [absurd h ho, absurd h ho, h.1]
    have hUfits : ∀ q ∈ U, ∀ m m', j₀ ≤ m.castSucc → j₀ ≤ m'.castSucc → q ∉ off m →
        q ∉ off m' → |B.radial m' q.1| < c * w m' (q.1 + δ m q, q.2) :=
      fun q hq m m' hm hm' ho ho' => by
      have := Set.mem_iInter.1 (Set.mem_iInter.1 hq m) m'
      rw [if_pos ⟨hm, hm'⟩] at this
      rcases this with (h | h) | h
      exacts [absurd h ho, absurd h ho', h.2.2]
    have hband : ∀ {q : F × Q} {m}, q ∉ off m → q ∈ B.band w c m := fun {q m} h =>
      (not_lt.1 h).trans_lt ((mul_lt_mul_iff_of_pos_right (hw.pos m q)).2 hbc)
    have hδ0 : ∀ q ∈ S j₀, ∀ m, j₀ ≤ m.castSucc → q ∈ B.band w c m →
        q ∈ Ω m ∧ δ m q = 0 := fun q hq m hm hb' => by
      have h1 := hS.proj_mem m j₀ hm q hq hb'
      exact ⟨(hdeep m hm).2.1 h1, by simp only [δ, π, (hdeep m hm).2.2.2.1 _ h1, sub_self]⟩
    have hSU : S j₀ ⊆ U := fun q hq => Set.mem_iInter.2 fun m => Set.mem_iInter.2 fun m' => by
      split_ifs with h
      · by_cases ho : q ∈ off m
        · exact Or.inl (Or.inl ho)
        by_cases ho' : q ∈ off m'
        · exact Or.inl (Or.inr ho')
        obtain ⟨h1, h2⟩ := hδ0 q hq m h.1 (hband ho)
        refine Or.inr ⟨(hδ0 q hq m' h.2 (hband ho')).1, h1, ?_⟩
        rw [h2, add_zero]
        exact hband ho'
      · trivial
    let L : F × Q → F := fun q => q.1 + ∑ m, B.bandWeight w c' b j₀ m q • δ m q
    have hweight : ∀ {q : F × Q} {m}, B.bandWeight w c' b j₀ m q ≠ 0 →
        j₀ ≤ m.castSucc ∧ q ∉ off m := fun {q m} h => by
      have := not_imp_comm.1 (bandWeight_eq_zero hw hb hab) h
      exact ⟨this.1, fun ho => lt_asymm (show b * w m q < _ from ho) this.2⟩
    have hL : ContDiffOn ℝ ∞ L U := contDiff_fst.contDiffOn.add (ContDiffOn.sum fun m _ => by
      by_cases hm : j₀ ≤ m.castSucc
      · refine fun q hq => ?_
        by_cases ho : q ∈ off m
        · have he : (fun q => B.bandWeight w c' b j₀ m q • δ m q) =ᶠ[nhds q] fun _ => 0 :=
            Filter.eventually_of_mem ((hoff m).mem_nhds ho) fun q' hq' => by
              have : B.bandWeight w c' b j₀ m q' = 0 := by
                by_contra h
                exact (hweight h).2 hq'
              simp [this]
          exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
        · exact (contDiff_bandWeight hw hab j₀ m).contDiffAt.contDiffWithinAt.smul
            (((hδ m hm).contDiffAt ((hΩ m hm).mem_nhds (hUΩ q hq m hm ho))).contDiffWithinAt)
      · refine (contDiffOn_const (c := (0 : F))).congr fun q _ => ?_
        simp [bandWeight, hm])
    let V : Set (F × Q) := U ∩ (fun q => (L q, q.2)) ⁻¹' O j₀
    have hV : IsOpen V := (hL.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage
      hU (hO j₀)
    have hLS : ∀ q ∈ S j₀, L q = q.1 := fun q hq => by
      refine add_eq_left.2 (Finset.sum_eq_zero fun m _ => ?_)
      by_cases h : B.bandWeight w c' b j₀ m q = 0
      · rw [h, zero_smul]
      · rw [(hδ0 q hq m (hweight h).1 (hband (hweight h).2)).2, smul_zero]
    let R₀ : F × Q → F := fun q => R j₀ (L q, q.2)
    refine ⟨Function.update O' j₀ V, Function.update R' j₀ R₀, fun j hj => ?_⟩
    by_cases hj₀ : j = j₀
    · subst hj₀
      simp only [Good, Function.update_self]
      refine ⟨hV, fun q hq => ⟨hSU hq, ?_⟩, ?_, fun q hq => ?_, fun q hq => ?_, ?_⟩
      · show (L q, q.2) ∈ O j₀
        rw [hLS q hq]
        exact hsub j₀ hq
      · exact (hR j₀).comp ((hL.mono Set.inter_subset_left).prodMk contDiff_snd.contDiffOn)
          fun q hq => hq.2
      · show R j₀ (L q, q.2) = q.1
        rw [hLS q hq]
        exact hfix j₀ q hq
      · exact hmem j₀ _ hq.2
      intro m hm q hq hqb
      have hne : m.succ ≠ j₀ := fun h => by
        have := Fin.le_def.1 hm
        rw [← h, Fin.val_succ, Fin.val_castSucc] at this
        omega
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      have ho : q ∉ off m := not_lt.2 ((le_of_lt hqb).trans
        (mul_le_mul_of_nonneg_right hcb.le (hw.pos m q).le))
      have hqΩ := hUΩ q hq.1 m hm ho
      refine ⟨hqΩ, fun hz => ?_⟩
      obtain ⟨hy, hys⟩ : (R' m.succ (π m q), q.2) ∈ S m.succ ∧
          B.proj m (R' m.succ (π m q)) = R' m.succ (π m q) :=
        ⟨(hdeep m hm).2.2.2.2.1 _ hqΩ, hS.support m _ ((hdeep m hm).2.2.2.2.1 _ hqΩ)⟩
      set y := R' m.succ (π m q) with hy_def
      -- the point of the stratum over the point
      have hz₀ : (q.1 + δ m q, q.2) ∈ S j₀ := by
        exact hz.1
      have hrad : ∀ m' : Fin i, m' ≤ m → B.radial m' (q.1 + δ m q) = B.radial m' q.1 :=
        fun m' hm' => by
          rw [map_add, add_eq_left]
          show B.radial m' (y - B.proj m q.1) = 0
          rw [← hys, ← map_sub, B.radial_proj, if_neg hm'.not_gt]
      have hLq : L q = q.1 + δ m q := by
        refine congrArg (q.1 + ·) (sum_bandWeight_smul hm
          (bandCutoff_eq_one hw hab hqb) _ _ rfl fun m' hm' hne' => ?_)
        -- a shallower band corrects in the same way
        obtain ⟨hj', ho'⟩ := hweight hne'
        have hb' : (q.1 + δ m q, q.2) ∈ B.band w c m' := by
          show |B.radial m' (q.1 + δ m q)| < _
          rw [hrad m' hm'.le]
          exact hUfits q hq.1 m m' hm hj' ho ho'
        have hb₀ : (B.proj m' (q.1 + δ m q), q.2) ∈ B.band w c m := by
          show |B.radial m (B.proj m' (q.1 + δ m q))| < c * w m (B.proj m' (q.1 + δ m q), q.2)
          rw [B.radial_proj, if_pos hm', hrad m le_rfl,
            ← hw.proj m (B.proj m' (q.1 + δ m q), q.2)]
          simp only [(B.proj_proj hm'.le (q.1 + δ m q)).1]
          rw [hw.proj m (q.1 + δ m q, q.2)]
          exact hUfits q hq.1 m m hm hm ho ho
        have hq' : π m' q ∈ B.band w c' m := by
          show |B.radial m (B.proj m' q.1)| < c' * w m (B.proj m' q.1, q.2)
          rw [B.radial_proj, if_pos hm', ← hw.proj m (B.proj m' q.1, q.2)]
          simp only [(B.proj_proj hm'.le q.1).1]
          rw [hw.proj m q]
          exact hqb
        have heq : B.replace m (π m' q).1 (R' m.succ (B.proj m (π m' q).1, q.2)) =
            B.proj m' (q.1 + δ m q) := by
          have hy' : B.proj m' y = y := by rw [← hys, (B.proj_proj hm'.le _).2]
          have hδ' : B.proj m' (δ m q) = y - B.proj m q.1 := by
            show B.proj m' (y - B.proj m q.1) = _
            rw [map_sub, hy', (B.proj_proj hm'.le q.1).2]
          show B.proj m' q.1 + (R' m.succ (B.proj m (B.proj m' q.1), q.2) -
            B.proj m (B.proj m' q.1)) = B.proj m' (q.1 + δ m q)
          rw [(B.proj_proj hm'.le q.1).1, map_add, hδ']
        have hle : m'.succ ≤ m.castSucc := by
          rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          exact hm'
        obtain ⟨-, hcomp⟩ := (hdeep m' hj').2.2.2.2.2 m hle _ (hUΩ q hq.1 m' hj' ho') hq'
        have hmem' : (B.proj m' (q.1 + δ m q), q.2) ∈ S m'.succ ∩ B.band w c m :=
          ⟨hS.proj_mem m' j₀ hj' (q.1 + δ m q, q.2) hz₀ hb', hb₀⟩
        rw [← heq] at hmem'
        show R' m'.succ (π m' q) - B.proj m' q.1 = δ m q
        rw [hcomp hmem']
        simp only [π, replace, δ, (B.proj_proj hm'.le q.1).1]
        abel
      show R j₀ (L q, q.2) = _
      rw [hLq, hfix j₀ _ hz₀]
      simp only [δ, replace, ← hy_def, π]
    · have hlt : i < (j : ℕ) + t := by
        have : (j : ℕ) ≠ i - t := fun h => hj₀ (Fin.ext h)
        omega
      have hne : ∀ m : Fin i, j ≤ m.castSucc → m.succ ≠ j₀ := fun m hm h => by
        have h1 := Fin.le_def.1 hm
        have h2 : (m : ℕ) + 1 = i - t := congrArg Fin.val h
        rw [Fin.val_castSucc] at h1
        omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg j hlt
      simp only [Good, Function.update_of_ne hj₀]
      refine ⟨h1, h2, h3, h4, h5, fun m hm => ?_⟩
      rw [Function.update_of_ne (hne m hm), Function.update_of_ne (hne m hm)]
      exact h6 m hm

variable {a' : ℝ} {T O : Fin (i + 1) → Set (F × Q)} {R h : Fin (i + 1) → F × Q → F}

end CobordismSingularities.Extend.BandCoords
