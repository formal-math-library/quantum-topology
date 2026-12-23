/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Timing
import Canon.Lemmas.Braid.ConfLoop.Destabilise

/-!
# From the kept strands of a drawing to the drawing of their word

In the pages the kept strands move in three stages: their time is changed to that of the letters,
they move along segments to the strands of their word in time with them, and the time is changed
back.  All the while they keep a distance of one and stand about the angle `0`.

## Main definitions

* `ShortProofs.SurgeryHQFT.keptSlot hn i`: the kept slot of rank `i`.
* `ShortProofs.SurgeryHQFT.keptFamily w hn`: the moving strands, as radius and height.

## Main results

* `ShortProofs.SurgeryHQFT.one_le_keptFamily_dist`: they keep apart.
* `ShortProofs.SurgeryHQFT.keptFamily_zero`, `keptFamily_one`: the two drawings.
* `ShortProofs.SurgeryHQFT.keptFamily_of_abs_le`: they stand about the angle `0`.
-/

open Set Function
open Braid Braid.ClosedBraid FieldTheoryResults.SurgeryHQFT
open scoped ContDiff

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {n n' : ℕ} {K : Fin n → Bool} (hn : slotRank K n = n')

/-- The kept slot of a rank. -/
def keptSlot (i : Fin n') : Fin n :=
  (exists_kept_slotRank_eq (K := K) (i.isLt.trans_eq hn.symm)).choose

/-- The slot of a rank is kept. -/
theorem keptSlot_kept (i : Fin n') : K (keptSlot hn i) :=
  (exists_kept_slotRank_eq (K := K) (i.isLt.trans_eq hn.symm)).choose_spec.1

/-- The slot of a rank has that rank. -/
theorem slotRank_keptSlot (i : Fin n') : slotRank K (keptSlot hn i) = i :=
  (exists_kept_slotRank_eq (K := K) (i.isLt.trans_eq hn.symm)).choose_spec.2

/-- A kept slot is that of its rank. -/
theorem keptSlot_eq {k : Fin n} (hk : K k) {i : Fin n'} (hi : i.val = slotRank K k) :
    keptSlot hn i = k :=
  eq_of_slotRank_eq (keptSlot_kept hn i) hk ((slotRank_keptSlot hn i).trans hi)

/-- The kept slots are in the order of their ranks. -/
theorem strictMono_keptSlot : StrictMono (keptSlot hn) := fun i j h => by
  rcases lt_trichotomy (keptSlot hn i) (keptSlot hn j) with h' | h' | h'
  · exact h'
  · exact absurd (Fin.ext ((slotRank_keptSlot hn i).symm.trans
      ((congrArg (fun k : Fin n => slotRank K k) h').trans (slotRank_keptSlot hn j)))) h.ne
  · have := slotRank_lt (keptSlot_kept hn j) (Fin.lt_def.1 h')
    rw [slotRank_keptSlot, slotRank_keptSlot] at this
    exact absurd (Fin.lt_def.1 h) this.not_gt

variable (w : List (Fin (n - 1) × Bool)) (hinv : ∀ k, K (strandPerm w k) = K k)

include hinv in
/-- The permutation of the kept slots is that of their word. -/
theorem keptSlot_strandPerm (i : Fin n') :
    keptSlot hn (strandPerm (dropWord n' w K) i) = strandPerm w (keptSlot hn i) := by
  refine keptSlot_eq hn ((hinv _).trans (keptSlot_kept hn i)) ?_
  rw [strandPerm_dropWord w K hn _ (keptSlot_kept hn i) i (slotRank_keptSlot hn i).symm,
    show K ∘ (strandPerm w).symm = K from funext fun j => by
      simpa using (hinv ((strandPerm w).symm j)).symm]

include hinv in
/-- Whole turns commute with taking kept slots. -/
theorem keptSlot_strandPerm_zpow (m : ℤ) (i : Fin n') :
    keptSlot hn ((strandPerm (dropWord n' w K) ^ m) i) =
      (strandPerm w ^ m) (keptSlot hn i) := by
  induction m using Int.induction_on generalizing i with
  | zero => simp
  | succ m ih => rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      keptSlot_strandPerm hn w hinv]
  | pred m ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    congr 1
    rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.eq_symm_apply,
      ← keptSlot_strandPerm hn w hinv, Equiv.apply_symm_apply]

/-- The progress of the stage `m` of the three at the time `u`. -/
def stage (m : ℕ) (u : ℝ) : ℝ :=
  Real.smoothTransition (3 * u - m)

/-- The moving strand of a rank on one turn. -/
def keptTurn (u : ℝ) (i : Fin n') (θ : ℝ) : ℝ × ℝ :=
  let t := w.length * (θ / Real.pi - 1 / 2)
  (1 - stage 1 u) • pagePos n (strand w (keptSlot hn i)
      ((1 - stage 0 u) * t + stage 0 u * letterTime w.length t)) +
    stage 1 u • pagePos n' (strand (dropWord n' w K) i ((1 - stage 2 u) * keptTime w K t +
      stage 2 u * ((dropWord n' w K).length * (θ / Real.pi - 1 / 2))))

/-- The moving strand of a rank. -/
def keptFamily (u : ℝ) (i : Fin n') (θ : ℝ) : ℝ × ℝ :=
  (monodromyExtend (strandPerm (dropWord n' w K)) (fun a s => (keptTurn hn w u a s).1) i θ,
    monodromyExtend (strandPerm (dropWord n' w K)) (fun a s => (keptTurn hn w u a s).2) i θ)

/-- The place at which the strand of a rank stands. -/
def keptPlace (u : ℝ) (i : Fin n') : ℝ :=
  (1 - stage 1 u) * ((n : ℝ) - (keptSlot hn i).val) + stage 1 u * ((n' : ℝ) - i.val)

/-- After a full turn a moving strand goes on as that of the rank it has reached. -/
theorem keptFamily_add_two_pi (u : ℝ) (i : Fin n') (θ : ℝ) :
    keptFamily hn w u i (θ + 2 * Real.pi) =
      keptFamily hn w u (strandPerm (dropWord n' w K) i) θ :=
  by simp only [keptFamily, monodromyExtend_add_two_pi]

/-- At any angle a moving strand is that of one turn. -/
theorem exists_keptFamily_eq (u : ℝ) (θ : ℝ) : ∃ (π : Equiv.Perm (Fin n')) (s : ℝ),
    ∀ i, keptFamily hn w u i θ = keptTurn hn w u (π i) s :=
  ⟨strandPerm (dropWord n' w K) ^ turns θ, θ - turns θ * (2 * Real.pi), fun _ => rfl⟩

/-- In the first quarter turn and before, a moving strand is at its place. -/
theorem keptTurn_of_le (u : ℝ) (i : Fin n') {θ : ℝ} (hθ : θ ≤ Real.pi / 2) :
    keptTurn hn w u i θ = (keptPlace hn u i, 0) := by
  have hx : θ / Real.pi - 1 / 2 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ Real.pi_pos]; linarith
  have hL : (w.length : ℝ) * (θ / Real.pi - 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
  have hL' : ((dropWord n' w K).length : ℝ) * (θ / Real.pi - 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
  have h0 : 0 ≤ stage 0 u ∧ stage 0 u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h2 : 0 ≤ stage 2 u ∧ stage 2 u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  simp only [keptTurn, letterTime_of_nonpos _ hL, keptTime_of_nonpos _ _ hL, mul_zero, add_zero,
    zero_add]
  rw [strand_of_nonpos w _ (mul_nonpos_of_nonneg_of_nonpos (by linarith [h0.2]) hL),
    strand_of_nonpos _ i (mul_nonpos_of_nonneg_of_nonpos h2.1 hL'), pagePos_natCast,
    pagePos_natCast]
  exact Prod.ext rfl (by simp)

include hinv in
/-- In the last quarter turn and after, a moving strand is at the place where it goes on. -/
theorem keptTurn_of_ge (u : ℝ) (i : Fin n') {θ : ℝ} (hθ : 3 * Real.pi / 2 ≤ θ) :
    keptTurn hn w u i θ = (keptPlace hn u (strandPerm (dropWord n' w K) i), 0) := by
  have hx : 1 ≤ θ / Real.pi - 1 / 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ Real.pi_pos]; linarith
  have hL : (w.length : ℝ) ≤ w.length * (θ / Real.pi - 1 / 2) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hx
  have hL' : ((dropWord n' w K).length : ℝ) ≤
      (dropWord n' w K).length * (θ / Real.pi - 1 / 2) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hx
  have h0 : 0 ≤ stage 0 u ∧ stage 0 u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h2 : 0 ≤ stage 2 u ∧ stage 2 u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  simp only [keptTurn, letterTime_of_ge _ hL, keptTime_of_ge w K hn hL]
  rw [strand_of_length_le w _ (by nlinarith), strand_of_length_le _ i (by nlinarith),
    pagePos_natCast, pagePos_natCast, ← keptSlot_strandPerm hn w hinv]
  exact Prod.ext rfl (by simp)

include hinv in
/-- **About the angle `0` the strands stand.** -/
theorem keptFamily_of_abs_le (u : ℝ) (i : Fin n') {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) :
    keptFamily hn w u i θ = (keptPlace hn u i, 0) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  rcases le_or_gt 0 θ with h | h
  · rw [keptFamily, monodromyExtend_of_mem_Ico _ _ _ ⟨h, by linarith⟩,
      monodromyExtend_of_mem_Ico _ _ _ ⟨h, by linarith⟩]
    exact keptTurn_of_le hn w u i h2
  · conv_lhs => rw [← (strandPerm (dropWord n' w K)).apply_symm_apply i, ← keptFamily_add_two_pi]
    rw [keptFamily, monodromyExtend_of_mem_Ico _ _ _ ⟨by linarith, by linarith⟩,
      monodromyExtend_of_mem_Ico _ _ _ ⟨by linarith, by linarith⟩]
    refine (keptTurn_of_ge hn w hinv u _ (by linarith)).trans ?_
    rw [Equiv.apply_symm_apply]

include hinv in
/-- **The moving strands are smooth in time and angle.** -/
theorem contDiff_keptFamily (i : Fin n') :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => keptFamily hn w p.1 i p.2 := by
  have hpi := Real.pi_pos
  have hst : ∀ m, ContDiff ℝ ∞ fun p : ℝ × ℝ => stage m p.1 := fun m =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have ht : ∀ L : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => L * (p.2 / Real.pi - 1 / 2) := fun L =>
    contDiff_const.mul ((contDiff_snd.div_const _).sub contDiff_const)
  have hturn : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => keptTurn hn w p.1 a p.2 := fun a => by
    refine ContDiff.add (ContDiff.smul (contDiff_const.sub (hst 1)) ?_) (ContDiff.smul (hst 1) ?_)
    · exact (contDiff_pagePos n).comp ((contDiff_strand w _).comp (ContDiff.add
        ((contDiff_const.sub (hst 0)).mul (ht _))
        ((hst 0).mul ((contDiff_letterTime _).comp (ht _)))))
    · exact (contDiff_pagePos n').comp ((contDiff_strand _ _).comp (ContDiff.add
        ((contDiff_const.sub (hst 2)).mul ((contDiff_keptTime _ _).comp (ht _)))
        ((hst 2).mul (ht _))))
  have hc : ∀ u a θ, -(Real.pi / 2) < θ → θ < 0 → keptTurn hn w u a (θ + 2 * Real.pi) =
      keptTurn hn w u (strandPerm (dropWord n' w K) a) θ := fun u a θ h1 h2 => by
    rw [keptTurn_of_ge hn w hinv u a (by linarith), keptTurn_of_le hn w u _ (by linarith)]
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u₀, θ₀⟩
  obtain ⟨hk1, hk2⟩ := (turns_eq_iff (θ := θ₀) (k := turns θ₀)).1 rfl
  set k := turns θ₀
  refine (((hturn ((strandPerm (dropWord n' w K) ^ k) i)).comp (contDiff_fst.prodMk
    (contDiff_snd.sub (contDiff_const (c := (k : ℝ) * (2 * Real.pi)))))).contDiffAt
      ).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds
    (show (k : ℝ) * (2 * Real.pi) - Real.pi / 2 < θ₀ by linarith) hk2)] with p hp
  simp only [keptFamily, comp_apply]
  refine Prod.ext ?_ ?_
  · exact monodromyExtend_eq_of_compat (g := fun a s => (keptTurn hn w p.1 a s).1) (by linarith)
      (fun a θ h1 h2 => congrArg Prod.fst (hc p.1 a θ h1 h2)) i k hp.1 hp.2
  · exact monodromyExtend_eq_of_compat (g := fun a s => (keptTurn hn w p.1 a s).2) (by linarith)
      (fun a θ h1 h2 => congrArg Prod.snd (hc p.1 a θ h1 h2)) i k hp.1 hp.2

/-- A moving strand is off the axis and near the plane of the pages' middles. -/
theorem keptFamily_mem (u : ℝ) (i : Fin n') (θ : ℝ) :
    1 ≤ (keptFamily hn w u i θ).1 ∧ |(keptFamily hn w u i θ).2| ≤ 1 / 2 := by
  obtain ⟨π, s, h⟩ := exists_keptFamily_eq hn w u θ
  rw [h i]
  have hu : stage 1 u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have key : ∀ {m : ℕ} (v : List (Fin (m - 1) × Bool)) j t,
      1 ≤ (pagePos m (strand v j t)).1 ∧ |(pagePos m (strand v j t)).2| ≤ 1 / 2 := fun v j t =>
    ⟨by simp only [pagePos]; linarith [(strand_re_mem v j t).2],
      by simpa [pagePos] using strand_abs_im_le v j t⟩
  simp only [keptTurn, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  generalize (1 - stage 0 u) * _ + _ = t₁
  generalize (1 - stage 2 u) * _ + _ = t₂
  obtain ⟨hr, hz⟩ := key w (keptSlot hn (π i)) t₁
  obtain ⟨hr', hz'⟩ := key (dropWord n' w K) (π i) t₂
  refine ⟨by nlinarith [hu.1, hu.2], (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (sub_nonneg.2 hu.2)]
  nlinarith [hu.1, hu.2]

/-- **Different moving strands keep a distance of one.** -/
theorem one_le_keptFamily_dist (u : ℝ) {i j : Fin n'} (hij : i ≠ j) (θ : ℝ) :
    1 ≤ ((keptFamily hn w u i θ).1 - (keptFamily hn w u j θ).1) ^ 2 +
      ((keptFamily hn w u i θ).2 - (keptFamily hn w u j θ).2) ^ 2 := by
  obtain ⟨π, s, h⟩ := exists_keptFamily_eq hn w u θ
  rw [h i, h j]
  set k := keptSlot hn (π i)
  set k' := keptSlot hn (π j)
  have hij' : π i ≠ π j := fun e => hij (π.injective e)
  have hkk : k ≠ k' := fun e => hij' ((strictMono_keptSlot hn).injective e)
  set t := (w.length : ℝ) * (s / Real.pi - 1 / 2)
  set t₁ := (1 - stage 0 u) * t + stage 0 u * letterTime w.length t with ht₁
  set t₂ := (1 - stage 2 u) * keptTime w K t +
    stage 2 u * ((dropWord n' w K).length * (s / Real.pi - 1 / 2)) with ht₂
  set D := strand w k t₁ - strand w k' t₁
  set D' := strand (dropWord n' w K) (π i) t₂ - strand (dropWord n' w K) (π j) t₂
  have hu : stage 1 u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hD : 1 ≤ ‖(1 - stage 1 u) • D + stage 1 u • D'‖ := by
    rcases le_or_gt (3 * u) 1 with h1 | h1
    · rw [show stage 1 u = 0 from Real.smoothTransition.zero_of_nonpos (by push_cast; linarith)]
      simpa using Exact.one_le_norm_strand_sub w hkk t₁
    rcases le_or_gt 2 (3 * u) with h2 | h2
    · rw [show stage 1 u = 1 from Real.smoothTransition.one_of_one_le (by push_cast; linarith)]
      simpa using Exact.one_le_norm_strand_sub (dropWord n' w K) hij' t₂
    have e0 : t₁ = letterTime w.length t := by
      rw [ht₁, show stage 0 u = 1 from Real.smoothTransition.one_of_one_le
        (by push_cast; linarith)]
      ring
    have e2 : t₂ = keptTime w K t := by
      rw [ht₂, show stage 2 u = 0 from Real.smoothTransition.zero_of_nonpos
        (by push_cast; linarith)]
      ring
    simp only [D, D', e0, e2]
    exact one_le_norm_kept_lerp w hn (keptSlot_kept hn _) (keptSlot_kept hn _) hkk
      (slotRank_keptSlot hn _).symm (slotRank_keptSlot hn _).symm t hu
  have hsq : 1 ≤ Complex.normSq ((1 - stage 1 u) • D + stage 1 u • D') := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hD]
  refine hsq.trans_eq ?_
  simp only [Complex.normSq_apply, keptTurn, pagePos, D, D', Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, Complex.sub_re, Complex.sub_im, k, k', t, t₁, t₂]
  ring

/-- The stages have not begun at the time `0`. -/
theorem stage_zero (m : ℕ) : stage m 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp)

/-- The stages are over at the time `1`. -/
theorem stage_one {m : ℕ} (hm : m ≤ 2) : stage m 1 = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  linarith

include hinv in
/-- **At the beginning the strands are the kept ones of the drawing.** -/
theorem keptFamily_zero (i : Fin n') (θ : ℝ) :
    keptFamily hn w 0 i θ = pagePos n (drawnPoint w (keptSlot hn i) θ) := by
  change keptTurn hn w 0 ((strandPerm (dropWord n' w K) ^ turns θ) i)
    (θ - turns θ * (2 * Real.pi)) = _
  simp only [keptTurn, stage_zero, zero_mul, add_zero, sub_zero, one_mul, one_smul, zero_smul,
    keptSlot_strandPerm_zpow hn w hinv]
  simp only [drawnPoint, turns, Int.fract]
  congr 3
  field_simp

/-- **At the end they are the drawing of their word.** -/
theorem keptFamily_one (i : Fin n') (θ : ℝ) :
    keptFamily hn w 1 i θ = pagePos n' (drawnPoint (dropWord n' w K) i θ) := by
  change keptTurn hn w 1 ((strandPerm (dropWord n' w K) ^ turns θ) i)
    (θ - turns θ * (2 * Real.pi)) = _
  simp only [keptTurn, stage_one le_rfl, stage_one (Nat.zero_le 2), stage_one one_le_two,
    sub_self, zero_mul, zero_add, one_mul, one_smul, zero_smul]
  simp only [drawnPoint, turns, Int.fract]
  congr 3
  field_simp

end ShortProofs.SurgeryHQFT
