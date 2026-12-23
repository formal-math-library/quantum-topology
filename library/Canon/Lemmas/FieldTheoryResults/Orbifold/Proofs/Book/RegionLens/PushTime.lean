/-
The time of the pushed book along the rays at the faces.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookDrawn
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Shift

/-!
# The time of a pushed point

With a smooth cut off supported before `c` the moved time is smooth with a positive derivative,
keeps between times that are at the seam or between `c` and `1 - c`, where it stands still.
The faces of a timed layering at the start and at the end are those of triangles that no flip
has met yet, or will meet any more; the other faces are between the first and the last window.

## Main definitions

* `FieldTheoryResults.Orbifold.faceTri`: the triangle of a face.

## Main results

* `FieldTheoryResults.Orbifold.lensTime_eq_sum`, `FieldTheoryResults.Orbifold.deriv_lensTime_pos`: the moved time.
* `FieldTheoryResults.Orbifold.lowerFace_first_or_le`, `FieldTheoryResults.Orbifold.upperFace_last_or_le`: the
  levels of the faces.
* `FieldTheoryResults.Orbifold.eventually_faceWeights`: weights near those of a barycentre.
-/

open Set Filter Topology
open scoped ContDiff
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.TetraSystem (faceWeights)

noncomputable section

namespace FieldTheoryResults.Orbifold

section Time

variable {Y : Type} [TopologicalSpace Y] {ρ : Y → ℝ} {χ : ℝ → ℝ} {h : ℝ}
  (H : IsLensProfile ρ χ h) {μ : Y → Y} {c : ℝ} (hc : c ≤ 1 / 2)
  (hzero : ∀ s, c ≤ s → χ s = 0)

omit [TopologicalSpace Y] in
include hc hzero in
/-- The moved time with both motions at every time. -/
theorem lensTime_eq_sum (p : Y) (t : ℝ) :
    lensTime ρ χ μ p t = t + ρ p * χ t - ρ (μ p) * χ (1 - t) := by
  simp only [lensTime]
  split_ifs with ht
  · rw [hzero (1 - t) (by linarith), mul_zero, sub_zero]
  · rw [hzero t (hc.trans (not_le.1 ht).le), mul_zero, add_zero]

omit [TopologicalSpace Y] in
include hc hzero in
/-- The moved time is smooth. -/
theorem contDiff_lensTime (hχ : ContDiff ℝ ∞ χ) (p : Y) :
    ContDiff ℝ ∞ (lensTime ρ χ μ p) := by
  rw [funext (lensTime_eq_sum (ρ := ρ) (μ := μ) hc hzero p)]
  exact (contDiff_id.add (contDiff_const.mul hχ)).sub
    (contDiff_const.mul (hχ.comp (contDiff_const.sub contDiff_id)))

include H in
/-- Below the bound the motion keeps a positive speed. -/
theorem add_mul_deriv_pos (hχ : ContDiff ℝ ∞ χ) {p : Y} (hp : ρ p < h) (t : ℝ) :
    0 < 1 + ρ p * deriv χ t := by
  have hd : HasDerivAt (fun s => s + h * χ s) (1 + h * deriv χ t) t :=
    (hasDerivAt_id t).add ((hχ.differentiable (by simp) t).hasDerivAt.const_mul h)
  have hm := hd.deriv ▸ H.strictMono.monotone.deriv_nonneg (x := t)
  have h₀ := (H.height_mem p).1
  rcases le_or_gt 0 (deriv χ t) with hs | hs
  · linarith [mul_nonneg h₀ hs]
  · linarith [mul_lt_mul_of_neg_right hp hs]

include H hc hzero in
/-- **The moved time has a positive derivative** below the bound. -/
theorem deriv_lensTime_pos (hχ : ContDiff ℝ ∞ χ) {p : Y} (hp : ρ p < h) (hp' : ρ (μ p) < h)
    (t : ℝ) : 0 < deriv (lensTime ρ χ μ p) t := by
  have hd := fun s => (hχ.differentiable (by simp) s).hasDerivAt
  have hz : ∀ s, c ≤ s → deriv χ s = 0 := fun s hs => by
    refine tendsto_nhds_unique (((hχ.continuous_deriv (by simp)).tendsto s).mono_left
      (nhdsWithin_le_nhds (s := Ioi s))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
    have e : χ =ᶠ[𝓝 u] fun _ => 0 :=
      eventually_of_mem (Ioi_mem_nhds (hs.trans_lt hu)) fun v hv => hzero v (mem_Ioi.1 hv).le
    simp [e.deriv_eq]
  have hg : HasDerivAt (fun s => s + ρ p * χ s - ρ (μ p) * χ (1 - s))
      (1 + ρ p * deriv χ t + ρ (μ p) * deriv χ (1 - t)) t := by
    have h₂ := ((hd (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)).const_mul (ρ (μ p))
    refine (((hasDerivAt_id t).add ((hd t).const_mul (ρ p))).sub h₂).congr_deriv ?_
    ring
  rw [funext (lensTime_eq_sum (ρ := ρ) (μ := μ) hc hzero p), hg.deriv]
  rcases le_or_gt c t with ht | ht
  · rw [hz _ ht, mul_zero, add_zero]
    exact add_mul_deriv_pos H hχ hp' (1 - t)
  · rw [hz (1 - t) (by linarith), mul_zero, add_zero]
    exact add_mul_deriv_pos H hχ hp t

include H hzero in
/-- **The moved time keeps between two times** that are at the seam or off the margins. -/
theorem lensTime_mem_between (p : Y) {t A B : ℝ} (ht : t ∈ Icc A B)
    (hA : A = 0 ∨ A ∈ Icc c (1 - c)) (hB : B = 1 ∨ B ∈ Icc c (1 - c)) :
    lensTime ρ χ μ p t ∈ Icc A B := by
  have hm := (strictMono_lensTime H (μ := μ) p).monotone
  have hself : ∀ u ∈ Icc c (1 - c), lensTime ρ χ μ p u = u := fun u hu =>
    lensTime_eq_self p (hzero u hu.1) (hzero _ (by linarith [hu.2]))
  refine ⟨le_trans ?_ (hm ht.1), (hm ht.2).trans ?_⟩
  · rcases hA with rfl | hA
    · rw [lensTime_zero H]
      exact (H.height_mem p).1
    · exact (hself A hA).ge
  · rcases hB with rfl | hB
    · rw [lensTime_one H]
      linarith [(H.height_mem (μ p)).1]
    · exact (hself B hB).le

end Time

/-- Weights near those of the barycentre are those of points near it. -/
theorem eventually_faceWeights {Q : stdSimplex ℝ (Fin 3) → Prop}
    (h : ∀ᶠ q in 𝓝 (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)), Q q) (s : ℝ) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s), ∀ q : stdSimplex ℝ (Fin 3),
      (q : Fin 3 → ℝ) = faceWeights z.1 z.2.1 → Q q := by
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  have hw : Tendsto (fun z : ℝ × ℝ × ℝ => faceWeights z.1 z.2.1) (𝓝 ((0 : ℝ), (0 : ℝ), s))
      (𝓝 ((stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ)) := by
    have hc : Continuous fun z : ℝ × ℝ × ℝ => faceWeights z.1 z.2.1 := continuous_pi fun i => by
      fin_cases i <;> simp [faceWeights] <;> fun_prop
    refine hc.tendsto' _ _ (funext fun i => ?_)
    show _ = (Fintype.card (Fin 3) : ℝ)⁻¹
    fin_cases i <;> simp [faceWeights]
  exact hw.eventually h

/-- The triangle of a face in its stage. -/
abbrev faceTri {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ)
    (a : Fin L.flips × Fin 4) : C(stdSimplex ℝ (Fin 3), Y) :=
  L.tri (L.stageOf a).1 (L.stageOf a).2

section Levels

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ)
  (hlev : ∀ a : Fin L.flips × Fin 4, L.faceLevel a ∈
    bif L.isUpperFace a then Icc ((((a.1 : ℕ) : ℝ) + 1) / L.flips) 1
    else Icc (0 : ℝ) ((a.1 : ℕ) / L.flips))
include hlev

/-- **A lower face** is at the start, its triangle being a first one, or after the first flip. -/
theorem lowerFace_first_or_le {a : Fin L.flips × Fin 4} (ha : L.isUpperFace a = false) :
    (L.faceLevel a = 0 ∧ faceTri L a = L.tri 0 (L.stageOf a).2) ∨
      L.faceLevel a ∈ Icc (1 / (L.flips : ℝ)) (1 - 1 / L.flips) := by
  classical
  obtain ⟨k, j⟩ := a
  obtain ⟨b, rfl⟩ := (eq_lowerFace_or_eq_upperFace (L.order k) j).resolve_right fun ⟨b, hb⟩ => by
    rw [hb, L.isUpperFace_upperFace] at ha
    simp at ha
  simp only [faceTri, L.stageOf_lowerFace]
  by_cases hf : ∀ m : Fin L.flips, m < k → L.Keeps m (L.pair k b)
  · exact Or.inl ⟨L.faceLevel_first k b hf,
      ((L.stable_of_keeps (Nat.zero_le k) k.isLt.le fun m _ hm => hf m (Fin.lt_def.2 hm)).1).symm⟩
  refine Or.inr ?_
  push Not at hf
  obtain ⟨m₀, hm₀, hne⟩ := hf
  set s := Finset.univ.filter fun m : Fin L.flips => m < k ∧ ¬ L.Keeps m (L.pair k b)
  have hs : s.Nonempty := ⟨m₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm₀, hne⟩⟩
  obtain ⟨hmk, hm⟩ := (Finset.mem_filter.1 (s.max'_mem hs)).2
  obtain ⟨b', hb'⟩ := not_forall_not.1 hm
  have e := L.faceLevel_next hmk hb'.symm fun q hq hqk => hb' ▸ by_contra fun hn =>
    (s.le_max' q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hqk, hn⟩)).not_gt hq
  have hup := hlev (s.max' hs, upperFace (L.order (s.max' hs)) b')
  rw [L.isUpperFace_upperFace, cond_true, e] at hup
  have hlow := hlev (k, lowerFace (L.order k) b)
  rw [L.isUpperFace_lowerFace, cond_false] at hlow
  have hF : (0 : ℝ) < L.flips := Nat.cast_pos.2 k.pos
  refine ⟨le_trans ?_ hup.1, hlow.2.trans ?_⟩
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) hF.le
  · rw [le_sub_iff_add_le, ← add_div, div_le_one hF]
    exact_mod_cast k.isLt

/-- **An upper face** is at the end, its triangle being a last one, or before the last flip. -/
theorem upperFace_last_or_le {a : Fin L.flips × Fin 4} (ha : L.isUpperFace a = true) :
    (L.faceLevel a = 1 ∧
        faceTri L a = L.tri L.flips (L.stageOf a).2) ∨
      L.faceLevel a ∈ Icc (1 / (L.flips : ℝ)) (1 - 1 / L.flips) := by
  classical
  obtain ⟨k, j⟩ := a
  obtain ⟨b, rfl⟩ := (eq_lowerFace_or_eq_upperFace (L.order k) j).resolve_left fun ⟨b, hb⟩ => by
    rw [hb, L.isUpperFace_lowerFace] at ha
    simp at ha
  simp only [faceTri, L.stageOf_upperFace]
  by_cases hf : ∀ m : Fin L.flips, k < m → L.Keeps m (L.pair k b)
  · exact Or.inl ⟨L.faceLevel_last k b hf,
      (L.stable_of_keeps (show k.1 + 1 ≤ L.flips from k.isLt) le_rfl
        fun m hm _ => hf m (Fin.lt_def.2 hm)).1⟩
  refine Or.inr ?_
  push Not at hf
  obtain ⟨m₀, hm₀, hne⟩ := hf
  set s := Finset.univ.filter fun m : Fin L.flips => k < m ∧ ¬ L.Keeps m (L.pair k b)
  have hs : s.Nonempty := ⟨m₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm₀, hne⟩⟩
  obtain ⟨hkm, hm⟩ := (Finset.mem_filter.1 (s.min'_mem hs)).2
  obtain ⟨b', hb'⟩ := not_forall_not.1 hm
  have e := L.faceLevel_next hkm hb' fun q hq hqm => by_contra fun hn =>
    (s.min'_le q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, hn⟩)).not_gt hqm
  have hlow := hlev (s.min' hs, lowerFace (L.order (s.min' hs)) b')
  rw [L.isUpperFace_lowerFace, cond_false, ← e] at hlow
  have hup := hlev (k, upperFace (L.order k) b)
  rw [L.isUpperFace_upperFace, cond_true] at hup
  have hF : (0 : ℝ) < L.flips := Nat.cast_pos.2 k.pos
  refine ⟨le_trans ?_ hup.1, hlow.2.trans ?_⟩
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) hF.le
  · rw [le_sub_iff_add_le, ← add_div, div_le_one hF]
    exact_mod_cast (s.min' hs).isLt

end Levels

end FieldTheoryResults.Orbifold

end
