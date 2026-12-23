import Canon.CobordismSingularities.Structured.Proofs.Extend.Approx
import Canon.CobordismSingularities.Structured.Proofs.Extend.BandedRetraction

/-!
# Extensions that are products in the bands

Smooth maps of open sets that satisfy the equations of the bands on closed families, with their
derivatives along given vectors, are corrected from the deepest stratum on to maps which satisfy
the equations in narrower bands on open sets, without change of the values and of these
derivatives on the families.

## Main results

* `CobordismSingularities.Extend.BandCoords.exists_isBandFamily_correct`: the correction.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Extend.BandCoords

variable {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {i : ℕ} {B : BandCoords F i} {w : Fin i → F × V → ℝ} {a b : ℝ}

/-- **Maps that are products in the bands on families extend as products in the bands.** -/
theorem exists_isBandFamily_correct (hw : B.IsWidth w) (ha : 0 ≤ a) (hab : a < b)
    {S : Fin (i + 1) → Set (F × V)} {T : Fin (i + 1) → F × V → Set (F × V)}
    {O : Fin (i + 1) → Set (F × V)} {P : Fin (i + 1) → F × V → F} (hO : ∀ j, IsOpen (O j))
    (hP : ∀ j, ContDiffOn ℝ ∞ (P j) (O j)) (hS : ∀ j, S j ⊆ O j)
    (hsupp : ∀ (m : Fin i), ∀ q ∈ O m.succ, B.proj m q.1 = q.1 →
      B.proj m (P m.succ q) = P m.succ q)
    (hband : ∀ (m : Fin i) (j : Fin (i + 1)), j ≤ m.castSucc → ∀ q ∈ S j, q ∈ B.band w b m →
      (B.proj m q.1, q.2) ∈ S m.succ ∧
        P j q = B.replace m q.1 (P m.succ (B.proj m q.1, q.2)) ∧
        ∀ v ∈ T j q, (B.proj m v.1, v.2) ∈ T m.succ (B.proj m q.1, q.2) ∧
          fderiv ℝ (P j) q v = B.replace m v.1
            (fderiv ℝ (P m.succ) (B.proj m q.1, q.2) (B.proj m v.1, v.2))) :
    ∃ (O' : Fin (i + 1) → Set (F × V)) (P' : Fin (i + 1) → F × V → F),
      B.IsBandFamily w a O' P' ∧ ∀ j, S j ⊆ O' j ∧
        ∀ q ∈ S j, P' j q = P j q ∧ ∀ v ∈ T j q, fderiv ℝ (P' j) q v = fderiv ℝ (P j) q v := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hab2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc : 0 ≤ c := ha.trans hac.le
  have hac2 : a ^ 2 < c ^ 2 := pow_lt_pow_left₀ hac ha two_ne_zero
  have hwc : ∀ m, Continuous (w m) := fun m => (hw.contDiff m).continuous
  let Good (j : Fin (i + 1)) (O' : Fin (i + 1) → Set (F × V))
      (P' : Fin (i + 1) → F × V → F) : Prop :=
    IsOpen (O' j) ∧ S j ⊆ O' j ∧ ContDiffOn ℝ ∞ (P' j) (O' j) ∧
      (∀ q ∈ S j, P' j q = P j q ∧ ∀ v ∈ T j q, fderiv ℝ (P' j) q v = fderiv ℝ (P j) q v) ∧
      (∀ m : Fin i, j ≤ m.castSucc → ∀ q ∈ O' j, q ∈ B.band w a m →
        (B.proj m q.1, q.2) ∈ O' m.succ ∧
          P' j q = B.replace m q.1 (P' m.succ (B.proj m q.1, q.2))) ∧
      ∀ m : Fin i, m.succ = j → ∀ q ∈ O' j, B.proj m q.1 = q.1 →
        B.proj m (P' j q) = P' j q
  suffices h : ∀ t : ℕ, ∃ O' P', ∀ j : Fin (i + 1), i < (j : ℕ) + t → Good j O' P' by
    obtain ⟨O', P', h⟩ := h (i + 1)
    have g := fun j => h j (by omega)
    exact ⟨O', P', ⟨fun j => (g j).1, fun j => (g j).2.2.1,
      fun m j hj q hq hq' => (g j).2.2.2.2.1 m hj q hq hq',
      fun m => (g m.succ).2.2.2.2.2 m rfl⟩, fun j => ⟨(g j).2.1, (g j).2.2.2.1⟩⟩
  intro t
  induction t with
  | zero => exact ⟨O, P, fun j hj => absurd hj (by omega)⟩
  | succ t ih =>
    obtain ⟨O', P', hg⟩ := ih
    by_cases ht : i < t
    · exact ⟨O', P', fun j _ => hg j (by omega)⟩
    let j₀ : Fin (i + 1) := ⟨i - t, by omega⟩
    have hdeep : ∀ m : Fin i, j₀ ≤ m.castSucc → Good m.succ O' P' := fun m hm => hg _ (by
      rw [Fin.le_def, Fin.val_castSucc] at hm
      simp only [Fin.val_succ, j₀] at hm ⊢
      omega)
    let π : Fin i → (F × V) →L[ℝ] F × V := fun m =>
      ((B.proj m).comp (ContinuousLinearMap.fst ℝ F V)).prod (ContinuousLinearMap.snd ℝ F V)
    let D : Fin i → F × V → F := fun m q => B.replace m q.1 (P' m.succ (π m q))
    let Ω : Fin i → Set (F × V) := fun m => π m ⁻¹' O' m.succ
    have hΩ : ∀ m, j₀ ≤ m.castSucc → IsOpen (Ω m) := fun m hm =>
      (hdeep m hm).1.preimage (π m).continuous
    have hD : ∀ m, j₀ ≤ m.castSucc → ContDiffOn ℝ ∞ (D m) (Ω m) := fun m hm =>
      contDiff_fst.contDiffOn.add (((hdeep m hm).2.2.1.comp (π m).contDiff.contDiffOn
        fun q hq => hq).sub ((B.proj m).contDiff.comp contDiff_fst).contDiffOn)
    let off : Fin i → Set (F × V) := fun m => {q | c * w m q < |B.radial m q.1|}
    have hoff : ∀ m, IsOpen (off m) := fun m => isOpen_lt (by fun_prop) (by fun_prop)
    let U : Set (F × V) := O j₀ ∩ ⋂ m : Fin i, if j₀ ≤ m.castSucc then off m ∪ Ω m else univ
    have hU : IsOpen U := (hO j₀).inter (isOpen_iInter_of_finite fun m => by
      split_ifs with h
      exacts [(hoff m).union (hΩ m h), isOpen_univ])
    have hUΩ : ∀ q ∈ U, ∀ m, j₀ ≤ m.castSucc → q ∉ off m → q ∈ Ω m := fun q hq m hm ho => by
      have := mem_iInter.1 hq.2 m
      rw [if_pos hm] at this
      exact this.resolve_left ho
    let L : F × V → F := fun q =>
      P j₀ q + ∑ m, B.bandWeight w a c j₀ m q • (D m q - P j₀ q)
    have hweight : ∀ {q : F × V} {m}, B.bandWeight w a c j₀ m q ≠ 0 →
        j₀ ≤ m.castSucc ∧ q ∉ off m := fun {q m} h => by
      have := not_imp_comm.1 (bandWeight_eq_zero hw hc hac2) h
      exact ⟨this.1, fun ho => lt_asymm (show c * w m q < _ from ho) this.2⟩
    have hterm : ∀ m, ContDiffOn ℝ ∞
        (fun q => B.bandWeight w a c j₀ m q • (D m q - P j₀ q)) U := fun m q hq => by
      by_cases hm : j₀ ≤ m.castSucc ∧ q ∉ off m
      · exact (contDiff_bandWeight hw hac2 j₀ m).contDiffAt.contDiffWithinAt.smul
          ((((hD m hm.1).contDiffAt ((hΩ m hm.1).mem_nhds (hUΩ q hq m hm.1 hm.2)))).sub
            ((hP j₀).contDiffAt ((hO j₀).mem_nhds hq.1))).contDiffWithinAt
      · refine ((contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_).contDiffWithinAt
        by_cases hm' : j₀ ≤ m.castSucc
        · refine Filter.eventually_of_mem ((hoff m).mem_nhds (not_not.1 fun h => hm ⟨hm', h⟩))
            fun q' hq' => ?_
          have : B.bandWeight w a c j₀ m q' = 0 := by
            by_contra h
            exact (hweight h).2 hq'
          simp [this]
        · exact Filter.Eventually.of_forall fun q' => by simp [bandWeight, hm']
    have hL : ContDiffOn ℝ ∞ L U :=
      ((hP j₀).mono inter_subset_left).add (ContDiffOn.sum fun m _ => hterm m)
    have hband' : ∀ {q : F × V} {m}, q ∉ off m → q ∈ B.band w b m := fun {q m} h =>
      (not_lt.1 h).trans_lt ((mul_lt_mul_iff_of_pos_right (hw.pos m q)).2 hcb)
    have hSU : S j₀ ⊆ U := fun q hq => ⟨hS j₀ hq, mem_iInter.2 fun m => by
      split_ifs with hm
      · by_cases ho : q ∈ off m
        · exact Or.inl ho
        · exact Or.inr ((hdeep m hm).2.1 (hband m j₀ hm q hq (hband' ho)).1)
      · trivial⟩
    have hfix : ∀ q ∈ S j₀, L q = P j₀ q ∧
        ∀ v ∈ T j₀ q, fderiv ℝ L q v = fderiv ℝ (P j₀) q v := by
      intro q hq
      have hval : ∀ m, B.bandWeight w a c j₀ m q ≠ 0 → D m q = P j₀ q := fun m hne => by
        obtain ⟨hm, ho⟩ := hweight hne
        obtain ⟨h1, h2, -⟩ := hband m j₀ hm q hq (hband' ho)
        rw [h2]
        exact congrArg (B.replace m q.1) ((hdeep m hm).2.2.2.1 _ h1).1
      refine ⟨add_eq_left.2 (Finset.sum_eq_zero fun m _ => ?_), fun v hv => ?_⟩
      · by_cases h : B.bandWeight w a c j₀ m q = 0
        · rw [h, zero_smul]
        · rw [hval m h, sub_self, smul_zero]
      have hd : ∀ m, DifferentiableAt ℝ
          (fun q => B.bandWeight w a c j₀ m q • (D m q - P j₀ q)) q := fun m =>
        ((hterm m).contDiffAt (hU.mem_nhds (hSU hq))).differentiableAt (by simp)
      have hdP : DifferentiableAt ℝ (P j₀) q :=
        ((hP j₀).contDiffAt ((hO j₀).mem_nhds (hS j₀ hq))).differentiableAt (by simp)
      show fderiv ℝ (fun q => P j₀ q + ∑ m, _) q v = _
      rw [(hdP.hasFDerivAt.fun_add (HasFDerivAt.fun_sum (u := Finset.univ)
        fun m _ => (hd m).hasFDerivAt)).fderiv]
      rw [add_apply, sum_apply, add_eq_left]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : j₀ ≤ m.castSucc ∧ q ∉ off m
      · have hq' := hUΩ q (hSU hq) m hm.1 hm.2
        obtain ⟨h1, h2, h3⟩ := hband m j₀ hm.1 q hq (hband' hm.2)
        obtain ⟨h4, h5⟩ := h3 v hv
        have hdD : HasFDerivAt (D m) (ContinuousLinearMap.fst ℝ F V +
            ((fderiv ℝ (P' m.succ) (π m q)).comp (π m) -
              (B.proj m).comp (ContinuousLinearMap.fst ℝ F V))) q :=
          hasFDerivAt_fst.fun_add ((((((hdeep m hm.1).2.2.1).contDiffAt
            ((hdeep m hm.1).1.mem_nhds hq')).differentiableAt (by simp)).hasFDerivAt.comp q
              (π m).hasFDerivAt).fun_sub ((B.proj m).hasFDerivAt.comp q hasFDerivAt_fst))
        have hzero : D m q - P j₀ q = 0 := by
          rw [h2]
          show B.replace m q.1 (P' m.succ (π m q)) - _ = 0
          rw [sub_eq_zero]
          exact congrArg (B.replace m q.1) ((hdeep m hm.1).2.2.2.1 _ h1).1
        rw [(((contDiff_bandWeight hw hac2 j₀ m).differentiable (by simp) q).hasFDerivAt.fun_smul
          (hdD.fun_sub hdP.hasFDerivAt)).fderiv]
        have hD0 : fderiv ℝ (P j₀) q v = v.1 + (fderiv ℝ (P' m.succ) (π m q) (π m v) -
            B.proj m v.1) := by
          rw [h5]
          exact congrArg (fun y => v.1 + (y - B.proj m v.1))
            (((hdeep m hm.1).2.2.2.1 _ h1).2 _ h4).symm
        simp [hzero, hD0]
      · have he : (fun q => B.bandWeight w a c j₀ m q • (D m q - P j₀ q)) =ᶠ[𝓝 q]
            fun _ => 0 := by
          by_cases hm' : j₀ ≤ m.castSucc
          · refine Filter.eventually_of_mem ((hoff m).mem_nhds
              (not_not.1 fun h => hm ⟨hm', h⟩)) fun q' hq' => ?_
            have : B.bandWeight w a c j₀ m q' = 0 := by
              by_contra h
              exact (hweight h).2 hq'
            simp [this]
          · exact Filter.Eventually.of_forall fun q' => by simp [bandWeight, hm']
        simp [he.fderiv_eq]
    have hne : ∀ m : Fin i, ∀ j, j ≤ m.castSucc → j₀ ≤ j → m.succ ≠ j₀ := fun m j hm h0 h => by
      have := Fin.le_def.1 (h0.trans hm)
      rw [← h, Fin.val_succ, Fin.val_castSucc] at this
      omega
    refine ⟨Function.update O' j₀ U, Function.update P' j₀ L, fun j hj => ?_⟩
    have hj₀le : j₀ ≤ j := by
      show i - t ≤ (j : ℕ)
      omega
    by_cases hj₀ : j = j₀
    · subst hj₀
      simp only [Good, Function.update_self]
      refine ⟨hU, hSU, hL, hfix, fun m hm q hq hqb => ?_, fun m' hm' q hq hp => ?_⟩
      swap
      · show B.proj m' (P j₀ q + ∑ m, B.bandWeight w a c j₀ m q • (D m q - P j₀ q)) = _
        have hP0 : B.proj m' (P j₀ q) = P j₀ q := by
          have hq₀ : q ∈ O j₀ := hq.1
          rw [← hm'] at hq₀ ⊢
          exact hsupp m' q hq₀ hp
        rw [map_add, map_sum, hP0]
        refine congrArg (P j₀ q + ·) (Finset.sum_congr rfl fun m _ => ?_)
        rw [map_smul, map_sub, hP0]
        by_cases h : B.bandWeight w a c j₀ m q = 0
        · rw [h, zero_smul, zero_smul]
        obtain ⟨hm, ho⟩ := hweight h
        have hle : m' ≤ m := by
          rw [← hm', Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hm
          exact Nat.le_of_succ_le hm
        have hY := (hdeep m hm).2.2.2.2.2 m rfl _ (hUΩ q hq m hm ho)
          (B.proj_proj le_rfl q.1).1
        refine congrArg (fun y => B.bandWeight w a c j₀ m q • (y - P j₀ q)) ?_
        show B.proj m' (q.1 + (P' m.succ (π m q) - B.proj m q.1)) = _
        rw [map_add, map_sub, hp, (B.proj_proj hle q.1).2]
        conv_lhs => rw [← hY, (B.proj_proj hle _).2, hY]
        rfl
      rw [Function.update_of_ne (hne m _ hm le_rfl), Function.update_of_ne (hne m _ hm le_rfl)]
      have ho : q ∉ off m := not_lt.2 ((le_of_lt hqb).trans
        (mul_le_mul_of_nonneg_right hac.le (hw.pos m q).le))
      refine ⟨hUΩ q hq m hm ho, ?_⟩
      show P j₀ q + ∑ m', B.bandWeight w a c j₀ m' q • (D m' q - P j₀ q) = _
      rw [sum_bandWeight_smul hm (bandCutoff_eq_one hw hac2 hqb)
        (fun m' => D m' q - P j₀ q) (D m q - P j₀ q) rfl fun m' hm' hne' => ?_]
      · exact add_sub_cancel _ _
      -- a shallower band gives the same value
      obtain ⟨hj', ho'⟩ := hweight hne'
      have hq' : (B.proj m' q.1, q.2) ∈ B.band w a m := by
        show |B.radial m (B.proj m' q.1)| < a * w m (B.proj m' q.1, q.2)
        rw [B.radial_proj, if_pos hm', ← hw.proj m (B.proj m' q.1, q.2)]
        simp only [(B.proj_proj hm'.le q.1).1]
        rw [hw.proj m q]
        exact hqb
      obtain ⟨-, hcomp⟩ := (hdeep m' hj').2.2.2.2.1 m (by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact hm') _ (hUΩ q hq m' hj' ho') hq'
      refine congrArg (· - P j₀ q) ?_
      show q.1 + (P' m'.succ (B.proj m' q.1, q.2) - B.proj m' q.1) = _
      rw [show ((B.proj m' q.1, q.2) : F × V) = π m' q from rfl, hcomp]
      simp only [replace, D, π, (B.proj_proj hm'.le q.1).1, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', Function.comp_apply,
        ContinuousLinearMap.coe_snd']
      abel
    · have hlt : i < (j : ℕ) + t := by
        have : (j : ℕ) ≠ i - t := fun h => hj₀ (Fin.ext h)
        omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg j hlt
      simp only [Good, Function.update_of_ne hj₀]
      refine ⟨h1, h2, h3, h4, fun m hm => ?_, h6⟩
      rw [Function.update_of_ne (hne m j hm hj₀le), Function.update_of_ne (hne m j hm hj₀le)]
      exact h5 m hm

end CobordismSingularities.Extend.BandCoords
