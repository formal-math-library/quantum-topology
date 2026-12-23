/-
An immersed bigon between the axis and a line gives a lune of the meander of the line.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneOfImmersion
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneSteps
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lunes of immersed bigons on a line

An immersed bigon with its lower side on the axis and its upper side along an injective line that
crosses the axis transversely: the crossings that the line passes between the times of the two
corners, in the order from the first corner to the second, form a lune, on the side to which the
second corner lies to the right of the first.
-/

noncomputable section

open Set Filter Real
open scoped Topology ContDiff

namespace BorderedFloer.CurveFloer

/-- A lune word only depends on the places between its ends. -/
theorem IsLuneWord.congr {w w' : ℕ → ℝ} {up b : Bool} {i j : ℕ} (h : IsLuneWord w up b i j) :
    (∀ x, i ≤ x → x ≤ j → w x = w' x) → i < j ∧ IsLuneWord w' up b i j := by
  have forward : ∀ {up : Bool} {p q : ℕ}, w p = w' p → w q = w' q → Forward w up p q →
      Forward w' up p q := fun hp hq h => by simpa [Forward, hp, hq] using h
  induction h with
  | peak h =>
    exact fun e => ⟨by omega, .peak (forward (e _ le_rfl (by omega)) (e _ (by omega) le_rfl) h)⟩
  | side h =>
    exact fun e => ⟨by omega, .side (forward (e _ (by omega) le_rfl) (e _ le_rfl (by omega)) h)⟩
  | @consPeak up i k j h child hchild rest ihc ihr =>
    intro e
    have hc := child.odd.1
    have hr := rest.odd.1
    exact ⟨by omega, .consPeak (forward (e _ le_rfl (by omega)) (e _ (by omega) (by omega)) h)
      (ihc fun x hx hx' => e x (by omega) (by omega)).2
      (forward (e _ (by omega) (by omega)) (e _ (by omega) (by omega)) hchild)
      (ihr fun x hx hx' => e x (by omega) hx').2⟩
  | @consSide up b i k j h child hchild rest ihc ihr =>
    intro e
    have hc := child.odd.1
    have hr := rest.odd.1
    exact ⟨by omega, .consSide (forward (e _ (by omega) (by omega)) (e _ le_rfl (by omega)) h)
      (ihc fun x hx hx' => e x (by omega) (by omega)).2
      (forward (e _ (by omega) (by omega)) (e _ (by omega) (by omega)) hchild)
      (ihr fun x hx hx' => e x (by omega) hx').2⟩

/-- An immersed bigon between the axis and an injective transverse line gives a lune of the
crossings that the line passes from the first corner to the second. -/
theorem exists_isLune_of_immersion {l : ℝ → ℝ × ℝ} (hl : Differentiable ℝ l)
    (hinj : Function.Injective l) (htr : ∀ t, (l t).2 = 0 → (deriv l t).2 ≠ 0)
    {f : ℝ × ℝ → ℝ × ℝ} {ψ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hψ : Differentiable ℝ ψ)
    (hjac : ∀ z ∈ lens, 0 < planeJacobian f z)
    (hlow : ∀ u ∈ Icc (-1 : ℝ) 1, (f (u, -lensHeight u)).2 = 0)
    (hup : ∀ u ∈ Icc (-1 : ℝ) 1, f (upperPoint u) = l (ψ u)) :
    ∃ (m : ℕ) (s : ℕ → ℝ) (up : ℕ → Bool), 0 < m ∧ s 0 = ψ (-1) ∧ s m = ψ 1 ∧
      (StrictMonoOn s (Iic m) ∨ StrictAntiOn s (Iic m)) ∧
      s '' Iic m = {τ | τ ∈ uIcc (ψ (-1)) (ψ 1) ∧ (l τ).2 = 0} ∧
      (∀ k < m, up (k + 1) = !up k ∧
        ∀ τ ∈ uIoo (s k) (s (k + 1)), if up k then 0 < (l τ).2 else (l τ).2 < 0) ∧
      up 0 = decide ((l (s 0)).1 < (l (s m)).1) ∧ (l (s 0)).1 ≠ (l (s m)).1 ∧
      IsLune (fun k => (l (s k)).1) (up 0) 0 m := by
  have hd : ∀ u ∈ Icc (-1 : ℝ) 1, fderiv ℝ f (upperPoint u) (sideDirection u) =
      deriv ψ u • deriv l (ψ u) := fun u hu =>
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) u hu).eq_deriv _
      (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_upperPoint u)).hasDerivWithinAt)
      ((((hl _).hasDerivAt.scomp u (hψ u).hasDerivAt).hasDerivWithinAt).congr hup (hup u hu))
  have hψ0 : ∀ u ∈ Icc (-1 : ℝ) 1, deriv ψ u ≠ 0 := fun u hu h => by
    obtain ⟨L, hL⟩ := exists_fderiv_equiv (hjac _ (upperPoint_mem_lens hu))
    have := hd u hu
    rw [h, zero_smul, ← hL, ContinuousLinearEquiv.coe_coe, L.map_eq_zero_iff] at this
    simpa [sideDirection] using congrArg Prod.fst this
  have hψi : InjOn ψ (Icc (-1 : ℝ) 1) := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero h hψ.continuous.continuousOn hab
      exact hψ0 c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩ hc0
    · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero h hψ.continuous.continuousOn hab.symm
      exact hψ0 c ⟨hb.1.trans hc.1.le, hc.2.le.trans ha.2⟩ hc0
  have hA : IsAxisLens f := ⟨hf, hjac, hlow, fun u hu h0 => by
    rw [hd u hu, Prod.smul_snd, smul_eq_mul]
    exact mul_ne_zero (hψ0 u hu) (htr _ (by rw [← hup u hu]; exact h0))⟩
  obtain ⟨m, u, up, hm, hu0, hum, hmono, himg, hside, hlune⟩ := hA.exists_isLune
    (fun a ha b hb h => hψi ha hb (hinj (by rw [← hup a ha, ← hup b hb]; exact h)))
  have huI : ∀ k ≤ m, u k ∈ crossTimes f := fun k hk => himg ▸ mem_image_of_mem u hk
  set w : ℕ → ℝ := fun k => (f (upperPoint (u k))).1
  have hw : ∀ k ≤ m, w k = (l (ψ (u k))).1 ∧ (l (ψ (u k))).2 = 0 := fun k hk => by
    rw [← hup _ (huI k hk).1]
    exact ⟨rfl, (huI k hk).2⟩
  have huu : ∀ k ≤ m, (l (ψ (u k))).1 = w k := fun k hk => (hw k hk).1.symm
  have hmonoψ : StrictMonoOn ψ (Icc (-1) 1) ∨ StrictAntiOn ψ (Icc (-1) 1) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) hψ.continuous.continuousOn hψi
  have hmaps : ∀ t ∈ Icc (-1 : ℝ) 1, ψ t ∈ uIcc (ψ (-1)) (ψ 1) := fun t ht => by
    rcases hmonoψ with h | h
    · exact Icc_subset_uIcc ⟨h.monotoneOn ⟨le_rfl, by norm_num⟩ ht ht.1,
        h.monotoneOn ht ⟨by norm_num, le_rfl⟩ ht.2⟩
    · exact Icc_subset_uIcc' ⟨h.antitoneOn ht ⟨by norm_num, le_rfl⟩ ht.2,
        h.antitoneOn ⟨le_rfl, by norm_num⟩ ht ht.1⟩
  have hlune' : IsLune (fun k => (l (ψ (u k))).1) (up 0) 0 m :=
    ⟨(hlune.1.congr fun x _ hx => (huu x hx).symm).2, by
      simpa [Forward, huu 0 (Nat.zero_le m), huu m le_rfl, w] using hlune.2⟩
  have hne : (l (ψ (u 0))).1 ≠ (l (ψ (u m))).1 ∧
      up 0 = decide ((l (ψ (u 0))).1 < (l (ψ (u m))).1) := by
    have h := hlune'.2
    unfold Forward at h
    cases h0 : up 0
    · simp only [h0, Bool.false_eq_true, if_false] at h
      exact ⟨h.ne', by simp [h.le]⟩
    · simp only [h0, if_true] at h
      exact ⟨h.ne, by simp [h]⟩
  refine ⟨m, fun k => ψ (u k), up, hm, congrArg ψ hu0, congrArg ψ hum, ?_, ?_, fun k hk => ⟨(hside k hk).1,
    fun τ hτ => ?_⟩, hne.2, hne.1, hlune'⟩
  · have hmapsI : MapsTo u (Iic m) (Icc (-1) 1) := fun k hk => (huI k hk).1
    exact hmonoψ.imp (fun h => h.comp hmono hmapsI) fun h => h.comp_strictMonoOn hmono hmapsI
  · refine Subset.antisymm ?_ fun τ hτ => ?_
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨hmaps _ (huI k hk).1, (hw k hk).2⟩
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc
        (hψ.continuous.continuousOn (s := uIcc (-1) 1)) hτ.1
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have htc : t ∈ crossTimes f := ⟨ht, by rw [hup t ht]; exact hτ.2⟩
      rw [← himg] at htc
      obtain ⟨k, hk, rfl⟩ := htc
      exact ⟨k, hk, rfl⟩
  have hlt : u k < u (k + 1) := hmono hk.le hk k.lt_succ_self
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc (hψ.continuous.continuousOn
    (s := uIcc (u k) (u (k + 1)))) (uIoo_subset_uIcc_self hτ)
  rw [uIcc_of_le hlt.le] at ht
  have htI : t ∈ Ioo (u k) (u (k + 1)) := by
    refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩ <;> rintro rfl
    · exact left_notMem_uIoo hτ
    · exact right_notMem_uIoo hτ
  obtain ⟨h0, hs⟩ := (hside k hk).2 t htI
  rw [hup t ⟨(huI k hk.le).1.1.trans ht.1, ht.2.trans (huI _ hk).1.2⟩] at h0 hs
  cases hb : up k
  · simp only [hb, Bool.false_eq_true, iff_false, not_lt, if_false] at hs ⊢
    exact hs.lt_of_ne h0
  · simp only [hb, iff_true, if_true] at hs ⊢
    exact hs

end BorderedFloer.CurveFloer

end
