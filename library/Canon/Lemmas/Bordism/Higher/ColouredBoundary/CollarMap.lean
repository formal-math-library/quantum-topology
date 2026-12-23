/-
Maps that straighten manifolds with boundary on a hyperplane near the boundary.
-/
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.CutEmbedding
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.InwardFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Collars of manifolds with boundary on a hyperplane

For families of manifolds with boundary on a hyperplane there is an embedding `Ψ` whose preimages
of them are products near the hyperplane: follow the flow of a field that points into them for the
time given by the distance from the hyperplane.

## Main definition and result

* `HigherBord.IsCollarMap`: the embeddings.
* `HigherBord.exists_isCollarMap`: they exist.
-/

open Set Function Filter Topology
open CobordismSingularities.Looping (imagePoint toAmbient_imagePoint continuous_imagePoint)
open scoped ContDiff NNReal

noncomputable section

namespace HigherBord

variable {r n d l m : ℕ} {D : CutDomain d l}

/-- There is a bounded smooth function that is the identity up to `1` and grows more slowly
afterwards. -/
theorem exists_collarTime : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∃ C, ∀ t, |τ t| ≤ C) ∧
    (∀ t, 0 ≤ deriv τ t) ∧ (∀ t, |t| ≤ 1 → τ t = t ∧ deriv τ t = 1) ∧
    ∀ t, 1 < |t| → deriv τ t < 1 := by
  let φ (t : ℝ) : ℝ := Real.smoothTransition (2 - t ^ 2)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 (t : ℝ) (ht : |t| ≤ 1) : φ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [(sq_le_one_iff_abs_le_one t).2 ht])
  have hφi : MeasureTheory.Integrable φ := hφ.continuous.integrable_of_hasCompactSupport
    (.intro (isCompact_closedBall 0 2) fun t ht => Real.smoothTransition.zero_of_nonpos (by
      have h2 : 2 < |t| := by simpa using ht
      nlinarith [sq_abs t]))
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, ∀ t, τ t = ∫ s in (0 : ℝ)..t, φ s := ⟨_, fun _ => rfl⟩
  have hd (t) : HasDerivAt τ (φ t) t :=
    (hφ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.congr_of_eventuallyEq (.of_forall hτ)
  have hd' : deriv τ = φ := funext fun t => (hd t).deriv
  refine ⟨τ, contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, hd' ▸ hφ⟩,
    ⟨∫ s, |φ s|, fun t => ?_⟩, fun t => hd' ▸ Real.smoothTransition.nonneg _, fun t ht =>
      ⟨?_, hd' ▸ h1 t ht⟩, fun t ht => hd' ▸ Real.smoothTransition.lt_one_of_lt_one ?_⟩
  · rw [hτ]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (MeasureTheory.setIntegral_le_integral hφi.norm (.of_forall fun _ => norm_nonneg _))
  · rw [hτ, intervalIntegral.integral_congr (g := fun _ => 1) fun s hs => h1 s ?_]
    · simp
    · exact le_trans (by simpa using abs_sub_left_of_mem_uIcc hs) ht
  · nlinarith [sq_abs t]

/-- The map `Ψ` is an embedding of the part over the base that maps the half-space onto itself, and
**the preimages of the manifolds with boundary** `S β` **are products near the hyperplane**. -/
structure IsCollarMap (D : CutDomain d l) (S : Fin m → Set (Total (r + 1) d l))
    (Ψ : Ambient (r + 1) d l → Ambient (r + 1) d l) : Prop extends IsCutEmbedding D Ψ where
  sign (x : Total (r + 1) d l) : x.2 ∈ D.base →
    SignType.sign ((imagePoint Ψ x).1 0) = SignType.sign (x.1 0)
  surj (y : Total (r + 1) d l) : y.2 ∈ D.base → 0 ≤ y.1 0 →
    ∃ x : Total (r + 1) d l, 0 ≤ x.1 0 ∧ imagePoint Ψ x = y
  collar (β) (x : Total (r + 1) d l) (a) : 0 ≤ x.1 0 → x.1 0 < 1 → 0 ≤ a → a < 1 →
    imagePoint Ψ x ∈ S β → imagePoint Ψ (update x.1 0 a, x.2) ∈ S β

/-- **Manifolds with boundary on a hyperplane have a collar.** -/
theorem exists_isCollarMap {S : Fin m → Set (Total (r + 1) d l)}
    (hS : ∀ β, IsHalfFamily n D (S β)) (hdisj : Pairwise (Function.onFun Disjoint S)) :
    ∃ Ψ, IsCollarMap D S Ψ := by
  obtain ⟨v, Θ, h⟩ := exists_isInwardFlow hS hdisj
  obtain ⟨τ, hτ, ⟨T, hT⟩, hτ0, hτ1, hτ2⟩ := exists_collarTime
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ∀ t, ρ t = t - τ t := ⟨_, fun _ => rfl⟩
  have hρd (t) : HasDerivAt ρ (1 - deriv τ t) t := ((hasDerivAt_id t).sub
    (hτ.differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq (.of_forall hρ)
  let B (x : Total (r + 1) d l) : Total (r + 1) d l := (x.1 - τ (x.1 0) • Pi.single 0 1, x.2)
  have hB (x) : (B x).1 0 = ρ (x.1 0) := by simp [B, hρ]
  let b (e : Ambient (r + 1) d l) : Ambient (r + 1) d l := (e.1 - τ (e.1 0) • Pi.single 0 1, e.2)
  have hb : ContDiff ℝ ∞ b := by fun_prop
  let ψ (e : Ambient (r + 1) d l) : Ambient (r + 1) d l := Θ (τ (e.1 0)) (b e)
  have hψ : ContDiff ℝ ∞ ψ := h.contDiff.comp ((hτ.comp (by fun_prop)).prodMk hb)
  have hfwd (e) : Θ (-τ (e.1 0)) (ψ e) = b e := by rw [← h.add, neg_add_cancel, h.zero]
  have hamb (t) (x : Total (r + 1) d l) : (imagePoint (Θ t) x).toAmbient = Θ t x.toAmbient :=
    toAmbient_imagePoint (h.simplex t) x
  have hadd (s t) (x : Total (r + 1) d l) :
      imagePoint (Θ s) (imagePoint (Θ t) x) = imagePoint (Θ (s + t)) x :=
    Total.toAmbient_injective (by rw [hamb, hamb, hamb, h.add])
  have hzero (x : Total (r + 1) d l) : imagePoint (Θ 0) x = x :=
    Total.toAmbient_injective (by rw [hamb, h.zero])
  have hback (x : Total (r + 1) d l) (t) :
      imagePoint (Θ t) (imagePoint ψ x) = imagePoint (Θ (t + τ (x.1 0))) (B x) :=
    hadd t (τ (x.1 0)) (B x)
  have hmono (e) : Monotone fun t => (Θ t e).1 0 := monotone_of_hasDerivAt_nonneg
    (fun t => hasDerivAt_pi.1 (h.hasDerivAt t e).fst 0) fun t => h.nonneg _
  have hle (x : Total (r + 1) d l) {t} (ht : 0 ≤ t) : x.1 0 ≤ (imagePoint (Θ t) x).1 0 :=
    (congrArg (fun e => e.1 0) (h.zero x.toAmbient)).symm.trans_le (hmono x.toAmbient ht)
  have hτm : Monotone τ := monotone_of_deriv_nonneg (hτ.differentiable (by simp)) hτ0
  have hρm : Monotone ρ := monotone_of_hasDerivAt_nonneg hρd fun t => sub_nonneg.2 (by
    rcases le_or_gt |t| 1 with ht | ht
    · exact (hτ1 t ht).2.le
    · exact (hτ2 t ht).le)
  have hρ0 {t} (ht : |t| ≤ 1) : ρ t = 0 := by rw [hρ, (hτ1 t ht).1, sub_self]
  have hρ1 {t} (ht : 1 < |t|) (s) := lt_of_monotone_of_hasDerivAt hρm (hρd t)
    (sub_pos.2 (hτ2 t ht)) s
  -- points of the hyperplane leave it
  have hpos {x : Total (r + 1) d l} (hx : x.2 ∈ D.base) (hx0 : x.1 0 = 0) (t) :
      (0 < t → 0 < (imagePoint (Θ t) x).1 0) ∧ (t < 0 → (imagePoint (Θ t) x).1 0 < 0) := by
    have h1 := lt_of_monotone_of_hasDerivAt (hmono x.toAmbient)
      (hasDerivAt_pi.1 (h.hasDerivAt 0 _).fst 0) (by rw [h.zero]; exact h.pos x hx hx0) t
    rw [h.zero, show x.toAmbient.1 0 = 0 from hx0] at h1
    exact h1
  obtain ⟨C, hC⟩ := h.norm_sub_le
  have hnorm (e) : ‖ψ e - e‖ ≤ C * T + T := by
    have h1 : b e - e = (-τ (e.1 0) • Pi.single 0 1, 0) := by simp [b, Prod.ext_iff]
    have h2 : ‖b e - e‖ ≤ T := by
      rw [h1]
      simpa [norm_smul, Prod.norm_def, Pi.norm_single] using hT (e.1 0)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b e) _).trans (add_le_add ?_ h2)
    exact (hC _ _).trans (mul_le_mul_of_nonneg_left (hT _) C.2)
  refine ⟨ψ, ⟨hψ, fun e => h.simplex _ _, ⟨_, hnorm⟩, fun x hx => h.mem_base _ (B x) hx,
    fun R K hK hKc => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x j hj => ?_⟩,
    fun x hx => ?_, fun y hy hy0 => ?_, fun β x a hx0 hx1 ha0 ha1 hx => ?_⟩
  · -- compact sets
    have h1 : Continuous fun q : ℝ × Total (r + 1) d l => (imagePoint (Θ q.1) q.2).2 :=
      (h.contDiff.continuous.comp (continuous_fst.prodMk (Total.continuous_toAmbient.comp
        continuous_snd))).snd.fst.prodMk continuous_snd.snd.snd
    refine ⟨_, ?_, ((isCompact_closedBall 0 T).prod
      ((isCompact_closedBall 0 (C * T + T + R)).prod hKc)).image h1, fun x hxR hx =>
        ⟨(-τ (x.1 0), imagePoint ψ x), ⟨?_, ?_, hx⟩, ?_⟩⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact h.mem_base q.1 q.2 (hK hq.2.2)
    · simpa using hT (x.1 0)
    · exact mem_closedBall_zero_iff.2 ((norm_le_norm_sub_add _ x.1).trans
        (add_le_add ((norm_fst_le _).trans (hnorm x.toAmbient)) hxR))
    · change (imagePoint (Θ (-τ (x.1 0))) (imagePoint ψ x)).2 = x.2
      rw [hback, neg_add_cancel, hzero]
  · -- a direction `w` that `ψ` forgets; follow the flow backwards from `ψ` to `b`
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hline : HasDerivAt (fun t : ℝ => x.toAmbient + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x.toAmbient
    have h1 : HasDerivAt (fun t : ℝ => ψ (x.toAmbient + t • w)) 0 0 :=
      ((hψ.differentiable (by simp) x.toAmbient).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
        (by simp)).congr_deriv hw
    obtain ⟨c, hc⟩ : ∃ c, deriv τ (x.1 0) = c := ⟨_, rfl⟩
    have h2 : HasDerivAt (fun t : ℝ => τ ((x.toAmbient + t • w).1 0)) (c * w.1 0) 0 :=
      hc ▸ (hτ.differentiable (by simp) (x.1 0)).hasDerivAt.comp_of_eq (0 : ℝ)
        (hasDerivAt_pi.1 hline.fst 0) (by simp [Total.toAmbient])
    have hQ : HasFDerivAt (fun p : ℝ × Ambient (r + 1) d l => Θ p.1 p.2) _
      (-τ (x.1 0), ψ x.toAmbient) := (h.contDiff.differentiable (by simp) _).hasFDerivAt
    have h3 := hQ.comp_hasDerivAt_of_eq (0 : ℝ) (h2.neg.prodMk h1) (by simp [Total.toAmbient])
    have h4 := hQ.comp_hasDerivAt_of_eq (0 : ℝ)
      (h2.neg.prodMk (hasDerivAt_const (0 : ℝ) (ψ x.toAmbient))) (by simp [Total.toAmbient])
    have h5 : HasDerivAt (fun t : ℝ => b (x.toAmbient + t • w))
        (-(c * w.1 0) • v (b x.toAmbient)) 0 := by
      refine (h3.congr_deriv (h4.unique ?_)).congr_of_eventuallyEq
        (.of_forall fun t => (hfwd (x.toAmbient + t • w)).symm)
      rw [← hfwd]
      exact (h.hasDerivAt (-τ (x.1 0)) (ψ x.toAmbient)).scomp_of_eq (0 : ℝ) h2.neg
        (by simp [Total.toAmbient])
    have hline1 : HasDerivAt (fun t : ℝ => (x.toAmbient + t • w).1) w.1 0 := hline.fst
    have hline2 : HasDerivAt (fun t : ℝ => (x.toAmbient + t • w).2) w.2 0 := hline.snd
    have h6 : (w.1 - (c * w.1 0) • Pi.single 0 1, w.2) = -(c * w.1 0) • v (b x.toAmbient) :=
      ((hline1.sub (h2.smul_const _)).prodMk hline2).unique h5
    have h7 : 0 < 1 - c + c * (v (b x.toAmbient)).1 0 := by
      rcases le_or_gt |x.1 0| 1 with h7 | h7
      · rw [← hc, (hτ1 _ h7).2, sub_self, zero_add, one_mul]
        exact h.pos (B x) hx ((hB x).trans (hρ0 h7))
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 (hc ▸ hτ2 _ h7))
          (mul_nonneg (hc ▸ hτ0 _) (h.nonneg _))
    have h8 : w.1 0 = 0 := by
      have h8 := congrArg (fun e => e.1 0) h6
      simp at h8
      exact (mul_eq_zero.1 (show (1 - c + c * (v (b x.toAmbient)).1 0) * w.1 0 = 0 by
        linear_combination h8)).resolve_left h7.ne'
    simpa [h8] using h6
  · -- injectivity
    have h1 {x y : Total (r + 1) d l} (hy : y.2 ∈ D.base)
        (hxy : imagePoint ψ x = imagePoint ψ y) (hlt : x.1 0 < y.1 0) : False := by
      have h2 := hback x (-τ (x.1 0))
      rw [neg_add_cancel, hzero, hxy, hback] at h2
      have h3 := (hle (B y) (t := -τ (x.1 0) + τ (y.1 0)) (by linarith [hτm hlt.le])).trans_eq
        (congrArg (fun x => x.1 0) h2)
      rw [hB, hB] at h3
      have hx1 : |x.1 0| ≤ 1 := not_lt.1 fun hx => ((hρ1 hx _).1 hlt).not_ge h3
      have hy1 : |y.1 0| ≤ 1 := not_lt.1 fun hy => ((hρ1 hy _).2 hlt).not_ge h3
      have h4 := (hpos (x := B y) hy ((hB y).trans (hρ0 hy1)) (-τ (x.1 0) + τ (y.1 0))).1
        (by rw [(hτ1 _ hx1).1, (hτ1 _ hy1).1]; linarith)
      rw [h2, hB, hρ0 hx1] at h4
      exact h4.false
    have h2 : x.1 0 = y.1 0 := le_antisymm (not_lt.1 fun hlt => h1 hx hxy.symm hlt)
      (not_lt.1 fun hlt => h1 hy hxy hlt)
    have h3 := hback x (-τ (x.1 0))
    rw [neg_add_cancel, hzero, hxy, hback, h2, neg_add_cancel, hzero] at h3
    have h4 : x.1 = y.1 := by simpa [B, h2] using (congrArg Prod.fst h3).symm
    exact Prod.ext h4 (congrArg Prod.snd h3).symm
  · -- cuts
    rcases hj with hj | hj
    · exact h.cut (τ (x.1 0)) (B x) j hj
    · have h1 := h.cut (-τ (x.1 0)) (imagePoint ψ x) j hj
      rw [← hamb, hback, neg_add_cancel, hzero] at h1
      exact h1.symm
  · -- sign
    have h0 : τ 0 = 0 ∧ ρ 0 = 0 := ⟨(hτ1 0 (by simp)).1, hρ0 (by simp)⟩
    have h1 (h1 : |x.1 0| ≤ 1) := hpos (x := B x) hx ((hB x).trans (hρ0 h1)) (τ (x.1 0))
    rcases lt_trichotomy (x.1 0) 0 with h2 | h2 | h2
    · rw [sign_neg h2]
      refine sign_neg ?_
      rcases le_or_gt |x.1 0| 1 with h3 | h3
      · exact (h1 h3).2 ((hτ1 _ h3).1.trans_lt h2)
      · have h4 := hmono (B x).toAmbient ((hτm h2.le).trans_eq h0.1)
        simp only [h.zero] at h4
        exact h4.trans_lt ((hB x).trans_lt (((hρ1 h3 0).1 h2).trans_eq h0.2))
    · have h3 := hback x 0
      rw [hzero, h2, h0.1, add_zero, hzero] at h3
      rw [h3, hB, h2, h0.2]
    · rw [sign_pos h2]
      refine sign_pos ?_
      rcases le_or_gt |x.1 0| 1 with h3 | h3
      · exact (h1 h3).1 (h2.trans_eq (hτ1 _ h3).1.symm)
      · exact (h0.2.symm.trans_lt ((hρ1 h3 0).2 h2)).trans_le
          ((hB x).symm.trans_le (hle (B x) (h0.1.symm.trans_le (hτm h2.le))))
  · -- surjectivity
    have h1 : Continuous fun t => ρ t - (imagePoint (Θ (-τ t)) y).1 0 :=
      (continuous_iff_continuousAt.2 fun t => (hρd t).continuousAt).sub
        ((continuous_apply 0).comp (h.contDiff.continuous.comp
          (hτ.continuous.neg.prodMk continuous_const)).fst)
    have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT 0)
    have h0 : τ 0 = 0 ∧ ρ 0 = 0 := ⟨(hτ1 0 (by simp)).1, hρ0 (by simp)⟩
    have h2 : 0 ∈ Icc (ρ 0 - (imagePoint (Θ (-τ 0)) y).1 0)
        (ρ (y.1 0 + T) - (imagePoint (Θ (-τ (y.1 0 + T))) y).1 0) := by
      rw [h0.1, neg_zero, hzero, h0.2, zero_sub]
      have h3 := hle (imagePoint (Θ (-τ (y.1 0 + T))) y) (t := τ (y.1 0 + T))
        (h0.1.symm.trans_le (hτm (by linarith)))
      rw [hadd, add_neg_cancel, hzero] at h3
      refine ⟨neg_nonpos.2 hy0, ?_⟩
      rw [hρ]
      linarith [le_of_abs_le (hT (y.1 0 + T))]
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (by linarith) h1.continuousOn h2
    obtain ⟨z, hz⟩ : ∃ z, imagePoint (Θ (-τ t)) y = z := ⟨_, rfl⟩
    have h3 : ρ t = z.1 0 := hz ▸ sub_eq_zero.1 hty
    have h4 : (update z.1 0 t, z.2).1 0 = t := update_self (0 : Fin (r + 1)) t z.1
    have h5 : B (update z.1 0 t, z.2) = z := by
      refine Prod.ext (funext fun i => ?_) rfl
      rcases eq_or_ne i 0 with rfl | hi
      · rw [hB, h4, h3]
      · simp [B, hi]
    have h6 := hback (update z.1 0 t, z.2) 0
    rw [hzero, zero_add, h5, h4] at h6
    exact ⟨(update z.1 0 t, z.2), ht.1.trans_eq h4.symm, h6.trans
      (by rw [← hz, hadd, add_neg_cancel, hzero])⟩
  · -- collar
    have h1 : |x.1 0| ≤ 1 := abs_le.2 ⟨by linarith, hx1.le⟩
    have h2 : |a| ≤ 1 := abs_le.2 ⟨by linarith, ha1.le⟩
    have h5 : (update x.1 0 a, x.2).1 0 = a := update_self (0 : Fin (r + 1)) a x.1
    have h3 : B (update x.1 0 a, x.2) = B x := by
      refine Prod.ext (funext fun i => ?_) rfl
      rcases eq_or_ne i 0 with rfl | hi
      · rw [hB, hB, h5, hρ0 h1, hρ0 h2]
      · simp [B, hi]
    have h4 : (B x).1 0 = 0 := (hB x).trans (hρ0 h1)
    have h6 := h.mem β _ hx (-τ (x.1 0))
    rw [← hamb, hback, neg_add_cancel, hzero] at h6
    have h7 := hback (update x.1 0 a, x.2) 0
    rw [hzero, zero_add, h3, h5, (hτ1 a h2).1] at h7
    exact h7 ▸ h.mem β _ (h6 h4.ge) a (h4.ge.trans (hle (B x) ha0))

end HigherBord

end
