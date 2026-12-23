/-
Transport of complex structures on the punctured strip of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Intertwiner
import Canon.Lemmas.FloerAnalysis.TRI.CornerRegion
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPieces

/-!
# Transport on the punctured strip

Deep in each of the three ends of the strip without the origin only the abscissa of the end
coordinate matters.  A smooth map moves the punctured strip into a compact part without changing
that abscissa, and this part lies in a compact set that is star-shaped at `(1, 0)`.  So the
transport of complex structures of a compact star-shaped set gives one on the punctured strip,
which again depends only on the abscissa deep in the ends.

## Main definitions

* `FloerAnalysis.EndEquiv T p p'`: beyond `T` the points are in one end with the same abscissa.

## Main results

* `FloerAnalysis.exists_end_retraction`: the map into a compact part.
* `FloerAnalysis.exists_punctured_intertwiner`: the transport.
-/

open Complex Set Metric HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- Beyond `T` the two points lie in the same end of the punctured strip and have the same
abscissa in its coordinate. -/
def EndEquiv (T : ℝ) (p p' : ℝ × ℝ) : Prop :=
  (T ≤ p.2 ∧ T ≤ p'.2 ∧ p.1 = p'.1) ∨ (p.2 ≤ -T ∧ p'.2 ≤ -T ∧ p.1 = p'.1) ∨
    ((cornerCoord p).2 ≤ -T ∧ (cornerCoord p').2 ≤ -T ∧ (cornerCoord p).1 = (cornerCoord p').1)

/-- Further out is also further out than less. -/
theorem EndEquiv.mono {T T' : ℝ} (h : T' ≤ T) {p p' : ℝ × ℝ} (he : EndEquiv T p p') :
    EndEquiv T' p p' := by
  rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  exacts [Or.inl ⟨h.trans h1, h.trans h2, h3⟩, Or.inr (Or.inl ⟨by linarith, by linarith, h3⟩),
    Or.inr (Or.inr ⟨by linarith, by linarith, h3⟩)]

/-- On the closed strip without the origin the inverse undoes the coordinate. -/
theorem cornerInv_cornerCoord {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    holoMap (cornerInv 0) (cornerCoord p) = p := by
  set z := equivRealProdCLM.symm p with hz
  obtain ⟨hre, hsz⟩ := equivRealProd_symm_mem hp
  rw [← hz] at hre hsz
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have hne : cornerExp 0 z - 1 ≠ 0 := fun h => hsz (by simp [cornerSize, h])
  have he : cexp (-(π * I * cornerMap 0 z)) = -(cornerExp 0 z - 1) := by
    rw [show -(π * I * cornerMap 0 z) = log (cornerExp 0 z - 1) + -(π * I) from ?_,
      Complex.exp_add, exp_log hne, exp_neg, exp_pi_mul_I]
    · norm_num
    · rw [cornerMap]
      field_simp
      linear_combination (-log (cornerExp 0 z - 1)) * I_mul_I
  have him : ((π : ℂ) * I * (z - (0 : ℝ) * I)).im = π * z.re := by simp
  have key : cornerInv 0 (cornerMap 0 z) = z := by
    rw [cornerInv, he, neg_sub, sub_sub_cancel, cornerExp,
      log_exp (by rw [him]; nlinarith [Real.pi_pos, hre.1])
        (by rw [him]; nlinarith [Real.pi_pos, hre.2]),
      mul_div_cancel_left₀ _ hπ, add_sub_cancel]
  simp only [cornerCoord, holoMap, ContinuousLinearEquiv.symm_apply_apply, ← hz, key]
  simp [hz]

/-- The abscissa at the puncture lies in `[0, 1]`. -/
theorem cornerCoord_fst_mem {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    (cornerCoord p).1 ∈ Icc (0 : ℝ) 1 := by
  simpa [cornerCoord, holoMap, equivRealProdCLM_apply] using
    re_cornerMap_mem (c := 0) (equivRealProd_symm_mem hp).1

/-- Below height zero the inverse of the coordinate at the puncture is smooth. -/
theorem contDiffAt_cornerInv {w : ℝ × ℝ} (ht : w.2 < 0) :
    ContDiffAt ℝ ∞ (holoMap (cornerInv 0)) w := by
  set z := equivRealProdCLM.symm w with hz
  have hn : ‖cexp (-(π * I * z))‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    simp [hz, equivRealProdCLM_symm_apply]
    nlinarith [Real.pi_pos]
  have hslit : 1 - cexp (-(π * I * z)) ∈ slitPlane := by
    refine Or.inl ?_
    have := (re_le_norm (cexp (-(π * I * z)))).trans_lt hn
    simp only [sub_re, one_re]
    linarith
  have h1 : ContDiffAt ℂ ∞ (cornerInv 0) z := by
    have h2 : ContDiffAt ℂ ∞ (fun w : ℂ => log (1 - cexp (-(π * I * w)))) z :=
      (contDiffAt_log hslit).comp z (contDiffAt_const.sub
        ((contDiffAt_const.mul contDiffAt_id).neg.cexp))
    exact contDiffAt_const.add (h2.div_const _)
  exact equivRealProdCLM.contDiff.contDiffAt.comp w
    (ContDiffAt.comp (g := cornerInv 0) w (h1.restrict_scalars ℝ)
      equivRealProdCLM.symm.contDiff.contDiffAt)

/-- Below height zero a point in the coordinate at the puncture is a point of the punctured strip,
smooth in its coordinate. -/
theorem cornerInv_point {w : ℝ × ℝ} (hs : w.1 ∈ Icc (0 : ℝ) 1) (ht : w.2 < 0) :
    holoMap (cornerInv 0) w ∈ triangleStrip ∧ cornerCoord (holoMap (cornerInv 0) w) = w ∧
      ContDiffAt ℝ ∞ (holoMap (cornerInv 0)) w := by
  set z := equivRealProdCLM.symm w with hz
  have hre : z.re = w.1 := by simp [hz, equivRealProdCLM_symm_apply]
  have him : z.im = w.2 := by simp [hz, equivRealProdCLM_symm_apply]
  have hn : ‖cexp (-(π * I * z))‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    simp [him]
    nlinarith [Real.pi_pos]
  have hne : cexp (-(π * I * z)) ≠ 1 := fun h => by simp [h] at hn
  obtain ⟨hinv, hsz⟩ := Punctured.cornerMap_cornerInv_closed (c := 0) (hre ▸ hs) hne
  have hstrip := (re_cornerInv (c := 0) (hre ▸ hs)).1
  refine ⟨⟨⟨?_, trivial⟩, fun h0 => ?_⟩, ?_, ?_⟩
  · simpa [holoMap, ← hz, equivRealProdCLM_apply] using hstrip
  · have h1 : cornerInv 0 z = 0 := by
      have := congrArg equivRealProdCLM.symm (mem_singleton_iff.1 h0)
      simpa [holoMap, ← hz, Complex.ext_iff] using this
    rw [h1] at hsz
    exact (Real.exp_pos _).ne' (hsz.symm.trans (by simp [cornerSize, cornerExp]))
  · simp only [cornerCoord, holoMap, ContinuousLinearEquiv.symm_apply_apply, ← hz, hinv]
    simp [hz]
  · exact contDiffAt_cornerInv ht

/-- Close to the puncture means far out in its end. -/
theorem exists_corner_deep (R : ℝ) :
    ∃ δ > 0, ∀ p ∈ triangleStrip, ‖p‖ < δ → (cornerCoord p).2 < -R := by
  have hf : ContinuousAt (fun p : ℝ × ℝ => ‖cornerExp 0 (equivRealProdCLM.symm p) - 1‖) 0 :=
    Continuous.continuousAt (by simp only [cornerExp]; fun_prop)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hf (Real.exp (-(π * R))) (Real.exp_pos _)
  refine ⟨δ, hδ, fun p hp hlt => ?_⟩
  have h1 := h (by simpa [dist_zero_right] using hlt)
  obtain ⟨-, hsz⟩ := equivRealProd_symm_mem hp
  have hpos : 0 < ‖cornerExp 0 (equivRealProdCLM.symm p) - 1‖ :=
    norm_pos_iff.2 fun h => hsz (by simp [cornerSize, h])
  have h2 : ‖cornerExp 0 (equivRealProdCLM.symm p) - 1‖ < Real.exp (-(π * R)) := by
    simpa [cornerExp, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using h1
  have h3 : (cornerCoord p).2 = Real.log ‖cornerExp 0 (equivRealProdCLM.symm p) - 1‖ / π :=
    im_cornerMap _
  rw [h3, div_lt_iff₀ Real.pi_pos]
  calc _ < Real.log (Real.exp (-(π * R))) := Real.log_lt_log hpos h2
    _ = _ := by rw [Real.log_exp]; ring

/-- The part of a rectangle off a small triangle at the origin. -/
def triangleCore (b δ : ℝ) : Set (ℝ × ℝ) :=
  (Icc (0 : ℝ) 1 ×ˢ Icc (-b) b) ∩ {p | δ ≤ p.1 + |p.2|}

/-- **The map into a compact part.** A smooth map of the punctured strip into a core that moves
points only within their end beyond `R`, without changing the abscissa, and is constant on the
classes beyond some `T`. -/
theorem exists_end_retraction (R : ℝ) :
    ∃ (ret : ℝ × ℝ → ℝ × ℝ) (T b δ : ℝ), R ≤ T ∧ 0 < δ ∧ δ ≤ 1 ∧
      ContDiffOn ℝ ∞ ret triangleStrip ∧ MapsTo ret triangleStrip (triangleCore b δ) ∧
      (∀ p ∈ triangleStrip, ret p ∈ triangleStrip ∧ (ret p = p ∨ EndEquiv R p (ret p))) ∧
      ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T p p' → ret p = ret p' := by
  obtain ⟨R₀, hR₀, hsmall⟩ := exists_corner_small (ε := 1 / 4) (by norm_num)
  set a := max R (max (R₀ + 1) 1) with ha
  have haR : R ≤ a := le_max_left _ _
  have ha₀ : R₀ + 1 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have ha1 : 1 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨χ, hχ, hχb, hχid, hχp, hχm, hχtop, hχbot⟩ :=
    IndexBridge.exists_clamp (a := a) (by linarith)
  obtain ⟨δ, hδ, hdeep⟩ := exists_corner_deep (a + 1)
  set ret : ℝ × ℝ → ℝ × ℝ := fun p => if (cornerCoord p).2 < -a then
    holoMap (cornerInv 0) ((cornerCoord p).1, χ (cornerCoord p).2) else (p.1, χ p.2) with hret
  -- near the puncture the time is small
  have hnear : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -R₀ → |p.2| < 1 / 4 := fun p hp h => by
    have h' : |p.2| ≤ ‖p‖ := norm_snd_le p
    linarith [hsmall p hp h]
  have hin : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -R₀ →
      χ (cornerCoord p).2 < -R₀ ∧ ret p =
        holoMap (cornerInv 0) ((cornerCoord p).1, χ (cornerCoord p).2) := fun p hp h => by
    by_cases hlt : (cornerCoord p).2 < -a
    · exact ⟨by linarith [hχm _ hlt], if_pos hlt⟩
    have hid := hχid _ (abs_le.2 ⟨not_lt.1 hlt, by linarith⟩)
    refine ⟨by rwa [hid], ?_⟩
    rw [hret]
    simp only [if_neg hlt, hid, cornerInv_cornerCoord hp,
      hχid p.2 (by linarith [hnear p hp h]), Prod.mk.eta]
  have hout : ∀ p : ℝ × ℝ, -a ≤ (cornerCoord p).2 → ret p = (p.1, χ p.2) := fun p h =>
    if_neg (not_lt.2 h)
  -- the three ends
  have hspec : ∀ p ∈ triangleStrip, ret p ∈ triangleStrip ∧ (ret p = p ∨ EndEquiv R p (ret p)) ∧
      ret p ∈ triangleCore (a + 1) (min δ 1) := by
    intro p hp
    have hcore : ∀ z ∈ triangleStrip, |z.2| ≤ a + 1 → -(a + 1) ≤ (cornerCoord z).2 →
        z ∈ triangleCore (a + 1) (min δ 1) := fun z hz hzt hzc => by
      refine ⟨⟨hz.1.1, abs_le.1 hzt⟩, ?_⟩
      by_contra hcon
      rw [mem_ofPred_eq, not_le] at hcon
      have hlt : z.1 + |z.2| < δ := hcon.trans_le (min_le_left _ _)
      have := hdeep z hz (by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz.1.1.1, max_lt_iff]
        constructor <;> linarith [abs_nonneg z.2, hz.1.1.1])
      linarith
    by_cases hlt : (cornerCoord p).2 < -a
    · obtain ⟨hχlt, he⟩ := hin p hp (by linarith)
      obtain ⟨hmem, hco, -⟩ := cornerInv_point (w := ((cornerCoord p).1, χ (cornerCoord p).2))
        (cornerCoord_fst_mem hp) (by simp only; linarith)
      rw [← he] at hmem hco
      refine ⟨hmem, Or.inr (Or.inr (Or.inr ⟨by linarith, ?_, by rw [hco]⟩)), hcore _ hmem ?_ ?_⟩
      · rw [hco]; linarith [hχm _ hlt]
      · linarith [hnear _ hmem (by rw [hco]; exact hχlt)]
      · rw [hco]
        exact (abs_le.1 (hχb _)).1
    rw [not_lt] at hlt
    rw [hout p hlt]
    have hmem : ∀ t : ℝ, a < |t| → ((p.1, t) : ℝ × ℝ) ∈ triangleStrip := fun t ht =>
      ⟨⟨hp.1.1, trivial⟩, fun h0 => by
        rw [mem_singleton_iff, Prod.mk_eq_zero] at h0
        rw [h0.2, abs_zero] at ht
        linarith⟩
    have hfar : ∀ t : ℝ, a < |t| → |t| ≤ a + 1 →
        ((p.1, t) : ℝ × ℝ) ∈ triangleCore (a + 1) (min δ 1) := fun t ht ht' => by
      refine ⟨⟨hp.1.1, abs_le.1 ht'⟩, ?_⟩
      have := hp.1.1.1
      simp only [mem_ofPred_eq]
      linarith [min_le_right δ 1]
    rcases lt_or_ge a p.2 with h | h
    · have h' := hχp _ h
      have habs : a < |χ p.2| := h'.trans_le (le_abs_self _)
      exact ⟨hmem _ habs, Or.inr (Or.inl ⟨by linarith, by simp only; linarith, rfl⟩),
        hfar _ habs (hχb _)⟩
    rcases lt_or_ge p.2 (-a) with h2 | h2
    · have h' := hχm _ h2
      have habs : a < |χ p.2| := by rw [abs_of_neg (by linarith)]; linarith
      exact ⟨hmem _ habs, Or.inr (Or.inr (Or.inl ⟨by linarith, by simp only; linarith, rfl⟩)),
        hfar _ habs (hχb _)⟩
    rw [hχid _ (abs_le.2 ⟨h2, h⟩), Prod.mk.eta]
    exact ⟨hp, Or.inl rfl, hcore p hp (by rw [abs_le]; constructor <;> linarith) (by linarith)⟩
  refine ⟨ret, a + 1, a + 1, min δ 1, by linarith, lt_min hδ one_pos, min_le_right _ _, ?_,
    fun p hp => (hspec p hp).2.2, fun p hp => ⟨(hspec p hp).1, (hspec p hp).2.1⟩, ?_⟩
  · intro p hp
    have hc := contDiffOn_cornerCoord p hp
    have hcc : ContinuousWithinAt (fun z => (cornerCoord z).2) triangleStrip p :=
      hc.continuousWithinAt.snd
    rcases lt_or_ge (-a) (cornerCoord p).2 with h | h
    · refine ((contDiff_fst.prodMk (hχ.comp contDiff_snd)).contDiffWithinAt).congr_of_eventuallyEq
        ?_ (hout p h.le)
      filter_upwards [hcc.eventually (lt_mem_nhds h)] with z hz using hout z hz.le
    · have hlt : (cornerCoord p).2 < -R₀ := by linarith
      obtain ⟨hχlt, he⟩ := hin p hp hlt
      have hout' := (cornerInv_point (w := ((cornerCoord p).1, χ (cornerCoord p).2))
        (cornerCoord_fst_mem hp) (by simp only; linarith)).2.2
      refine (ContDiffAt.comp_contDiffWithinAt (g := holoMap (cornerInv 0))
        (f := fun z => ((cornerCoord z).1, χ (cornerCoord z).2)) p hout'
        (hc.fst.prodMk (hχ.contDiffAt.comp_contDiffWithinAt p hc.snd))).congr_of_eventuallyEq ?_ he
      filter_upwards [hcc.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with z hz hzs
        using (hin z hzs hz).2
  · rintro p hp p' hp' (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · have hnot : ∀ z ∈ triangleStrip, a + 1 ≤ z.2 → -a ≤ (cornerCoord z).2 := fun z hz h => by
        by_contra hc
        linarith [le_abs_self z.2, hnear z hz (by linarith)]
      rw [hout p (hnot p hp h1), hout p' (hnot p' hp' h2), hχtop _ h1, hχtop _ h2, h3]
    · have hnot : ∀ z ∈ triangleStrip, z.2 ≤ -(a + 1) → -a ≤ (cornerCoord z).2 := fun z hz h => by
        by_contra hc
        linarith [neg_abs_le z.2, hnear z hz (by linarith)]
      rw [hout p (hnot p hp h1), hout p' (hnot p' hp' h2), hχbot _ h1, hχbot _ h2, h3]
    · rw [(hin p hp (by linarith)).2, (hin p' hp' (by linarith)).2, hχbot _ h1, hχbot _ h2, h3]

/-- **Transport on the punctured strip.** For a smooth family of maps of square `-1` on the
punctured strip times a closed ball that depends only on the abscissa beyond `R` in each end, a
smooth field of invertible maps carrying the value at `((1, 0), 0)` to all values, with the same
property beyond some `T`. -/
theorem exists_punctured_intertwiner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R r : ℝ} {J : (ℝ × ℝ) × E → E →L[ℝ] E}
    (hJ : ContDiffOn ℝ ∞ J (triangleStrip ×ˢ closedBall 0 r))
    (hJ2 : ∀ q ∈ triangleStrip ×ˢ closedBall (0 : E) r, J q * J q = -1)
    (hJR : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv R p p' →
      ∀ v ∈ closedBall (0 : E) r, J (p, v) = J (p', v)) :
    ∃ (Θ : (ℝ × ℝ) × E → E →L[ℝ] E) (T : ℝ), R ≤ T ∧
      ContDiffOn ℝ ∞ Θ (triangleStrip ×ˢ closedBall 0 r) ∧
      (∀ q ∈ triangleStrip ×ˢ closedBall (0 : E) r,
        IsUnit (Θ q) ∧ Θ q * J ((1, 0), 0) = J q * Θ q) ∧
      ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T p p' →
        ∀ v, Θ (p, v) = Θ (p', v) := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨ret, T, b, δ, hT, hδ, hδ1, hrs, hrcore, hr, hrT⟩ := exists_end_retraction R
  set K : Set ((ℝ × ℝ) × E) := triangleCore b δ ×ˢ closedBall 0 r with hK
  set e : (ℝ × ℝ) × E := ((1, 0), 0) with he
  have hsub : triangleCore b δ ⊆ triangleStrip := fun p hp => ⟨⟨hp.1.1, trivial⟩, fun h0 => by
    have := hp.2
    rw [mem_singleton_iff.1 h0] at this
    simp at this
    linarith⟩
  have hKc : IsCompact K :=
    (((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const
      (continuous_fst.add continuous_snd.abs)))).prod (isCompact_closedBall _ _)
  set K' : Set ((ℝ × ℝ) × E) := (fun z => z + e) ⁻¹' K with hK'
  have hK'c : IsCompact K' := (Homeomorph.addRight e).isCompact_preimage.2 hKc
  have hstar : ∀ z ∈ K', ∀ c ∈ Icc (0 : ℝ) 1, c • z ∈ K' := by
    rintro ⟨⟨s, t⟩, v⟩ hz c ⟨hc0, hc1⟩
    simp only [hK', hK, he, triangleCore, mem_preimage, mem_prod, mem_inter_iff, mem_Icc,
      mem_ofPred_eq, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, add_zero,
      mem_closedBall_zero_iff] at hz ⊢
    obtain ⟨⟨⟨⟨hs0, hs1⟩, ht0, ht1⟩, hd⟩, hv⟩ := hz
    refine ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩, ?_⟩, ?_⟩
    · rw [abs_mul, abs_of_nonneg hc0]
      nlinarith [mul_le_mul_of_nonneg_left hd hc0]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans hv
  have hKsub : K ⊆ triangleStrip ×ˢ closedBall (0 : E) r := prod_mono hsub le_rfl
  obtain ⟨Θ₀, hΘs, hΘ⟩ := IndexBridge.exists_intertwiner (I := fun z => J (z + e)) hK'c hstar
    ((hJ.mono hKsub).comp (contDiff_id.add contDiff_const).contDiffOn fun z hz => hz)
    fun z hz => hJ2 _ (hKsub hz)
  refine ⟨fun q => Θ₀ ((ret q.1, q.2) - e), T, hT, ?_, fun q hq => ?_, ?_⟩
  · refine hΘs.comp ((((hrs.comp contDiff_fst.contDiffOn fun q hq => hq.1).prodMk
      contDiff_snd.contDiffOn).sub contDiffOn_const)) fun q hq => ?_
    simp only [hK', mem_preimage, sub_add_cancel]
    exact ⟨hrcore hq.1, hq.2⟩
  · have hmem : (ret q.1, q.2) - e ∈ K' := by
      simp only [hK', mem_preimage, sub_add_cancel]
      exact ⟨hrcore hq.1, hq.2⟩
    obtain ⟨hu, hi⟩ := hΘ _ hmem
    simp only [zero_add, sub_add_cancel] at hi
    refine ⟨hu, hi.trans ?_⟩
    congr 1
    obtain ⟨hrm, hor⟩ := hr q.1 hq.1
    rcases hor with h | h
    · rw [h]
    · exact (hJR _ hq.1 _ hrm h q.2 hq.2).symm
  · intro p hp p' hp' h v
    simp only [hrT p hp p' hp' h]

end FloerAnalysis
