/-
Transport of complex structures on the strip of a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleStrip

/-!
# Transport on the strip of a rectangle

The map into a compact part of the strip without the origin, followed after the one moved to
`(0, h)`, moves the strip without both points into a compact part without changing the abscissas
deep in the four ends.  This part lies in a compact set that is star-shaped at `(1, 0)`, a wedge
at `(0, h)` of slope more than `h` being left out.  So the transport of complex structures of a
compact star-shaped set gives one on the strip of a rectangle.

## Main results

* `FloerAnalysis.exists_rectangle_intertwiner`: the transport.
-/

open Set Metric HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The compact part of the strip of a rectangle: a window off a small triangle at the origin and
a flat one at `(0, h)`. -/
def rectangleTruncation (h b δ δ' : ℝ) : Set (ℝ × ℝ) :=
  triangleCore b δ ∩ {p | δ' ≤ (h + 1) * p.1 + |p.2 - h|}

/-- The compact part lies in the strip of the rectangle. -/
theorem rectangleTruncation_subset {h b δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    rectangleTruncation h b δ δ' ⊆ rectangleStrip h := by
  rintro ⟨s, t⟩ ⟨⟨hz, hd⟩, hd'⟩
  refine mem_rectangleStrip.2 ⟨hz.1, fun hs => ?_⟩
  subst hs
  simp only [mem_ofPred_eq, zero_add, mul_zero] at hd hd'
  exact ⟨fun e => by simp [e] at hd; linarith, fun e => by simp [e] at hd'; linarith⟩

/-- The compact part, moved to have `(1, 0)` at the origin, is star-shaped there. -/
theorem rectangleTruncation_star {h b δ δ' c : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hδ : δ ≤ 1)
    (hδ' : δ' ≤ 1)
    (hc : c ∈ Icc (0 : ℝ) 1) {z : ℝ × ℝ} (hz : z + (1, 0) ∈ rectangleTruncation h b δ δ') :
    c • z + (1, 0) ∈ rectangleTruncation h b δ δ' := by
  obtain ⟨s, t⟩ := z
  obtain ⟨hc0, hc1⟩ := hc
  simp only [rectangleTruncation, triangleCore, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq,
    Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, add_zero] at hz ⊢
  obtain ⟨⟨⟨⟨hs0, hs1⟩, ht0, ht1⟩, hd⟩, hd'⟩ := hz
  refine ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩, ?_⟩, ?_⟩
  · rw [abs_mul, abs_of_nonneg hc0]
    nlinarith [mul_le_mul_of_nonneg_left hd hc0]
  · have h1 : c * |t - h| - (1 - c) * h ≤ |c * t - h| := by
      have := abs_add_le (c * t - h) ((1 - c) * h)
      rw [show c * t - h + (1 - c) * h = c * (t - h) by ring, abs_mul, abs_of_nonneg hc0,
        abs_of_nonneg (mul_nonneg (sub_nonneg.2 hc1) hh)] at this
      linarith
    have h2 : c * δ' ≤ c * ((h + 1) * (s + 1) + |t - h|) := mul_le_mul_of_nonneg_left hd' hc0
    nlinarith

/-- **Transport on the strip of a rectangle.** For a smooth family of maps of square `-1` on the
strip of a rectangle times a closed ball that depends only on the abscissa beyond `R` in each
end, a smooth field of invertible maps carrying the value at `((1, 0), 0)` to all values, with the
same property beyond some `T`. -/
theorem exists_rectangle_intertwiner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {h R r : ℝ} (hh : 0 < h) {J : (ℝ × ℝ) × E → E →L[ℝ] E}
    (hJ : ContDiffOn ℝ ∞ J (rectangleStrip h ×ˢ closedBall 0 r))
    (hJ2 : ∀ q ∈ rectangleStrip h ×ˢ closedBall (0 : E) r, J q * J q = -1)
    (hJR : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h R p p' →
      ∀ v ∈ closedBall (0 : E) r, J (p, v) = J (p', v)) :
    ∃ (Θ : (ℝ × ℝ) × E → E →L[ℝ] E) (T : ℝ), R ≤ T ∧
      ContDiffOn ℝ ∞ Θ (rectangleStrip h ×ˢ closedBall 0 r) ∧
      (∀ q ∈ rectangleStrip h ×ˢ closedBall (0 : E) r,
        IsUnit (Θ q) ∧ Θ q * J ((1, 0), 0) = J q * Θ q) ∧
      ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
        ∀ v, Θ (p, v) = Θ (p', v) := by
  have := FiniteDimensional.complete ℝ E
  by_contra hG
  obtain ⟨Rs, -, hsmall⟩ := exists_corner_small (ε := h / 4) (by linarith)
  -- the map at the origin
  obtain ⟨r₀, T₀, b, δ, hT₀, hδ, hδ1, hr₀s, hr₀c, hr₀, hr₀T⟩ :=
    exists_end_retraction (max R (max (2 * h + 1) (Rs + 1)))
  -- the map at the other puncture
  obtain ⟨r₁, T₁, b₁, δ₁, hT₁, hδ₁, -, hr₁s, hr₁c, hr₁, hr₁T⟩ :=
    exists_end_retraction (max T₀ Rs + 2 * h + 1)
  set ε := min δ₁ (min (h / 4) 1) with hε
  have hεpos : 0 < ε := lt_min hδ₁ (lt_min (div_pos hh zero_lt_four) one_pos)
  have hεh : ε ≤ h / 4 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨Rm, hRm⟩ : ∃ Rm, Rm = max R (max (2 * h + 1) (Rs + 1)) := ⟨_, rfl⟩
  rw [← hRm] at hT₀ hr₀
  obtain ⟨hR, hhR, hRsR⟩ : R ≤ Rm ∧ 2 * h + 1 ≤ Rm ∧ Rs + 1 ≤ Rm := hRm ▸ ⟨le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨A, hA⟩ : ∃ A, A = max T₀ Rs + 2 * h + 1 := ⟨_, rfl⟩
  rw [← hA] at hT₁ hr₁
  have hAT : T₀ + 2 * h + 1 ≤ A ∧ Rs < A := by
    have := le_max_left T₀ Rs
    have := le_max_right T₀ Rs
    constructor <;> linarith
  set m₁ : ℝ × ℝ → ℝ × ℝ := fun p => r₁ (p + (0, -h)) + (0, h) with hm₁
  have hback : ∀ p, m₁ p + (0, -h) = r₁ (p + (0, -h)) := fun p => by
    simp only [hm₁]; ext <;> simp
  have hm₁mem : ∀ p ∈ rectangleStrip h, m₁ p ∈ rectangleStrip h ∧
      ε ≤ (m₁ p).1 + |(m₁ p).2 - h| ∧ (m₁ p = p ∨ RectangleEndEquiv h T₀ p (m₁ p)) := by
    intro p hp
    have hp' := (mem_triangleStrip_of_rectangleStrip hp).2
    obtain ⟨hm, hor⟩ := hr₁ _ hp'
    have hd : ε ≤ (m₁ p).1 + |(m₁ p).2 - h| := by
      refine (min_le_left _ _).trans ((hr₁c hp').2.trans_eq ?_)
      simp [hm₁]
    rcases hor with e | e
    · have : m₁ p = p := by simp only [hm₁, e]; ext <;> simp
      exact ⟨by rw [this]; exact hp, hd, Or.inl this⟩
    have hother : (m₁ p).2 ≠ 0 ∧ RectangleEndEquiv h T₀ p (m₁ p) := by
      rcases e with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp only [Prod.snd_add, Prod.fst_add, add_zero] at h1 h3
        have hsnd : T₀ + h < (m₁ p).2 := by simp only [hm₁, Prod.snd_add]; linarith
        exact ⟨fun e => by linarith,
          Or.inl (Or.inl ⟨by linarith, by linarith, by simp [hm₁, h3]⟩)⟩
      · simp only [Prod.snd_add, Prod.fst_add, add_zero] at h1 h3
        have hsnd : (m₁ p).2 < -T₀ := by simp only [hm₁, Prod.snd_add]; linarith
        exact ⟨fun e => by linarith,
          Or.inl (Or.inr (Or.inl ⟨by linarith, hsnd.le, by simp [hm₁, h3]⟩))⟩
      · have hn := (norm_snd_le _).trans_lt (hsmall _ hm (h2.trans_lt (neg_lt_neg hAT.2)))
        rw [← hback, Real.norm_eq_abs, Prod.snd_add, abs_lt] at hn
        simp only at hn
        refine ⟨fun e => by linarith [hn.1], Or.inr ⟨?_, ?_, ?_⟩⟩ <;>
          simp only [cornerCoordAt, hback] <;> first | exact h3 | linarith
    refine ⟨⟨⟨by simpa [hm₁] using hm.1.1, trivial⟩, fun hbad => ?_⟩, hd, Or.inr hother.2⟩
    rcases hbad with hbad | hbad
    · exact hother.1 (by rw [hbad]; rfl)
    · exact hm.2 (by rw [← hback, mem_singleton_iff.1 hbad]; simp)
  have hm₁s : ContDiffOn ℝ ∞ m₁ (rectangleStrip h) :=
    (hr₁s.comp (contDiff_id.add contDiff_const).contDiffOn
      fun p hp => (mem_triangleStrip_of_rectangleStrip hp).2).add contDiffOn_const
  -- their composition
  have hret : ∀ p ∈ rectangleStrip h, r₀ p ∈ rectangleStrip h ∧
      (ε ≤ p.1 + |p.2 - h| → r₀ p ∈ rectangleTruncation h b δ ε) ∧
      (r₀ p = p ∨ RectangleEndEquiv h R p (r₀ p)) := by
    intro p hp
    have hp' := (mem_triangleStrip_of_rectangleStrip hp).1
    obtain ⟨hm, hor⟩ := hr₀ p hp'
    have hcore : ε ≤ (r₀ p).1 + |(r₀ p).2 - h| → r₀ p ∈ rectangleTruncation h b δ ε := fun h' =>
      ⟨hr₀c hp', show ε ≤ _ from h'.trans
        (by nlinarith [hm.1.1.1, mul_nonneg hh.le hm.1.1.1])⟩
    rcases hor with e | e
    · exact ⟨by rw [e]; exact hp, fun h' => hcore (by rw [e]; exact h'), Or.inl e⟩
    have haway : h / 2 < |(r₀ p).2 - h| := by
      rcases e with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
      · have hn := (norm_snd_le _).trans_lt (hsmall _ hm (by linarith))
        rw [Real.norm_eq_abs, abs_lt] at hn
        rw [abs_of_nonpos (by linarith)]; linarith
    refine ⟨⟨hm.1, fun e' => e'.elim (fun e' => hm.2 e') fun e' => ?_⟩,
      fun _ => hcore (le_trans (by linarith) (le_add_of_nonneg_left hm.1.1.1)),
      Or.inr ((RectangleEndEquiv.mono hR (Or.inl e)))⟩
    rw [mem_singleton_iff.1 e'] at haway
    simp at haway
    linarith
  set K : Set ((ℝ × ℝ) × E) := rectangleTruncation h b δ ε ×ˢ closedBall 0 r with hK
  refine hG ?_
  set e : (ℝ × ℝ) × E := ((1, 0), 0) with he
  have hb : 0 ≤ b := by
    have := (hr₀c (show ((1, 0) : ℝ × ℝ) ∈ triangleStrip from
      ⟨⟨right_mem_Icc.2 zero_le_one, trivial⟩, by simp⟩)).1.2
    linarith [this.1, this.2]
  have hKc : IsCompact K :=
    (((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const
      (continuous_fst.add continuous_snd.abs))).inter_right (isClosed_le continuous_const
      ((continuous_const.mul continuous_fst).add
        (continuous_snd.sub continuous_const).abs))).prod (isCompact_closedBall _ _)
  set K' : Set ((ℝ × ℝ) × E) := (fun z => z + e) ⁻¹' K with hK'
  have hK'c : IsCompact K' := (Homeomorph.addRight e).isCompact_preimage.2 hKc
  have hstar : ∀ z ∈ K', ∀ c ∈ Icc (0 : ℝ) 1, c • z ∈ K' := by
    rintro ⟨q, v⟩ ⟨hq, hv⟩ c hc
    refine ⟨rectangleTruncation_star hb hh.le hδ1 ((min_le_right _ _).trans (min_le_right _ _)) hc
      hq, ?_⟩
    simp only [he, Prod.smul_mk, Prod.mk_add_mk, add_zero, mem_closedBall_zero_iff, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hc.1] at hv ⊢
    exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans hv
  have hKsub : K ⊆ rectangleStrip h ×ˢ closedBall (0 : E) r :=
    prod_mono (rectangleTruncation_subset hδ hεpos) le_rfl
  obtain ⟨Θ₀, hΘs, hΘ⟩ := IndexBridge.exists_intertwiner (I := fun z => J (z + e)) hK'c hstar
    ((hJ.mono hKsub).comp (contDiff_id.add contDiff_const).contDiffOn fun z hz => hz)
    fun z hz => hJ2 _ (hKsub hz)
  have hmem : ∀ p ∈ rectangleStrip h, r₀ (m₁ p) ∈ rectangleTruncation h b δ ε := fun p hp =>
    (hret _ (hm₁mem p hp).1).2.1 (hm₁mem p hp).2.1
  refine ⟨fun q => Θ₀ ((r₀ (m₁ q.1), q.2) - e), T₁ + h, by linarith, ?_, fun q hq => ?_, ?_⟩
  · refine hΘs.comp (((((hr₀s.mono fun p hp => (mem_triangleStrip_of_rectangleStrip hp).1).comp
      hm₁s fun p hp => (hm₁mem p hp).1).comp contDiff_fst.contDiffOn fun q hq => hq.1).prodMk
      contDiff_snd.contDiffOn).sub contDiffOn_const) fun q hq => ?_
    simp only [hK', mem_preimage, sub_add_cancel]
    exact ⟨hmem _ hq.1, hq.2⟩
  · have hq' : (r₀ (m₁ q.1), q.2) - e ∈ K' := by
      simp only [hK', mem_preimage, sub_add_cancel]
      exact ⟨hmem _ hq.1, hq.2⟩
    obtain ⟨hu, hi⟩ := hΘ _ hq'
    simp only [zero_add, sub_add_cancel] at hi
    refine ⟨hu, hi.trans ?_⟩
    congr 1
    obtain ⟨hm, -, hor⟩ := hm₁mem q.1 hq.1
    obtain ⟨hrm, -, hor'⟩ := hret _ hm
    have e1 : J (r₀ (m₁ q.1), q.2) = J (m₁ q.1, q.2) := by
      rcases hor' with h' | h'
      · rw [h']
      · exact (hJR _ hm _ hrm h' q.2 hq.2).symm
    rcases hor with h' | h'
    · rw [e1, h']
    · rw [e1]
      exact (hJR _ hq.1 _ hm (h'.mono (hR.trans hT₀)) q.2 hq.2).symm
  · intro p hp p' hp' hpp v
    suffices hs : r₀ (m₁ p) = r₀ (m₁ p') by simp only [hs]
    have hshift : EndEquiv T₁ (p + (0, -h)) (p' + (0, -h)) → m₁ p = m₁ p' := fun he => by
      simp only [hm₁, hr₁T _ (mem_triangleStrip_of_rectangleStrip hp).2 _
        (mem_triangleStrip_of_rectangleStrip hp').2 he]
    rcases hpp with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
    · rw [hshift (Or.inl ⟨by simp; exact h1, by simp; exact h2, by simp [h3]⟩)]
    · rw [hshift (Or.inr (Or.inl ⟨by simp; linarith, by simp; linarith, by simp [h3]⟩))]
    · have hfix : ∀ z ∈ rectangleStrip h, (cornerCoord z).2 ≤ -(T₁ + h) → m₁ z = z := by
        intro z hz hzd
        have hn := (norm_snd_le _).trans_lt
          (hsmall _ (mem_triangleStrip_of_rectangleStrip hz).1 (by linarith))
        rw [Real.norm_eq_abs, abs_lt] at hn
        obtain ⟨-, hor⟩ := hr₁ _ (mem_triangleStrip_of_rectangleStrip hz).2
        rcases hor with e' | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩
        · simp only [hm₁, e']; ext <;> simp
        · simp at e1; linarith
        · simp at e1; linarith
        · have hn' := (norm_snd_le _).trans_lt
            (hsmall _ (mem_triangleStrip_of_rectangleStrip hz).2 (e1.trans_lt (neg_lt_neg hAT.2)))
          rw [Real.norm_eq_abs, Prod.snd_add, abs_lt] at hn'
          simp only at hn'
          linarith
      rw [hfix p hp h1, hfix p' hp' h2]
      exact hr₀T _ (mem_triangleStrip_of_rectangleStrip hp).1 _
        (mem_triangleStrip_of_rectangleStrip hp').1
        (Or.inr (Or.inr ⟨by linarith, by linarith, h3⟩))
    · rw [hshift (Or.inr (Or.inr ⟨by simp only [cornerCoordAt] at h1; linarith,
        by simp only [cornerCoordAt] at h2; linarith, h3⟩))]

end FloerAnalysis
