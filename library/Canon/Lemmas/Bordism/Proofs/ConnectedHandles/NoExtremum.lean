/-
Removing the extrema of a Morse function in a connected band.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.BandCancel
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Saddle

/-!
# No extrema in a connected band

In dimension at least three a Morse function is changed inside a connected band until it has no
minimum and no maximum there: a minimum forces a saddle to a lower minimum and is cancelled with
it, and maxima are minima of the function turned upside down.

## Main results

* `HandleCalculus.IsHeightBand.exists_no_minimum`, `HandleCalculus.IsHeightBand.exists_no_extremum`.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.IsHeightBand

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
  [CompactSpace M] {f : M → ℝ} {O : Set M} {b c : ℝ}

/-- A Morse function is changed inside a connected band until it has no minimum there; the
critical points that remain keep their germs. -/
theorem exists_no_minimum (hn : 2 ≤ n) (hband : IsHeightBand (n + 1) f O b c)
    (hf : IsMorseFunction (𝓡 (n + 1)) f)
    (hinj : InjOn f ({z | IsCriticalPoint (𝓡 (n + 1)) f z} ∩ O))
    (hidx : ∀ p, IsCriticalPoint (𝓡 (n + 1)) f p → ∃ i, HasMorseIndex (n + 1) f p i) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 (n + 1)) g ∧ IsHeightBand (n + 1) g O b c ∧
      (∀ z ∉ O, g =ᶠ[𝓝 z] f) ∧
      (∀ p, IsCriticalPoint (𝓡 (n + 1)) g p →
        IsCriticalPoint (𝓡 (n + 1)) f p ∧ g =ᶠ[𝓝 p] f) ∧
      ∀ p ∈ O, IsCriticalPoint (𝓡 (n + 1)) g p → ¬HasMorseIndex (n + 1) g p 0 := by
  classical
  induction hk : hf.finite_setOf_isCriticalPoint.toFinset.card using Nat.strong_induction_on
    generalizing f with
  | _ k ih =>
  by_cases hmin : ∃ p ∈ O, IsCriticalPoint (𝓡 (n + 1)) f p ∧ HasMorseIndex (n + 1) f p 0
  swap
  · exact ⟨f, hf, hband, fun z _ => .refl _ _, fun p hp => ⟨hp, .refl _ _⟩,
      fun p hpO hp hi => hmin ⟨p, hpO, hp, hi⟩⟩
  obtain ⟨p, hpO, hp, hp0⟩ := hmin
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hf fun q hq =>
    let ⟨i, hi⟩ := hidx q hq; ⟨i, hi.2⟩
  obtain ⟨X, φ, hX, hφ, -, -, hbr, -⟩ :=
    hX₀.exists_branches_to_ends hf hn isClosed_empty fun _ hx => hx.elim
  obtain ⟨p₀, p', q, x, x', hp₀, hp', hq, hp₀O, hqO, hlt, hb, ht, hb', ht'⟩ :=
    hband.exists_saddle_to_lower_minimum hX hf hφ (by omega) hinj hbr
      ((hX.hasMorseIndex_iff hp).1 hp0) hpO
  obtain ⟨g, K, hg, -, hKO, hgK, hgc, hgf⟩ :=
    hband.exists_cancel_minimum hX hf hφ hp₀ hp' hq hb ht hb' ht' hlt hp₀O hqO
  have hgcr : ∀ z, IsCriticalPoint (𝓡 (n + 1)) g z → IsCriticalPoint (𝓡 (n + 1)) f z ∧
      g z = f z := fun z hz => ⟨((hgc z).1 hz).1, (hgf z hz).eq_of_nhds⟩
  obtain ⟨g', hg', hband', hout', hcr', hno⟩ := ih _ (by
      rw [← hk]
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
      · simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hz ⊢
        exact ((hgc z).1 hz).1
      · have := hsub ((Set.Finite.mem_toFinset _).2
          (hX.isCriticalPoint_of_field_eq_zero hp₀.field_eq_zero))
        rw [Set.Finite.mem_toFinset] at this
        exact ((hgc p₀).1 this).2.1 rfl)
    (hband.congr hg hKO hgK fun z hz hzc => (hgcr z hzc).2 ▸ hband.mem_Ioo z hz) hg
    (fun u hu v hv e => hinj ⟨(hgcr u hu.1).1, hu.2⟩ ⟨(hgcr v hv.1).1, hv.2⟩ (by
      rwa [← (hgcr u hu.1).2, ← (hgcr v hv.1).2]))
    (fun z hz => by
      obtain ⟨i, hi⟩ := hidx z ((hgcr z hz).1)
      exact ⟨i, (Cerf.hasMorseIndex_congr (hgf z hz)).2 hi⟩) rfl
  exact ⟨g', hg', hband', fun z hz => (hout' z hz).trans (hgK z fun hzK => hz (hKO hzK)),
    fun z hz => ⟨(hgcr z (hcr' z hz).1).1, (hcr' z hz).2.trans (hgf z (hcr' z hz).1)⟩, hno⟩

/-- A Morse function is changed inside a connected band until it has neither a minimum nor a
maximum there; the critical points that remain keep their germs. -/
theorem exists_no_extremum (hn : 2 ≤ n) (hband : IsHeightBand (n + 1) f O b c)
    (hf : IsMorseFunction (𝓡 (n + 1)) f)
    (hinj : InjOn f ({z | IsCriticalPoint (𝓡 (n + 1)) f z} ∩ O))
    (hidx : ∀ p, IsCriticalPoint (𝓡 (n + 1)) f p → ∃ i, HasMorseIndex (n + 1) f p i) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 (n + 1)) g ∧ IsHeightBand (n + 1) g O b c ∧
      (∀ z ∉ O, g =ᶠ[𝓝 z] f) ∧
      (∀ p, IsCriticalPoint (𝓡 (n + 1)) g p →
        IsCriticalPoint (𝓡 (n + 1)) f p ∧ g =ᶠ[𝓝 p] f) ∧
      ∀ p ∈ O, IsCriticalPoint (𝓡 (n + 1)) g p →
        ∃ i, HasMorseIndex (n + 1) g p i ∧ 1 ≤ i ∧ i ≤ n := by
  obtain ⟨g, hg, hgband, hgout, hgcr, hgmin⟩ := hband.exists_no_minimum hn hf hinj hidx
  have hgidx : ∀ p, IsCriticalPoint (𝓡 (n + 1)) g p → ∃ i, HasMorseIndex (n + 1) g p i :=
    fun p hp => let ⟨i, hi⟩ := hidx p (hgcr p hp).1
      ⟨i, (Cerf.hasMorseIndex_congr (hgcr p hp).2).2 hi⟩
  have hneg : ∀ {z}, IsCriticalPoint (𝓡 (n + 1)) (fun z => -g z) z →
      IsCriticalPoint (𝓡 (n + 1)) g z := fun h => isCriticalPoint_neg_iff.1 h
  obtain ⟨h, hh, hhband, hhout, hhcr, hhmin⟩ := hgband.neg.exists_no_minimum hn hg.neg
    (fun u hu v hv e => hinj ⟨(hgcr u (hneg hu.1)).1, hu.2⟩ ⟨(hgcr v (hneg hv.1)).1, hv.2⟩ (by
      rw [← (hgcr u (hneg hu.1)).2.eq_of_nhds, ← (hgcr v (hneg hv.1)).2.eq_of_nhds]
      exact neg_injective e))
    fun p hp => let ⟨i, hi⟩ := hgidx p (hneg hp); ⟨_, hi.neg⟩
  have hback : ∀ {z}, h =ᶠ[𝓝 z] (fun w => -g w) → (fun w => -h w) =ᶠ[𝓝 z] g := fun e =>
    e.mono fun w hw => by simp [hw]
  have hcrit : ∀ {z}, IsCriticalPoint (𝓡 (n + 1)) (fun w => -h w) z →
      IsCriticalPoint (𝓡 (n + 1)) g z ∧ (fun w => -h w) =ᶠ[𝓝 z] g := fun {z} hz =>
    have hz' := hhcr z (isCriticalPoint_neg_iff.1 hz)
    ⟨hneg hz'.1, hback hz'.2⟩
  refine ⟨fun w => -h w, hh.neg, by simpa using hhband.neg,
    fun z hz => (hback (hhout z hz)).trans (hgout z hz),
    fun p hp => ⟨(hgcr p (hcrit hp).1).1, (hcrit hp).2.trans (hgcr p (hcrit hp).1).2⟩,
    fun p hpO hp => ?_⟩
  obtain ⟨i, hi⟩ := hgidx p (hcrit hp).1
  refine ⟨i, (Cerf.hasMorseIndex_congr (hcrit hp).2).2 hi,
    Nat.one_le_iff_ne_zero.2 fun e => hgmin p hpO (hcrit hp).1 (e ▸ hi), ?_⟩
  refine Nat.lt_succ_iff.1 (lt_of_le_of_ne hi.1 fun e => ?_)
  have hp' := isCriticalPoint_neg_iff.1 hp
  exact hhmin p hpO hp' ((Cerf.hasMorseIndex_congr (hhcr p hp').2).2
    (by simpa [e] using hi.neg))

end HandleCalculus.IsHeightBand
