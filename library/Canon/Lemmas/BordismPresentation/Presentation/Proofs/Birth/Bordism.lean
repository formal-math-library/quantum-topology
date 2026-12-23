/-
Births of a generic path on a bordism of dimension three.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Family
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Shift

/-!
# Births on a bordism

Where a family of functions adapted to the collars of a bordism has a birth, arbitrarily close
members on its two sides are joined by paths of Morse functions to two functions which differ by
a birth inserted in a chart, in a band of values inside the interval of the bordism.

## Main results

* `BordismPresentation.IsBirthPointOn.exists_isBirthOn_morseJoined`.
-/

open scoped Manifold ContDiff Topology
open Set Filter BordismB

noncomputable section

namespace BordismPresentation

variable {M N : ClosedOrientedManifold 2} {W : BordismB M N} {F : ℝ → W.carrier → ℝ} {a b : ℝ}
  {t₀ : ℝ} {z : W.carrier}

/-- **The two sides of a birth on a bordism.**  Let a family adapted to fixed collars have a birth
`z` at an inner time `t₀`, where its other critical points are non-degenerate.  Members at times
near `t₀` on opposite sides are joined to two Morse functions which differ by an inserted
birth. -/
theorem IsBirthPointOn.exists_isBirthOn_morseJoined
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × W.carrier => F q.1 q.2)
    (hab : a < b)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ,
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        F t (W.inCollar p) = a + p.1.1 0) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
        F t (W.outCollar p) = b - p.1.1 0)
    (hval : ∀ x, x ∉ (𝓡∂ (2 + 1)).boundary W.carrier → F t₀ x ∈ Ioo a b)
    (hb : IsBirthPointOn (𝓡∂ (2 + 1)) F t₀ z)
    (hnd : ∀ x, x ≠ z → Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (F t₀) x →
      Manifold.IsNondegenerateCriticalPointB (𝓡∂ (2 + 1)) (F t₀) x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t₁ t₂ : ℝ) (G G' : W.carrier → ℝ) (s s' α c η : ℝ)
      (ψ : OpenPartialHomeomorph W.carrier Canon.BirthModel.Space),
      |t₁ - t₀| < δ ∧ |t₂ - t₀| < δ ∧ (t₁ - t₀) * (t₂ - t₀) < 0 ∧
      IsMorseFunctionOn W G a b ∧ IsMorseFunctionOn W G' a b ∧
      IsBirthOn (𝓡∂ (2 + 1)) G G' s s' α c η ψ ∧ 0 < η ∧ a < c - η ∧ c + η < b ∧
      MorseJoined W a b (F t₁) G ∧ MorseJoined W a b (F t₂) G' := by
  obtain ⟨ε, hε, hcol⟩ := hcol
  set U := W.collarNhd (ε / 2)
  have hUo : IsOpen U := W.isOpen_collarNhd _
  have hint : ∀ x ∉ U, (𝓡∂ (2 + 1)).IsInteriorPoint x := fun x hx =>
    W.isInteriorPoint_of_notMem_collarNhd (by linarith) hx
  have hFU : ∀ t, ∀ x ∈ U, F t x = F t₀ x := by
    rintro t x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · have hp' : p.1.1 0 < ε / 2 := hp
      rw [(hcol t).1 p (by linarith), (hcol t₀).1 p (by linarith)]
    · have hp' : p.1.1 0 < ε / 2 := hp
      rw [(hcol t).2 p (by linarith), (hcol t₀).2 p (by linarith)]
  have hreg : ∀ t, ∀ x ∈ U, ¬Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (F t) x := fun t x hx =>
    W.not_isCriticalPoint_of_mem_collarNhd (fun p hp => (hcol t).1 p (show p.1.1 0 < ε from hp))
      (fun p hp => (hcol t).2 p (show p.1.1 0 < ε from hp))
      (W.closedCollarNhd_subset_collarNhd (s := ε / 2) (by linarith)
        (W.collarNhd_subset_closedCollarNhd _ hx))
  have hzU : z ∉ closure U := fun hz =>
    W.not_isCriticalPoint_of_mem_collarNhd (fun p hp => (hcol t₀).1 p (show p.1.1 0 < ε from hp))
      (fun p hp => (hcol t₀).2 p (show p.1.1 0 < ε from hp))
      (W.closedCollarNhd_subset_collarNhd (s := ε / 2) (by linarith)
        (closure_minimal (W.collarNhd_subset_closedCollarNhd _)
          (W.isClosed_closedCollarNhd _) hz)) (hb.isDegenerate hF).1
  -- room in the interval
  have hroom : ∀ᶠ e in 𝓝 ((0, t₀) : ℝ × ℝ), ∀ x ∈ Uᶜ,
      F e.2 x - e.1 ∈ Ioo a b ∧ F e.2 x + e.1 ∈ Ioo a b := by
    refine hUo.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    have hmem : F t₀ x ∈ Ioo a b :=
      hval x fun h => hx (W.boundary_subset_collarNhd (by linarith) h)
    have hc : Continuous fun w : (ℝ × ℝ) × W.carrier => F w.1.2 w.2 :=
      hF.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have h1 : Continuous fun w : (ℝ × ℝ) × W.carrier => w.1.1 := continuous_fst.comp continuous_fst
    exact ((hc.sub h1).tendsto' ((0, t₀), x) (F t₀ x) (by simp) |>.eventually
      (isOpen_Ioo.eventually_mem hmem)).and
      ((hc.add h1).tendsto' ((0, t₀), x) (F t₀ x) (by simp) |>.eventually
      (isOpen_Ioo.eventually_mem hmem))
  rw [nhds_prod_eq] at hroom
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hroom
  obtain ⟨η₀, hη₀, hη₀pos⟩ := ((hP.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  replace hη₀pos : 0 < η₀ := hη₀pos
  set ξ := η₀ / 4 with hξdef
  -- near members adapted to the collars
  have hmorse : ∀ g : W.carrier → ℝ, ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ g →
      (∀ x ∈ U, g x = F t₀ x) → (∃ t, Q t ∧ ∀ x, |g x - F t x| < 2 * ξ) →
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x →
        Manifold.IsNondegenerateCriticalPointB (𝓡∂ (2 + 1)) g x) →
      IsMorseFunctionOn W g a b := by
    rintro g hg hgU ⟨t, htQ, ht⟩ hgn
    refine ⟨hg, hab,
      ⟨ε / 2, by linarith, fun p hp => by
        rw [hgU _ (Or.inl ⟨p, hp, rfl⟩), (hcol t₀).1 p (by linarith)]⟩,
      ⟨ε / 2, by linarith, fun p hp => by
        rw [hgU _ (Or.inr ⟨p, hp, rfl⟩), (hcol t₀).2 p (by linarith)]⟩, fun x hx => ?_, hgn⟩
    by_cases hxU : x ∈ U
    · rw [hgU x hxU]
      exact hval x hx
    · obtain ⟨h1, h2⟩ := hPQ hη₀ htQ x hxU
      have h := abs_lt.1 (ht x)
      simp only [mem_Ioo] at h1 h2
      exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have hpath : ∀ K : ℝ → W.carrier → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × W.carrier => K q.1 q.2) →
      (∀ t, ∀ x ∈ U, K t x = F t₀ x) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsMorseFunctionOn W (K t) a b) →
      MorseJoined W a b (K 0) (K 1) := fun K hK hKU hKm =>
    .rel _ _ ⟨K, hK, rfl, rfl, ⟨ε / 2, by linarith, fun t =>
      ⟨fun p hp => by rw [hKU t _ (Or.inl ⟨p, hp, rfl⟩), (hcol t₀).1 p (by linarith)],
        fun p hp => by rw [hKU t _ (Or.inr ⟨p, hp, rfl⟩), (hcol t₀).2 p (by linarith)]⟩⟩, hKm⟩
  -- a value of its own
  obtain ⟨β, hβ, hβU, hβξ, hb', hnd', hnear⟩ :=
    hb.exists_shift hF hUo hint hreg hzU hnd (ξ := ξ) (by positivity)
  set F' : ℝ → W.carrier → ℝ := fun t x => F t x + β x
  have hF' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × W.carrier => F' q.1 q.2 := hF.add (hβ.comp contMDiff_snd)
  have hreg' : ∀ t, ∀ x ∈ U, ¬Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (F' t) x := fun t x hx hc =>
    hreg t x hx ((Manifold.isCriticalPoint_congr_of_eventuallyEq
      ((hUo.eventually_mem hx).mono fun y hy => by simp [F', hβU y hy])).1 hc)
  obtain ⟨δ', hδ', hδQ⟩ := Metric.eventually_nhds_iff.1
    (hQ.and (eventually_nhdsWithin_iff.1 hnear))
  obtain ⟨Φ, t₁, t₂, s, s', α, c, η, ψ, h₁, h₂, h₁₂, hΦ, hΦ₁, hΦ₂, hΦU, hΦq, hbirth, hη, hηξ,
      hc⟩ := hb'.exists_isBirthOn hF' hUo hint hreg' hzU hnd' (δ := min δ δ') (ξ := ξ)
    (lt_min hδ hδ') (by positivity)
  have hΦU' : ∀ q, ∀ x ∈ U, Φ q x = F t₀ x := fun q x hx => by
    obtain ⟨t, ht⟩ := hΦU q
    rw [ht x hx]
    simp [F', hβU x hx, hFU t x hx]
  have hΦm : ∀ q ∈ birthParameters, IsMorseFunctionOn W (Φ q) a b := fun q hq => by
    obtain ⟨⟨t, ht, htx⟩, hn⟩ := hΦq q hq
    refine hmorse _ (contMDiff_member (K := fun _ : ℝ => Φ q)
      (hΦ (fun _ => q) contDiff_const) (0 : ℝ)) (hΦU' q)
      ⟨t, (hδQ (y := t) (by rw [Real.dist_eq]; exact ht.trans_le (min_le_right _ _))).1,
        fun x => ?_⟩ hn
    calc |Φ q x - F t x| = |(Φ q x - F' t x) + β x| := by simp only [F']; ring_nf
      _ ≤ |Φ q x - F' t x| + |β x| := abs_add_le _ _
      _ < 2 * ξ := by linarith [htx x, hβξ x]
  -- the path which raises the birth
  have hraise : ∀ t, |t - t₀| < min δ δ' → t ≠ t₀ → MorseJoined W a b (F t) (F' t) := by
    intro t ht htne
    obtain ⟨htQ, htn⟩ := hδQ (y := t) (by rw [Real.dist_eq]; exact ht.trans_le (min_le_right _ _))
    set K : ℝ → W.carrier → ℝ := fun σ x => F t x + σ * β x
    have hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × W.carrier => K q.1 q.2 :=
      ((contMDiff_member hF t).comp contMDiff_snd).add
        (contMDiff_fst.mul (hβ.comp contMDiff_snd))
    have hKU : ∀ σ, ∀ x ∈ U, K σ x = F t₀ x := fun σ x hx => by
      simp [K, hβU x hx, hFU t x hx]
    have := hpath K hK hKU fun σ hσ => hmorse _ (contMDiff_member hK σ) (hKU σ)
      ⟨t, htQ, fun x => ?_⟩ (htn htne σ hσ)
    · simpa [K, F'] using this
    · simp only [K, add_sub_cancel_left, abs_mul, abs_of_nonneg hσ.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hσ.2) (by linarith [hβξ x])
  -- the three paths of blends
  have hblend : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ →
      (∀ m ∈ Icc (0 : ℝ) 1, γ m ∈ birthParameters) → MorseJoined W a b (Φ (γ 0)) (Φ (γ 1)) :=
    fun γ hγ hγQ => hpath (fun m => Φ (γ m)) (hΦ γ hγ) (fun m => hΦU' _)
      fun m hm => hΦm _ (hγQ m hm)
  have j₁ := hblend (fun m => (m, 0, 1)) (by fun_prop) fun m hm => .inl ⟨m, hm, rfl⟩
  have j₂ := hblend (fun m => (m, 1, 1)) (by fun_prop) fun m hm => .inr (.inl ⟨m, hm, rfl⟩)
  have j₃ := hblend (fun m => (0, 1 - m, 1 - 2 * m)) (by fun_prop)
    fun m hm => .inr (.inr ⟨m, hm, rfl⟩)
  norm_num at j₁ j₂ j₃
  rw [hΦ₁] at j₁
  rw [hΦ₂] at j₃
  have hne₁ : t₁ ≠ t₀ := fun h => by simp [h] at h₁₂
  have hne₂ : t₂ ≠ t₀ := fun h => by simp [h] at h₁₂
  have hzint : F t₀ z - η₀ ∈ Ioo a b ∧ F t₀ z + η₀ ∈ Ioo a b :=
    hPQ hη₀ hQ.self_of_nhds z fun h => hzU (subset_closure h)
  have hcz := abs_lt.1 hc
  have hβz := abs_lt.1 (hβξ z)
  refine ⟨t₁, t₂, Φ (1, 0, 1), Φ (1, 1, 1), s, s', α, c, η, ψ,
    h₁.trans_le (min_le_left _ _), h₂.trans_le (min_le_left _ _), h₁₂,
    hΦm _ (.inl ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩),
    hΦm _ (.inr (.inl ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)), hbirth, hη, ?_, ?_,
    (hraise t₁ h₁ hne₁).trans _ _ _ j₁,
    ((hraise t₂ h₂ hne₂).trans _ _ _ (j₃.symm _ _)).trans _ _ _ j₂⟩
  all_goals simp only [F', mem_Ioo] at hcz hzint ⊢
  · linarith [hzint.1.1]
  · linarith [hzint.2.2]

end BordismPresentation
