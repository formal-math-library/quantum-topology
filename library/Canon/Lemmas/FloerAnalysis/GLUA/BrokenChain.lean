/-
Chains of two members are neighbourhoods of broken pairs.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Canon.Lemmas.FloerAnalysis.GLUB.BrokenTimes

/-!
# From chains to neighbourhoods of broken pairs

Compactness gives, for a sequence of strips, times drifting apart at which the strips converge to
the members of a chain and uniform closeness to the breaking points in between.  For a chain of
two members this says that the strips are eventually in every neighbourhood of the broken pair of
any translates of the two members, and that a chain of one member gives uniform convergence of
translates.  These are the forms in which the ends of a moduli space use compactness.

## Main results

* `FloerAnalysis.GLUA.eventually_isSplicedAt_of_isChainLimit`
* `FloerAnalysis.GLUA.eventually_isNearBroken_of_isChainLimit`
* `FloerAnalysis.GLUA.eventually_dist_le_of_isChainLimit_one`
-/

open Filter Set Topology
open FloerAnalysis.GLUB

namespace FloerAnalysis.GLUA

variable {W : Type*} [MetricSpace W] {f : ℕ → ℝ × ℝ → W}

/-- The times of a chain of two members are eventually as far apart as asked, so that a strip
close to the chain is spliced from any translates of the members at the times of the chain moved
by the translations. -/
theorem eventually_isSplicedAt_of_isChainLimit {p : Fin 3 → W} {v : Fin 2 → ℝ × ℝ → W}
    {c : ℕ → Fin 2 → ℝ} (h : IsChainLimit f 2 p v c) {f₁ f₂ : Icc (0 : ℝ) 1 → ℝ → W}
    {r₁ r₂ : ℝ} (h₁ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), f₁ s t = v 0 (↑s, t + r₁))
    (h₂ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), f₂ s t = v 1 (↑s, t + r₂)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsSplicedAt f₁ f₂ ε (c n 0 + r₁) (c n 1 + r₂)
      fun (s : Icc (0 : ℝ) 1) t => f n (↑s, t) := by
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  obtain ⟨R₀, hn₀⟩ := h.neck (ε / 4) hε4
  obtain ⟨A₀, hA₀⟩ := h.end_bot 0 (ε / 4) hε4
  obtain ⟨B₀, hB₀⟩ := h.end_top 0 (ε / 4) hε4
  obtain ⟨A₁, hA₁⟩ := h.end_bot 1 (ε / 4) hε4
  obtain ⟨B₁, hB₁⟩ := h.end_top 1 (ε / 4) hε4
  obtain ⟨R, hR₀, hRA₀, hRB₀, hRA₁, hRB₁, hRpos⟩ :
      ∃ R, R₀ ≤ R ∧ A₀ ≤ R ∧ B₀ ≤ R ∧ A₁ ≤ R ∧ B₁ ≤ R ∧ 0 ≤ R :=
    ⟨|R₀| + |A₀| + |B₀| + |A₁| + |B₁|, by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith [le_abs_self R₀, le_abs_self A₀, le_abs_self B₀, le_abs_self A₁, le_abs_self B₁,
          abs_nonneg R₀, abs_nonneg A₀, abs_nonneg B₀, abs_nonneg A₁, abs_nonneg B₁]⟩
  filter_upwards [hn₀, h.tendsto 0 R (ε / 4) hε4, h.tendsto 1 R (ε / 4) hε4,
    (h.gap 0 1 (by decide)).eventually_gt_atTop
      (max (ε⁻¹ + |r₁| + |r₂|) (2 * R + |r₁| + |r₂|))] with n hneck ht₀ ht₁ hgap
  obtain ⟨hg₁, hg₂⟩ := max_lt_iff.1 hgap
  have e₁ := abs_le.1 (le_refl |r₁|)
  have e₂ := abs_le.1 (le_refl |r₂|)
  refine ⟨by linarith, fun s t => le_trans ?_ (half_le_self hε.le)⟩
  have hs : (s : ℝ) ∈ Icc (0 : ℝ) 1 := s.2
  have key : ∀ {x y q : W}, dist x q < ε / 4 → dist y q < ε / 4 → dist x y ≤ ε / 2 :=
    fun {x y q} hx hy => (dist_triangle_right x y q).trans (by linarith)
  have hv₀ : f₁ s (t - (c n 0 + r₁)) = v 0 (↑s, t - c n 0) := by
    rw [h₁]; congr 2; ring
  have hv₁ : f₂ s (t - (c n 1 + r₂)) = v 1 (↑s, t - c n 1) := by
    rw [h₂]; congr 2; ring
  have hnk : ∀ j : Fin 3, ((0 : Fin 2).castSucc < j → c n 0 + R ≤ t) →
      ((1 : Fin 2).castSucc < j → c n 1 + R ≤ t) → (j ≤ (0 : Fin 2).castSucc → t ≤ c n 0 - R) →
      (j ≤ (1 : Fin 2).castSucc → t ≤ c n 1 - R) → dist (f n (↑s, t)) (p j) < ε / 4 := by
    intro j ha hb hc hd
    refine hneck j (↑s, t) ⟨hs, mem_univ _⟩ (fun i hi => ?_) fun i hi => ?_
    · fin_cases i
      · exact le_trans (by simp; linarith) (ha hi)
      · exact le_trans (by simp; linarith) (hb hi)
    · fin_cases i
      · exact (hc hi).trans (by simp; linarith)
      · exact (hd hi).trans (by simp; linarith)
  simp only [splice]
  rcases le_or_gt t (c n 0 + R) with hlow | hlow
  · rw [if_pos (show t ≤ (c n 0 + r₁ + (c n 1 + r₂)) / 2 by linarith), hv₀]
    rcases le_or_gt t (c n 0 - R) with hlo | hlo
    · refine key (q := p 0) (hnk 0 (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
        (fun _ => hlo) (fun _ => by linarith)) ?_
      exact hA₀ (↑s, t - c n 0) ⟨hs, by simp only [mem_Iic]; linarith⟩
    · have := ht₀ (↑s, t - c n 0) ⟨hs, by constructor <;> simp only <;> linarith⟩
      rw [sub_add_cancel] at this
      exact this.le.trans (by linarith)
  · rcases le_or_gt (c n 1 - R) t with hhi | hhi
    · rw [if_neg (show ¬ t ≤ (c n 0 + r₁ + (c n 1 + r₂)) / 2 by intro hh; linarith), hv₁]
      rcases le_or_gt (c n 1 + R) t with hh | hh
      · refine key (q := p 2) (hnk 2 (fun _ => by linarith) (fun _ => hh)
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))) ?_
        exact hB₁ (↑s, t - c n 1) ⟨hs, by simp only [mem_Ici]; linarith⟩
      · have := ht₁ (↑s, t - c n 1) ⟨hs, by constructor <;> simp only <;> linarith⟩
        rw [sub_add_cancel] at this
        exact this.le.trans (by linarith)
    · have hp : dist (f n (↑s, t)) (p 1) < ε / 4 :=
        hnk 1 (fun _ => hlow.le) (fun h => absurd h (by decide))
          (fun h => absurd h (by decide)) (fun _ => hhi.le)
      split_ifs
      · rw [hv₀]
        exact key hp (hB₀ (↑s, t - c n 0) ⟨hs, by simp only [mem_Ici]; linarith⟩)
      · rw [hv₁]
        exact key hp (hA₁ (↑s, t - c n 1) ⟨hs, by simp only [mem_Iic]; linarith⟩)

/-- A strip close to a chain of two members is near the broken pair of any translates of the
members. -/
theorem eventually_isNearBroken_of_isChainLimit {p : Fin 3 → W} {v : Fin 2 → ℝ × ℝ → W}
    {c : ℕ → Fin 2 → ℝ} (h : IsChainLimit f 2 p v c) {f₁ f₂ : Icc (0 : ℝ) 1 → ℝ → W}
    {r₁ r₂ : ℝ} (h₁ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), f₁ s t = v 0 (↑s, t + r₁))
    (h₂ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), f₂ s t = v 1 (↑s, t + r₂)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsNearBroken f₁ f₂ ε fun (s : Icc (0 : ℝ) 1) t => f n (↑s, t) :=
  (eventually_isSplicedAt_of_isChainLimit h h₁ h₂ (half_pos hε)).mono fun _ hn =>
    hn.isNearBroken (half_pos hε) (half_lt_self hε)

/-- A chain of one member gives uniform convergence of translates on the strip. -/
theorem eventually_dist_le_of_isChainLimit_one {p : Fin 2 → W} {v : Fin 1 → ℝ × ℝ → W}
    {c : ℕ → Fin 1 → ℝ} (h : IsChainLimit f 1 p v c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (s : Icc (0 : ℝ) 1) (t : ℝ),
      dist (f n (↑s, t + c n 0)) (v 0 (↑s, t)) ≤ ε := by
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  obtain ⟨R₀, hn₀⟩ := h.neck (ε / 2) hε2
  obtain ⟨A₀, hA₀⟩ := h.end_bot 0 (ε / 2) hε2
  obtain ⟨B₀, hB₀⟩ := h.end_top 0 (ε / 2) hε2
  obtain ⟨R, hR₀, hRA, hRB⟩ : ∃ R, R₀ ≤ R ∧ A₀ ≤ R ∧ B₀ ≤ R :=
    ⟨max R₀ (max A₀ B₀), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  filter_upwards [hn₀, h.tendsto 0 R ε hε] with n hneck ht s t
  have hs : (s : ℝ) ∈ Icc (0 : ℝ) 1 := s.2
  rcases le_or_gt t (-R) with hlo | hlo
  · have h1 := hneck 0 (↑s, t + c n 0) ⟨hs, mem_univ _⟩ (fun i hi => absurd hi (by simp))
      fun i _ => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp only; linarith
    have h2 := hA₀ (↑s, t) ⟨hs, by simp only [mem_Iic]; linarith⟩
    exact (dist_triangle_right _ _ (p 0)).trans (by simp at h2; linarith)
  rcases le_or_gt R t with hhi | hhi
  · have h1 := hneck 1 (↑s, t + c n 0) ⟨hs, mem_univ _⟩
      (fun i _ => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp only; linarith)
      fun i hi => absurd hi (by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp)
    have h2 := hB₀ (↑s, t) ⟨hs, by simp only [mem_Ici]; linarith⟩
    exact (dist_triangle_right _ _ (p 1)).trans (by simp at h2; linarith)
  · exact (ht (↑s, t) ⟨hs, hlo.le, hhi.le⟩).le

end FloerAnalysis.GLUA
