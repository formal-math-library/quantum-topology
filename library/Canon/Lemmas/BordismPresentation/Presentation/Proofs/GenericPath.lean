/-
Generic paths between adapted Morse functions on a bordism.
-/
import Canon.Lemmas.BordismPresentation.Generation.Morse.Existence
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.GenericPath.Perturbation
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.GenericPath.Separation

/-!
# Generic paths on a bordism

Two Morse functions adapted to the collars of a bordism, with the same values on the ends, are
joined by a smooth family of functions adapted to the collars at every time which is Morse except
at finitely many times, at each of which it has one birth or death at an interior point.  Critical
values may coincide.

## Main results

* `BordismPresentation.IsMorseFunctionOn.exists_generic_path`.
-/

open scoped Manifold ContDiff Topology
open Set Filter BordismB

noncomputable section

namespace BordismPresentation

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {f₀ f₁ : W.carrier → ℝ}
  {a b : ℝ}

/-- **Generic paths.**  Two Morse functions on a bordism with values in `[a, b]` are joined by a
smooth family, adapted to fixed collars and with values in `(a, b)` off the boundary, which is
Morse except at finitely many times, at each of which the only degenerate critical point is a
birth or death. -/
theorem IsMorseFunctionOn.exists_generic_path (h₀ : IsMorseFunctionOn W f₀ a b)
    (h₁ : IsMorseFunctionOn W f₁ a b) :
    ∃ F : ℝ → W.carrier → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × W.carrier => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ,
        (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
          F t (W.inCollar p) = a + p.1.1 0) ∧
        ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
          F t (W.outCollar p) = b - p.1.1 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ (𝓡∂ (m + 1)).boundary W.carrier → F t x ∈ Ioo a b) ∧
      ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → IsMorseFunctionOn W (F t) a b) ∧
        ∀ t ∈ T, ∃ z, IsBirthPointOn (𝓡∂ (m + 1)) F t z ∧ ∀ x, x ≠ z →
          Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (F t) x →
            Manifold.IsNondegenerateCriticalPointB (𝓡∂ (m + 1)) (F t) x := by
  -- common collars of the linear family
  obtain ⟨ε₀, hε₀, hi₀⟩ := h₀.inCollar
  obtain ⟨ε₁, hε₁, hi₁⟩ := h₁.inCollar
  obtain ⟨ε₂, hε₂, ho₀⟩ := h₀.outCollar
  obtain ⟨ε₃, hε₃, ho₁⟩ := h₁.outCollar
  set r := min (min ε₀ ε₁) (min ε₂ ε₃)
  have hr : 0 < r := lt_min (lt_min hε₀ hε₁) (lt_min hε₂ hε₃)
  have hr₀ : r ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁ : r ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₂ : r ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₃ : r ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  set B : ℝ → W.carrier → ℝ := fun t x => (1 - t) * f₀ x + t * f₁ x
  have hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × W.carrier => B q.1 q.2 :=
    ((contMDiff_const.sub contMDiff_fst).mul (h₀.contMDiff.comp contMDiff_snd)).add
      (contMDiff_fst.mul (h₁.contMDiff.comp contMDiff_snd))
  have hB0 : B 0 = f₀ := funext fun x => by simp [B]
  have hB1 : B 1 = f₁ := funext fun x => by simp [B]
  have hBin : ∀ t : ℝ, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < r →
      B t (W.inCollar p) = a + p.1.1 0 := fun t p hp => by
    simp only [B, hi₀ p (hp.trans_le hr₀), hi₁ p (hp.trans_le hr₁)]
    ring
  have hBout : ∀ t : ℝ, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < r →
      B t (W.outCollar p) = b - p.1.1 0 := fun t p hp => by
    simp only [B, ho₀ p (hp.trans_le hr₂), ho₁ p (hp.trans_le hr₃)]
    ring
  set U := W.collarNhd (r / 4)
  have hint : ∀ x ∉ U, (𝓡∂ (m + 1)).IsInteriorPoint x := fun x hx =>
    W.isInteriorPoint_of_notMem_collarNhd (by linarith) hx
  have hUc : IsCompact Uᶜ := (W.isOpen_collarNhd _).isClosed_compl.isCompact
  -- room for the perturbation
  have hroom : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Uᶜ,
      B q.1 q.2 - η ∈ Ioo a b ∧ B q.1 q.2 + η ∈ Ioo a b := by
    refine (isCompact_Icc.prod hUc).eventually_forall_of_forall_eventually fun q hq => ?_
    have hx : q.2 ∉ (𝓡∂ (m + 1)).boundary W.carrier := fun h =>
      hq.2 (W.boundary_subset_collarNhd (by linarith) h)
    have hmem : B q.1 q.2 ∈ Ioo a b := convex_Ioo a b (h₀.mem_Ioo _ hx) (h₁.mem_Ioo _ hx)
      (sub_nonneg.2 hq.1.2) hq.1.1 (sub_add_cancel 1 _)
    have hc : Continuous fun w : ℝ × (ℝ × W.carrier) => B w.2.1 w.2.2 :=
      hB.continuous.comp continuous_snd
    exact ((hc.sub continuous_fst).tendsto' (0, q) (B q.1 q.2) (by simp) |>.eventually
      (isOpen_Ioo.eventually_mem hmem)).and
      ((hc.add continuous_fst).tendsto' (0, q) (B q.1 q.2) (by simp) |>.eventually
      (isOpen_Ioo.eventually_mem hmem))
  obtain ⟨η, hη, hηpos⟩ := ((hroom.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨F, hF, hF0, hF1, hFU, hFη, hFdeg⟩ := exists_family_isBirthPointOn hB
    (fun x => by rw [hB0]; exact h₀.nondegenerate x)
    (fun x => by rw [hB1]; exact h₁.nondegenerate x)
    (W.isOpen_collarNhd (r / 4)) (W.isOpen_collarNhd (r / 2))
    ((closure_minimal (W.collarNhd_subset_closedCollarNhd _)
      (W.isClosed_closedCollarNhd _)).trans
      (W.closedCollarNhd_subset_collarNhd (by linarith))) hint
    (fun t _ x hx hc => absurd hc (W.not_isCriticalPoint_of_mem_collarNhd (hBin t) (hBout t)
      (W.closedCollarNhd_subset_collarNhd (s := r / 2) (by linarith)
        (closure_minimal (W.collarNhd_subset_closedCollarNhd _)
          (W.isClosed_closedCollarNhd _) hx.1))))
    hηpos
  have hFmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Uᶜ, F q.1 q.2 ∈ Ioo a b := fun q hq => by
    have h := abs_lt.1 (hFη q.1 hq.1 q.2)
    obtain ⟨h1, h2⟩ := hη q hq
    exact ⟨by linarith [h1.1, h.1], by linarith [h2.2, h.2]⟩
  have hwide : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Uᶜ, F (q.1 + d) q.2 ∈ Ioo a b :=
    (isCompact_Icc.prod hUc).eventually_forall_of_forall_eventually fun q hq =>
      ((hF.continuous.comp (((continuous_fst.comp continuous_snd).add continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))).tendsto' (0, q) (F q.1 q.2) (by simp)).eventually
        (isOpen_Ioo.eventually_mem (hFmem q hq))
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1 hwide
  obtain ⟨G, hG, hG0, hG1, hGF, T, hT, hTm, hTb⟩ :=
    exists_family_separated_births hF (W.isOpen_collarNhd (r / 4)) hint hFdeg hδ
  -- the collars of the new family
  have hGin : ∀ t : ℝ, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < r / 4 →
      G t (W.inCollar p) = a + p.1.1 0 := fun t p hp => by
    obtain ⟨t', -, e⟩ := hGF t (W.inCollar p)
    rw [e, hFU t' _ (Or.inl ⟨p, hp, rfl⟩), hBin t' p (by linarith)]
  have hGout : ∀ t : ℝ, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < r / 4 →
      G t (W.outCollar p) = b - p.1.1 0 := fun t p hp => by
    obtain ⟨t', -, e⟩ := hGF t (W.outCollar p)
    rw [e, hFU t' _ (Or.inr ⟨p, hp, rfl⟩), hBout t' p (by linarith)]
  have hGmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ (𝓡∂ (m + 1)).boundary W.carrier →
      G t x ∈ Ioo a b := by
    intro t ht x hx
    obtain ⟨t', ht', e⟩ := hGF t x
    by_cases hxU : x ∈ U
    · rw [e, hFU t' x hxU]
      have h := h₀.mem_Ioo x hx
      rcases hxU with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have hp' : p.1.1 0 < r / 4 := hp
        rwa [hBin t' p (by linarith), ← hi₀ p (by linarith)]
      · have hp' : p.1.1 0 < r / 4 := hp
        rwa [hBout t' p (by linarith), ← ho₀ p (by linarith)]
    · rw [e]
      have := hδF (y := t' - t) (by simpa [Real.dist_eq] using ht') (t, x) ⟨ht, hxU⟩
      simpa using this
  have hGcrit : ∀ t x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (G t) x → x ∉ U := fun t x hc hxU =>
    W.not_isCriticalPoint_of_mem_collarNhd (hGin t) (hGout t) hxU hc
  refine ⟨G, hG, hG0.trans (hF0.trans hB0), hG1.trans (hF1.trans hB1),
    ⟨r / 4, by linarith, fun t => ⟨hGin t, hGout t⟩⟩, hGmem, T, hT, fun t ht hT' => ?_,
    fun t ht => ?_⟩
  · exact ⟨contMDiff_member hG t, h₀.lt, ⟨r / 4, by linarith, hGin t⟩,
      ⟨r / 4, by linarith, hGout t⟩, hGmem t ht,
      fun x hc => hTm t ht hT' x (hGcrit t x hc) hc⟩
  · obtain ⟨z, -, hz, hzn⟩ := hTb t ht
    exact ⟨z, hz, fun x hx hc => hzn x (hGcrit t x hc) hx hc⟩

end BordismPresentation
