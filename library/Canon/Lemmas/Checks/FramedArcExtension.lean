/-
Isotopy extension for framed arcs in space with fixed ends.
-/
import Canon.Lemmas.Checks.FramedTangleDeformation

/-!
# Isotopy extension for framed arcs

A framed arc of space moves, the part of it outside a closed interval of times staying fixed.  If
the moving part stays in an open set, then the motion is induced by a family of diffeomorphisms
supported in this set.

## Main results

* `FurtherNotions.exists_supportedFamily_framedArc`: the extension.
-/

open Set Function Filter
open scoped ContDiff Topology Manifold

namespace FurtherNotions

/-- **Isotopy extension for framed arcs.**  The arcs `c s` on `[a, b]` with the fields `ν s` depend
smoothly on `s`, are fixed at the times off `[a', b']` and stay in the open set `O` at the others.
Then a family of diffeomorphisms supported in `O` moves the first framed arc to the last one. -/
theorem exists_supportedFamily_framedArc {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) {a a' b' b : ℝ}
    {c ν : ℝ → ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 q.2)
    (hν : ContDiff ℝ ∞ fun q : ℝ × ℝ => ν q.1 q.2)
    (hout : ∀ s, ∀ t ∉ Icc a' b', c s t = c 0 t ∧ ν s t = ν 0 t)
    (hmem : ∀ s, ∀ t ∈ Icc a' b', c s t ∈ O)
    (hind : ∀ s, ∀ t ∈ Icc a b, LinearIndependent ℝ ![deriv (c s) t, ν s t])
    (hinj : ∀ s, InjOn (c s) (Icc a b)) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily O Θ ∧ ∀ t ∈ Icc a b,
      Θ 1 (c 0 t) = c 1 t ∧ fderiv ℝ (Θ 1) (c 0 t) (deriv (c 0) t) = deriv (c 1) t ∧
        fderiv ℝ (Θ 1) (c 0 t) (ν 0 t) = ν 1 t := by
  let A : ℝ → ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := fun s t =>
    frameTransport (deriv (c 0) t) (ν 0 t) (deriv (c s) t) (ν s t)
  have hcs : ∀ s, ContDiff ℝ ∞ (c s) := fun s => hc.comp (contDiff_const.prodMk contDiff_id)
  have hdc : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (c q.1) q.2 :=
    ContDiff.fderiv_apply (f := fun (q : ℝ × ℝ) t => c q.1 t) (k := fun _ => (1 : ℝ)) (m := ∞)
      (hc.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      contDiff_const (by simp)
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0 : ℝ), q.2) := contDiff_const.prodMk contDiff_snd
  have hK : IsCompact (c 0 '' Icc a b) := isCompact_Icc.image (hcs 0).continuous
  -- off the moving times the frames stay
  have hA : ∀ s, ∀ t ∈ Icc a b, t ∉ Icc a' b' → A s t = ContinuousLinearMap.id ℝ _ := by
    intro s t ht ht'
    have h1 : c s =ᶠ[𝓝 t] c 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht'] with r hr using (hout s r hr).1
    simp only [A, h1.deriv_eq, (hout s t ht').2]
    exact frameTransport_self (hind 0 t ht)
  -- a map with the right jets
  obtain ⟨f, hf, hfj⟩ := exists_contDiff_jet_of_local (p := fun t : Icc a b => c 0 t)
    (by
      have : range (fun t : Icc a b => c 0 t) = c 0 '' Icc a b := by
        rw [image_eq_range]
      rwa [this])
    (φ := fun t s => c s t) (L := fun t s => A s t) (by
      rintro ⟨t₁, ht₁⟩
      let J : Set ℝ := {t | LinearIndependent ℝ ![deriv (c 0) t, ν 0 t]}
      have hJ : IsOpen J := by
        refine isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun k => ?_)
        fin_cases k
        · exact hdc.continuous.comp (Continuous.prodMk_right 0)
        · exact hν.continuous.comp (Continuous.prodMk_right 0)
      obtain ⟨ε, hε, U, hU, hpU, g, hg, hgt⟩ := exists_local_jet hc (A := A) hJ
        (contDiffOn_frameTransport (hdc.comp h0).contDiffOn (hν.comp h0).contDiffOn
          hdc.contDiffOn hν.contDiffOn fun q hq => hq.2)
        (fun s t ht => frameTransport_left ht _ _) (hind 0 t₁ ht₁) ((hind 0 t₁ ht₁).ne_zero 0)
      have hcl : IsClosed (c 0 '' (Icc a b ∩ {t | ε ≤ |t - t₁|})) :=
        ((isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).image
          (hcs 0).continuous).isClosed
      refine ⟨U ∩ (c 0 '' (Icc a b ∩ {t | ε ≤ |t - t₁|}))ᶜ, hU.inter hcl.isOpen_compl,
        ⟨hpU, ?_⟩, g, hg.mono (prod_mono_right inter_subset_left), ?_⟩
      · rintro ⟨t, ⟨ht, hte⟩, he⟩
        rw [hinj 0 ht ht₁ he, mem_ofPred_eq, sub_self, abs_zero] at hte
        exact hε.not_ge hte
      · rintro ⟨t, ht⟩ hm s
        exact hgt t (not_le.1 fun h => hm.2 ⟨t, ⟨ht, h⟩, rfl⟩) s)
  have hjet : ∀ t ∈ Icc a b, ∀ s, f (s, c 0 t) - f (0, c 0 t) = c s t - c 0 t ∧
      HasFDerivAt (fun y => f (s, y) - f (0, y)) (A s t - ContinuousLinearMap.id ℝ _) (c 0 t) :=
    fun t ht s => by
      obtain ⟨h1, h2⟩ := hfj ⟨t, ht⟩ s
      obtain ⟨h3, h4⟩ := hfj ⟨t, ht⟩ 0
      refine ⟨by rw [h1, h3], (h2.fun_sub h4).congr_fderiv ?_⟩
      simp only [A, frameTransport_self (hind 0 t ht)]
  -- it is cut off
  have hK₀ : IsCompact (c 0 '' Icc a' b') := isCompact_Icc.image (hcs 0).continuous
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCO, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hK₀ hO
    (image_subset_iff.2 fun t ht => hmem 0 t ht)
  let g : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s y => y + χ y • (f (s, y) - f (0, y))
  have hgj : ∀ t ∈ Icc a b, ∀ s, g s (c 0 t) = c s t ∧ HasFDerivAt (g s) (A s t) (c 0 t) := by
    intro t ht s
    obtain ⟨h1, h2⟩ := hjet t ht s
    have h3 := (hasFDerivAt_id (𝕜 := ℝ) (c 0 t)).fun_add
      (((hχ.differentiable (by simp)) (c 0 t)).hasFDerivAt.fun_smul h2)
    by_cases ht' : t ∈ Icc a' b'
    · have e := hχ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ ht'))
      refine ⟨by simp only [g, h1, e.self_of_nhds, one_smul, add_sub_cancel], ?_⟩
      have h4 := (hasFDerivAt_id (𝕜 := ℝ) (c 0 t)).fun_add h2
      rw [add_sub_cancel] at h4
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [e] with y hy
      simp only [g, hy, one_smul, id]
    · rw [(hout s t ht').1, sub_self] at h1
      refine ⟨by simp only [g, h1, smul_zero, add_zero, (hout s t ht').1], h3.congr_fderiv ?_⟩
      exact ContinuousLinearMap.ext fun v => by simp [h1, hA s t ht ht']
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (W := univ) (O := O) (V := Cᶜ) hK isOpen_univ (subset_univ _) (f := g)
    (contDiff_snd.add ((hχ.comp contDiff_snd).smul
      (hf.sub (hf.comp (contDiff_const.prodMk contDiff_snd))))).contDiffOn
    (fun y _ => by simp [g]) hO hC.isClosed.isOpen_compl
    (fun s y hy => by simp [g, hχ0 y hy.1]) (fun s _ y hy y' hy' he => by
      obtain ⟨t, ht, rfl⟩ := hy
      obtain ⟨t', ht', rfl⟩ := hy'
      rw [(hgj t ht s).1, (hgj t' ht' s).1] at he
      rw [hinj s ht ht' he])
    (fun s _ y hy => by
      obtain ⟨t, ht, rfl⟩ := hy
      rw [(hgj t ht s).2.fderiv]
      exact frameTransport_bijective (hind 0 t ht) (hind s t ht))
    (fun s _ y hy => by
      obtain ⟨t, ht, rfl⟩ := hy
      rw [(hgj t ht s).1]
      by_cases ht' : t ∈ Icc a' b'
      · exact .inl (hmem s t ht')
      · rw [(hout s t ht').1]
        by_cases hCt : c 0 t ∈ C
        exacts [.inl (hCO hCt), .inr hCt])
  refine ⟨Θ, hΘ, fun t ht => ?_⟩
  have he : Θ 1 =ᶠ[𝓝 (c 0 t)] g 1 :=
    (hev.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ ht))).mono fun y hy => by rw [hy 1, hτ1]
  obtain ⟨h1, h2⟩ := hgj t ht 1
  rw [he.fderiv_eq, h2.fderiv, he.self_of_nhds]
  exact ⟨h1, frameTransport_left (hind 0 t ht) _ _, frameTransport_right (hind 0 t ht) _ _⟩

end FurtherNotions
