/-
The loop of two arcs between two crossings, turned smooth at its corners.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Slide

/-!
# Loops of two arcs

Two arcs with common ends and disjoint interiors close to a smooth loop after a quarter turn of
the second at both corners, a move which is a square and fixes the corners.

## Main results

* `FloerAnalysis.MinusParity.exists_dual_avoiding`: a dual curve off two points.
* `FloerAnalysis.MinusParity.exists_corner_map`: the quarter turns at both corners.
* `FloerAnalysis.MinusParity.exists_loop`: the loop of two arcs with common germs at both ends.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MinusParity

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A curve which does not separate has a dual transverse to a given curve and off two given
points. -/
theorem exists_dual_avoiding (o : ManifoldOrientation (𝓡 2) F) {a : SimpleClosedCurve (𝓡 2) F}
    (ha : IsPreconnected a.rangeᶜ) (b : SimpleClosedCurve (𝓡 2) F) (x z : F) :
    ∃ d : SimpleClosedCurve (𝓡 2) F, a.IsTransverse d ∧ b.IsTransverse d ∧
      (a.range ∩ d.range).ncard = 1 ∧ x ∉ d.range ∧ z ∉ d.range := by
  obtain ⟨d₀, -, htd, hd1⟩ := exists_dual o isOpen_univ (subset_univ a.range)
    (by rwa [← compl_eq_univ_sdiff])
  obtain ⟨g, hg, hgd, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ d₀.range)
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (hg.eventually_ncard_eq o (g := a) (hgd.symm ▸ htd.symm))
  obtain ⟨r, hrI, hrS, hrb⟩ := hg.exists_isTransverse_parallel (fun _ : Unit => b) hδ
    (toFinite ({bandHeight g x, bandHeight g z} : Set ℝ))
  obtain ⟨hra, hcard⟩ :=
    hev (show dist r 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hrI.1]; exact hrI.2)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hrS
  refine ⟨hg.parallel r, hra.symm, (hrb ()).symm, ?_,
    fun h => hrS.1 (hg.mem_range_parallel_iff.1 h).2.symm,
    fun h => hrS.2 (hg.mem_range_parallel_iff.1 h).2.symm⟩
  rw [inter_comm, hcard, hgd, inter_comm, hd1]

/-- A map fixing two crossings of two curves, whose square turns the second curve onto the first
at both and brings no inner point of an arc of the second free of the first onto the first
arc. -/
theorem exists_corner_map (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) {la Δ : ℝ} (hla : la ∈ Ioo (0 : ℝ) 1)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (h0 : a la = b 0) (h1 : a 0 = b Δ)
    (hfree : ∀ v ∈ Ioo 0 Δ, b v ∉ a.range) {N : Set F} (hN : IsOpen N) (hNP : a la ∈ N)
    (hNQ : a 0 ∈ N) :
    ∃ k, IsIsotopicToIdIn (𝓡 2) N k ∧ k (a la) = a la ∧ k (a 0) = a 0 ∧
      (∀ v ∈ Ioo 0 Δ, ∀ s ∈ Icc 0 la, k (k (b v)) ≠ a s) ∧
      ∃ η > 0, η < la ∧ η < Δ ∧ η < 1 - la ∧ η < 1 - Δ ∧
        ∀ v, |v| < η → k (k (b v)) = a (la + v) ∧ k (k (b (Δ + v))) = a v := by
  have hne : a la ≠ a 0 := fun h => hla.1.ne' (a.injOn_Ico 0 ⟨hla.1.le, by linarith [hla.2]⟩
    ⟨le_rfl, by norm_num⟩ h)
  obtain ⟨Vp, Vq, hVp, hVq, hpV, hqV, hV⟩ := t2_separation hne
  obtain ⟨κ, ρ₁, hρ₁, hinj, haκ, hbκ, hκ⟩ :=
    exists_cornerChart o ht h0 (hN.inter hVp) ⟨hNP, hpV⟩
  obtain ⟨μ, ρ₂, hρ₂, hinj', haμ, hbμ, hμ⟩ :=
    exists_cornerChart o ht h1 (hN.inter hVq) ⟨hNQ, hqV⟩
  set ρ := min (min ρ₁ ρ₂) (min (min (la / 2) (Δ / 2)) (min ((1 - la) / 2) ((1 - Δ) / 2)))
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) (lt_min (lt_min (by linarith [hla.1])
    (by linarith [hΔ.1])) (lt_min (by linarith [hla.2]) (by linarith [hΔ.2])))
  have hle₁ : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨h3, h4, h5, h6⟩ : ρ ≤ la / 2 ∧ ρ ≤ Δ / 2 ∧ ρ ≤ (1 - la) / 2 ∧ ρ ≤ (1 - Δ) / 2 :=
    ⟨(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsub₁ := Metric.ball_subset_ball (x := (0 : ℝ × ℝ)) hle₁
  have hsub₂ := Metric.ball_subset_ball (x := (0 : ℝ × ℝ)) hle₂
  have hBp : κ '' Metric.ball 0 ρ ⊆ N ∩ Vp :=
    image_subset_iff.2 fun q hq => (hκ q (hsub₁ hq)).2.2.1
  have hBq : μ '' Metric.ball 0 ρ ⊆ N ∩ Vq :=
    image_subset_iff.2 fun q hq => (hμ q (hsub₂ hq)).2.2.1
  obtain ⟨k, hk, hk0, hkout, ⟨ρp, hρp, hρpρ, hkgerm⟩, hkaxis⟩ := exists_quarter_turn hρ
    (hinj.mono hsub₁) (fun q hq => ⟨(hκ q (hsub₁ hq)).1, (hκ q (hsub₁ hq)).2.1⟩)
    (subset_rfl : κ '' Metric.ball 0 ρ ⊆ _)
  obtain ⟨l, hl, hl0, hlout, ⟨ρq, hρq, hρqρ, hlgerm⟩, hlaxis⟩ := exists_quarter_turn hρ
    (hinj'.mono hsub₂) (fun q hq => ⟨(hμ q (hsub₂ hq)).1, (hμ q (hsub₂ hq)).2.1⟩)
    (subset_rfl : μ '' Metric.ball 0 ρ ⊆ _)
  have hdis : Disjoint (κ '' Metric.ball 0 ρ) (μ '' Metric.ball 0 ρ) :=
    hV.mono (hBp.trans inter_subset_right) (hBq.trans inter_subset_right)
  have hP : κ 0 = a la := by
    rw [← Prod.mk_zero_zero, haκ 0 (by simpa using hρ₁), add_zero]
  have hQ : μ 0 = a 0 := by
    rw [← Prod.mk_zero_zero, haμ 0 (by simpa using hρ₂), add_zero]
  -- the composite on each disc and off both
  have hκl : ∀ x ∈ κ '' Metric.ball 0 ρ, l x = x := fun x hx =>
    hlout fun h => disjoint_left.1 hdis hx h
  have hμk : ∀ x ∈ μ '' Metric.ball 0 ρ, k x = x := fun x hx =>
    hkout fun h => disjoint_left.1 hdis h hx
  have hkp : ∀ x ∈ κ '' Metric.ball 0 ρ, k (l (k (l x))) = k (k x) := fun x hx => by
    rw [hκl x hx, hκl (k x) (hk.mapsTo hx)]
  have hkq : ∀ x ∈ μ '' Metric.ball 0 ρ, k (l (k (l x))) = l (l x) := fun x hx => by
    rw [hμk (l x) (hl.mapsTo hx), hμk (l (l x)) (hl.mapsTo (hl.mapsTo hx))]
  have hmem₁ : ∀ v, |v| < ρ → ((0, v) : ℝ × ℝ) ∈ Metric.ball 0 ρ := fun v hv => by
    simpa [Prod.norm_def] using hv
  have haxis₁ : ∀ v, |v| < ρ → κ (v, 0) = a (la + v) := fun v hv => haκ v (hv.trans_le hle₁)
  have haxis₂ : ∀ v, |v| < ρ → μ (v, 0) = a v := fun v hv => by
    simpa using haμ v (hv.trans_le hle₂)
  have hb₁ : ∀ v, |v| < ρ → κ (0, v) = b v := fun v hv => by
    simpa using hbκ v (hv.trans_le hle₁)
  have hb₂ : ∀ v, |v| < ρ → μ (0, v) = b (Δ + v) := fun v hv => hbμ v (hv.trans_le hle₂)
  refine ⟨k ∘ l, (hk.mono (hBp.trans inter_subset_left)).comp
    (hl.mono (hBq.trans inter_subset_left)), ?_, ?_, ?_, min ρp ρq, lt_min hρp hρq, ?_, ?_, ?_, ?_,
    fun v hv => ?_⟩
  · show k (l (a la)) = a la
    rw [hκl _ ⟨0, Metric.mem_ball_self hρ, hP⟩, ← hP, hk0]
  · show k (l (a 0)) = a 0
    rw [← hQ, hl0, hμk _ ⟨0, Metric.mem_ball_self hρ, rfl⟩]
  · intro v hv s hs he
    change k (l (k (l (b v)))) = a s at he
    have hint : ∀ w, |w| < ρ → b v = b w → v = w := fun w hw hbw => by
      obtain ⟨m, hm⟩ := b.injective_mod w v hbw.symm
      obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
      obtain rfl : m = 0 := int_eq_zero_of_abs_lt
        (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      simpa using hm
    have hint' : ∀ w, |w| < ρ → b v = b (Δ + w) → v = Δ + w := fun w hw hbw => by
      obtain ⟨m, hm⟩ := b.injective_mod (Δ + w) v hbw.symm
      obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
      obtain rfl : m = 0 := int_eq_zero_of_abs_lt
        (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      simpa using hm
    by_cases hbp : b v ∈ κ '' Metric.ball 0 ρ
    · obtain ⟨⟨q₁, q₂⟩, hq, hqe⟩ := hbp
      obtain rfl : q₁ = 0 := (hκ _ (hsub₁ hq)).2.2.2.2 v hqe.symm
      have hq₂ : |q₂| < ρ := by simpa [Prod.norm_def] using hq
      obtain rfl := hint q₂ hq₂ (hqe.symm.trans (hb₁ q₂ hq₂))
      rw [hkp _ ⟨_, hq, hqe⟩, ← hb₁ v hq₂] at he
      obtain ⟨w, hw, hwe, hw2⟩ := hkaxis v hq₂
      obtain rfl := hw2 ((hκ w (hsub₁ hw)).2.2.2.1 s (he.symm.trans hwe))
      rw [hwe, haxis₁ v hq₂] at he
      have := a.injOn_Ico 0 ⟨by linarith [hla.1, hv.1], by linarith [le_abs_self v]⟩
        ⟨hs.1, by linarith [hs.2, hla.2]⟩ he
      linarith [hs.2, hv.1]
    by_cases hbq : b v ∈ μ '' Metric.ball 0 ρ
    · obtain ⟨⟨q₁, q₂⟩, hq, hqe⟩ := hbq
      obtain rfl : q₁ = 0 := (hμ _ (hsub₂ hq)).2.2.2.2 v hqe.symm
      have hq₂ : |q₂| < ρ := by simpa [Prod.norm_def] using hq
      obtain rfl := hint' q₂ hq₂ (hqe.symm.trans (hb₂ q₂ hq₂))
      rw [hkq _ ⟨_, hq, hqe⟩, ← hb₂ q₂ hq₂] at he
      obtain ⟨w, hw, hwe, hw2⟩ := hlaxis q₂ hq₂
      obtain rfl := hw2 ((hμ w (hsub₂ hw)).2.2.2.1 s (he.symm.trans hwe))
      rw [hwe, haxis₂ q₂ hq₂, ← a.periodic q₂] at he
      have := a.injOn_Ico 0 ⟨by linarith [(abs_lt.1 hq₂).1], by linarith [hv.2]⟩
        ⟨hs.1, by linarith [hs.2, hla.2]⟩ he
      linarith [hs.2, (abs_lt.1 hq₂).1]
    · have hl' : l (b v) = b v := hlout hbq
      have hk' : k (b v) = b v := hkout hbp
      rw [hl', hk', hl', hk'] at he
      exact hfree v hv ⟨s, he.symm⟩
  iterate 4 linarith [min_le_left ρp ρq, hla.1, hla.2, hΔ.1, hΔ.2]
  · change k (l (k (l (b v)))) = _ ∧ k (l (k (l (b (Δ + v))))) = _
    have hp : |v| < ρp := hv.trans_le (min_le_left _ _)
    have hq : |v| < ρq := hv.trans_le (min_le_right _ _)
    constructor
    · rw [hkp _ ⟨_, hmem₁ v (hp.trans_le hρpρ), hb₁ v (hp.trans_le hρpρ)⟩,
        ← hb₁ v (hp.trans_le hρpρ), hkgerm v hp, haxis₁ v (hp.trans_le hρpρ)]
    · rw [hkq _ ⟨_, hmem₁ v (hq.trans_le hρqρ), hb₂ v (hq.trans_le hρqρ)⟩,
        ← hb₂ v (hq.trans_le hρqρ), hlgerm v hq, haxis₂ v (hq.trans_le hρqρ)]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The smooth loop of two arcs which continue one another at both ends. -/
theorem exists_loop {a g : SimpleClosedCurve (𝓡 2) F} {la Δ η : ℝ} (hla : la ∈ Ioo (0 : ℝ) 1)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (hη : 0 < η) (hηla : η < la) (hηΔ : η < Δ)
    (hgerm : ∀ v, |v| < η → g v = a (la + v) ∧ g (Δ + v) = a v)
    (hdis : ∀ v ∈ Ioo 0 Δ, ∀ s ∈ Icc 0 la, g v ≠ a s) :
    ∃ L : SimpleClosedCurve (𝓡 2) F,
      (∀ s ∈ Ioo (-η) (la + η), L (s / (la + Δ)) = a s ∧
        L.velocity (s / (la + Δ)) = (la + Δ) • a.velocity s) ∧
      ∀ v ∈ Ioo (-η) (Δ + η), L ((la + v) / (la + Δ)) = g v ∧
        L.velocity ((la + v) / (la + Δ)) = (la + Δ) • g.velocity v := by
  set ℓ := la + Δ with hℓdef
  have hℓ : 0 < ℓ := by linarith [hla.1, hΔ.1]
  set c : ℝ → F := fun t => if ℓ * t ≤ la then a (ℓ * t) else g (ℓ * t - la) with hc
  have hca : ∀ t, ℓ * t ∈ Ioo (-η) (la + η) → c t = a (ℓ * t) := fun t ht => by
    simp only [hc]
    split_ifs with h
    · rfl
    · rw [(hgerm (ℓ * t - la) (abs_lt.2 ⟨by linarith, by linarith [ht.2]⟩)).1, add_sub_cancel]
  have hcg : ∀ t, ℓ * t - la ∈ Ioo (-η) (Δ + η) → c t = g (ℓ * t - la) := fun t ht => by
    simp only [hc]
    split_ifs with h
    · rw [(hgerm (ℓ * t - la) (abs_lt.2 ⟨by linarith [ht.1], by linarith⟩)).1, add_sub_cancel]
    · rfl
  have hlin : Continuous fun t : ℝ => ℓ * t := continuous_const.mul continuous_id
  have heva : ∀ t, ℓ * t ∈ Ioo (-η) (la + η) → c =ᶠ[𝓝 t] fun s => a (ℓ * s + 0) := fun t ht => by
    filter_upwards [hlin.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)] with s hs
    rw [add_zero, hca s hs]
  have hevg : ∀ t, ℓ * t - la ∈ Ioo (-η) (Δ + η) →
      c =ᶠ[𝓝 t] fun s => g (ℓ * s + -la) := fun t ht => by
    filter_upwards [(hlin.sub continuous_const).continuousAt.eventually
      (isOpen_Ioo.mem_nhds ht)] with s hs
    rw [← sub_eq_add_neg, hcg s hs]
  set δ := η / ℓ with hδdef
  have hδ : 0 < δ := div_pos hη hℓ
  have hℓδ : ℓ * δ = η := mul_div_cancel₀ _ hℓ.ne'
  have hdom : ∀ t ∈ Ioo (0 - δ) (0 + 1 + δ), ℓ * t ∈ Ioo (-η) (la + η) ∨
      ℓ * t - la ∈ Ioo (-η) (Δ + η) := fun t ht => by
    have h1 : -η < ℓ * t := by nlinarith [ht.1]
    have h2 : ℓ * t < ℓ + η := by nlinarith [ht.2]
    by_cases h : ℓ * t < la + η
    · exact .inl ⟨h1, h⟩
    · exact .inr ⟨by linarith [not_lt.1 h], by linarith⟩
  obtain ⟨L, hL⟩ := exists_periodicLoop (I := 𝓡 2) (c := c) (lo := 0) hδ
    (fun t ht => by
      rcases hdom t ht with h | h
      · exact (a.contMDiff_toFun.comp
          ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff).contMDiffAt
          |>.congr_of_eventuallyEq
          (heva t h)
      · exact (g.contMDiff_toFun.comp
          ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff).contMDiffAt
          |>.congr_of_eventuallyEq
          (hevg t h))
    (fun t ht => by
      have h1 : |ℓ * t| < η := by
        rw [abs_lt]; constructor <;> nlinarith [ht.1, ht.2]
      rw [hcg (t + 1) ⟨by nlinarith [(abs_lt.1 h1).1], by nlinarith [(abs_lt.1 h1).2]⟩,
        hca t ⟨(abs_lt.1 h1).1, by linarith [(abs_lt.1 h1).2]⟩,
        show ℓ * (t + 1) - la = Δ + ℓ * t by rw [hℓdef]; ring]
      exact (hgerm _ h1).2)
    (fun s hs t ht hst => by
      rw [zero_add] at hs ht
      have hs' : 0 ≤ ℓ * s ∧ ℓ * s < ℓ := ⟨mul_nonneg hℓ.le hs.1, by nlinarith [hs.2]⟩
      have ht' : 0 ≤ ℓ * t ∧ ℓ * t < ℓ := ⟨mul_nonneg hℓ.le ht.1, by nlinarith [ht.2]⟩
      simp only [hc] at hst
      split_ifs at hst with h h' h'
      · exact mul_left_cancel₀ hℓ.ne' (a.injOn_Ico 0 ⟨hs'.1, by linarith [hla.2]⟩
          ⟨ht'.1, by linarith [hla.2]⟩ hst)
      · exact absurd hst.symm (hdis _ ⟨by linarith, by linarith⟩ _ ⟨hs'.1, h⟩)
      · exact absurd hst (hdis _ ⟨by linarith, by linarith⟩ _ ⟨ht'.1, h'⟩)
      · exact mul_left_cancel₀ hℓ.ne' (sub_left_inj.1 (g.injOn_Ico 0
          ⟨by linarith, by linarith [hΔ.2]⟩ ⟨by linarith, by linarith [hΔ.2]⟩ hst)))
    (fun t ht => by
      rw [zero_add] at ht
      rcases hdom t ⟨by linarith [ht.1], by linarith [ht.2]⟩ with h | h
      · rw [(heva t h).mfderiv_eq]
        exact fun h0 => smul_ne_zero hℓ.ne' (a.immersion _)
          ((a.mfderiv_affine_comp ℓ 0 t).symm.trans h0)
      · rw [(hevg t h).mfderiv_eq]
        exact fun h0 => smul_ne_zero hℓ.ne' (g.immersion _)
          ((g.mfderiv_affine_comp ℓ (-la) t).symm.trans h0))
  have hLc : ∀ t ∈ Ioo (-δ) (1 + δ), L t = c t := fun t ht => by
    have hd : ∀ u ∈ Icc (0 : ℝ) 1, L u = c u := fun u hu =>
      (hL u ⟨hu.1, by rw [zero_add]; exact hu.2⟩).self_of_nhds
    have hδ1 : δ < 1 := (div_lt_one hℓ).2 (by rw [hℓdef]; linarith [hΔ.1])
    rcases lt_or_ge t 0 with h | h
    · rw [← L.periodic t, hd (t + 1) ⟨by linarith [ht.1], by linarith⟩]
      have h1 : |ℓ * t| < η := by rw [abs_lt]; constructor <;> nlinarith [ht.1]
      rw [hcg (t + 1) ⟨by nlinarith [(abs_lt.1 h1).1], by nlinarith [(abs_lt.1 h1).2]⟩,
        hca t ⟨(abs_lt.1 h1).1, by linarith [(abs_lt.1 h1).2]⟩,
        show ℓ * (t + 1) - la = Δ + ℓ * t by rw [hℓdef]; ring]
      exact (hgerm _ h1).2
    rcases le_or_gt t 1 with h' | h'
    · exact hd t ⟨h, h'⟩
    · rw [show t = t - 1 + 1 by ring, L.periodic, hd (t - 1) ⟨by linarith, by linarith [ht.2]⟩]
      have h1 : |ℓ * (t - 1)| < η := by rw [abs_lt]; constructor <;> nlinarith [ht.2]
      rw [hcg (t - 1 + 1) ⟨by nlinarith [(abs_lt.1 h1).1], by nlinarith [(abs_lt.1 h1).2]⟩,
        hca (t - 1) ⟨(abs_lt.1 h1).1, by linarith [(abs_lt.1 h1).2]⟩,
        show ℓ * (t - 1 + 1) - la = Δ + ℓ * (t - 1) by rw [hℓdef]; ring]
      exact (hgerm _ h1).2.symm
  refine ⟨L, fun s hs => ?_, fun v hv => ?_⟩
  · have hmul : ℓ * (s / ℓ) = s := mul_div_cancel₀ _ hℓ.ne'
    have hmem : s / ℓ ∈ Ioo (-δ) (1 + δ) := by
      rw [hδdef, mem_Ioo, ← neg_div, one_add_div hℓ.ne', div_lt_div_iff_of_pos_right hℓ,
        div_lt_div_iff_of_pos_right hℓ]
      exact ⟨hs.1, by linarith [hs.2, hΔ.1]⟩
    refine ⟨by rw [hLc _ hmem, hca _ (by rwa [hmul]), hmul], ?_⟩
    have hev : L.toFun =ᶠ[𝓝 (s / ℓ)] fun u => a (ℓ * u + 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem, heva _ (by rwa [hmul])] with u hu hu'
      exact (hLc u hu).trans hu'
    rw [SimpleClosedCurve.velocity, hev.mfderiv_eq]
    exact (a.mfderiv_affine_comp ℓ 0 _).trans (by rw [hmul, add_zero])
  · have hmul : ℓ * ((la + v) / ℓ) = la + v := mul_div_cancel₀ _ hℓ.ne'
    have hmem : (la + v) / ℓ ∈ Ioo (-δ) (1 + δ) := by
      rw [hδdef, mem_Ioo, ← neg_div, one_add_div hℓ.ne', div_lt_div_iff_of_pos_right hℓ,
        div_lt_div_iff_of_pos_right hℓ]
      exact ⟨by linarith [hv.1, hla.1], by linarith [hv.2]⟩
    have hmem' : ℓ * ((la + v) / ℓ) - la ∈ Ioo (-η) (Δ + η) := by
      rw [hmul, add_sub_cancel_left]; exact hv
    refine ⟨by rw [hLc _ hmem, hcg _ hmem', hmul, add_sub_cancel_left], ?_⟩
    have hev : L.toFun =ᶠ[𝓝 ((la + v) / ℓ)] fun u => g (ℓ * u + -la) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem, hevg _ hmem'] with u hu hu'
      exact (hLc u hu).trans hu'
    rw [SimpleClosedCurve.velocity, hev.mfderiv_eq]
    exact (g.mfderiv_affine_comp ℓ (-la) _).trans (by
      rw [hmul, ← sub_eq_add_neg, add_sub_cancel_left])

end FloerAnalysis.MinusParity
