/-
Pushed copies with twists near the punctures.
-/
import Canon.Lemmas.EmbeddedContact.Twisting.Count
import Canon.Lemmas.EmbeddedContact.Twisting.Fibre
import Canon.Lemmas.EmbeddedContact.Twisting.Function
import Canon.Lemmas.EmbeddedContact.Twisting.PlaneMotion
import Canon.Lemmas.EmbeddedContact.Twisting.Rotation

/-!
# The change of the frame for standard ends

A copy of a surface that is pushed along one frame of the contact planes becomes a copy pushed along
another one by twists near the punctures.  The new intersections with a second surface lie over the
zeros of the twisted functions, so their number can be read off when the ends are standard.

## Main results

* `EmbeddedContact.isPushed_of_eventually_eq`: surfaces moved by a function are pushed copies.
* `EmbeddedContact.HasRelativeIntersection.change_frame_of_isStandardEnd`: the change of the
  relative intersection number.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M} {q q' : ℤ}

/-- A function without zeros on a closed orbit is near a standard end at it the restriction of a
twisted function. -/
theorem exists_twisted_halfCylinder [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    {γ : ℝ → M} {T : ℝ} (hγ : Manifold3.IsReebOrbit α γ T) {Θ : M → ℂ}
    (hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Θ) (h0 : ∀ t, Θ (γ t) ≠ 0)
    (hq : Circle.HasTurns (fun t => Circle.exp (Θ (γ (T * t))).arg) q) (τ : ℤˣ) (n : ℕ) :
    ∃ (G : ℂ → ℂ) (B : ℝ) (Z : Finset ℂ), (∀ η ≠ 0, ContDiffAt ℝ ∞ G η) ∧
      (∀ η ≠ 0, ‖G η‖ ≤ B) ∧ (∀ η, 1 ≤ ‖η‖ → G η = 1) ∧
      (∀ η ≠ 0, ‖η‖ ≤ 1 / 2 → ∀ ρ : ℝ, 0 < ρ →
        G η = Θ (halfCylinder γ T τ ((ρ * η) ^ n)).2) ∧
      (∀ η ∈ Z, η ≠ 0) ∧ (∀ η ≠ 0, G η = 0 ↔ η ∈ Z) ∧
      ∃ s : ℤ, Z.card * s = τ * (n * q) ∧ ∀ η ∈ Z, s ≠ 0 ∧
        ∀ A : ℂ →L[ℝ] ℂ, HasFDerivAt G A η → (SignType.sign A.det : ℤ) = s := by
  have harg : ∀ (η : ℂ) (ρ : ℝ), 0 < ρ → (halfCylinder γ T τ ((ρ * η) ^ n)).2 =
      (halfCylinder γ T τ (η ^ n)).2 := fun η ρ hρ => by
    rw [mul_pow, ← Complex.ofReal_pow, halfCylinder, halfCylinder,
      Complex.arg_real_mul _ (pow_pos hρ n)]
  have hW : ∀ η : ℂ, η ≠ 0 → ContDiffAt ℝ ∞ (fun η => Θ (halfCylinder γ T τ (η ^ n)).2) η :=
    fun η hη => by
      rw [← contMDiffAt_iff_contDiffAt]
      exact (hΘ.contMDiffAt.comp η (contMDiffAt_snd.comp η ((contMDiffAt_halfCylinder hγ.2.2.1
        (Manifold3.Reeb.contMDiff_trajectory hα hγ.2.1) τ (pow_ne_zero n hη)).comp η
          (contDiff_id.pow n).contMDiff.contMDiffAt)))
  obtain ⟨G, B, Z, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_twisted hW (fun η hη => by
      have h1 : η / ‖η‖ = ((‖η‖⁻¹ : ℝ) : ℂ) * η := by
        push_cast
        ring
      rw [h1, harg _ _ (inv_pos.2 (norm_pos_iff.2 hη))])
    (hasLogOn_halfCylinder hγ.2.2.1 hγ.2.1.1.continuous hΘ.continuous h0 hq τ n)
  refine ⟨G, B, Z, h1, h2, h3, fun η hη hη' ρ hρ => by rw [h4 η hη hη', harg η ρ hρ], h6, h7,
    _, ?_, fun η hη => ⟨fun h9 => ?_, h8 η hη⟩⟩
  · rw [h5, mul_neg, mul_comm, Int.sign_mul_natAbs, neg_neg]
  · rw [neg_eq_zero, Int.sign_eq_zero_iff_zero] at h9
    rw [h9, Int.natAbs_zero, Finset.card_eq_zero] at h5
    rw [h5] at hη
    exact absurd hη (Finset.notMem_empty _)

/-- A surface moved by a complex function, which near the punctures is the restriction of a function
on the contact manifold, is a pushed copy. -/
theorem isPushed_of_eventually_eq [T2Space M] [CompactSpace v.Domain] [T2Space v.Domain]
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hve : ∀ p ∈ v.punctures, ∃ σ C m, v.IsEnd α p σ C m) {F : ℂ × M → M}
    (hF : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 3)) (𝓡 3) ∞ F) {Θ : M → ℂ} (hΘ : Continuous Θ)
    {G : v.Domain → ℂ} (hG : ∀ w ∈ v.interior, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G w)
    (hGΘ : ∀ r ∈ v.punctures, ∀ᶠ w in 𝓝[≠] r, G w = Θ (v.map w).2)
    {Ψ : ℝ → (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × M)}
    (hΨ : Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ) :
    IsPushed v (fun x => F (Θ x, x)) fun w => Ψ 1 ((v.map w).1, F (G w, (v.map w).2)) := by
  obtain ⟨hs, h0, S, hS, hfix⟩ := hΨ
  obtain ⟨R, hR⟩ := (hS.image continuous_fst).isBounded.exists_norm_le
  have hO : ∀ r ∈ v.punctures, ∃ O : Set v.Domain, IsOpen O ∧ r ∈ O ∧ ∀ w ∈ O, w ≠ r →
      G w = Θ (v.map w).2 ∧ R < |(v.map w).1| := fun r hr => by
    obtain ⟨σ, C, m, he⟩ := hve r hr
    obtain ⟨O, hO, hOo, hrO⟩ := eventually_nhds_iff.1 ((eventually_nhdsWithin_iff.1
      (hGΘ r hr)).and (he.eventually_abs R))
    exact ⟨O, hOo, hrO, fun w hw hwr => ⟨(hO w hw).1 hwr, (hO w hw).2 hwr⟩⟩
  choose! O hOo hrO hO using hO
  have hG' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G v.interior := fun w hw => (hG w hw).contMDiffWithinAt
  refine ⟨(Ψ 1).contMDiff.comp_contMDiffOn ((contMDiff_fst.comp_contMDiffOn hv).prodMk
      (hF.comp_contMDiffOn (hG'.prodMk (contMDiff_snd.comp_contMDiffOn hv)))),
    (⋃ r ∈ v.punctures, O r)ᶜ, fun t w => Ψ t ((v.map w).1,
      F ((1 - t) • Θ (v.map w).2 + t • G w, (v.map w).2)),
    (isOpen_biUnion hOo).isClosed_compl.isCompact,
    fun w hw hwr => hw (mem_biUnion hwr (hrO w hwr)), ?_, fun w _ => ⟨?_, ?_⟩, fun t _ w hw => ?_⟩
  · have h1 : ContinuousOn (fun p : ℝ × v.Domain => v.map p.2) (Icc 0 1 ×ˢ v.interior) :=
      hv.continuousOn.comp continuousOn_snd fun p hp => hp.2
    have h2 : ContinuousOn (fun p : ℝ × v.Domain => G p.2) (Icc 0 1 ×ˢ v.interior) :=
      hG'.continuousOn.comp continuousOn_snd fun p hp => hp.2
    refine hs.continuous.comp_continuousOn (continuousOn_fst.prodMk
      ((continuous_fst.comp_continuousOn h1).prodMk (hF.continuous.comp_continuousOn
        (ContinuousOn.prodMk ?_ (continuous_snd.comp_continuousOn h1)))))
    exact ((continuousOn_const.sub continuousOn_fst).smul
      (hΘ.comp_continuousOn (continuous_snd.comp_continuousOn h1))).add (continuousOn_fst.smul h2)
  · simp only [sub_zero, one_smul, zero_smul, add_zero, h0]
    rfl
  · simp only [sub_self, one_smul, zero_smul, zero_add]
  · obtain ⟨r, hr, hwO⟩ := mem_iUnion₂.1 (not_not.1 hw.2)
    obtain ⟨h1, h2⟩ := hO r hr w hwO fun e => hw.1 (e ▸ hr)
    have h3 : (1 - t) • Θ (v.map w).2 + t • G w = Θ (v.map w).2 := by
      rw [h1, ← add_smul, sub_add_cancel, one_smul]
    simp only [h3]
    exact hfix t _ fun h => not_le.2 h2 (hR _ ⟨_, h, rfl⟩)

/-- **The change of the frame for standard ends.** -/
theorem HasRelativeIntersection.change_frame_of_isStandardEnd [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (h : HasRelativeIntersection α ψ u v q)
    (h' : HasRelativeIntersection α ψ' u v q') {σ : u.Domain → ℤˣ} {C : u.Domain → Set M}
    {m : u.Domain → ℕ} (hu : ∀ p ∈ u.punctures, u.IsStandardEnd α p (σ p) (C p) (m p))
    {τ : v.Domain → ℤˣ} {D : v.Domain → Set M} {n : v.Domain → ℕ}
    (hv : ∀ r ∈ v.punctures, v.IsStandardEnd α r (τ r) (D r) (n r)) {w : v.Domain → ℤ}
    (hw : ∀ r ∈ v.punctures, HasFrameTurns α ψ ψ' (D r) (w r)) :
    q' = q + ∑ r ∈ v.punctures, (τ r : ℤ) * (n r * w r) *
      (∑ p ∈ u.punctures with σ p = τ r ∧ C p = D r, m p : ℕ) := by
  classical
  obtain ⟨hu', hv', P₀, hP₀, hP₀0, hP₀1, -⟩ := id h
  obtain ⟨-, hv'', P', hP', hP'0, hP'1, hPq'⟩ := id h'
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := id hu'
  obtain ⟨hv1, hv2, hv3, hv4, -⟩ := id hv'
  have hψ := (isMotion_push hP₀ hP₀0 hP₀1).contMDiff_velocity 0
  have hψ' := (isMotion_push hP' hP'0 hP'1).contMDiff_velocity 0
  have hfr := fun r hr => hv'.isFrameOn r hr _ _ _ (hv r hr).isEnd
  have hfr' := fun r hr => hv''.isFrameOn r hr _ _ _ (hv r hr).isEnd
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain rfl : ψ = ψ' := funext fun x => isEmptyElim x
    have h1 : v.punctures = ∅ := Finset.eq_empty_of_forall_notMem fun r _ => isEmptyElim (v.map r).2
    rw [h1, Finset.sum_empty, add_zero]
    exact h'.unique hα h
  -- the frame and the family of motions
  have hone : ∀ (x : M) (w : TangentSpace (𝓡 3) x), (fun _ : Fin 1 => w) = ![w] := fun x w => by
    funext k
    fin_cases k
    rfl
  obtain ⟨X, hX, hXα, hXpos⟩ := Manifold3.exists_second_field hα hψ (C := ⋃ r ∈ v.punctures, D r)
    (v.punctures.isCompact_biUnion fun r hr => (hv r hr).isEnd.isCompact).isClosed fun x hx => by
      obtain ⟨r, hr, hx⟩ := mem_iUnion₂.1 hx
      have h := hfr r hr x hx
      exact ⟨hone x _ ▸ h.1, h.2⟩
  have hfrm : ∀ r ∈ v.punctures, ∀ x ∈ D r, GaugeAnalysis.formAt α x (ψ x) = 0 ∧
      GaugeAnalysis.formAt α x (ψ' x) = 0 ∧ GaugeAnalysis.formAt α x (X x) = 0 ∧
        0 < GaugeAnalysis.curvatureAt α x (ψ x) (X x) ∧ ψ' x ≠ 0 := fun r hr x hx =>
    ⟨(GaugeAnalysis.covector_apply _ _).trans (hfr r hr x hx).1,
      (GaugeAnalysis.covector_apply _ _).trans (hfr' r hr x hx).1,
      (GaugeAnalysis.covector_apply _ _).trans ((hone x _).symm ▸ hXα x),
      (hXpos x (mem_biUnion hr hx)).trans_eq (GaugeAnalysis.bilinear_apply _ _ _).symm,
      (hfr' r hr x hx).2⟩
  obtain ⟨F, hF⟩ := exists_isPlaneMotion hψ hX
  obtain ⟨hP, hP1⟩ := hF.push
  have hP0 : ∀ x, F ((0 : ℝ), x) = x := fun x => by
    rw [Complex.ofReal_zero]
    exact hF.map_zero x
  let Θ : M → ℂ := fun x => contactFrameMap α x (ψ x) (X x) (ψ' x)
  have hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Θ := contMDiff_frameMap hα.1 hψ hψ' hX
  obtain ⟨δ, hδ, hsep⟩ := hF.exists_forall_ne hα hu'.exists_isEnd hv'.exists_isEnd
    fun r hr σ' D' n' he x hx => by
      obtain ⟨h1, -, h2, h3, -⟩ := hfrm r hr x ((he.unique (hv r hr).isEnd).2.1 ▸ hx)
      exact ⟨h1, h2, h3⟩
  -- the twisted functions at the punctures
  have hloc : ∀ r ∈ v.punctures, ∃ (γ : ℝ → M) (T : ℝ) (g : ℂ → ℂ) (B : ℝ) (Z : Finset ℂ) (s : ℤ),
      0 < n r ∧ Manifold3.IsReebOrbit α γ T ∧ range γ = D r ∧
      (∀ᶠ z in 𝓝[≠] r, v.map z =
        halfCylinder γ T (τ r) ((chartAt ℂ r z - chartAt ℂ r r) ^ n r)) ∧
      (∀ η ≠ 0, ContDiffAt ℝ ∞ g η) ∧ (∀ η ≠ 0, ‖g η‖ ≤ B) ∧ (∀ η, 1 ≤ ‖η‖ → g η = 1) ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ᶠ z in 𝓝[≠] r,
        g ((chartAt ℂ r z - chartAt ℂ r r) / ρ) = Θ (v.map z).2) ∧
      (∀ η ∈ Z, η ≠ 0) ∧ (∀ η ≠ 0, g η = 0 ↔ η ∈ Z) ∧ Z.card * s = τ r * (n r * w r) ∧
      ∀ η ∈ Z, s ≠ 0 ∧
        ∀ A : ℂ →L[ℝ] ℂ, HasFDerivAt g A η → (SignType.sign A.det : ℤ) = s :=
    fun r hr => by
      obtain ⟨hn, γ, T, hγ, hγD, he⟩ := hv r hr
      have hwr := hw r hr
      rw [← hγD] at hwr
      obtain ⟨h1, h2⟩ := hwr.hasTurns_frameMap hα hγ (hγD ▸ hfrm r hr) hΘ.continuous
      obtain ⟨g, B, Z, h3, h4, h5, h6, h7, h8, s, h9, h10⟩ :=
        exists_twisted_halfCylinder hα hγ hΘ h1 h2 (τ r) (n r)
      refine ⟨γ, T, g, B, Z, s, hn, hγ, hγD, he, h3, h4, h5, fun ρ hρ => ?_, h7, h8, h9, h10⟩
      have h11 : Tendsto (fun z => ‖(chartAt ℂ r z - chartAt ℂ r r) / ρ‖) (𝓝[≠] r) (𝓝 0) := by
        have h12 : ContinuousAt (fun z => ‖(chartAt ℂ r z - chartAt ℂ r r) / ρ‖) r :=
          ((((chartAt ℂ r).continuousAt (mem_chart_source ℂ r)).sub continuousAt_const).div_const
            _).norm
        have h13 := h12.tendsto
        rw [sub_self, zero_div, norm_zero] at h13
        exact h13.mono_left nhdsWithin_le_nhds
      filter_upwards [he, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (chart_source_mem_nhds ℂ r), h11.eventually_le_const one_half_pos] with z hz hzr hzs hz1
      have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
      rw [h6 _ (div_ne_zero (sub_ne_zero.2 fun e => hzr ((chartAt ℂ r).injOn hzs
        (mem_chart_source ℂ r) e)) hρ') hz1 ρ hρ, mul_div_cancel₀ _ hρ', hz]
  choose! γ T g B Z s hn hγ hγD he hgs hgB hg1 hgΘ hZ0 hZ hZs hsign using hloc
  -- the size of the push
  have hf := ((hF.isMotion (Θ := fun p => Θ p.2) (hΘ.comp contMDiff_snd)).scale
    (c := fun s => 1 - s) (contDiff_const.sub contDiff_id)).comp
      ((isMotion_push hP' hP'0 hP'1).scale (c := fun s => s) contDiff_id)
  have h3 := eventually_count_eq hα hu' hv' hf fun r hr σ' D' n' he' t ht x hx => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hfrm r hr x ((he'.unique (hv r hr).isEnd).2.1 ▸ hx)
    have key : ∀ a b c : EuclideanSpace ℝ (Fin 3), GaugeAnalysis.formAt α x a = 0 →
        GaugeAnalysis.formAt α x b = 0 → GaugeAnalysis.formAt α x c = 0 →
        0 < GaugeAnalysis.curvatureAt α x a b → c ≠ 0 →
        GaugeAnalysis.formAt α x ((1 - t) • ((contactFrameMap α x a b c).re • a +
          (contactFrameMap α x a b c).im • b) + t • c) = 0 ∧ (1 - t) • ((contactFrameMap α x a b c).re • a +
          (contactFrameMap α x a b c).im • b) + t • c ≠ 0 := fun a b c ha hb hc hpos hc0 => by
      rw [← smul_eq_frame hα ha hb hc fun h0 => by simp [h0] at hpos, smul_smul, ← add_smul]
      refine ⟨by rw [map_smul, hc, smul_zero], smul_ne_zero (ne_of_gt ?_) hc0⟩
      rcases ht.2.lt_or_eq with h | rfl
      · linarith [mul_pos (sub_pos.2 h) hpos, ht.1]
      · simp
    obtain ⟨h6, h7⟩ := key _ _ _ h1 h3 h2 h4 h5
    exact ⟨(GaugeAnalysis.covector_apply _ _).symm.trans h6, h7⟩
  have h5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r ∈ v.punctures, ε * |B r| < δ :=
    (eventually_all_finset _).2 fun r hr => by
      have h6 : Tendsto (fun ε : ℝ => ε * |B r|) (𝓝[>] 0) (𝓝 0) := by
        have h7 : ContinuousAt (fun ε : ℝ => ε * |B r|) 0 := by fun_prop
        have h8 := h7.tendsto
        rw [zero_mul] at h8
        exact h8.mono_left nhdsWithin_le_nhds
      exact h6.eventually_lt_const hδ
  obtain ⟨ε, ⟨hne, Ψ, hΨ, hg₀, q₀, hq₀⟩, h2, h3, ⟨g'', S'', hg'', hS''⟩, h5, hε⟩ :=
    ((eventually_exists_isotopy_isCount hα hu' hv' (P := fun ε x => F (ε, x)) hP hP0 hP1).and
      ((h.eventually_eq hα (P := fun ε x => F (ε, x)) hP hP0 hP1).and (h3.and (hPq'.and
        (h5.and self_mem_nhdsWithin))))).exists
  replace hε : 0 < ε := hε
  obtain rfl := h2 _ _ hg₀ hq₀
  -- far from the support of the isotopy
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x : ℝ × M, R < |x.1| → Ψ 1 x = x := by
    obtain ⟨-, -, K, hK, hfix⟩ := id hΨ
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    exact ⟨R, fun x hx => hfix 1 x fun h => not_le.2 hx (hR _ ⟨_, h, rfl⟩)⟩
  have hN : ∀ r ∈ v.punctures, _ := fun r hr =>
    (eventually_nhdsWithin_iff.1 (he r hr)).and (((hv r hr).isEnd.eventually_abs R).and
      (eventually_nhdsWithin_iff.1 (eventually_exists_fibre hα hu4.continuousOn hu (hv r hr))))
  obtain ⟨ρ, O, hρ, hd, hO⟩ := exists_discs v.punctures hN
  have hO' := fun r hr => (⟨(hO r hr).1, (hO r hr).2.2.2.1, (hO r hr).2.2.2.2⟩ : _ ∧ _ ∧ _)
  obtain ⟨G, hGs, hGO, hG1⟩ := exists_glued hρ hd hO' hgs hg1
  obtain ⟨Y, hY, hYs⟩ := exists_zeros_of_glued hρ hd hO' hg1 hGO hZ0 hZ
  have hnear : ∀ r ∈ v.punctures, ∀ z ∈ O r, z ≠ r → _ := fun r hr z hz hzr =>
    (⟨((hO r hr).2.2.1 hz).1 hzr, ((hO r hr).2.2.1 hz).2.1 hzr, ((hO r hr).2.2.1 hz).2.2 hzr⟩ :
      _ ∧ _ ∧ _)
  have hmem : ∀ r ∈ v.punctures, ∀ z ∈ O r, z ≠ r → (v.map z).2 ∈ D r := fun r hr z hz hzr => by
    rw [(hnear r hr z hz hzr).1, ← hγD r hr]
    exact mem_range_self _
  have hint : ∀ r ∈ v.punctures, ∀ z ∈ O r, z ≠ r → z ∈ v.interior := fun r hr z hz hzr hzv => by
    by_contra
    exact disjoint_left.1 (hd hzv hr hzr) (hO z hzv).2.1 hz
  have hfib : ∀ z, ∃ (K : Finset u.Domain) (c : ℤ), ∀ r ∈ v.punctures, z ∈ O r → z ≠ r → c = s r ∧
      (∀ y, y ∈ K ↔ y ∈ u.interior ∧ u.map y = v.map z) ∧
        K.card = ∑ p ∈ u.punctures with σ p = τ r ∧ C p = D r, m p ∧
        ∀ y ∈ K, ∀ b b' : ℝ × EuclideanSpace ℝ (Fin 3), SignType.sign (volume α (u.map y).2
          ![pairDeriv u.map y 1, pairDeriv u.map y Complex.I, b, b']) =
            SignType.sign (GaugeAnalysis.curvatureAt α (u.map y).2 b.2 b'.2) := fun z => by
    by_cases hz : ∃ r ∈ v.punctures, z ∈ O r ∧ z ≠ r
    · obtain ⟨r, hr, hzO, hzr⟩ := hz
      obtain ⟨-, K, hK⟩ := (hnear r hr z hzO hzr).2.2
      refine ⟨K, s r, fun r' hr' hzO' _ => ?_⟩
      obtain rfl := hd.elim_set hr hr' z hzO hzO'
      exact ⟨rfl, hK⟩
    · exact ⟨∅, 0, fun r hr hzO hzr => absurd ⟨r, hr, hzO, hzr⟩ hz⟩
  choose K c hKc using hfib
  let g₁ : v.Domain → ℝ × M := fun z => Ψ 1 ((v.map z).1, F (ε • G z, (v.map z).2))
  have hg₁ : IsPushed v (fun x => F (ε • Θ x, x)) g₁ :=
    isPushed_of_eventually_eq hv4 hv'.exists_isEnd hF.contMDiff (hΘ.continuous.const_smul ε)
      (G := fun z => ε • G z) (fun z hz =>
        (contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := ε)).smul (hGs z hz)) (fun r hr => by
        filter_upwards [hgΘ r hr ρ hρ, mem_nhdsWithin_of_mem_nhds ((hO r hr).1.mem_nhds
          (hO r hr).2.1)] with z hz hzO
        exact congrArg (ε • ·) ((hGO r hr z hzO).trans hz)) hΨ
  -- over the discs the moved surface meets the other one at the zeros only
  have hdeep : ∀ r ∈ v.punctures, ∀ z ∈ O r, z ≠ r → ∀ (a : ℂ), ‖a‖ < δ → ∀ y ∈ u.interior,
      u.map y = ((v.map z).1, F (a, (v.map z).2)) → a = 0 := fun r hr z hz hzr a ha y hy he => by
    obtain ⟨p, hp, hyC⟩ := (hnear r hr z hz hzr).2.2.1 y hy (congrArg Prod.fst he :)
    by_contra h0
    exact hsep a h0 ha p hp r hr _ _ _ _ _ _ (hu p hp).isEnd (hv r hr).isEnd _ hyC _
      (hmem r hr z hz hzr) (congrArg Prod.snd he).symm
  have hg₁O : ∀ r ∈ v.punctures, ∀ z ∈ O r, z ≠ r →
      g₁ z = ((v.map z).1, F (ε • G z, (v.map z).2)) := fun r hr z hz hzr =>
    hR _ (hnear r hr z hz hzr).2.1
  have hη : ∀ r ∈ v.punctures, ∀ z ∈ O r, z ≠ r → (chartAt ℂ r z - chartAt ℂ r r) / ρ ≠ 0 :=
    fun r hr z hz hzr => div_ne_zero (sub_ne_zero.2 fun e => hzr ((chartAt ℂ r).injOn
      ((hO' r hr).2.1 hz) (mem_chart_source ℂ r) e)) (Complex.ofReal_ne_zero.2 hρ.ne')
  have hGδ : ∀ r ∈ v.punctures, ∀ z ∈ O r, z ≠ r → ‖ε • G z‖ < δ := fun r hr z hz hzr => by
    refine lt_of_le_of_lt ?_ (h5 r hr)
    rw [norm_smul, Real.norm_of_nonneg hε.le, hGO r hr z hz]
    exact mul_le_mul_of_nonneg_left ((hgB r hr _ (hη r hr z hz hzr)).trans (le_abs_self _)) hε.le
  have hcount : IsCount α u.map g₁ (q₀ + ∑ z ∈ Y, (K z).card * c z) := by
    refine hq₀.add_local (fun z hz => ?_) (fun z hz y => ?_) (fun z hz => ?_)
      (fun y hy z hz he => ?_) fun y hy z hz he => ?_
    · obtain ⟨r, hr, hzO, hzr, -⟩ := (hY z).1 hz
      exact hint r hr z hzO hzr
    · obtain ⟨r, hr, hzO, hzr, h0⟩ := (hY z).1 hz
      rw [(hKc z r hr hzO hzr).2.1, hg₁O r hr z hzO hzr, h0, smul_zero, hF.map_zero]
    · obtain ⟨r, hr, hzO, hzr, h0⟩ := (hY z).1 hz
      have h1 := hη r hr z hzO hzr
      have hzs := (hO' r hr).2.1 hzO
      obtain ⟨hs0, hs1⟩ := hsign r hr _ ((hZ r hr _ h1).1 ((hGO r hr z hzO).symm.trans h0))
      obtain ⟨G', hG', hdet⟩ := exists_hasMFDerivAt_scaled hzs hρ
        ((hgs r hr _ h1).differentiableAt (by simp)).hasFDerivAt
        (((hO r hr).1.eventually_mem hzO).mono fun z' hz' => hGO r hr z' hz')
      have hev : ∀ᶠ z' in 𝓝 z, z' ∈ O r ∧ z' ≠ r :=
        ((hO r hr).1.eventually_mem hzO).and (isOpen_compl_singleton.mem_nhds hzr)
      obtain ⟨a, ha, h2⟩ := exists_hasMFDerivAt_pow hzs hzr (hn r hr)
      obtain ⟨d, R', -, -, hR', h3⟩ := exists_pairDeriv_eq_of_halfCylinder (hγ r hr) (g := v.map)
        (W := fun z => (chartAt ℂ r z - chartAt ℂ r r) ^ n r) ha (pow_ne_zero _
          (sub_ne_zero.2 fun e => hzr ((chartAt ℂ r).injOn hzs (mem_chart_source ℂ r) e))) h2
        (hev.mono fun z' hz' => (hnear r hr z' hz'.1 hz'.2).1)
      rw [(hKc z r hr hzO hzr).1]
      refine ⟨hs0, fun y hy => ?_⟩
      have h4 := (hKc z r hr hzO hzr).2.2.2 y hy (pairDeriv g₁ z 1) (pairDeriv g₁ z Complex.I)
      rw [(((hKc z r hr hzO hzr).2.1 y).1 hy).2] at h4
      rw [← hs1 _ ((hgs r hr _ h1).differentiableAt (by simp)).hasFDerivAt, ← hdet]
      refine congrArg (fun x : SignType => (x : ℤ)) ?_
      rw [(((hKc z r hr hzO hzr).2.1 y).1 hy).2]
      exact h4.trans (hF.sign_curvatureAt ((hv4.contMDiffAt
        (Parametrisation.isOpen_compl_punctures.mem_nhds (hint r hr z hzO hzr))).mdifferentiableAt
          (by simp)) hG' h0 hε.ne' (hev.mono fun z' hz' => hg₁O r hr z' hz'.1 hz'.2) hR'
            (fun h => ⟨_, congrArg Prod.snd (h3 h)⟩) (hfrm r hr _ (hmem r hr z hzO hzr)).2.2.2.1)
    · rcases hG1 z with ⟨r, hr, hzO⟩ | h1
      · have hzr : z ≠ r := fun e => hz (e ▸ hr)
        refine .inl ((hY z).2 ⟨r, hr, hzO, hzr, ?_⟩)
        have h1 := hdeep r hr z hzO hzr _ (hGδ r hr z hzO hzr) y hy (he.trans (hg₁O r hr z hzO hzr))
        exact (smul_eq_zero.1 h1).resolve_left hε.ne'
      · refine .inr (h1.mono fun z' hz' => ?_)
        simp only [g₁, hz', Complex.real_smul, mul_one]
    · have h1 : ∀ r ∈ v.punctures, z ∉ O r := fun r hr hzO => by
        have hzr : z ≠ r := fun e => hz (e ▸ hr)
        have h2 : u.map y = ((v.map z).1, F (ε, (v.map z).2)) :=
          he.trans (hR _ (hnear r hr z hzO hzr).2.1)
        obtain ⟨p, hp, hyC⟩ := (hnear r hr z hzO hzr).2.2.1 y hy (congrArg Prod.fst h2 :)
        exact hne p hp r hr _ _ _ _ _ _ (hu p hp).isEnd (hv r hr).isEnd _ hyC _
          (hmem r hr z hzO hzr) (congrArg Prod.snd h2)
      refine ⟨fun hz' => ?_, ?_⟩
      · obtain ⟨r, hr, hzO, -⟩ := (hY z).1 hz'
        exact h1 r hr hzO
      · rcases hG1 z with ⟨r, hr, hzO⟩ | h2
        · exact absurd hzO (h1 r hr)
        · refine h2.mono fun z' hz' => ?_
          simp only [g₁, hz', Complex.real_smul, mul_one]
  have hsum : ∑ z ∈ Y, ((K z).card * c z : ℤ) = ∑ r ∈ v.punctures, (τ r : ℤ) * (n r * w r) *
      (∑ p ∈ u.punctures with σ p = τ r ∧ C p = D r, m p : ℕ) := by
    rw [hYs _ (fun r => (∑ p ∈ u.punctures with σ p = τ r ∧ C p = D r, m p : ℕ) * s r)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [← hZs r hr]
      ring
    · intro r hr z hzO hzr
      rw [(hKc z r hr hzO hzr).1, (hKc z r hr hzO hzr).2.2.1]
  rw [← hsum]
  refine (h3 g₁ g'' _ _ ?_ ?_ hcount ⟨S'', hS''⟩).symm
  · simpa only [zero_mul, hP'0, sub_zero, one_mul] using hg₁
  · simpa only [sub_self, zero_mul, zero_smul, hF.map_zero, one_mul] using hg''

end EmbeddedContact
