/-
The signed number of zeros of a complex function on a surface with punctures.
-/
import Canon.Lemmas.ContinuousLog.Filling
import Canon.Lemmas.EmbeddedContact.ZeroCount.SurfaceFunction

/-!
# Zeros of a function on a punctured Riemann surface

For a smooth complex-valued function on a closed Riemann surface less finitely many punctures, with
transverse zeros, the signed number of zeros and the winding numbers about the punctures add up to
zero: the function extends over each puncture with as many zeros as it winds.

## Main results

* `EmbeddedContact.exists_fill_puncture`: a function extends over a puncture.
* `EmbeddedContact.sum_sign_det_add_sum_winding`: zeros and winding numbers add up to zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Metric

noncomputable section

namespace EmbeddedContact

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- The determinant of a map of the plane, in coordinates. -/
theorem planeDet_eq_det (L : ℂ →L[ℝ] ℂ) : ContinuousLog.planeDet L = L.det :=
  (det_eq (L : ℂ →ₗ[ℝ] ℂ)).symm

/-- A function has in every chart of a Riemann surface the same sign of the determinant. -/
theorem exists_hasMFDerivAt_comp_chart [IsManifold 𝓘(ℂ) ω D] {p z : D}
    (hz : z ∈ (chartAt ℂ p).source) {F : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}
    (hF : HasFDerivAt F L (chartAt ℂ p z)) : ∃ w' : ℂ →L[ℝ] ℂ,
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => F (chartAt ℂ p z)) z w' ∧
        SignType.sign w'.det = SignType.sign L.det := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  have hz' : z ∈ (extChartAt 𝓘(ℝ, ℂ) z).source ∩ (extChartAt 𝓘(ℝ, ℂ) p).source :=
    ⟨mem_extChartAt_source z, by simpa using hz⟩
  let T : ℂ →L[ℝ] ℂ := tangentCoordChange 𝓘(ℝ, ℂ) z p z
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) z T := by
    refine ⟨(chartAt ℂ p).continuousAt hz, ?_⟩
    exact hasFDerivWithinAt_tangentCoordChange hz'
  refine ⟨L.comp T, hF.hasMFDerivAt.comp z h1, ?_⟩
  have h2 : 0 < T.det := by
    have e := FloerAnalysis.Diag.tangentCoordChange_apply_eq hz'
    have hI : T Complex.I = Complex.I * T 1 := by
      have h := (tangentCoordChange 𝓘(ℂ) z p z).map_smul Complex.I 1
      rw [smul_eq_mul, smul_eq_mul, mul_one, ← e, ← e] at h
      exact h
    have h0 : T 1 ≠ 0 := fun h => by
      have h3 := (tangentCoordChange_comp (v := (1 : ℂ)) ⟨hz', mem_extChartAt_source z⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source z))
      exact one_ne_zero (h3.symm.trans
        ((congrArg (tangentCoordChange 𝓘(ℝ, ℂ) p z z) h).trans (map_zero _)))
    refine (Complex.normSq_pos.2 h0).trans_eq (Eq.trans ?_ (det_eq (T : ℂ →ₗ[ℝ] ℂ)).symm)
    change _ = (T 1).re * (T Complex.I).im - (T 1).im * (T Complex.I).re
    rw [hI, Complex.normSq_apply]
    simp
  have h3 : (L.comp T).det = L.det * T.det := LinearMap.det_comp _ _
  rw [h3, sign_mul, sign_pos h2, mul_one]

/-- **Filling a puncture**: a function that winds `n` times about the puncture `p` is outside a
disc about `p` equal to a function that is smooth at `p` and has in the disc zeros with signs adding
up to `n`. -/
theorem exists_fill_puncture [IsManifold 𝓘(ℂ) ω D] [T2Space D] {P Z : Finset D} {p : D}
    (hp : p ∉ P) {w : D → ℂ} {w' : D → ℂ →L[ℝ] ℂ} {n : ℤ}
    (hw : ∀ z ∉ P, z ≠ p → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ w z)
    (h0 : ∀ z, z ∈ Z ↔ z ∉ P ∧ z ≠ p ∧ w z = 0)
    (hZ : ∀ z ∈ Z, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w z (w' z) ∧ (w' z).det ≠ 0)
    (hn : ∀ᶠ r in 𝓝[>] (0 : ℝ), ContinuousLog.HasLogOn
      (fun ζ => w ((chartAt ℂ p).symm (chartAt ℂ p p + ζ)) * ζ ^ (-n)) (sphere 0 r)) :
    ∃ (v : D → ℂ) (v' : D → ℂ →L[ℝ] ℂ) (Y : Finset D),
      (∀ z ∉ P, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v z) ∧ (∀ z, z ∈ Y ↔ z ∉ P ∧ v z = 0) ∧
      (∀ z ∈ Y, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) v z (v' z) ∧ (v' z).det ≠ 0) ∧
      (∀ q ∈ P, v =ᶠ[𝓝 q] w) ∧ ∑ z ∈ Y, (SignType.sign (v' z).det : ℤ) =
        ∑ z ∈ Z, (SignType.sign (w' z).det : ℤ) + n := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  set κ := chartAt ℂ p with hκ
  set c := κ p with hc
  have hpκ : p ∈ κ.source := mem_chart_source ℂ p
  have hpZ : p ∉ Z := fun h => ((h0 p).1 h).2.1 rfl
  have hN : κ.target ∩ κ.symm ⁻¹' ((Z ∪ P : Finset D) : Set D)ᶜ ∈ 𝓝 c := by
    refine (κ.symm.isOpen_inter_preimage (Z ∪ P).finite_toSet.isClosed.isOpen_compl).mem_nhds
      ⟨κ.map_source hpκ, ?_⟩
    simp [hc, κ.left_inv hpκ, hp, hpZ]
  obtain ⟨R, hR, hRN⟩ := nhds_basis_closedBall.mem_iff.1 hN
  obtain ⟨r, hlog, hr, hrR⟩ := (hn.and (Ioo_mem_nhdsGT hR)).exists
  have hin : ∀ {ζ : ℂ}, ‖ζ‖ ≤ R → c + ζ ∈ κ.target ∧ κ.symm (c + ζ) ∉ Z ∧ κ.symm (c + ζ) ∉ P :=
    fun {ζ} hζ => by
      have h := hRN (show c + ζ ∈ closedBall c R by simpa using hζ)
      exact ⟨h.1, fun h1 => h.2 (by simp [h1]), fun h1 => h.2 (by simp [h1])⟩
  have hback : ∀ {ζ : ℂ}, ‖ζ‖ ≤ R → κ (κ.symm (c + ζ)) - c = ζ := fun {ζ} hζ => by
    rw [κ.right_inv (hin hζ).1, add_sub_cancel_left]
  obtain ⟨F, Y₀, L, r', hr', hFf, hF, hY, hsum⟩ := ContinuousLog.exists_filling (half_pos hr)
    (half_lt_self hr) hrR (f := fun ζ => w (κ.symm (c + ζ))) (fun ζ h1 h2 => by
      obtain ⟨h3, h4, h5⟩ := hin h2.le
      have h6 : κ.symm (c + ζ) ≠ p := fun h => by
        have h7 := hback h2.le
        rw [h, ← hc, sub_self] at h7
        rw [← h7, norm_zero] at h1
        exact (half_pos hr).not_gt h1
      refine ⟨?_, fun h7 => h4 ((h0 _).2 ⟨h5, h6, h7⟩)⟩
      have h8 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun ζ => w (κ.symm (c + ζ))) ζ := by
        have h9 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ.symm (c + ζ) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).contMDiffAt (κ.open_target.mem_nhds h3)
        exact ContMDiffAt.comp ζ (g := w) (hw _ h5 h6) (h9.comp ζ
          (contDiffAt_const.add contDiffAt_id).contMDiffAt)
      exact contMDiffAt_iff_contDiffAt.1 h8) hlog
  have hYR : ∀ ζ ∈ Y₀, ‖ζ‖ ≤ R := fun ζ hζ => ((hY ζ hζ).1.trans ((half_lt_self hr).trans hrR)).le
  let v : D → ℂ := fun z => if z ∈ κ.source ∧ ‖κ z - c‖ < r then F (κ z - c) else w z
  -- the disc in which the function is changed
  let O : Set D := κ.source ∩ κ ⁻¹' ball c R
  have hO : IsOpen O := κ.isOpen_inter_preimage isOpen_ball
  have hvO : ∀ z ∈ O, v z = F (κ z - c) := fun z hz => by
    by_cases h : ‖κ z - c‖ < r
    · exact if_pos ⟨hz.1, h⟩
    · rw [hFf _ (hr'.trans_le (not_lt.1 h))]
      refine (if_neg fun h1 => h h1.2).trans ?_
      rw [add_sub_cancel, κ.left_inv hz.1]
  have hvO' : ∀ z ∈ O, v =ᶠ[𝓝 z] fun z => F (κ z - c) := fun z hz =>
    eventually_of_mem (hO.mem_nhds hz) hvO
  have hvw : ∀ z ∉ O, v =ᶠ[𝓝 z] w := fun z hz => by
    have hC : IsCompact (κ.symm '' closedBall c r) :=
      (isCompact_closedBall c r).image_of_continuousOn (κ.continuousOn_symm.mono fun x hx =>
        (hRN (closedBall_subset_closedBall hrR.le hx)).1)
    refine eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds ?_) fun z' hz' =>
      if_neg fun h => hz' ?_
    · rintro ⟨x, hx, rfl⟩
      have h1 := (hRN (closedBall_subset_closedBall hrR.le hx)).1
      refine hz ⟨κ.map_target h1, ?_⟩
      rw [mem_preimage, κ.right_inv h1]
      exact closedBall_subset_ball hrR hx
    · exact ⟨κ z', by simpa [dist_eq_norm] using h.2.le, κ.left_inv h.1⟩
  have hOZP : ∀ z ∈ O, z ∉ Z ∧ z ∉ P := fun z hz => by
    have h := hin (ζ := κ z - c) (by simpa [dist_eq_norm] using (mem_ball.1 hz.2).le)
    rw [add_sub_cancel, κ.left_inv hz.1] at h
    exact h.2
  have hpO : p ∈ O := ⟨hpκ, mem_ball_self hR⟩
  -- the new zeros
  let g : ℂ → D := fun ζ => κ.symm (c + ζ)
  have hgO : ∀ ζ ∈ Y₀, g ζ ∈ O := fun ζ hζ => by
    refine ⟨κ.map_target (hin (hYR ζ hζ)).1, ?_⟩
    rw [mem_preimage, mem_ball, dist_eq_norm, hback (hYR ζ hζ)]
    exact (hY ζ hζ).1.trans ((half_lt_self hr).trans hrR)
  have hginj : InjOn g Y₀ := fun ζ hζ ζ' hζ' h => by
    rw [← hback (hYR ζ hζ), ← hback (hYR ζ' hζ')]
    exact congrArg (fun z => κ z - c) h
  have hd : ∀ ζ ∈ Y₀, ∃ l : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) v (g ζ) l ∧
      SignType.sign l.det = SignType.sign (L ζ).det := fun ζ hζ => by
    have h1 : HasFDerivAt (fun x => F (x - c)) (L ζ) (κ (g ζ)) := by
      have h2 : HasFDerivAt F (L ζ) (κ (g ζ) - c) := by
        rw [hback (hYR ζ hζ)]
        exact (hY ζ hζ).2.1
      exact (h2.comp (κ (g ζ)) ((hasFDerivAt_id _).sub_const c)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    obtain ⟨l, hl, hs⟩ := exists_hasMFDerivAt_comp_chart (hgO ζ hζ).1 h1
    exact ⟨l, hl.congr_of_eventuallyEq (hvO' _ (hgO ζ hζ)), hs⟩
  choose! l hl hls using hd
  have hdet : ∀ ζ ∈ Y₀, (l ζ).det ≠ 0 := fun ζ hζ => by
    have h := (hY ζ hζ).2.2
    rw [planeDet_eq_det] at h
    rwa [← sign_ne_zero, hls ζ hζ, sign_ne_zero]
  have hdis : Disjoint Z (Y₀.image g) := Finset.disjoint_left.2 fun z hz hz' => by
    obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.1 hz'
    exact (hOZP _ (hgO ζ hζ)).1 hz
  let v' : D → ℂ →L[ℝ] ℂ := fun z => if z ∈ Z then w' z else l (κ z - c)
  have hv'g : ∀ ζ ∈ Y₀, v' (g ζ) = l ζ := fun ζ hζ => by
    refine (if_neg (hOZP _ (hgO ζ hζ)).1).trans ?_
    rw [hback (hYR ζ hζ)]
  refine ⟨v, v', Z ∪ Y₀.image g, fun z hz => ?_, fun z => ?_, fun z hz => ?_,
    fun q hq => hvw q fun h => (hOZP q h).2 hq, ?_⟩
  · by_cases h : z ∈ O
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ z :=
        (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := p)).contMDiffAt (κ.open_source.mem_nhds h.1)
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => F (x - c)) (κ z) :=
        ((hF (κ z - c) (by simpa [dist_eq_norm] using h.2)).1.comp (κ z)
          (contDiffAt_id.sub contDiffAt_const)).contMDiffAt
      exact (h2.comp z h1).congr_of_eventuallyEq (hvO' z h)
    · exact (hw z hz fun h1 => h (h1 ▸ hpO)).congr_of_eventuallyEq (hvw z h)
  · rw [Finset.mem_union, Finset.mem_image]
    by_cases h : z ∈ O
    · rw [hvO z h, (hF (κ z - c) (by simpa [dist_eq_norm] using h.2)).2]
      refine ⟨fun h1 => ⟨(hOZP z h).2, ?_⟩, fun h1 => .inr ⟨_, h1.2, ?_⟩⟩
      · obtain ⟨ζ, hζ, rfl⟩ := h1.resolve_left (hOZP z h).1
        rwa [hback (hYR ζ hζ)]
      · change κ.symm (c + (κ z - c)) = z
        rw [add_sub_cancel, κ.left_inv h.1]
    · rw [(hvw z h).self_of_nhds, h0]
      refine ⟨fun h1 => ?_, fun h1 => .inl ⟨h1.1, fun h2 => h (h2 ▸ hpO), h1.2⟩⟩
      rcases h1 with h1 | ⟨ζ, hζ, rfl⟩
      · exact ⟨h1.1, h1.2.2⟩
      · exact absurd (hgO ζ hζ) h
  · rcases Finset.mem_union.1 hz with h | h
    · have h1 : v' z = w' z := if_pos h
      rw [h1]
      exact ⟨(hZ z h).1.congr_of_eventuallyEq (hvw z fun h2 => (hOZP z h2).1 h), (hZ z h).2⟩
    · obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.1 h
      rw [hv'g ζ hζ]
      exact ⟨hl ζ hζ, hdet ζ hζ⟩
  · rw [Finset.sum_union hdis, Finset.sum_image hginj, ← hsum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun z hz => ?_) (Finset.sum_congr rfl fun ζ hζ => ?_)
    · have h1 : v' z = w' z := if_pos hz
      rw [h1]
    · rw [hv'g ζ hζ, hls ζ hζ, ContinuousLog.orientationSign, planeDet_eq_det]

/-- **Zeros and punctures**: for a function on a closed Riemann surface less finitely many
punctures the signed number of zeros and the winding numbers about the punctures add up to zero. -/
theorem sum_sign_det_add_sum_winding [IsManifold 𝓘(ℂ) ω D] [CompactSpace D] [T2Space D]
    {n : D → ℤ} (P : Finset D) : ∀ {w : D → ℂ} {w' : D → ℂ →L[ℝ] ℂ} {Z : Finset D},
      (∀ z ∉ P, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ w z) → (∀ z, z ∈ Z ↔ z ∉ P ∧ w z = 0) →
      (∀ z ∈ Z, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w z (w' z) ∧ (w' z).det ≠ 0) →
      (∀ p ∈ P, ∀ᶠ r in 𝓝[>] (0 : ℝ), ContinuousLog.HasLogOn
        (fun ζ => w ((chartAt ℂ p).symm (chartAt ℂ p p + ζ)) * ζ ^ (-n p)) (sphere 0 r)) →
      ∑ z ∈ Z, (SignType.sign (w' z).det : ℤ) + ∑ p ∈ P, n p = 0 := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro w w' Z hw h0 hZ _
    have h1 := finsum_sign_det_eq_zero (fun z => hw z (by simp)) (fun z hz => (hZ z ((h0 z).2
      ⟨by simp, hz⟩)).1) fun z hz => (hZ z ((h0 z).2 ⟨by simp, hz⟩)).2
    have h2 : {z | w z = 0} = (Z : Set D) := Set.ext fun z => by simpa using (h0 z).symm
    rw [h2, finsum_mem_coe_finset] at h1
    simpa using h1
  | insert p P hp ih =>
    intro w w' Z hw h0 hZ hn
    obtain ⟨v, v', Y, hv, hv0, hY, hvw, hsum⟩ := exists_fill_puncture hp (n := n p)
      (fun z h1 h2 => hw z (by simp [h1, h2])) (fun z => by rw [h0 z]; simp; tauto) hZ
      (hn p (Finset.mem_insert_self p P))
    have h1 := ih hv hv0 hY fun q hq => ?_
    · rw [Finset.sum_insert hp, ← h1, hsum]
      ring
    · have hc : Tendsto (fun ζ : ℂ => (chartAt ℂ q).symm (chartAt ℂ q q + ζ)) (𝓝 0) (𝓝 q) := by
        have h2 := (chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)
        rw [ContinuousAt, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at h2
        exact h2.comp ((continuous_const_add _).tendsto' 0 _ (add_zero _))
      obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually (hvw q hq))
      filter_upwards [hn q (Finset.mem_insert_of_mem hq), Ioo_mem_nhdsGT hε] with r hr hrε
      refine hr.congr fun ζ hζ => ?_
      rw [hε' ζ (by simpa [mem_sphere_zero_iff_norm.1 hζ] using hrε.2)]

end EmbeddedContact
