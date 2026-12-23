/-
Round pieces with bands in arbitrary position.
-/
import Canon.Lemmas.Clasper.RoundPiece.Constituent
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Round pieces with bands in arbitrary position

The arcs along which bands are attached to a round piece do not fill its outer circle.  Cutting the
circle at a point outside them, the arcs can be numbered in their order; and next to a single arc
there is room for two small ones.

## Main results

* `Clasper.exists_isPieceMap_one`, `Clasper.exists_isPieceMap_three`: the standard piece embedded
  in a round piece with one and with three given bands.
-/

open Set Function Filter Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-- A map of the plane which is smooth near a point and has positive Jacobian there is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_det_pos {f : ℂ → ℂ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w) (h : 0 < (fderiv ℝ f z).det) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (hf.mono fun w hw => hw.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  exact (LinearMap.equivOfDetNeZero _ h.ne').bijective

/-- **A point of the circle outside disjoint arcs.** -/
theorem exists_cut {ι : Type*} [Finite ι] {β : ι → ℂ → ℂ} (i₀ : ι) (hβ : ∀ i, IsBandGerm (β i))
    (hinj : ∀ i j, ∀ z ∈ endChord, ∀ z' ∈ endChord, β i z = β j z' → i = j ∧ z = z') :
    ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ i, ∀ z ∈ endChord, β i z ≠ p := by
  have hz₀ : (⟨2, 21 / 10⟩ : ℂ) ∈ endChord := ⟨rfl, by norm_num [abs_of_pos]⟩
  obtain ⟨T, hT, hTi⟩ := InjOn.exists_mem_nhdsSet (f := β i₀) (s := endChord)
    (fun z hz w hw e => (hinj i₀ i₀ z hz w hw e).2) isCompact_endChord
    (fun z hz => ((hβ i₀).eventually z hz).self_of_nhds.1.continuousAt) fun z hz => by
      obtain ⟨Φ, hΦ, he⟩ := isLocalDiffeomorphAt_of_det_pos
        (((hβ i₀).eventually z hz).mono fun _ h => h.1) ((hβ i₀).det_pos z hz)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun a ha b hb e =>
        Φ.injOn ha hb (by rwa [← he ha, ← he hb])⟩
  -- a point of the circle just after the end of one arc
  have hpath : Tendsto (fun η : ℝ => (⟨2, 21 / 10 + η⟩ : ℂ)) (𝓝[>] 0) (𝓝 ⟨2, 21 / 10⟩) := by
    have h : Continuous fun η : ℝ => (⟨2, 21 / 10 + η⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk (continuous_const.add continuous_id))
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfar : ∀ᶠ z in 𝓝 (⟨2, 21 / 10⟩ : ℂ), ∀ j, j ≠ i₀ → β i₀ z ∉ β j '' endChord := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i₀
    · exact .of_forall fun z h => absurd hj h
    · have hc := (isCompact_endChord.image_of_continuousOn (hβ j).continuousOn).isClosed
      filter_upwards [((hβ i₀).eventually _ hz₀).self_of_nhds.1.continuousAt.preimage_mem_nhds
        (hc.isOpen_compl.mem_nhds (show β i₀ ⟨2, 21 / 10⟩ ∉ β j '' endChord by
          rintro ⟨w, hw, e⟩
          exact hj (hinj j i₀ w hw _ hz₀ e).1))] with z hz _ using hz
  obtain ⟨η, ⟨⟨h1, h2⟩, h3⟩, hη⟩ := ((hpath.eventually (((eventually_nhdsSet_iff_forall.1
    (eventually_mem_set.2 hT)) _ hz₀ |>.and ((hβ i₀).eventually _ hz₀)).and hfar)).and
      self_mem_nhdsWithin).exists
  refine ⟨β i₀ ⟨2, 21 / 10 + η⟩, ?_, fun i z hz h => ?_⟩
  · have h4 := h2.2
    simpa [sub_eq_zero] using h4
  · by_cases hi : i = i₀
    · subst hi
      have h5 := hTi (subset_of_mem_nhdsSet hT hz) h1 h
      have h6 := (abs_le.1 hz.2).2
      rw [h5] at h6
      simp only at h6
      linarith
    · exact h3 i hi ⟨z, hz, h⟩

/-- The chord is convex. -/
theorem convex_endChord : Convex ℝ endChord := by
  have h : endChord = Complex.reCLM ⁻¹' {2} ∩ Complex.imCLM ⁻¹' Icc (-(21 / 10)) (21 / 10) := by
    ext z
    simp [endChord, abs_le]
  rw [h]
  exact ((convex_singleton _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)

/-- A unit vector other than `-1` lies off the negative half line. -/
theorem mem_slitPlane_of_norm_eq_one {ζ : ℂ} (h : ‖ζ‖ = 1) (hne : ζ ≠ -1) :
    ζ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  refine hne (Complex.ext ?_ (by simpa using hc.2))
  have h1 := Complex.abs_re_eq_norm.2 hc.2
  rw [h, abs_of_nonpos hc.1] at h1
  simp [← h1]

/-- A rotation which moves disjoint arcs away from the point `-1`. -/
theorem exists_mul_mem_slitPlane {ι : Type*} [Finite ι] {β : ι → ℂ → ℂ} (i₀ : ι)
    (hβ : ∀ i, IsBandGerm (β i))
    (hinj : ∀ i j, ∀ z ∈ endChord, ∀ z' ∈ endChord, β i z = β j z' → i = j ∧ z = z') :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, ∀ z ∈ endChord, u * β i z ∈ Complex.slitPlane := by
  obtain ⟨p, hp, hpβ⟩ := exists_cut i₀ hβ hinj
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  have hu : ‖-p⁻¹‖ = 1 := by rw [norm_neg, norm_inv, hp, inv_one]
  refine ⟨-p⁻¹, hu, fun i z hz => mem_slitPlane_of_norm_eq_one
    (by rw [norm_mul, hu, (hβ i).norm_eq hz, one_mul]) fun h => hpβ i z hz ?_⟩
  rwa [neg_mul, neg_inj, inv_mul_eq_div, div_eq_one_iff_eq hp0] at h

variable {nl nd nn : ℕ} {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {V : Set ℂ}

/-- A rotated embedding of the standard piece. -/
theorem IsPieceMap.mul {u : ℂ} (hu : ‖u‖ = 1) {σ : ℂ → ℂ}
    (h : IsPieceMap c ((fun ζ => u * ζ) ⁻¹' V) σ) : IsPieceMap c V fun z => u * σ z := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hn : ∀ ζ, ‖u * ζ‖ = ‖ζ‖ := fun ζ => by rw [norm_mul, hu, one_mul]
  have hR : ∀ ζ, u * ζ ∈ roundPiece c ↔ ζ ∈ roundPiece c := fun ζ => by
    rcases c with l | c <;> simp [roundPiece, hu]
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz w hw e => h.injOn hz hw (mul_left_cancel₀ h0 e),
    fun z hz => (hR _).2 (h.mapsTo hz), fun ζ hζ hζV => ?_⟩
  · filter_upwards [h.contDiffAt z hz] with w hw using contDiffAt_const.mul hw
  · have h1 : HasDerivAt (fun z => u * z) u (σ z) := by
      simpa using (hasDerivAt_id (σ z)).const_mul u
    exact det_fderiv_comp_pos (g := fun z => u * z) h1.complexToReal_fderiv.differentiableAt
      ((h.contDiffAt z hz).self_of_nhds.differentiableAt (by simp))
      (det_fderiv_pos_of_hasDerivAt h1 h0) (h.det_pos z hz)
  · obtain ⟨ζ', rfl⟩ : ∃ ζ', u * ζ' = ζ := ⟨u⁻¹ * ζ, mul_inv_cancel_left₀ h0 ζ⟩
    obtain ⟨z, hz, rfl, hzi⟩ := h.exists_eq ζ' ((hR _).1 hζ) hζV
    exact ⟨z, hz, rfl, fun h => hzi (by rwa [hn] at h)⟩

/-- **A round piece with three bands.**  The round piece contains a copy of the standard piece with
the three given bands, in some order. -/
theorem exists_isPieceMap_three (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {β : Fin 3 → ℂ → ℂ}
    (hβ : ∀ k, IsBandGerm (β k))
    (hinj : ∀ i j, ∀ z ∈ endChord, ∀ z' ∈ endChord, β i z = β j z' → i = j ∧ z = z')
    (hV : IsOpen V) (hVc : ∀ k, ∀ z ∈ endChord, |z.im| = 21 / 10 → β k z ∈ V) :
    ∃ (π : Equiv.Perm (Fin 3)) (σ : ℂ → ℂ), IsPieceMap c V σ ∧
      ∀ k, ∀ z ∈ endChord, ∀ᶠ w in 𝓝 z, σ (slotDir k * w) = β (π k) w := by
  obtain ⟨u, hu1, hslit⟩ := exists_mul_mem_slitPlane 0 hβ hinj
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have heq : ∀ i j, ∀ z ∈ endChord, ∀ z' ∈ endChord, (u * β i z).arg = (u * β j z').arg →
      i = j ∧ z = z' := fun i j z hz z' hz' h => by
    refine hinj i j z hz z' hz' (mul_left_cancel₀ hu0 (Complex.ext_norm_arg ?_ h))
    rw [norm_mul, norm_mul, (hβ i).norm_eq hz, (hβ j).norm_eq hz']
  have h2 : (2 : ℂ) ∈ endChord := ⟨rfl, by norm_num⟩
  -- an arc lies on one side of another one
  have hside : ∀ i j, (u * β i 2).arg < (u * β j 2).arg → ∀ z ∈ endChord, ∀ z' ∈ endChord,
      (u * β i z).arg < (u * β j z').arg := by
    intro i j hij z hz z' hz'
    by_contra hle
    rw [not_lt] at hle
    have hc : ∀ k, ContinuousOn (fun z => (u * β k z).arg) endChord := fun k w hw =>
      ((Complex.continuousAt_arg (hslit k w hw)).comp_continuousWithinAt
        (f := fun z => u * β k z) ((hβ k).continuousOn.const_mul u w hw))
    obtain ⟨q, hq, hq0⟩ := (convex_endChord.prod convex_endChord).isPreconnected.intermediate_value
      (f := fun q : ℂ × ℂ => (u * β j q.2).arg - (u * β i q.1).arg) (a := (z, z')) (b := (2, 2))
      ⟨hz, hz'⟩ ⟨h2, h2⟩ (((hc j).comp continuousOn_snd fun q hq => hq.2).sub
        ((hc i).comp continuousOn_fst fun q hq => hq.1)) ⟨sub_nonpos.2 hle, (sub_pos.2 hij).le⟩
    rw [(heq j i q.2 hq.2 q.1 hq.1 (sub_eq_zero.1 hq0)).1] at hij
    exact lt_irrefl _ hij
  set τ := Tuple.sort fun k => (u * β k 2).arg with hτ
  have hmono : StrictMono fun k => (u * β (τ k) 2).arg :=
    (Tuple.monotone_sort fun k => (u * β k 2).arg).strictMono_of_injective fun i j h =>
      τ.injective (heq _ _ 2 h2 2 h2 h).1
  set π : Equiv.Perm (Fin 3) := (Equiv.addRight 1).trans τ with hπ
  obtain ⟨σ, hσ, hσβ⟩ := exists_isPieceMap_of_slit c (β := fun k w => u * β (π k) w)
    (V := (fun ζ => u⁻¹ * ζ) ⁻¹' V) (fun k => (hβ _).mul hu1) (fun k => hslit _)
    (fun z hz z' hz' => ⟨hside _ _ (hmono (show (0 : Fin 3) < 1 by decide)) z hz z' hz',
      hside _ _ (hmono (show (1 : Fin 3) < 2 by decide)) z hz z' hz'⟩)
    (hV.preimage (continuous_const_mul _)) fun k z hz h => by
      rw [mem_preimage, inv_mul_cancel_left₀ hu0]
      exact hVc _ z hz h
  refine ⟨π, fun z => u⁻¹ * σ z, hσ.mul (by rw [norm_inv, hu1, inv_one]), fun k z hz => ?_⟩
  filter_upwards [hσβ k z hz] with w hw
  rw [hw, inv_mul_cancel_left₀ hu0]

/-- The band at a small arc of the unit circle with the middle `e^{iα}`. -/
def smallBand (ε α : ℝ) (w : ℂ) : ℂ := Complex.exp (ε * (w - 2) + α * Complex.I)

/-- The small band is a band. -/
theorem isBandGerm_smallBand {ε : ℝ} (hε : 0 < ε) (α : ℝ) : IsBandGerm (smallBand ε α) := by
  have hd : ∀ w, HasDerivAt (smallBand ε α) (smallBand ε α w * ε) w := fun w => by
    have h : HasDerivAt (fun w : ℂ => ε * (w - 2) + α * Complex.I) ε w := by
      simpa using (((hasDerivAt_id w).sub_const 2).const_mul (ε : ℂ)).add_const (α * Complex.I)
    exact h.cexp
  refine ⟨fun z _ => .of_forall fun w => ⟨?_, ?_⟩, fun z _ => det_fderiv_pos_of_hasDerivAt (hd z)
    (mul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast hε.ne'))⟩
  · exact (Complex.contDiff_exp.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add
      contDiff_const)).contDiffAt
  · rw [smallBand, sign_norm_exp]
    have h : (ε * (w - 2) + α * Complex.I).re = ε * (w.re - 2) := by simp
    rw [h, sign_mul, sign_pos hε, one_mul]

/-- The arguments of the points of a small arc. -/
theorem arg_smallBand {ε α : ℝ} {z : ℂ} (h : |α + ε * z.im| < Real.pi) :
    (smallBand ε α z).arg = α + ε * z.im ∧ smallBand ε α z ∈ Complex.slitPlane := by
  have e : (ε * (z - 2) + α * Complex.I).im = α + ε * z.im := by
    simp [add_comm]
  have h1 : (smallBand ε α z).arg = α + ε * z.im := by
    rw [smallBand, ← Complex.log_im, Complex.log_exp (by rw [e]; exact (abs_lt.1 h).1)
      (by rw [e]; exact (abs_lt.1 h).2.le), e]
  exact ⟨h1, Complex.mem_slitPlane_iff_arg.2 ⟨by rw [h1]; exact (abs_lt.1 h).2.ne,
    Complex.exp_ne_zero _⟩⟩

/-- Small arcs near a point of the circle lie in a given neighbourhood of the point. -/
theorem eventually_smallBand_mem {α : ℝ} {V : Set ℂ} (hV : IsOpen V)
    (h : Complex.exp (α * Complex.I) ∈ V) (t : ℝ) (z : ℂ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, smallBand ε (α + t * ε) z ∈ V := by
  have hc : Continuous fun ε : ℝ => smallBand ε (α + t * ε) z := by
    unfold smallBand
    fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (hV.mem_nhds (by
    simpa [smallBand] using h)))

/-- **A round piece with one band.**  The round piece contains a copy of the standard piece with
the given band. -/
theorem exists_isPieceMap_one (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {f : ℂ → ℂ} (hf : IsBandGerm f)
    (hinj : InjOn f endChord) (hV : IsOpen V)
    (hVc : ∀ z ∈ endChord, |z.im| = 21 / 10 → f z ∈ V) :
    ∃ σ : ℂ → ℂ, IsPieceMap c V σ ∧ ∀ z ∈ endChord, ∀ᶠ w in 𝓝 z, σ w = f w := by
  obtain ⟨u, hu1, hslit⟩ := exists_mul_mem_slitPlane (ι := Unit) () (fun _ => hf)
    fun _ _ z hz z' hz' e => ⟨rfl, hinj hz hz' e⟩
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hV' : IsOpen ((fun ζ => u⁻¹ * ζ) ⁻¹' V) := hV.preimage (continuous_const_mul _)
  have hg : IsBandGerm fun w => u * f w := hf.mul hu1
  have hmono := (hg.strictMonoOn_arg (hslit ())).monotoneOn
  -- the ends of the arc
  have hend : ∀ y : ℝ, |y| = 21 / 10 → (⟨2, y⟩ : ℂ) ∈ endChord ∧
      Complex.exp ((u * f ⟨2, y⟩).arg * Complex.I) ∈ (fun ζ => u⁻¹ * ζ) ⁻¹' V := fun y hy => by
    have hz : (⟨2, y⟩ : ℂ) ∈ endChord := ⟨rfl, hy.le⟩
    refine ⟨hz, ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (u * f ⟨2, y⟩)
    rw [hg.norm_eq hz, Complex.ofReal_one, one_mul] at h
    rw [h, mem_preimage, inv_mul_cancel_left₀ hu0]
    exact hVc _ hz hy
  have h1 := hend (21 / 10) (by norm_num [abs_of_pos])
  have h2 := hend (-(21 / 10)) (by norm_num [abs_of_pos])
  set α := (u * f ⟨2, 21 / 10⟩).arg with hα
  set α' := (u * f ⟨2, -(21 / 10)⟩).arg with hα'
  have hα1 := abs_log_im_lt_pi (hslit () _ h1.1)
  have hα2 := abs_log_im_lt_pi (hslit () _ h2.1)
  rw [Complex.log_im, abs_lt] at hα1 hα2
  -- room for a small arc next to each end
  obtain ⟨ε, ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7, h8⟩, hε⟩ := (((((eventually_smallBand_mem hV' h1.2 3
    ⟨2, 21 / 10⟩).and (eventually_smallBand_mem hV' h1.2 3 ⟨2, -(21 / 10)⟩)).and
    (eventually_smallBand_mem hV' h2.2 (-3) ⟨2, 21 / 10⟩)).and
    (eventually_smallBand_mem hV' h2.2 (-3) ⟨2, -(21 / 10)⟩)).and
    (nhdsWithin_le_nhds ((gt_mem_nhds (show 0 < (Real.pi - α) / 6 by linarith)).and
      (gt_mem_nhds (show 0 < (Real.pi + α') / 6 by linarith))))).and self_mem_nhdsWithin |>.exists
  replace hε : 0 < ε := hε
  have him : ∀ z ∈ endChord, -(21 / 10) * ε ≤ ε * z.im ∧ ε * z.im ≤ 21 / 10 * ε := fun z hz => by
    have := abs_le.1 hz.2
    constructor <;> nlinarith
  have harg1 : ∀ z ∈ endChord, (smallBand ε (α + 3 * ε) z).arg = α + 3 * ε + ε * z.im ∧
      smallBand ε (α + 3 * ε) z ∈ Complex.slitPlane := fun z hz =>
    arg_smallBand (abs_lt.2 ⟨by linarith [him z hz], by linarith [him z hz]⟩)
  have harg2 : ∀ z ∈ endChord, (smallBand ε (α' + -3 * ε) z).arg = α' + -3 * ε + ε * z.im ∧
      smallBand ε (α' + -3 * ε) z ∈ Complex.slitPlane := fun z hz =>
    arg_smallBand (abs_lt.2 ⟨by linarith [him z hz], by linarith [him z hz]⟩)
  have hle : ∀ z ∈ endChord, α' ≤ (u * f z).arg ∧ (u * f z).arg ≤ α := fun z hz => by
    have hy := abs_le.1 hz.2
    have e : (⟨2, z.im⟩ : ℂ) = z := Complex.ext hz.1.symm rfl
    have a1 := hmono (left_mem_Icc.2 (by norm_num)) hy hy.1
    have a2 := hmono hy (right_mem_Icc.2 (by norm_num)) hy.2
    simp only [e] at a1 a2
    exact ⟨a1, a2⟩
  obtain ⟨σ, hσ, hσβ⟩ := exists_isPieceMap_of_slit c
    (β := ![fun w => u * f w, smallBand ε (α + 3 * ε), smallBand ε (α' + -3 * ε)])
    (V := (fun ζ => u⁻¹ * ζ) ⁻¹' V)
    (by
      intro k
      fin_cases k
      exacts [hg, isBandGerm_smallBand hε _, isBandGerm_smallBand hε _])
    (by
      intro k z hz
      fin_cases k
      exacts [hslit () z hz, (harg1 z hz).2, (harg2 z hz).2])
    (fun z hz z' hz' => by
      refine ⟨?_, ?_⟩
      · show (smallBand ε (α' + -3 * ε) z).arg < (u * f z').arg
        linarith [(harg2 z hz).1, (hle z' hz').1, him z hz]
      · show (u * f z).arg < (smallBand ε (α + 3 * ε) z').arg
        linarith [(harg1 z' hz').1, (hle z hz).2, him z' hz'])
    hV' (by
      intro k z hz h
      have e : (⟨2, z.im⟩ : ℂ) = z := Complex.ext hz.1.symm rfl
      rw [← e]
      fin_cases k
      · show u⁻¹ * (u * f ⟨2, z.im⟩) ∈ V
        rw [inv_mul_cancel_left₀ hu0, e]
        exact hVc z hz h
      · rcases (abs_eq (by norm_num)).1 h with h | h <;> rw [h]
        exacts [h3, h4]
      · rcases (abs_eq (by norm_num)).1 h with h | h <;> rw [h]
        exacts [h5, h6])
  refine ⟨fun z => u⁻¹ * σ z, hσ.mul (by rw [norm_inv, hu1, inv_one]), fun z hz => ?_⟩
  filter_upwards [hσβ 0 z hz] with w hw
  have h0 : slotDir 0 = 1 := by
    rw [slotDir_eq_cases]
    rfl
  rw [h0, one_mul] at hw
  rw [hw]
  exact inv_mul_cancel_left₀ hu0 _

end Clasper
