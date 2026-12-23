/-
The model turn of a round annulus, read in a surface, is a left-handed Dehn twist.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Rotation
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Smoothing
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Orientation
import Canon.Lemmas.BordismPresentation.GenusZero.RoundBand
import Canon.Surface.HomeoDehnTwist
import Canon.Surface.ESurface
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# The model twist is a left-handed Dehn twist

The map `ψ` is pushed by an isotopy `g` to a local diffeomorphism near the annulus, so that
`g ∘ ψ` carries a smooth positive band.  The twist of that band is the conjugate by `g` of the
smooth model twist, and the linear profile differs from the smooth one by an isotopy supported in
the annulus.

## Main result

* `BordismPresentation.Twist.exists_isLeftDehnTwist_turn`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace BordismPresentation.Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- An interior point is no boundary point. -/
theorem notMem_boundary {x : S} (hx : I.IsInteriorPoint x) : x ∉ I.boundary S := fun h =>
  (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 h hx

/-- A point of the band lies at distance `s - (s - r) t` from the centre. -/
theorem norm_band_sub (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (p : Circle × Icc (0 : ℝ) 1) : ‖band a r s p - a‖ = s - (s - r) * (p.2 : ℝ) := by
  rw [band, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg]
  nlinarith [p.2.2.1, p.2.2.2]

/-- The band fills the closed annulus. -/
theorem range_band (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    range (band a r s) = annulus a r s := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    rw [annulus, mem_ofPred_eq, norm_band_sub a hr hrs]
    constructor <;> nlinarith [p.2.2.1, p.2.2.2]
  · rintro ⟨h1, h2⟩
    have hsr : 0 < s - r := sub_pos.2 hrs
    have hn : 0 < ‖z - a‖ := hr.trans_le h1
    have ht : (s - ‖z - a‖) / (s - r) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hsr.le, (div_le_one hsr).2 (by linarith)⟩
    refine ⟨(⟨(‖z - a‖⁻¹ : ℝ) • (z - a), mem_sphere_zero_iff_norm.2 ?_⟩, ⟨_, ht⟩), ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · show a + (s - (s - r) * ((s - ‖z - a‖) / (s - r))) • ((‖z - a‖⁻¹ : ℝ) • (z - a)) = z
      rw [mul_div_cancel₀ _ hsr.ne', sub_sub_cancel, smul_smul, mul_inv_cancel₀ hn.ne', one_smul,
        add_sub_cancel]

/-- The band is injective. -/
theorem injective_band (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    Injective (band a r s) := by
  intro p q h
  have h1 : (p.2 : ℝ) = q.2 := by
    have h' := congrArg (fun z => ‖z - a‖) h
    simp only [norm_band_sub a hr hrs] at h'
    exact mul_left_cancel₀ (sub_ne_zero.2 hrs.ne') (sub_right_injective h')
  have hne : s - (s - r) * (q.2 : ℝ) ≠ 0 := by nlinarith [q.2.2.1, q.2.2.2]
  have h2 : a + (s - (s - r) * (p.2 : ℝ)) • (p.1 : ℂ) =
      a + (s - (s - r) * (q.2 : ℝ)) • (q.1 : ℂ) := h
  rw [h1] at h2
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ hne (add_left_cancel h2))) (Subtype.ext h1)

/-- The middle circle of the band is the round circle of radius `(r + s) / 2`. -/
theorem image_band_middle (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    band a r s '' {p | (p.2 : ℝ) = 1 / 2} = Metric.sphere a ((r + s) / 2) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_sphere_iff_norm, norm_band_sub a hr hrs, show (p.2 : ℝ) = 1 / 2 from hp]
    ring
  · intro hz
    rw [mem_sphere_iff_norm] at hz
    obtain ⟨p, hp⟩ : z ∈ range (band a r s) := by
      rw [range_band a hr hrs]
      exact ⟨by linarith, by linarith⟩
    refine ⟨p, ?_, hp⟩
    show (p.2 : ℝ) = 1 / 2
    have h := norm_band_sub a hr hrs p
    rw [hp, hz] at h
    have h2 : (s - r) * (p.2 : ℝ) = (s - r) * (1 / 2) := by linarith
    exact mul_left_cancel₀ (sub_ne_zero.2 hrs.ne') h2

/-- The twist of the band is the rotation by the smooth profile read from the outer circle. -/
theorem band_twist (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) (p : Circle × Icc (0 : ℝ) 1) :
    band a r s (Surface.AnnulusTwist.twist 1 p) = rotate a
      (fun ρ => 2 * Real.pi * Surface.AnnulusTwist.profile ((s - ρ) / (s - r))) (band a r s p) := by
  unfold rotate
  rw [norm_band_sub a hr hrs]
  simp only [band, Surface.AnnulusTwist.twist_apply, add_sub_cancel_left, sub_sub_cancel,
    mul_div_cancel_left₀ _ (sub_ne_zero.2 hrs.ne'), mul_one, Circle.coe_mul, Circle.coe_exp,
    Complex.real_smul]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- Composed with a local diffeomorphism near the annulus, the band is a smooth annulus with
bijective differential. -/
theorem contMDiff_and_bijective_comp_band {Φ : ℂ → S} {a : ℂ}
    {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hΦ : ∀ z ∈ annulus a r s, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ Φ z) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ (Φ ∘ band a r s) ∧
      ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I (Φ ∘ band a r s) p) := by
  have hm : ∀ p, band a r s p ∈ annulus a r s := fun p =>
    range_band a hr hrs ▸ mem_range_self p
  refine ⟨fun p => (hΦ _ (hm p)).contMDiffAt.comp p (contMDiff_band a r s p), fun p => ?_⟩
  rw [mfderiv_comp p ((hΦ _ (hm p)).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_band a r s p).mdifferentiableAt (by simp))]
  have h1 := ((hΦ _ (hm p)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have h2 := Surface.AnnulusExtension.bijective_mfderiv_of_preserves
    (preserves_band a hr hrs) p
  rw [ContinuousLinearMap.coe_comp]
  refine Bijective.comp ?_ h2
  rw [← (hΦ _ (hm p)).mfderivToContinuousLinearEquiv_coe (by simp)]
  exact h1

/-- **The model twist is a left-handed Dehn twist.**  Let `ψ` be injective, continuous and
orientation preserving on an open set around the annulus `r ≤ ‖z - a‖ ≤ s`, with values in the
interior of the surface.  The homeomorphism which is the turn of the annulus read through `ψ`, and
the identity elsewhere, is a left-handed Dehn twist about the image of the middle circle. -/
theorem exists_isLeftDehnTwist_turn (X : Surface.ESurface I S) (a : ℂ) {r s : ℝ} (hr : 0 < r)
    (hrs : r < s) {W : Set ℂ} (hW : IsOpen W) (hKW : annulus a r s ⊆ W) {ψ : ℂ → S}
    (hψ : ContinuousOn ψ W) (hi : InjOn ψ W) (hint : ∀ z ∈ W, I.IsInteriorPoint (ψ z))
    (ho : ∀ z ∈ W, Surface.PreservesOrientationAt X.orientation ψ z) :
    ∃ h : Surface.homeoGroup X.orientation (∅ : Set S),
      Surface.IsLeftDehnTwist X.orientation (ψ '' Metric.sphere a ((r + s) / 2))
        (Surface.HomeoMod.mk h) ∧
      (∀ z ∈ annulus a r s, (h : S ≃ₜ S) (ψ z) =
        ψ (Surface.Planar.turn a (-2 * Real.pi) r s z)) ∧
      ∀ x, x ∉ ψ '' annulus a r s → (h : S ≃ₜ S) x = x := by
  have : CompactSpace S := X.compactSpace
  set o := X.orientation
  set K := annulus a r s with hKdef
  set W' := W ∩ Metric.ball a (s + 1)
  have hW' : IsOpen W' := hW.inter Metric.isOpen_ball
  have hKW' : K ⊆ W' := fun z hz =>
    ⟨hKW hz, by rw [Metric.mem_ball, dist_eq_norm]; linarith [hz.2]⟩
  have hW'b : Bornology.IsBounded W' := Metric.isBounded_ball.subset inter_subset_right
  have hψK : ContinuousOn ψ K := hψ.mono hKW
  have hiK : InjOn ψ K := hi.mono hKW
  have hopen : IsOpen (ψ '' {z | r < ‖z - a‖ ∧ ‖z - a‖ < s}) := by
    have hsub : {z | r < ‖z - a‖ ∧ ‖z - a‖ < s} ⊆ W := fun z hz => hKW ⟨hz.1.le, hz.2.le⟩
    refine isOpen_image X.finrank_eq_two ?_ (hψ.mono hsub) (hi.mono hsub)
      fun z hz => hint z (hsub hz)
    exact (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hfixK : ∀ x ∈ I.boundary S, x ∉ ψ '' K := fun x hx ⟨z, hz, he⟩ =>
    notMem_boundary (hint z (hKW hz)) (he ▸ hx)
  -- smoothing
  obtain ⟨T, hT, hT0, hTf, hTd⟩ := exists_isotopy_isLocalDiffeomorphAt X.finrank_eq_two hW' hW'b
    (hψ.mono inter_subset_left) (hi.mono inter_subset_left) (fun z hz => hint z hz.1)
    (isCompact_annulus a r s) hKW'
  have hTb : ∀ t, ∀ x ∈ I.boundary S, T t x = x := fun t x hx =>
    hTf t x fun ⟨z, hz, he⟩ => notMem_boundary (hint z hz.1) (he ▸ hx)
  let g : Surface.homeoGroup o (∅ : Set S) := ⟨T 1, Surface.mem_homeoGroup_of_isotopy hT hT0 hTb 1⟩
  obtain ⟨e₀, hes, het, hee⟩ := exists_openPartialHomeomorph X.finrank_eq_two hW'
    (hψ.mono inter_subset_left) (hi.mono inter_subset_left) fun z hz => hint z hz.1
  have hΦo : ∀ z ∈ K, PlanarDomain.planeOrientation.PreservesAt o (T 1 ∘ ψ) z := fun z hz =>
    preservesAt_of_preservesOrientationAt (hTd z hz)
      (preservesOrientationAt_comp_isotopy hW' e₀ hes hee (fun w hw => ho w hw.1) hT hT0
        (fun t x hx => hTf t x (het ▸ hx)) (hKW' hz))
  -- the smooth annulus and its twist
  set b := band a r s
  have hbK : ∀ p, b p ∈ K := fun p => (range_band a hr hrs).subset (mem_range_self p)
  set e : Circle × Icc (0 : ℝ) 1 → S := (T 1 ∘ ψ) ∘ b with he_def
  obtain ⟨hes', heb⟩ := contMDiff_and_bijective_comp_band (Φ := T 1 ∘ ψ) hr hrs hTd
  have hei : Injective e := fun p q h =>
    injective_band a hr hrs (hiK (hbK p) (hbK q) ((T 1).injective h))
  have heo : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e :=
    fun p => (hΦo _ (hbK p)).comp (preserves_band a hr hrs p)
      ((hTd _ (hbK p)).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_band a r s p).mdifferentiableAt (by simp))
  obtain ⟨f, hfe, hfo⟩ := Surface.AnnulusExtension.exists_twist o hei hes' heb
    (disjoint_empty (range e))
  have hcore : e '' {p | (p.2 : ℝ) = 1 / 2} =
      (T 1) '' (ψ '' Metric.sphere a ((r + s) / 2)) := by
    rw [he_def, image_comp, image_comp, image_band_middle a hr hrs]
  have hpos : Surface.IsPositiveDehnTwist o ∅ (e '' {p | (p.2 : ℝ) = 1 / 2})
      (QuotientGroup.mk f⁻¹) := by
    refine ⟨e, f, (hes'.continuous.isClosedEmbedding hei).isEmbedding, hes', heo, disjoint_empty _,
      rfl, hfe, hfo, ?_⟩
    rw [QuotientGroup.mk_inv, inv_inv]
  let F : Surface.homeoGroup o (∅ : Set S) :=
    Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup (o := o) (∅ : Set S)) f
  let h₀ : Surface.homeoGroup o (∅ : Set S) := g⁻¹ * F⁻¹ * g⁻¹⁻¹
  have hleft : Surface.IsLeftDehnTwist o (ψ '' Metric.sphere a ((r + s) / 2))
      (Surface.HomeoMod.mk h₀) := by
    refine ⟨g⁻¹, F⁻¹, f⁻¹, e '' {p | (p.2 : ℝ) = 1 / 2}, rfl, hpos, ?_, rfl⟩
    show (T 1).symm '' _ = _
    rw [hcore, ← image_comp, Homeomorph.symm_comp_self, image_id]
  -- the smooth model
  set σ : ℝ → ℝ := fun ρ => 2 * Real.pi * Surface.AnnulusTwist.profile ((s - ρ) / (s - r))
    with hσdef
  have hσc : Continuous σ := continuous_const.mul
    (Surface.AnnulusTwist.contDiff_profile.continuous.comp
      ((continuous_const.sub continuous_id).div_const _))
  have hσr : σ r = 2 * Real.pi := by
    simp [hσdef, div_self (sub_ne_zero.2 hrs.ne'), Surface.AnnulusTwist.profile_of_ge (t := 1)
      (by norm_num)]
  have hσs : σ s = 0 := by
    simp [hσdef, Surface.AnnulusTwist.profile_of_le (t := 0) (by norm_num)]
  have hH : ∀ x, (f : S ≃ₜ S) (T 1 x) = T 1 (carry ψ a r s σ x) := by
    intro x
    by_cases hx : x ∈ ψ '' K
    · obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨p, rfl⟩ : z ∈ range b := by rw [range_band a hr hrs]; exact hz
      refine (hfe p).trans ?_
      show T 1 (ψ (b (Surface.AnnulusTwist.twist 1 p))) = _
      rw [carry_apply hiK _ (hbK p), hσdef]
      exact congrArg (fun w => T 1 (ψ w)) (band_twist a hr hrs p)
    · rw [carry_of_notMem _ hx]
      refine hfo _ ?_
      rintro ⟨p, hp⟩
      exact hx ⟨b p, hbK p, (T 1).injective hp⟩
  have hh₀ : ∀ x, (h₀ : S ≃ₜ S) x = carry ψ a r s (-σ) x := by
    intro x
    show (T 1).symm ((f : S ≃ₜ S).symm ((T 1).symm.symm x)) = _
    rw [Homeomorph.symm_symm, Homeomorph.symm_apply_eq, Homeomorph.symm_apply_eq, hH,
      carry_carry hiK, add_neg_cancel, carry_zero hiK]
  -- from the smooth to the linear profile
  set lin : ℝ → ℝ := fun ρ => -2 * Real.pi * Surface.Planar.profile r s ρ with hlin
  have hlc : Continuous lin := by
    rw [hlin]
    unfold Surface.Planar.profile
    fun_prop
  set δ : ℝ → ℝ := lin + σ with hδ
  have hlr : lin r = -2 * Real.pi := by
    simp [hlin, Surface.Planar.profile, div_self (sub_ne_zero.2 hrs.ne')]
  have hls : lin s = 0 := by simp [hlin, Surface.Planar.profile]
  have hδr : δ r = 0 := by rw [hδ, Pi.add_apply, hlr, hσr]; ring
  have hδs : δ s = 0 := by rw [hδ, Pi.add_apply, hls, hσs, add_zero]
  let D : unitInterval → S ≃ₜ S := fun u => carryHomeo hψK hiK hopen ((u : ℝ) • δ)
    ((hlc.add hσc).const_smul (u : ℝ))
    (by rw [Pi.smul_apply, hδr, smul_zero, Circle.exp_zero])
    (by rw [Pi.smul_apply, hδs, smul_zero, Circle.exp_zero])
  have hDc : Continuous fun p : unitInterval × S => D p.1 p.2 :=
    continuous_carry_family hψK hiK hopen (fun u : unitInterval => (u : ℝ) • δ)
      ((continuous_subtype_val.comp continuous_fst).smul ((hlc.add hσc).comp continuous_snd))
      (fun u => by rw [Pi.smul_apply, hδr, smul_zero, Circle.exp_zero])
      (fun u => by rw [Pi.smul_apply, hδs, smul_zero, Circle.exp_zero])
  have hD0 : D 0 = 1 := Homeomorph.ext fun x => by
    show carry ψ a r s (((0 : unitInterval) : ℝ) • δ) x = x
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul, carry_zero hiK]
  have hDm : ∀ u, D u ∈ Surface.homeoGroup o (∅ : Set S) :=
    Surface.mem_homeoGroup_of_isotopy hDc hD0
    fun u x hx => carry_of_notMem _ (hfixK x hx)
  let d : Surface.homeoGroup o (∅ : Set S) := ⟨D 1, hDm 1⟩
  have hd : (Surface.HomeoMod.mk d : Surface.HomeoMod o (∅ : Set S)) = 1 := by
    refine (Surface.HomeoMod.mk_eq_mk_iff (f := 1).2 ?_).symm.trans (QuotientGroup.mk_one _)
    exact Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => D p.1 p.2, hDc⟩,
      fun x => DFunLike.congr_fun hD0 x, fun x => rfl, fun u => ⟨D u, hDm u, fun x => rfl⟩⟩
  have hval : ∀ x, ((d * h₀ : Surface.homeoGroup o (∅ : Set S)) : S ≃ₜ S) x =
      carry ψ a r s lin x := fun x => by
    show carry ψ a r s (((1 : unitInterval) : ℝ) • δ) ((h₀ : S ≃ₜ S) x) = _
    rw [hh₀, carry_carry hiK, show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul, hδ,
      add_neg_cancel_right]
  refine ⟨d * h₀, ?_, fun z hz => ?_, fun x hx => ?_⟩
  · convert hleft using 1
    show (QuotientGroup.mk (d * h₀) : Surface.HomeoMod o (∅ : Set S)) = Surface.HomeoMod.mk h₀
    rw [QuotientGroup.mk_mul]
    exact (congrArg (· * Surface.HomeoMod.mk h₀) hd).trans (one_mul _)
  · rw [hval, carry_apply hiK _ hz, hlin, rotate_profile]
  · rw [hval, carry_of_notMem _ hx]

end BordismPresentation.Twist
