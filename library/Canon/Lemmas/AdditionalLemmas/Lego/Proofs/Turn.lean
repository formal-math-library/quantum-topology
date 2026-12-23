/-
Dehn twists as turns of annuli.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.TwistSupport
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.CurveTwist
import Canon.Lemmas.PlanarDomain.PreservesOrientation

/-!
# Dehn twists as turns of annuli

A left-handed Dehn twist is represented by a turn of a round annulus of the plane, read in the
surface, which may be taken inside any open set around the curve.  Conversely such a turn is a
left-handed Dehn twist about each circle of the annulus.

## Main definitions

* `AdditionalLemmas.Lego.IsTurn`: the homeomorphism is a turn of an annulus.

## Main results

* `AdditionalLemmas.Lego.exists_isTurn`: a left-handed Dehn twist is a turn.
* `AdditionalLemmas.Lego.IsTurn.isLeftDehnTwist`: a turn is a left-handed Dehn twist.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

open Twist (annulus rotate band)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {c O : Set S}

/-- The map `t` turns the annulus `r ≤ ‖z‖ ≤ s`, read in the interior of the surface through `ψ`,
by the angles `f`, which fall from a whole turn to nothing, and is the identity elsewhere.  The
circle of radius `m` goes onto `c`. -/
structure IsTurn (X : ESurface I S) (ψ : ℂ → S) (r m s : ℝ) (f : ℝ → ℝ) (c : Set S) (t : S → S) :
    Prop where
  pos : 0 < r
  lt_mid : r < m
  mid_lt : m < s
  continuousOn : ContinuousOn ψ (annulus 0 r s)
  injOn : InjOn ψ (annulus 0 r s)
  notMem_boundary : ∀ z ∈ annulus 0 r s, ψ z ∉ I.boundary S
  preserves : ∀ z, r < ‖z - 0‖ → ‖z - 0‖ < s → PreservesOrientationAt X.orientation ψ z
  image_eq : ψ '' sphere 0 m = c
  continuous_angle : Continuous f
  angle_inner : f r = -2 * Real.pi
  angle_outer : f s = 0
  apply_eq : ∀ z ∈ annulus 0 r s, t (ψ z) = ψ (rotate 0 f z)
  apply_of_notMem : ∀ x, x ∉ ψ '' annulus 0 r s → t x = x

variable [T2Space S]

/-- **A turn is a left-handed Dehn twist.** -/
theorem IsTurn.isLeftDehnTwist {ψ : ℂ → S} {r m s : ℝ} {f : ℝ → ℝ} {t : S ≃ₜ S}
    (h : IsTurn X ψ r m s f c t) : ∃ ht : t ∈ homeoGroup X.orientation (∅ : Set S),
      IsLeftDehnTwist X.orientation c (HomeoMod.mk ⟨t, ht⟩) := by
  have hsub : ∀ z : ℂ, r < ‖z - 0‖ → ‖z - 0‖ < s → z ∈ annulus 0 r s := fun z h₁ h₂ =>
    ⟨h₁.le, h₂.le⟩
  obtain ⟨t', ht', happ, hid⟩ := exists_isLeftDehnTwist_carry X 0 h.pos h.lt_mid h.mid_lt
    h.continuousOn h.injOn
    (fun z h₁ h₂ => isInteriorPoint_of_notMem_boundary (h.notMem_boundary z (hsub z h₁ h₂)))
    h.preserves h.continuous_angle h.angle_inner h.angle_outer
  have he : (t' : S ≃ₜ S) = t := Homeomorph.ext fun x => by
    by_cases hx : x ∈ ψ '' annulus 0 r s
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [happ z hz, h.apply_eq z hz]
    · rw [hid x hx, h.apply_of_notMem x hx]
  subst he
  exact ⟨t'.2, h.image_eq ▸ ht'⟩

/-- **A left-handed Dehn twist is a turn** of an annulus inside a given open set around its
curve.  The surface may have marked points. -/
theorem exists_isTurn {P : Set S} {φ : HomeoMod X.orientation P}
    (h : IsLeftDehnTwist X.orientation c φ) (hO : IsOpen O) (hc : c ⊆ O)
    (hOb : Disjoint O (I.boundary S)) :
    ∃ (ψ : ℂ → S) (r m s : ℝ) (f : ℝ → ℝ) (t : homeoGroup X.orientation P),
      IsTurn X ψ r m s f c (t : S ≃ₜ S) ∧ MapsTo ψ (annulus 0 r s) O ∧ HomeoMod.mk t = φ := by
  obtain ⟨a, F, f, c₀, hF, hf, hca, rfl⟩ := h
  obtain ⟨e, g, he, hsm, hor, hP, hcore, hge, hgo, hg⟩ := hf
  -- a thin annulus about the core goes into the set
  obtain ⟨α, β, hα, hβ, hαβ, hmid, hin⟩ : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β < 1 ∧
      α + β / 2 = 1 / 2 ∧ ∀ p, (a : S ≃ₜ S) (e (AnnulusExtension.rescale α β p)) ∈ O := by
    obtain ⟨u, v, -, hv, hu, hhv, hs⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1)))
      ((hO.preimage (a : S ≃ₜ S).continuous).preimage hsm.continuous) fun p hp =>
        hc (hca ▸ mem_image_of_mem _ (hcore.subset ⟨p, congrArg Subtype.val hp.2, rfl⟩))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv _ (hhv rfl)
    have h1 := min_le_right ε (1 / 2)
    have h2 := min_le_left ε (1 / 2)
    have h3 : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    refine ⟨(1 - min ε (1 / 2)) / 2, min ε (1 / 2), by linarith, h3, by linarith, by ring,
      fun p => hs ⟨hu (mem_univ _), hball ?_⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      AnnulusExtension.coe_rescale_snd (by linarith) h3.le (by linarith), abs_lt]
    have := p.2.2.1
    have := p.2.2.2
    constructor <;> nlinarith
  obtain ⟨g', hge', hgo', hg'⟩ := AnnulusExtension.exists_twist_rescale X.orientation he.injective
    hsm (AnnulusExtension.bijective_mfderiv_of_preserves hor) hP hge hgo hα.le hβ hαβ.le
  set G : homeoGroup X.orientation P := ⟨_, diffeoGroup_le_homeoGroup P (g'⁻¹).2⟩
  -- the annulus of the twist, read in the plane
  set b : Circle × Icc (0 : ℝ) 1 → ℂ := band 0 1 2 with hb
  have hbi : Injective b := Twist.injective_band 0 one_pos one_lt_two
  have hbn : ∀ p, ‖b p - 0‖ = 2 - p.2 := fun p => by
    rw [hb, Twist.norm_band_sub 0 one_pos one_lt_two]
    ring
  set k : ℂ → S := fun z => e (invFun b z) with hk
  have hkb : ∀ p, k (b p) = e p := fun p => congrArg e (leftInverse_invFun hbi p)
  have hkc : ContinuousOn k (annulus 0 1 2) := by
    rw [← Twist.range_band 0 one_pos one_lt_two, ← image_univ]
    exact continuousOn_image_of_comp isCompact_univ (Twist.contMDiff_band 0 1 2).continuous.continuousOn
      (hsm.continuous.continuousOn.congr fun p _ => hkb p)
  have hmem : ∀ z, z ∈ annulus 0 (2 - α - β) (2 - α) → ∃ p,
      b (AnnulusExtension.rescale α β p) = z := fun z hz => by
    obtain ⟨q, hq⟩ : z ∈ range b := by
      rw [hb, Twist.range_band 0 one_pos one_lt_two]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h := hbn q
    rw [hq] at h
    obtain ⟨p, hp⟩ := AnnulusExtension.mem_range_rescale (α := α) hβ (q := q)
      (by linarith [hz.2]) (by linarith [hz.1])
    exact ⟨p, hp ▸ hq⟩
  -- orientation
  have hpres : ∀ z ∈ annulus 0 (2 - α - β) (2 - α),
      PreservesOrientationAt X.orientation ((a : S ≃ₜ S) ∘ k) z := by
    intro z hz
    obtain ⟨p, rfl⟩ := hmem z hz
    set q := AnnulusExtension.rescale α β p
    have hq := AnnulusExtension.coe_rescale_snd hα.le hβ.le hαβ.le p
    have hqi : ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint q :=
      AnnulusExtension.isInteriorPoint_annulus
        (by rw [hq]; nlinarith [p.2.2.1]) (by rw [hq]; nlinarith [p.2.2.2])
    have hbs := Twist.contMDiff_band 0 1 2
    obtain ⟨Φ, hΦ, hΦb⟩ := AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hbs hqi
      (AnnulusExtension.bijective_mfderiv_of_preserves (Twist.preserves_band 0 one_pos one_lt_two) q)
    have ht : b q ∈ Φ.target := by
      rw [show b q = Φ q from hΦb hΦ]
      exact Φ.map_source' hΦ
    have hev : k =ᶠ[𝓝 (b q)] e ∘ Φ.invFun := by
      filter_upwards [Φ.open_target.mem_nhds ht] with w hw
      have h₁ : b (Φ.invFun w) = w := (hΦb (Φ.map_target' hw)).trans (Φ.right_inv' hw)
      rw [comp_apply, ← hkb, h₁]
    have hks : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ k (b q) :=
      ((hsm _).comp (b q) ((Φ.contMDiffOn_invFun _ ht).contMDiffAt
        (Φ.open_target.mem_nhds ht))).congr_of_eventuallyEq hev
    have hkd : MDifferentiableAt 𝓘(ℝ, ℂ) I k (b q) := hks.mdifferentiableAt (by simp)
    refine PreservesOrientationAt.comp_homeomorph_interior
      (OneHoledTorus.preservesOrientationAt_of_preservesAt hkd ?_ ?_) hks.continuousAt ?_ a.2.1
    · filter_upwards [(isOpen_openAnnulus 0 1 2).mem_nhds (x := b q)
        ⟨by rw [hbn, hq]; nlinarith [p.2.2.2], by rw [hbn, hq]; nlinarith [p.2.2.1]⟩] with w hw
      exact hkc.continuousAt (Filter.mem_of_superset ((isOpen_openAnnulus 0 1 2).mem_nhds hw)
        fun v hv => ⟨hv.1.le, hv.2.le⟩)
    · refine (Twist.preserves_band 0 one_pos one_lt_two q).of_comp_right
        ((hor q).congr_of_eventuallyEq (.of_forall fun p => (hkb p).symm)) hkd
        (hbs.mdifferentiableAt (by simp))
    · refine isInteriorPoint_of_notMem_boundary fun hB => ?_
      have := a.2.2.1 _ hB
      rw [hkb] at hB this
      exact disjoint_left.1 hOb (hin p) (this.symm ▸ hB)
  have hsub : annulus 0 (2 - α - β) (2 - α) ⊆ annulus 0 1 2 := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hmaps : MapsTo ((a : S ≃ₜ S) ∘ k) (annulus 0 (2 - α - β) (2 - α)) O := fun z hz => by
    obtain ⟨p, rfl⟩ := hmem z hz
    rw [comp_apply, hkb]
    exact hin p
  have hki : InjOn k (annulus 0 1 2) := by
    rw [← Twist.range_band 0 one_pos one_lt_two]
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    rw [hkb, hkb] at h
    rw [he.injective h]
  set f' : ℝ → ℝ := fun ρ => -(2 * Real.pi * AnnulusTwist.profile ((2 - α - ρ) / β)) with hf'
  have hrot : ∀ p, rotate 0 f' (b (AnnulusExtension.rescale α β p)) =
      b (AnnulusExtension.rescale α β ((AnnulusTwist.twist 1).symm p)) := fun p => by
    have h₁ := AnnulusExtension.coe_rescale_snd hα.le hβ.le hαβ.le p
    have h₂ : (2 - α - (2 - (α + β * (p.2 : ℝ)))) / β = p.2 := by field_simp; ring
    have h₃ : (((AnnulusExtension.rescale α β ((AnnulusTwist.twist 1).symm p)).2 : Icc (0 : ℝ) 1) :
        ℝ) = α + β * p.2 := AnnulusExtension.coe_rescale_snd hα.le hβ.le hαβ.le _
    have h₄ : (AnnulusExtension.rescale α β ((AnnulusTwist.twist 1).symm p)).1 =
        p.1 * Circle.exp (-(2 * Real.pi * 1 * AnnulusTwist.profile p.2)) := rfl
    have h₅ : (AnnulusExtension.rescale α β p).1 = p.1 := rfl
    rw [rotate, hbn, h₁, hf']
    simp only [hb, band, h₁, h₂, h₃, h₄, h₅, mul_one, Circle.coe_mul, Circle.coe_exp,
      Complex.real_smul]
    ring
  have hG : ∀ p, (G : S ≃ₜ S) (e (AnnulusExtension.rescale α β p)) =
      e (AnnulusExtension.rescale α β ((AnnulusTwist.twist 1).symm p)) := fun p => by
    refine (Homeomorph.symm_apply_eq (g' : S ≃ₜ S)).2 ?_
    rw [hge', Homeomorph.apply_symm_apply]
  refine ⟨(a : S ≃ₜ S) ∘ k, 2 - α - β, 3 / 2, 2 - α, f', a * G * a⁻¹, ⟨by linarith, by linarith,
    by linarith, (a : S ≃ₜ S).continuous.comp_continuousOn (hkc.mono hsub),
    (a : S ≃ₜ S).injective.comp_injOn (hki.mono hsub),
    fun z hz => disjoint_left.1 hOb (hmaps hz), fun z h₁ h₂ => hpres z ⟨h₁.le, h₂.le⟩,
    ?_, ?_, ?_, ?_, fun z hz => ?_,
    fun x hx => ?_⟩, hmaps, ?_⟩
  · have h := Twist.image_band_middle 0 one_pos one_lt_two
    rw [show ((1 : ℝ) + 2) / 2 = 3 / 2 by norm_num] at h
    rw [← h, image_comp, ← hca, ← hcore, image_image k]
    exact congrArg _ (image_congr fun p _ => hkb p)
  · exact (continuous_const.mul (AnnulusTwist.contDiff_profile.continuous.comp
      ((continuous_const.sub continuous_id).div_const _))).neg
  · have : (2 - α - (2 - α - β)) / β = 1 := by field_simp; ring
    simp only [hf', this, AnnulusTwist.profile_of_ge (t := 1) (by norm_num)]
    ring
  · simp [hf', AnnulusTwist.profile_of_le (t := 0) (by norm_num)]
  · obtain ⟨p, rfl⟩ := hmem z hz
    rw [hrot]
    show (a : S ≃ₜ S) ((G : S ≃ₜ S) ((a : S ≃ₜ S).symm ((a : S ≃ₜ S) (k _)))) = (a : S ≃ₜ S) (k _)
    rw [Homeomorph.symm_apply_apply, hkb, hkb, hG]
  · show (a : S ≃ₜ S) ((g' : S ≃ₜ S).symm ((a : S ≃ₜ S).symm x)) = x
    have hfix : (g' : S ≃ₜ S) ((a : S ≃ₜ S).symm x) = (a : S ≃ₜ S).symm x := by
      refine hgo' _ ?_
      rintro ⟨p, hp⟩
      refine hx ⟨b (AnnulusExtension.rescale α β p), ?_, ?_⟩
      · have := AnnulusExtension.coe_rescale_snd hα.le hβ.le hαβ.le p
        have h := hbn (AnnulusExtension.rescale α β p)
        rw [this] at h
        constructor <;> nlinarith [p.2.2.1, p.2.2.2]
      · rw [comp_apply, hkb, ← (a : S ≃ₜ S).apply_symm_apply x]
        exact congrArg _ hp
    rw [(Homeomorph.symm_apply_eq _).2 hfix.symm, Homeomorph.apply_symm_apply]
  · have hmod : (QuotientGroup.mk g'⁻¹ : Mod X.orientation P) = QuotientGroup.mk f := by
      rw [QuotientGroup.mk_inv, hg', hg, inv_inv]
    have hGF : HomeoMod.mk G = HomeoMod.mk F := by
      refine HomeoMod.mk_eq_mk_iff.2 ?_
      rw [← hF]
      obtain ⟨K, h0, h1, hK⟩ := Homeomorph.isotopicThrough_iff.1
        (SmoothIsotopicThrough.isotopicThrough (Mod.mk_eq_mk_iff.1 hmod))
      exact Homeomorph.isotopicThrough_iff.2 ⟨K, h0, h1, fun t => (hK t).imp fun _ hk =>
        ⟨diffeoGroup_le_homeoGroup P hk.1, hk.2⟩⟩
    show HomeoMod.mk (a * G * a⁻¹) = HomeoMod.mk (a * F * a⁻¹)
    simp only [HomeoMod.mk, QuotientGroup.mk_mul] at hGF ⊢
    rw [hGF]

end AdditionalLemmas.Lego
