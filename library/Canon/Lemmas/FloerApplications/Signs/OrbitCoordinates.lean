/-
The orientation of the orbit space of a class of index two by a coherent system.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitArc

/-!
# The orientation of index two orbit spaces

Where the linearised equation along a disk is onto with a kernel of dimension two there is a pair
of readings positive along it.  Two positive coordinates at one orbit grow together: a coherent
system gives the velocity and the velocity of the slice one orientation of the kernel.  So the
positive coordinates orient the orbit space.

## Main results

* `FarFloer.Signs.IsOrbitSetting.exists_isPositiveReading`: positive pairs exist.
* `FarFloer.Signs.IsOrbitSetting.exists_common_increase`: two positive coordinates grow together.
* `FarFloer.Signs.IsOrbitSetting.isOrientingFamily_positiveCoordinates`: the orientation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton

noncomputable section

namespace FarFloer.Signs

open FloerAnalysis (translate stripForm UnparametrizedModuliSpace)

/-- Two injective continuous functions on a one-manifold order the points near a point alike when
arbitrarily near it both are larger at one point. -/
theorem exists_nhds_lt_iff {M : Type*} [TopologicalSpace M] {θ : OpenPartialHomeomorph M ℝ}
    {m : M} (hm : m ∈ θ.source) {U U' : Set M} (hU : IsOpen U) (hU' : IsOpen U') (hmU : m ∈ U)
    (hmU' : m ∈ U') {f f' : M → ℝ} (hf : ContinuousOn f U) (hf' : ContinuousOn f' U')
    (hi : InjOn f U) (hi' : InjOn f' U')
    (h : ∀ V ∈ 𝓝 m, ∃ m' ∈ V, f m < f m' ∧ f' m < f' m') :
    ∃ V ∈ 𝓝 m, ∀ a ∈ V, ∀ b ∈ V, f a < f b ↔ f' a < f' b := by
  have hev : ∀ᶠ t in 𝓝 (θ m), t ∈ θ.target ∧ θ.symm t ∈ U ∩ U' := by
    refine (θ.open_target.eventually_mem (θ.map_source hm)).and ?_
    have := (θ.continuousAt_symm (θ.map_source hm)).tendsto
    rw [θ.left_inv hm] at this
    exact this.eventually ((hU.inter hU').eventually_mem ⟨hmU, hmU'⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  rw [Real.ball_eq_Ioo] at hball
  set I := Ioo (θ m - ε) (θ m + ε)
  have hab : θ m - ε < θ m + ε := by linarith
  have hsymm : ContinuousOn θ.symm I := θ.continuousOn_symm.mono fun t ht => (hball t ht).1
  have hinj : InjOn θ.symm I := θ.symm.injOn.mono fun t ht => (hball t ht).1
  have h₁ := (hf.comp hsymm fun t ht => (hball t ht).2.1).strictMonoOn_of_injOn_Ioo hab
    (hi.comp hinj fun t ht => (hball t ht).2.1)
  have h₂ := (hf'.comp hsymm fun t ht => (hball t ht).2.2).strictMonoOn_of_injOn_Ioo hab
    (hi'.comp hinj fun t ht => (hball t ht).2.2)
  have hV : θ.source ∩ θ ⁻¹' I ∈ 𝓝 m :=
    (θ.isOpen_inter_preimage isOpen_Ioo).mem_nhds ⟨hm, by linarith, by linarith⟩
  obtain ⟨m', ⟨hm's, hm'I⟩, hlt, hlt'⟩ := h _ hV
  have hmI : θ m ∈ I := ⟨by linarith, by linarith⟩
  refine ⟨_, hV, fun a ⟨has, haI⟩ b ⟨hbs, hbI⟩ => ?_⟩
  have key : ∀ {g : M → ℝ} {a b : M}, a ∈ θ.source → b ∈ θ.source → θ a ∈ I → θ b ∈ I →
      (StrictMonoOn (g ∘ θ.symm) I → (g a < g b ↔ θ a < θ b)) ∧
        (StrictAntiOn (g ∘ θ.symm) I → (g a < g b ↔ θ b < θ a)) := fun {g a b} ha hb haI hbI => by
    constructor <;> intro hg
    · simpa [θ.left_inv ha, θ.left_inv hb] using hg.lt_iff_lt haI hbI
    · simpa [θ.left_inv ha, θ.left_inv hb] using hg.lt_iff_gt haI hbI
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact ((key has hbs haI hbI).1 h₁).trans ((key has hbs haI hbI).1 h₂).symm
  · exact absurd (((key hm hm's hmI hm'I).1 h₁).1 hlt) (((key hm hm's hmI hm'I).2 h₂).1 hlt').asymm
  · exact absurd (((key hm hm's hmI hm'I).1 h₂).1 hlt') (((key hm hm's hmI hm'I).2 h₁).1 hlt).asymm
  · exact ((key has hbs haI hbI).2 h₁).trans ((key has hbs haI hbI).2 h₂).symm

/-- Where two frames are compared by signs, the minor has the sign of the second speed. -/
theorem pos_minor {s s' : ℤ} {sp sp' D : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (h : 0 < (s : ℝ) * sp) (h' : 0 < (s' : ℝ) * sp')
    (e : s' * (SignType.sign D : ℤ) = s * (SignType.sign sp : ℤ)) : 0 < D * sp' := by
  have h1 : s * (SignType.sign sp : ℤ) = 1 := by
    rcases hs with rfl | rfl <;> simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      neg_pos] at h
    · simp [sign_pos h]
    · simp [sign_neg h]
  rw [h1] at e
  rcases hs' with rfl | rfl <;> simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    neg_pos] at h'
  · rcases lt_trichotomy D 0 with hD | rfl | hD
    · simp [sign_neg hD] at e
    · simp at e
    · positivity
  · rcases lt_trichotomy D 0 with hD | rfl | hD
    · exact mul_pos_of_neg_of_neg hD h'
    · simp at e
    · simp [sign_pos hD] at e

/-- Frames compared through opposite minors have opposite signs. -/
theorem eq_neg_of_mul_sign {s s' : ℤ} {D : ℝ} (hD : D ≠ 0)
    (e : s' * ((-SignType.sign D : SignType) : ℤ) = s * (SignType.sign D : ℤ)) : s' = -s := by
  rcases hD.lt_or_gt with h | h <;> simp [sign_neg, sign_pos, h] at e <;> omega

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {φ : WhitneyClass Tα Tβ (x : X) y}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {o : CoherentOrientation 𝒥 Tα Tβ}
  {u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ}
  {ξ : FloerAnalysis.TR.StripSections d p}

namespace IsOrbitSetting

/-- A section not zero at an interior point is seen there by some reading. -/
theorem exists_reading (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) {w : FloerAnalysis.TR.StripSections d p}
    {q : ℝ × ℝ} (hq : q ∈ strip) (hw : FloerAnalysis.CR.rep w q ≠ 0) :
    ∃ e : PointReading d X, e.point = q ∧
      stripForm u.1 e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source ∧
      e.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
        (FloerAnalysis.CR.rep w e.point) ≠ 0 := by
  set rep := FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)
  have hv : rep.frameInChart (stripForm u.1 q) q (FloerAnalysis.CR.rep w q) ≠ 0 := fun h0 => by
    have hmap : rep.map q = stripForm u.1 q := (hξ.2 q hq).symm
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))
      (show rep.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u.1 q)).source by
        rw [hmap]; exact mem_extChartAt_source _)
    have h1 : rep.frame q (FloerAnalysis.CR.rep w q) = 0 :=
      e.injective ((DFunLike.congr_fun he _).trans (h0.trans (map_zero e).symm))
    have h2 := DFunLike.congr_fun ((hS.isOver_chartRep hc u.2 hξ).2.1 q hq).2
      (FloerAnalysis.CR.rep w q)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
    exact hw (h2.symm.trans (by erw [h1, map_zero]))
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv
  exact ⟨⟨q, stripForm u.1 q, ℓ⟩, rfl, mem_extChartAt_source _, hℓ⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

set_option maxHeartbeats 1000000 in
/-- **Positive pairs exist** where the linearised equation is onto with kernel of dimension
two. -/
theorem exists_isPositiveReading (hS : IsOrbitSetting p F J T φ) (hJ : J ∈ 𝒥)
    (hne : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ, ∃ z z', v z ≠ v z')
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r)
    (hsurj : Function.Surjective
      (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ))
    (hdim : Module.finrank ℝ
      (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ).ker = 2) :
    ∃ a b : PointReading d X, IsPositiveReading o J φ u.1 a b := by
  set rep := FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ) with hrep
  set D := fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ with hD
  obtain ⟨k, hk, hkv, hkvel⟩ := hS.exists_velocity hc hξ hr hsmall
  obtain ⟨-, hw, -, hhol⟩ := id u.2
  -- the first reading sees the velocity
  obtain ⟨s, hs, t, t', ht⟩ := FloerAnalysis.GLUB.exists_stripForm_ne hw (hne _ u.2)
  obtain ⟨q, hq, hqv⟩ := FloerAnalysis.GLUB.exists_chartVelocity_ne_zero hc.isOpen_target
    hc.contMDiffOn_inverse (FloerAnalysis.StripDisc.contMDiffOn_stripForm hhol.1)
    (fun q hq => (hξ.eq_inverse hc ⟨Ioo_subset_Icc_self hq, mem_univ _⟩).1)
    hc.isOpen_source hc.contMDiffOn hc.right_inv hs ht
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq, mem_univ _⟩
  obtain ⟨a, haq, hza, hak⟩ := hS.exists_reading hc hξ hqs (w := k)
    (by rw [hkvel q ⟨hq, mem_univ _⟩]; exact hqv)
  have hai : a.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := haq ▸ ⟨hq, mem_univ _⟩
  have hap : a.point ∈ strip := haq ▸ hqs
  set la := FloerAnalysis.Orientation.evalForm (p := p) hS.two_lt hS.ne_top ⟨a.point, hap⟩
    (a.inFrame rep)
  -- a second vector of the kernel on which it vanishes
  have hfin : FiniteDimensional ℝ D.ker := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  obtain ⟨⟨w₂, hw₂⟩, hw₂k⟩ : ∃ w : D.ker, ∀ c : ℝ, c • k ≠ w := by
    by_contra! hall
    have : Module.finrank ℝ D.ker ≤ 1 := finrank_le_one ⟨k, LinearMap.mem_ker.2 hk⟩ fun v =>
      (hall v).imp fun c hc' => Subtype.ext hc'
    omega
  set w' := w₂ - (la w₂ / la k) • k
  have hlw' : la w' = 0 := by simp [w', div_mul_cancel₀ _ (show la k ≠ 0 from hak)]
  have hDw' : D w' = 0 := by simp [w', show D w₂ = 0 from LinearMap.mem_ker.1 hw₂,
    show D k = 0 from hk]
  have hw'0 : w' ≠ 0 := fun h0 => hw₂k (la w₂ / la k) (sub_eq_zero.1 h0).symm
  obtain ⟨q', hq', hq'w⟩ : ∃ q' ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      FloerAnalysis.CR.rep w' q' ≠ 0 := by
    by_contra! hall
    refine hw'0 (FloerAnalysis.GLUB.eq_of_rep_eqOn hS.two_lt hS.ne_top fun q hq => ?_)
    rw [map_zero]
    refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (fun q hq => hall q hq)
      (FloerAnalysis.CR.continuousOn_rep w') continuousOn_const
      (prod_mono Ioo_subset_Icc_self Subset.rfl) ?_ hq
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  obtain ⟨b, hbq, hzb, hbw⟩ := hS.exists_reading hc hξ
    (⟨Ioo_subset_Icc_self hq'.1, mem_univ _⟩ : q' ∈ strip) hq'w
  have hbi : b.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := hbq ▸ hq'
  have hbp : b.point ∈ strip := ⟨Ioo_subset_Icc_self hbi.1, mem_univ _⟩
  let b' : PointReading d X := ⟨b.point, b.centre, -b.form⟩
  have hb' : ∀ v, b'.inFrame rep v = -b.inFrame rep v := fun v => by
    simp [b', PointReading.inFrame]
  have hfr : ∀ e : PointReading d X, ∀ he : e.point ∈ strip,
      e.inFrame rep (FloerAnalysis.CR.rep w' e.point) ≠ 0 →
      (pairBorder rep a e).IsFraming (rep.operator J) (stripSections d) (stripTargets d)
        (stripForms d) := fun e he hne' =>
    (hS.isFraming_pairBorder_iff hc u.2 hξ hap he).2 (bijective_of_triangular hsurj hdim la
      (FloerAnalysis.Orientation.evalForm hS.two_lt hS.ne_top ⟨e.point, he⟩ (e.inFrame rep))
      hk hDw' hak hlw' hne')
  have h₁ := hfr b hbp hbw
  have h₂ := hfr b' hbp (by simpa [hb'] using hbw)
  have hover := hS.isOver_chartRep hc u.2 hξ
  have hlin := hS.isLinearization_chartRep hc u.2 hξ
  have hker : ∀ v : FloerAnalysis.TR.StripSections d p, D v = 0 →
      FloerAnalysis.CR.rep v ∈ stripSections d ∧
        rep.operator J (FloerAnalysis.CR.rep v) = 0 := fun v hv => by
    obtain ⟨e₁, e₂⟩ := kernel_mem_stripSections hS.two_lt hS.ne_top hS.extendsLocally hS.straight
      hc u.2.2.1 (hS.isDecayingSection hc u.2 hξ) hξ.2 hv
    rw [FloerAnalysis.Orientation.fieldOperator_familyLead_const] at e₂
    exact ⟨e₁, e₂⟩
  -- the two borders have opposite signs
  have hdet : ∀ e : PointReading d X, (valueMatrix
      (fun ζ => ![a.inFrame rep (ζ a.point), e.inFrame rep (ζ e.point)])
      ![FloerAnalysis.CR.rep k, FloerAnalysis.CR.rep w']).det =
        la k * e.inFrame rep (FloerAnalysis.CR.rep w' e.point) := fun e => by
    have : a.inFrame rep (FloerAnalysis.CR.rep w' a.point) = 0 := hlw'
    simp [valueMatrix, Matrix.det_fin_two, la, this]
  have hsigns := sign_mul_sign_det o hJ hover h₁ h₂
    (k := ![FloerAnalysis.CR.rep k, FloerAnalysis.CR.rep w'])
    (fun j => by fin_cases j; exacts [(hker _ hk).1, (hker _ hDw').1])
    (fun j => by fin_cases j; exacts [(hker _ hk).2, (hker _ hDw').2])
  erw [hdet b, hdet b'] at hsigns
  rw [show b'.point = b.point from rfl, hb', mul_neg, Left.sign_neg] at hsigns
  have hspeed : a.speed u.1 ≠ 0 := by rw [← hkv a hai hza]; exact hak
  have hmap : ∀ q ∈ strip, rep.map q = stripForm u.1 q := fun q hq => (hξ.2 q hq).symm
  rcases lt_or_gt_of_ne (show (o.sign φ J rep (pairBorder rep a b) : ℝ) * a.speed u.1 ≠ 0 from
      mul_ne_zero (Int.cast_ne_zero.2 (by
        rcases o.sign_eq_one_or φ J rep _ hJ hover h₁ with h | h <;> rw [h] <;> norm_num))
        hspeed) with hneg | hpos
  · refine ⟨a, b', ⟨hai, hbi, hza, hzb, rep, hover, hmap, hlin, h₂, ?_⟩⟩
    have hflip : o.sign φ J rep (pairBorder rep a b') = -o.sign φ J rep (pairBorder rep a b) :=
      eq_neg_of_mul_sign (mul_ne_zero (show la k ≠ 0 from hak) hbw) hsigns
    rw [hflip, Int.cast_neg, neg_mul, neg_pos]
    exact hneg
  · exact ⟨a, b, hai, hbi, hza, hzb, rep, hover, hmap, hlin, h₁, hpos⟩

/-- **Two positive coordinates grow together**: arbitrarily near a common point both are larger
at one point. -/
theorem exists_common_increase (hS : IsOrbitSetting p F J T φ) (hJ : J ∈ 𝒥)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r)
    {f f' : UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ → ℝ}
    {a b a' b' : PointReading d X} (h : IsPositiveReading o J φ u.1 a b)
    (hf : ∀ᶠ v in 𝓝 u, a.value v.1 = a.value u.1 →
      f (UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ v) = b.value v.1)
    {u' : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ}
    (hu' : UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ u' =
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ u)
    (h' : IsPositiveReading o J φ u'.1 a' b')
    (hf' : ∀ᶠ v in 𝓝 u', a'.value v.1 = a'.value u'.1 →
      f' (UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ v) = b'.value v.1)
    {N : Set (UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)}
    (hN : N ∈ 𝓝 (UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ u)) :
    ∃ m ∈ N, f (UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ u) < f m ∧
      f' (UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ u) < f' m := by
  set mk := UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ
  set rep := FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)
  obtain ⟨κ, hκ⟩ := FloerAnalysis.GLUB.exists_translate_eq_of_mk_eq hu'.symm
  obtain ⟨hfr, hpos⟩ := h.at_rep hJ hS hc hξ
  have hu'' : IsPositiveReading o J φ (translate κ u.1) a' b' := hκ.symm ▸ h'
  obtain ⟨hfr', hpos'⟩ := hu''.of_translate hJ hS.isPath (hS.isOver_chartRep hc u.2 hξ)
    (fun q hq => (hξ.2 q hq).symm) (hS.isLinearization_chartRep hc u.2 hξ)
  set a₁ := a'.shift κ
  set b₁ := b'.shift κ
  have hsrc : ∀ {e : PointReading d X}, e.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      stripForm u'.1 e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source →
      stripForm u.1 (e.shift κ).point ∈
        (extChartAt 𝓘(ℝ, Fin d → ℂ) (e.shift κ).centre).source := fun {e} he hz => by
    rwa [← hκ, FloerAnalysis.NICE.stripForm_translate κ u.1
      ⟨Ioo_subset_Icc_self he.1, mem_univ _⟩] at hz
  have ha₁ : a₁.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨h'.point_fst.1, mem_univ _⟩
  have hb₁ : b₁.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨h'.point_snd.1, mem_univ _⟩
  have hza₁ := hsrc h'.point_fst h'.mem_fst
  have hzb₁ := hsrc h'.point_snd h'.mem_snd
  obtain ⟨γ, w, g, δ, hδ, hγ₀, hγ, hDw, haw, hbw, hg0, hgc, hon, -⟩ :=
    hS.exists_slice x.2 y.2 hc hξ hr hsmall h.point_fst h.point_snd h.mem_fst h.mem_snd hfr
  set t₀ := b.value u.1
  obtain ⟨k, hk, hkv, -⟩ := hS.exists_velocity hc hξ hr hsmall
  have hker : ∀ v : FloerAnalysis.TR.StripSections d p,
      fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ v = 0 →
      FloerAnalysis.CR.rep v ∈ stripSections d ∧
        rep.operator J (FloerAnalysis.CR.rep v) = 0 := fun v hv => by
    obtain ⟨e₁, e₂⟩ := kernel_mem_stripSections hS.two_lt hS.ne_top hS.extendsLocally hS.straight
      hc u.2.2.1 (hS.isDecayingSection hc u.2 hξ) hξ.2 hv
    rw [FloerAnalysis.Orientation.fieldOperator_familyLead_const] at e₂
    exact ⟨e₁, e₂⟩
  -- the derivatives of the shifted readings along the slice
  have hu0 : FloerAnalysis.TR.IsSectionOf Φ ρ (γ t₀) u.1 := by rwa [hγ₀]
  have hsm : ContDiffOn ℝ ∞ (FloerAnalysis.CR.rep (γ t₀)) strip := by
    rw [hγ₀]; exact (hS.isDecayingSection hc u.2 hξ).contDiffOn
  obtain ⟨L, hL, hL₁, hL₂⟩ := exists_hasFDerivAt_reading (J := J) hS.two_lt hS.ne_top hc hγ hu0
    hsm ha₁ hza₁
  obtain ⟨M, hM, hM₁, hM₂⟩ := exists_hasFDerivAt_reading (J := J) hS.two_lt hS.ne_top hc hγ hu0
    hsm hb₁ hzb₁
  rw [hγ₀] at hL₂ hM₂
  have hnhds : Ioo (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hformula : ∀ {e : PointReading d X}, e.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      (fun z : ℝ × ℝ => e.value (translate z.1 (g z.2).1)) =ᶠ[𝓝 (0, t₀)]
      fun z : ℝ × ℝ => e.form (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre
        (Φ ((e.point.1, e.point.2 + z.1),
          FloerAnalysis.CR.rep (γ z.2) (e.point.1, e.point.2 + z.1)))) := fun {e} he => by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hnhds] with z hz
    rw [e.value_translate z.1 ⟨Ioo_subset_Icc_self he.1, mem_univ _⟩]
    simp only [PointReading.value, PointReading.shift]
    rw [(hon z.2 hz).1.2 (e.point.1, e.point.2 + z.1) ⟨Ioo_subset_Icc_self he.1, mem_univ _⟩]
  have hFd := hL.congr_of_eventuallyEq (hformula ha₁)
  have hGd := hM.congr_of_eventuallyEq (hformula hb₁)
  -- the minor has the sign of the speed
  have hminor : 0 < (L (1, 0) * M (0, 1) - L (0, 1) * M (1, 0)) * L (1, 0) := by
    rw [hL₁, hL₂, hM₁, hM₂]
    have hd := sign_mul_sign_det o hJ (hS.isOver_chartRep hc u.2 hξ) hfr hfr'
      (k := ![FloerAnalysis.CR.rep k, FloerAnalysis.CR.rep w])
      (fun j => by fin_cases j; exacts [(hker _ hk).1, (hker _ hDw).1])
      (fun j => by fin_cases j; exacts [(hker _ hk).2, (hker _ hDw).2])
    have e₁ : (valueMatrix (fun ζ => ![a.inFrame rep (ζ a.point), b.inFrame rep (ζ b.point)])
        ![FloerAnalysis.CR.rep k, FloerAnalysis.CR.rep w]).det = a.speed u.1 := by
      simp [valueMatrix, Matrix.det_fin_two, hkv a h.point_fst h.mem_fst, haw, hbw, rep]
    have e₂ : (valueMatrix (fun ζ => ![a₁.inFrame rep (ζ a₁.point), b₁.inFrame rep (ζ b₁.point)])
        ![FloerAnalysis.CR.rep k, FloerAnalysis.CR.rep w]).det =
        a₁.speed u.1 * b₁.inFrame rep (FloerAnalysis.CR.rep w b₁.point) -
          a₁.inFrame rep (FloerAnalysis.CR.rep w a₁.point) * b₁.speed u.1 := by
      simp [valueMatrix, Matrix.det_fin_two, hkv a₁ ha₁ hza₁, hkv b₁ hb₁ hzb₁, rep]
    erw [e₁, e₂] at hd
    exact pos_minor (o.sign_eq_one_or φ J rep _ hJ (hS.isOver_chartRep hc u.2 hξ) hfr)
      (o.sign_eq_one_or φ J rep _ hJ (hS.isOver_chartRep hc u.2 hξ) hfr') hpos hpos' hd
  -- the nearby translates
  have hgt : Tendsto g (𝓝 t₀) (𝓝 u) := by
    have := (hgc.continuousAt hnhds).tendsto
    rwa [hg0] at this
  have hmove : ∀ᶠ v in 𝓝 u, a'.value (translate κ v.1) = a'.value u'.1 →
      f' (mk ⟨translate κ v.1, FloerAnalysis.translate_mem_moduliSpace v.2 κ⟩) =
        b'.value (translate κ v.1) := by
    have hc' := (continuous_translate (J := J) (φ := φ)).comp
      ((continuous_const (y := κ)).prodMk continuous_id)
    have := hc'.tendsto u
    rw [show ((fun z : ℝ × moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ =>
      (⟨translate z.1 z.2.1, FloerAnalysis.translate_mem_moduliSpace z.2.2 z.1⟩ :
        moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)) ∘ fun v => (κ, id v)) u = u' from
      Subtype.ext hκ] at this
    exact this.eventually hf'
  obtain ⟨η, hη, hηev⟩ := eventually_translate
    ((eventually_value_mem ⟨Ioo_subset_Icc_self ha₁.1, mem_univ _⟩ hza₁).and hmove)
  have hcont : ∀ᶠ t in 𝓝 t₀,
      ContinuousOn (fun τ => a₁.value (translate τ (g t).1)) (Ioo (-η) η) := by
    filter_upwards [hgt.eventually hηev] with t ht τ hτ
    have hz := (ht τ (abs_le.2 ⟨hτ.1.le, hτ.2.le⟩)).1
    rw [FloerAnalysis.NICE.stripForm_translate τ _ ⟨Ioo_subset_Icc_self ha₁.1, mem_univ _⟩] at hz
    exact (hasDerivAt_value_translate a₁ ha₁ hz).continuousAt.continuousWithinAt
  have hNev : ∀ᶠ v in 𝓝 u, mk v ∈ N :=
    FloerAnalysis.GLUB.isOpenQuotientMap_mk.continuous.continuousAt.eventually_mem hN
  obtain ⟨t, ⟨τ, hτ, hτa, hτb⟩, htt, htI, hfv, htN, htη⟩ :=
    ((exists_small_time_lt hFd hGd hη hcont hminor hη).and (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds ((eventually_mem_set.2 hnhds).and
        ((hgt.eventually hf).and ((hgt.eventually hNev).and (hgt.eventually hηev))))))).exists
  refine ⟨mk (g t), htN, ?_, ?_⟩
  · rw [hfv (hon t htI).2.1, hf.self_of_nhds rfl, (hon t htI).2.2]
    exact htt
  · have hap' : a'.point ∈ strip := ⟨Ioo_subset_Icc_self h'.point_fst.1, mem_univ _⟩
    have hbp' : b'.point ∈ strip := ⟨Ioo_subset_Icc_self h'.point_snd.1, mem_univ _⟩
    have hz := (htη τ hτ.le).2
    have hmk : mk ⟨translate κ (translate τ (g t).1), FloerAnalysis.translate_mem_moduliSpace
        (FloerAnalysis.translate_mem_moduliSpace (g t).2 τ) κ⟩ = mk (g t) := by
      let v₁ : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ :=
        ⟨translate τ (g t).1, FloerAnalysis.translate_mem_moduliSpace (g t).2 τ⟩
      exact ((FloerAnalysis.GLUB.mk_eq_mk_iff v₁ _).2
          (FloerAnalysis.GLUB.isTranslate_translate κ v₁.1)).symm.trans
        ((FloerAnalysis.GLUB.mk_eq_mk_iff (g t) v₁).2
          (FloerAnalysis.GLUB.isTranslate_translate τ _)).symm
    dsimp only at hτa hτb
    rw [translate_zero_eq, hg0] at hτa hτb
    rw [← hu', hf'.self_of_nhds rfl, ← hmk, hz ?_]
    · rw [b'.value_translate κ hbp', ← hκ, b'.value_translate κ hbp']
      exact hτb
    · rw [a'.value_translate κ hap', ← hκ, a'.value_translate κ hap']
      exact hτa

/-- **The orientation.**  Where every disk has a small section at which the linearised equation is
onto with kernel of dimension two, the positive coordinates orient the orbit space, which has
charts. -/
theorem isOrientingFamily_positiveCoordinates (hS : IsOrbitSetting p F J T φ) (hJ : J ∈ 𝒥)
    (hne : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ, ∃ z z', v z ≠ v z')
    (hreg : ∀ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ, ∃ Φ Ψ V W ρ R r,
      FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R ∧ 2 * r < ρ ∧
      ∃ ξ : FloerAnalysis.TR.StripSections d p, FloerAnalysis.TR.IsSectionOf Φ ρ ξ v.1 ∧
        (∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r) ∧
        Function.Surjective
          (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ) ∧
        Module.finrank ℝ
          (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ).ker = 2) :
    FloerAnalysis.GLUB.IsOrientingFamily {c | IsPositiveCoordinate o J φ c} ∧
      ∀ m, ∃ θ : OpenPartialHomeomorph (UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ
        (x : X) y φ) ℝ, m ∈ θ.source := by
  have hat : ∀ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
      (∃ θ : OpenPartialHomeomorph (UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ
        (x : X) y φ) ℝ, UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ v ∈
          θ.source) ∧
      ∃ c, IsPositiveCoordinate o J φ c ∧
        UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ v ∈ c.1 := fun v => by
    obtain ⟨Φ, Ψ, V, W, ρ, R, r, hc, hr, ξ, hξ, hsmall, hsurj, hdim⟩ := hreg v
    obtain ⟨a, b, hab⟩ := hS.exists_isPositiveReading (o := o) hJ hne hc hξ hr hsmall hsurj hdim
    exact hS.exists_isPositiveCoordinate hJ hne hc hξ hr hsmall hab
  have hrep := FloerAnalysis.GLUB.isOpenQuotientMap_mk (I := 𝓘(ℝ, Fin d → ℂ)) (J := J) (φ := φ)
  refine ⟨⟨fun c hc => hc.1, fun c hc => hc.2.1, fun c hc => hc.2.2.1, fun m => ?_,
    fun c hc c' hc' m hm => ?_⟩, fun m => ?_⟩
  · obtain ⟨v, rfl⟩ := hrep.surjective m
    exact (hat v).2
  · obtain ⟨u, a, b, rfl, hab, hcu⟩ := hc.2.2.2 m hm.1
    obtain ⟨u', a', b', hu', hab', hcu'⟩ := hc'.2.2.2 _ hm.2
    obtain ⟨Φ, Ψ, V, W, ρ, R, r, hch, hr, ξ, hξ, hsmall, -, -⟩ := hreg u
    obtain ⟨θ, hθ⟩ := (hat u).1
    exact exists_nhds_lt_iff hθ hc.1 hc'.1 hm.1 hm.2 hc.2.1 hc'.2.1 hc.2.2.1 hc'.2.2.1 fun N hN =>
      hS.exists_common_increase hJ hch hξ hr hsmall hab hcu hu' hab' hcu' hN
  · obtain ⟨v, rfl⟩ := hrep.surjective m
    exact (hat v).1

end IsOrbitSetting

end FarFloer.Signs
