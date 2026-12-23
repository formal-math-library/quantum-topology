/-
The intersection number of a holomorphic disc with a holomorphic curve near a common point.
-/
import Canon.Lemmas.EmbeddedContact.Index.Coordinates
import Canon.Lemmas.EmbeddedContact.Nearby.NormalOrder
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxChart
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitPoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SimplePoints
import Canon.Lemmas.Manifold.SignedZeros.Parts
import Canon.Lemmas.Manifold.SignedZeros.Polydisc

/-!
# Local intersection numbers

An immersed holomorphic disc and a holomorphic curve through a point of `ℝ × M` coincide near it or
have a positive intersection number there, which is at least two if they are tangent.

## Main results

* `EmbeddedContact.IsBox.exists_contactOrder`: the order of contact.
* `EmbeddedContact.Parametrisation.IsTamedCurve.exists_hasIntersectionNumber`: it is the local
  intersection number.
-/

open Complex Filter Function Manifold3 Metric Set SignedZeros Topology FarFloer.Taubes
open BorderedFloer.Strips.Adjunction (HasOrder)
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {Φ : ℂ × ℂ → ℝ × M}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {W : Set (ℂ × ℂ)} {φ ψ : ℂ → ℝ × M} {U : Set ℂ} {a : ℂ}
  {u : Parametrisation M}

/-- **The order of contact** of a holomorphic map with a holomorphic plane in coordinates. -/
theorem IsBox.exists_contactOrder (hX : IsInvariantStructure X) (hΦ : IsBox X W Φ J) (hW : IsOpen W)
    (h0 : (0 : ℂ × ℂ) ∈ W) (hJI : ∀ v, J 0 v = I • v) {V : Set ℂ} (hψ : IsHolomorphicMap X V ψ)
    (hV : V ∈ 𝓝 0) (hΦψ : ∀ᶠ z in 𝓝 0, Φ (z, 0) = ψ z) (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U)
    (ha : a ∈ U) (hφa : φ a = Φ 0) :
    (∀ᶠ w in 𝓝 a, (invFunOn Φ W (φ w)).2 = 0) ∨ ∃ m : ℕ, 0 < m ∧
      HasOrder (fun w => (invFunOn Φ W (φ w)).2) a m ∧
        ((∀ v, pairDeriv φ a v ∈ range (pairDeriv ψ 0)) → 2 ≤ m) := by
  have h1 : invFunOn Φ W (φ a) = 0 := by rw [hφa, hΦ.injOn.leftInvOn_invFunOn h0]
  have h2 : ∀ᶠ w in 𝓝 a, φ w ∈ Φ '' W := by
    refine (hφ.1.contMDiffAt (hU.mem_nhds ha)).continuousAt ((hΦ.isOpen_image hW hW
      subset_rfl).mem_nhds ?_)
    rw [hφa]
    exact mem_image_of_mem Φ h0
  have h3 := hΦ.contDiffAt_invFunOn hW hU hφ ha h2.self_of_nhds
  have h4 (z : ℂ) (hz : ((z, 0) : ℂ × ℂ) ∈ W) (hz' : ∀ᶠ z in 𝓝 z, Φ (z, 0) = ψ z) (v : ℂ) :
      pairDeriv ψ z v = boxDeriv Φ (z, 0) (v, 0) :=
    hΦ.pairDeriv_eq (g := fun z => (z, 0)) (hW.mem_nhds hz)
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const 0 z)) (hz'.mono fun z hz => hz.symm) v
  have hpl : Tendsto (fun z : ℂ => (z, (0 : ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h5 : ∀ᶠ z in 𝓝 (0 : ℂ), J (z, 0) (1, 0) = (I, 0) := by
    filter_upwards [hpl.eventually_mem (hW.mem_nhds h0), hΦψ.eventually_nhds, hV] with z hz h5 h6
    refine hΦ.injective_boxDeriv _ hz ?_
    rw [hΦ.boxDeriv_apply _ hz, ← h4 z hz h5, ← h4 z hz h5, h5.self_of_nhds]
    have h7 := hψ.2 z h6 1
    rw [mul_one] at h7
    exact h7.symm
  refine (exists_hasOrder_snd (hΦ.contDiffOn.contDiffAt (hW.mem_nhds h0)) ?_ h5 hJI h3.1 h1
    ?_).imp_right fun ⟨m, hm, hm', hm2⟩ => ⟨m, hm, hm', fun h => hm2 fun v => ?_⟩
  · filter_upwards [hW.mem_nhds h0] with q hq v
    refine hΦ.injective_boxDeriv q hq ?_
    rw [hΦ.boxDeriv_apply q hq, hΦ.boxDeriv_apply q hq, hX.apply_apply, map_neg]
  · filter_upwards [h2, hU.mem_nhds ha] with w h6 h7
    exact (hΦ.contDiffAt_invFunOn hW hU hφ h7 h6).2.2
  · obtain ⟨v', hv'⟩ := h v
    rw [h4 0 h0 hΦψ] at hv'
    have h6 := DFunLike.congr_fun h3.2.1 v
    rw [h1] at h6
    have h7 := hΦ.injective_boxDeriv _ h0 (hv'.trans h6)
    exact (congrArg Prod.snd h7).symm

/-- **The zeros of the difference** of a map and a plane on a small polydisc. -/
theorem exists_hasZeroNumber_polydisc {h : ℂ → ℂ × ℂ} {b : ℂ} {m : ℤ} (hb : h b = 0)
    (hc : ∀ᶠ w in 𝓝 b, ContinuousAt h w) (hm : HasOrder (fun w => (h w).2) b m)
    {O : Set (ℂ × ℂ)} (hO : O ∈ 𝓝 (0, b)) : ∃ s > 0, ∃ ε > 0,
      (∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 → ((s : ℝ) * p.1, b + (ε : ℝ) * p.2) ∈ O) ∧
      HasZeroNumber (fun _ => OpenPartialHomeomorph.refl (ℂ × ℂ)) {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
        (fun p => h (b + ε * p.2) - (s * p.1, 0)) m := by
  obtain ⟨V, hV, V', hV', hVO⟩ := mem_nhds_prod_iff.1 hO
  obtain ⟨s, hs, hsV⟩ := Metric.mem_nhds_iff.1 hV
  have h1 : ∀ᶠ w in 𝓝 b, ‖(h w).1‖ < s / 2 := by
    refine (hc.self_of_nhds.fst.norm).eventually_lt continuousAt_const ?_
    simp [hb, hs]
  have h2 : ∀ᶠ w in 𝓝 b, w ≠ b → (h w).2 ≠ 0 := eventually_nhdsWithin_iff.1 hm.eventually_ne_zero
  obtain ⟨η, hη, hη1⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and (h1.and (h2.and hV')))
  obtain ⟨ε, hε, hεη⟩ := ((eventually_hasWinding_of_hasOrder hm).and (Ioo_mem_nhdsGT hη)).exists
  have h3 (p : ℂ × ℂ) (hp : ‖p.2‖ ≤ 1) : b + ε * p.2 ∈ ball b η := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hεη.1.le]
    exact (mul_le_of_le_one_right hεη.1.le hp).trans_lt hεη.2
  have h4 {p : ℂ × ℂ} : ‖((s / 2 : ℝ) : ℂ) * p.1‖ = s / 2 * ‖p.1‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (half_pos hs).le]
  refine ⟨s / 2, half_pos hs, ε, hεη.1, fun p hp1 hp2 => hVO ⟨hsV ?_, (hη1 _ (h3 p hp2)).2.2.2⟩, ?_⟩
  · rw [mem_ball_zero_iff, h4]
    linarith [mul_le_of_le_one_right (half_pos hs).le hp1]
  have h5 := hasZeroNumber_mul (a := fun p => (h (b + ε * p.2)).1 - ((s / 2 : ℝ) : ℂ) * p.1)
    (b := fun p => (h (b + ε * p.2)).2) (m := 1) (n := m) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [one_mul] at h5
    convert h5 using 2 with p
    exact Prod.ext rfl (sub_zero _)
  · exact fun p hp => (((hη1 _ (h3 p hp.2)).1.fst.comp (f := fun p : ℂ × ℂ => b + ε * p.2)
      (by fun_prop)).sub (by fun_prop)).continuousWithinAt
  · exact fun p hp => ((hη1 _ (h3 p hp.2)).1.snd.comp (f := fun p : ℂ × ℂ => b + ε * p.2)
      (by fun_prop)).continuousWithinAt
  · intro p hp1 hp2 h6
    have h7 := (hη1 _ (h3 p hp2)).2.1
    rw [sub_eq_zero.1 h6, h4, hp1, mul_one] at h7
    exact lt_irrefl _ h7
  · intro p hp1 hp2
    refine (hη1 _ (h3 p hp2.le)).2.2.1 fun h6 => ?_
    rcases mul_eq_zero.1 (add_eq_left.1 h6) with h7 | h7
    · exact hεη.1.ne' (ofReal_eq_zero.1 h7)
    · rw [h7, norm_zero] at hp2
      exact zero_ne_one hp2
  · have h6 : (h b).1 = 0 := congrArg Prod.fst hb
    simp only [mul_zero, add_zero, h6, zero_sub]
    refine ⟨fun t => neg_ne_zero.2 (mul_ne_zero (ofReal_ne_zero.2 (half_pos hs).ne')
      (exp_ne_zero _)), fun t => t + 1 / 2, by fun_prop, fun t => ?_, by simp⟩
    have h7 : (2 * π * t * I : ℂ) = (2 * π * t : ℝ) * I := by push_cast; rfl
    have h8 : (2 * π * (t + 1 / 2 : ℝ) * I : ℂ) = 2 * π * t * I + π * I := by
      push_cast
      ring
    beta_reduce
    rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg (half_pos hs).le, h8, exp_add,
      exp_pi_mul_I, h7, norm_exp_ofReal_mul_I, mul_one, mul_neg_one, mul_neg]
  · exact hε

/-- **Coordinates along an immersed holomorphic disc.** -/
theorem IsHolomorphicMap.exists_isBox (hX : IsInvariantStructure X) (hφ : IsHolomorphicMap X U φ)
    (hU : IsOpen U) (ha : a ∈ U) (hd : curveDeriv (planeMap ∅ φ) a ≠ 0) :
    ∃ c > 0, ∃ (Φ : ℂ × ℂ → ℝ × M) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), IsBox X (ball 0 3) Φ J ∧
      (IsHolomorphicMap X (ball 0 3) fun z => φ (a + (c : ℝ) * z)) ∧
      (∀ z, ‖z‖ < 3 → Φ (z, 0) = φ (a + c * z)) ∧ (∀ v, J 0 v = I • v) ∧
      ∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9 := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU a ha
  have h1 {ρ t : ℝ} (hρ : 0 < ρ) (hρt : ρ * t ≤ δ) :
      IsHolomorphicMap X (ball 0 t) fun x => φ (a + ρ * x) :=
    hφ.comp_add_mul hU fun x hx => hδU (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hx) hρ).trans_le hρt)
  have h2 := h1 hδ (mul_one δ).le
  have h3 : curveDeriv (planeMap ∅ fun x => φ (a + δ * x)) (0 : ℂ) ≠ 0 := fun h3 => hd (by
    ext1 v
    have h4 := pairDeriv_add_mul (w := a) (z := 0) (ρ := δ)
      (hφ.mdifferentiableAt hU (z := a + δ * 0) (by simpa using ha)) ((δ : ℂ)⁻¹ * v)
    rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hδ.ne'), mul_zero, add_zero] at h4
    exact h4.symm.trans (DFunLike.congr_fun h3 _))
  obtain ⟨r, Φ, J, hr0, hr1, hΦ, -, hΦψ, hJI, hJ9⟩ := hX.exists_isBox h2.1 h3
    (h2.2 0 (mem_ball_self one_pos)) univ_mem
  refine ⟨δ * r, mul_pos hδ hr0, Φ, J, hΦ, h1 (mul_pos hδ hr0) (by nlinarith), fun z hz => ?_, hJI,
    hJ9⟩
  rw [hΦψ z hz, ofReal_mul, mul_assoc]

/-- **Local intersection numbers** of a holomorphic curve with an immersed holomorphic disc. -/
theorem Parametrisation.IsTamedCurve.exists_hasIntersectionNumber [T2Space M]
    (hα : IsContactForm o α) (hX : IsTamedStructure α X) (hu : u.IsTamedCurve α X) {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) (hDX : IsHolomorphicMap X U D)
    (hU : IsOpen U) (ha : a ∈ U) (hd : curveDeriv (planeMap ∅ D) a ≠ 0) {ζ : u.Domain}
    (hζ : ζ ∈ u.interior) (h0 : u.map ζ = D a)
    (hi : ∀ᶠ r in 𝓝 (a, ζ), D r.1 = u.map r.2 → r = (a, ζ)) {O : Set (ℂ × u.Domain)}
    (hO : O ∈ 𝓝 (a, ζ)) : ∃ Ω ⊆ O, IsOpen Ω ∧ (a, ζ) ∈ Ω ∧ ∃ m : ℕ, 0 < m ∧
      HasIntersectionNumber α Ω D u.map m ∧
        (range (curveDeriv u ζ) ⊆ range (curveDeriv (planeMap ∅ D) a) → 2 ≤ m) := by
  have := hu.2.1
  have := hu.2.2.2.1
  obtain ⟨c, hc, Φ, J, hΦ, hcD, hΦD, hJI, hJ9⟩ :=
    hDX.exists_isBox hX.toIsInvariantStructure hU ha hd
  have hW : IsOpen (ball (0 : ℂ × ℂ) 3) := isOpen_ball
  have h3 : (0 : ℝ) < 3 := by norm_num
  set W := ball (0 : ℂ × ℂ) 3
  have hW0 : (0 : ℂ × ℂ) ∈ W := mem_ball_self h3
  obtain ⟨Θ, hΘs, hΘt, hΘ, hΘ', h1, h2⟩ := hΦ.exists_openPartialHomeomorph hW
  let χ := chartAt ℂ ζ
  have hχ : ζ ∈ χ.source := mem_chart_source ℂ ζ
  have hφ : IsHolomorphicMap X (χ.target ∩ χ.symm ⁻¹' u.interior) (u.map ∘ χ.symm) :=
    hu.isHolomorphicMap_chart ζ
  have hU₁ : IsOpen (χ.target ∩ χ.symm ⁻¹' u.interior) :=
    χ.isOpen_inter_preimage_symm u.isOpen_interior
  have hb : χ ζ ∈ χ.target ∩ χ.symm ⁻¹' u.interior :=
    ⟨χ.map_source hχ, by rwa [mem_preimage, χ.left_inv hχ]⟩
  have hΦ0 : Φ 0 = D a := (hΦD 0 (by simp)).trans (by simp)
  have hφb : (u.map ∘ χ.symm) (χ ζ) = Φ 0 := by
    rw [comp_apply, χ.left_inv hχ, h0, hΦ0]
  let h (w : ℂ) : ℂ × ℂ := Θ ((u.map ∘ χ.symm) w)
  have hm := hΦ.exists_contactOrder hX.toIsInvariantStructure hW hW0 hJI hcD
    (ball_mem_nhds 0 h3) (Filter.mem_of_superset (ball_mem_nhds 0 h3)
      fun z hz => hΦD z (mem_ball_zero_iff.1 hz)) hφ hU₁ hb hφb
  rw [← hΘ] at hm
  change (∀ᶠ w in 𝓝 (χ ζ), (h w).2 = 0) ∨ _ at hm
  have hb0 : h (χ ζ) = 0 := by
    change Θ ((u.map ∘ χ.symm) (χ ζ)) = 0
    rw [hφb, ← hΘ', Θ.right_inv (hΘt ▸ hW0)]
  have hs : ∀ᶠ w in 𝓝 (χ ζ), w ∈ χ.target ∩ χ.symm ⁻¹' u.interior ∧
      (u.map ∘ χ.symm) w ∈ Θ.source := by
    refine (hU₁.eventually_mem hb).and ((hφ.1.contMDiffAt (hU₁.mem_nhds hb)).continuousAt
      (Θ.open_source.mem_nhds ?_))
    rw [hφb, hΘs]
    exact mem_image_of_mem Φ hW0
  have hhc : ∀ᶠ w in 𝓝 (χ ζ), ContinuousAt h w := hs.mono fun w hw =>
    (Θ.continuousAt hw.2).comp (hφ.1.contMDiffAt (hU₁.mem_nhds hw.1)).continuousAt
  have hat : Tendsto (fun q : ℂ × ℂ => (a + c * q.1, χ.symm q.2)) (𝓝 (0, χ ζ)) (𝓝 (a, ζ)) := by
    have h4 : ContinuousAt (fun q : ℂ × ℂ => (a + c * q.1, χ.symm q.2)) (0, χ ζ) :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_fst)).prodMk
        ((χ.continuousAt_symm hb.1).comp (f := Prod.snd) continuousAt_snd)
    simpa [ContinuousAt, χ.left_inv hχ] using h4
  rcases hm with hm | ⟨m, hm, hmo, hm2⟩
  · exfalso
    have h4 : Tendsto (fun w => ((h w).1, w)) (𝓝 (χ ζ)) (𝓝 (0, χ ζ)) := by
      have h4 := hhc.self_of_nhds.fst.prodMk continuousAt_id
      rwa [ContinuousAt, hb0] at h4
    have h5 : ∀ᶠ w in 𝓝 (χ ζ), ‖(h w).1‖ < 3 :=
      hhc.self_of_nhds.fst.norm.eventually_lt continuousAt_const (by simp [hb0])
    obtain ⟨w, ⟨h6, h7, h8, h9⟩, hw⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (hm.and (hs.and (h5.and ((hat.comp h4).eventually hi))))).and
        (self_mem_nhdsWithin (s := {χ ζ}ᶜ))).exists
    refine hw ?_
    have h10 : D (a + c * (h w).1) = u.map (χ.symm w) := by
      rw [← hΦD _ h8, ← h6, ← hΘ']
      exact Θ.left_inv h7.2
    have h11 : χ.symm w = ζ := congrArg Prod.snd (h9 h10)
    rw [← χ.right_inv h7.1.1, h11]
    rfl
  have hr : ∀ᶠ q in 𝓝 ((0 : ℂ), χ ζ), ‖q.1‖ < 3 ∧ (q.2 ∈ χ.target ∩ χ.symm ⁻¹' u.interior ∧
      (u.map ∘ χ.symm) q.2 ∈ Θ.source) ∧ (a + c * q.1, χ.symm q.2) ∈ O :=
    (continuousAt_fst.norm.eventually_lt continuousAt_const (by simp)).and
      ((continuousAt_snd.eventually hs).and (hat.eventually_mem hO))
  obtain ⟨s, hs0, ε, hε, hsε, hn⟩ := exists_hasZeroNumber_polydisc hb0 hhc hmo hr
  let F (p : ℂ × ℂ) : ℂ × ℂ := (a + c * (s * p.1), χ ζ + ε * p.2)
  let V : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
  have hV : IsOpen V := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hF : ContDiffOn ℝ ∞ F V := ContDiff.contDiffOn (by fun_prop)
  let L := ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)
  have hFL (p : ℂ × ℂ) : SignType.sign ((fderiv ℝ F p).comp (L.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ)).det =
      1 := by
    let A : ℂ × ℂ →L[ℝ] ℂ × ℂ := ((c * s) • ContinuousLinearMap.id ℝ ℂ).prodMap
      (ε • ContinuousLinearMap.id ℝ ℂ)
    have h6 : HasFDerivAt F A p := by
      have h6 : F = fun p => (a, χ ζ) + A p := by
        funext p
        refine Prod.ext ?_ ?_ <;> simp [F, A, mul_assoc]
      rw [h6]
      exact A.hasFDerivAt.const_add _
    have h7 : A.det = (c * s) ^ 2 * ε ^ 2 := by
      refine (LinearMap.det_prodMap _ _).trans ?_
      rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul]
      simp
    have h8 : (fderiv ℝ F p).comp (L.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ) = A := by
      rw [h6.fderiv]
      rfl
    rw [h8, h7]
    exact sign_pos (by positivity)
  have hFt : MapsTo F V (pairChart (a, ζ)).target := fun p hp =>
    ⟨mem_univ _, (hsε p hp.1.le hp.2.le).2.1.1.1⟩
  let Ω : Set (ℂ × u.Domain) := (pairChart (a, ζ)).symm '' (F '' V)
  have hΩ : IsOpen Ω := isOpen_image_of_det_ne_zero L hV hF (fun p _ h6 => by
    simpa [h6] using hFL p) hFt
  have h5 : HasZeroNumber pairChart Ω (fun r => Θ (u.map r.2) - Θ (D r.1)) m := by
    have h5 := isOrientedAtlas_pairChart.hasZeroNumber_image
      (f := fun r => Θ (u.map r.2) - Θ (D r.1)) (a, ζ) L hV hF ?_ hFt (s := 1) (by decide)
      (fun p _ => hFL p) ?_ hn
    · simpa using h5
    · intro p _ p' _ h6
      obtain ⟨h7, h8⟩ := Prod.mk.inj h6
      exact Prod.ext (by simpa [hc.ne', hs0.ne'] using h7) (by simpa [hε.ne'] using h8)
    · intro p hp
      obtain ⟨h6, h7, -⟩ := hsε p hp.1.le hp.2.le
      change Θ (u.map (χ.symm (χ ζ + ε * p.2))) - Θ (D (a + c * (s * p.1))) = _
      rw [← hΦD _ h6, ← hΘ', Θ.right_inv]
      · rfl
      · rw [hΘt]
        simpa [W] using h6
  have hΩO : ∀ r ∈ Ω, ∃ p ∈ V, r = (a + c * (s * p.1), χ.symm (χ ζ + ε * p.2)) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  refine ⟨Ω, fun r hr => ?_, hΩ, ⟨_, ⟨0, ⟨by simp, by simp⟩, rfl⟩, ?_⟩, m, hm, ?_,
    fun h6 => hm2 fun v => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hΩO r hr
    exact (hsε p hp.1.le hp.2.le).2.2
  · change (a + c * (s * 0), χ.symm (χ ζ + ε * 0)) = _
    simp [χ.left_inv hχ]
  · refine hasIntersectionNumber_of_coordinates h1 h2 (fun q hq => ?_) hα isOpen_univ
      u.isOpen_interior hΩ (fun r hr => ⟨mem_univ _, ?_⟩) hD.contMDiffOn hu.2.2.2.2.1
      (fun r hr => ?_) h5
    · rw [hΘt] at hq
      have h6 := hΦ.volume_pairBasis_pos hX hq (hJ9 q hq)
      rw [pairBasis_eq, ← hΦ.mfderiv_eq hW hq] at h6
      rw [hΘ']
      exact h6
    · obtain ⟨p, hp, rfl⟩ := hΩO r hr
      exact (hsε p hp.1.le hp.2.le).2.1.1.2
    · obtain ⟨p, hp, rfl⟩ := hΩO r hr
      have h6 := hsε p hp.1.le hp.2.le
      refine ⟨?_, h6.2.1.2⟩
      rw [← hΦD _ h6.1, hΘs]
      exact mem_image_of_mem Φ (by simpa [W] using h6.1)
  · have h7 : pairDeriv (u.map ∘ χ.symm) (χ ζ) = curveDeriv u ζ :=
      pairDeriv_comp_chartAt_symm ((hu.2.2.2.2.1.contMDiffAt
        (u.isOpen_interior.mem_nhds hζ)).of_le (by simp))
    obtain ⟨v', hv'⟩ := h6 ⟨v, rfl⟩
    refine ⟨(c : ℂ)⁻¹ * v', ?_⟩
    have h8 := pairDeriv_add_mul (w := a) (z := 0) (ρ := c)
      (hDX.mdifferentiableAt hU (z := a + c * 0) (by simpa using ha)) ((c : ℂ)⁻¹ * v')
    rw [h8, h7, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hc.ne'), mul_zero, add_zero]
    exact hv'

end EmbeddedContact
