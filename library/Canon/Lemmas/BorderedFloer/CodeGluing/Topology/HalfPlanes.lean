/-
A closed line cuts the plane into two half planes.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Closed lines in the plane

A closed embedded line, closed up at infinity, is a Jordan curve of the sphere.  An inversion
about a point off the line brings it into the plane, and the Schoenflies theorem there gives a
homeomorphism of the plane onto itself under which the line is the real axis with the identity
parametrisation.  A side of the line then is an open half plane.

## Main results

* `BorderedFloer.CodeGluing.exists_homeomorph_straighten`: the straightening.
* `BorderedFloer.CodeGluing.exists_homeomorph_halfPlane`: a side becomes the lower half plane.
-/

noncomputable section

open Set Filter Topology Complex

namespace BorderedFloer.CodeGluing

/-- A closed line misses some point of the plane. -/
theorem exists_notMem_range {L : ℝ → ℂ} (hL : IsClosedEmbedding L) : ∃ x₀, x₀ ∉ range L := by
  by_contra h
  push Not at h
  let e : ℝ ≃ₜ ℂ := hL.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr (eq_univ_of_forall h)).trans (Homeomorph.Set.univ ℂ))
  have hc : IsConnected ({e 0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) _
  have h' := hc.isPreconnected.preimage_of_isOpenMap e.injective e.isOpenMap
    (by simp [e.surjective.range_eq])
  have hset : e ⁻¹' {e 0}ᶜ = ({0}ᶜ : Set ℝ) := by ext; simp
  rw [hset] at h'
  exact h'.ordConnected.out (show (-1 : ℝ) ∈ ({0}ᶜ : Set ℝ) by norm_num)
    (show (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) by norm_num) ⟨by norm_num, zero_le_one⟩ rfl

/-- An inversion is continuous where a homeomorphism fixing the origin is put inside. -/
theorem continuous_inv_conj (G : ℂ ≃ₜ ℂ) (hG : G 0 = 0) (x y : ℂ) :
    Continuous fun z => y + (G ((z - x)⁻¹))⁻¹ := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z x with rfl | hz
  · rw [ContinuousAt, sub_self, inv_zero, hG, inv_zero]
    refine tendsto_const_nhds.add ?_
    rw [← nhdsNE_sup_pure z, tendsto_sup]
    refine ⟨?_, tendsto_pure_left.2 fun s hs => by simpa [hG] using mem_of_mem_nhds hs⟩
    have h1 : Tendsto (fun w => w - z) (𝓝[≠] z) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw =>
        sub_ne_zero.2 hw⟩
      exact ((continuous_sub_right z).tendsto' z 0 (sub_self z)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w => (w - z)⁻¹) (𝓝[≠] z) (cocompact ℂ) := by
      rw [Metric.cobounded_eq_cocompact.symm]
      exact Filter.tendsto_inv₀_nhdsNE_zero.comp h1
    have h3 : Tendsto (fun w => (G ((w - z)⁻¹))⁻¹) (𝓝[≠] z) (𝓝 0) := by
      have hG' : Tendsto G (cocompact ℂ) (cocompact ℂ) := G.map_cocompact.le
      have h4 := hG'.comp h2
      rw [← Metric.cobounded_eq_cocompact] at h4
      exact tendsto_inv₀_cobounded.comp h4
    exact h3
  · have hne : G ((z - x)⁻¹) ≠ 0 := fun e =>
      inv_ne_zero (sub_ne_zero.2 hz) (G.injective (e.trans hG.symm))
    exact continuousAt_const.add (((G.continuous.continuousAt).comp
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hz))).inv₀ hne)

/-- The point of the circle over a parameter of the line. -/
def lineTurn (t : ℝ) : ℂ :=
  ((t : ℂ) + I) / ((t : ℂ) - I)

/-- The parameter over a point of the circle other than one. -/
def turnLine (u : ℂ) : ℝ :=
  (I * (u + 1) / (u - 1)).re

/-- The point over a parameter lies on the circle and is not one. -/
theorem lineTurn_spec (t : ℝ) :
    ‖lineTurn t‖ = 1 ∧ lineTurn t ≠ 1 ∧ turnLine (lineTurn t) = t ∧
      (lineTurn t - 1) / (2 * I) = ((t : ℂ) - I)⁻¹ := by
  have h1 : (t : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have h2 : lineTurn t - 1 = 2 * I / ((t : ℂ) - I) := by
    rw [lineTurn, div_sub_one h1]
    ring
  refine ⟨?_, fun h => ?_, ?_, ?_⟩
  · rw [lineTurn, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h1), Complex.norm_def,
      Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    simp
  · rw [h, sub_self, eq_comm, div_eq_zero_iff] at h2
    exact h2.elim (by simp) h1
  · have h3 : I * (lineTurn t + 1) / (lineTurn t - 1) = t := by
      rw [h2, lineTurn]
      field_simp
      ring
    rw [turnLine, h3, ofReal_re]
  · rw [h2]
    field_simp

/-- Every point of the circle other than one is over a parameter. -/
theorem lineTurn_turnLine {u : ℂ} (hu : ‖u‖ = 1) (hne : u ≠ 1) : lineTurn (turnLine u) = u := by
  have hs : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  have h1 : u - 1 ≠ 0 := sub_ne_zero.2 hne
  have him : (I * (u + 1) / (u - 1)).im = 0 := by
    rw [Complex.div_im]
    simp
    rw [← sub_div, div_eq_zero_iff]
    left
    nlinarith
  have he : ((turnLine u : ℝ) : ℂ) = I * (u + 1) / (u - 1) :=
    Complex.ext (by simp [turnLine]) (by simp [him])
  rw [lineTurn, he]
  field_simp
  ring

/-- **A closed line is straightened by a homeomorphism of the plane.** -/
theorem exists_homeomorph_straighten {L : ℝ → ℂ} (hL : IsClosedEmbedding L) :
    ∃ G : ℂ ≃ₜ ℂ, ∀ t : ℝ, G (L t) = t := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_notMem_range hL
  have hsub : ∀ t, L t - x₀ ≠ 0 := fun t h => hx₀ ⟨t, sub_eq_zero.1 h⟩
  let γ : Circle → ℂ := fun u => if (u : ℂ) = 1 then 0 else (L (turnLine u) - x₀)⁻¹
  have hγi : Function.Injective γ := by
    intro u v h
    simp only [γ] at h
    split_ifs at h with hu hv hv
    · exact Circle.ext (hu.trans hv.symm)
    · exact absurd h.symm (inv_ne_zero (hsub _))
    · exact absurd h (inv_ne_zero (hsub _))
    · have := congrArg lineTurn (hL.injective (sub_left_injective (inv_injective h)))
      rw [lineTurn_turnLine (Circle.norm_coe u) hu,
        lineTurn_turnLine (Circle.norm_coe v) hv] at this
      exact Circle.ext this
  have hline : ∀ u : Circle, (u : ℂ) ≠ 1 → ContinuousAt (fun v : Circle => turnLine v) u := by
    intro u hu
    exact Complex.continuous_re.continuousAt.comp
      (((continuous_const.mul (continuous_subtype_val.add continuous_const)).continuousAt).div
        (continuous_subtype_val.sub continuous_const).continuousAt (sub_ne_zero.2 hu))
  have hγc : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : (u : ℂ) = 1
    · obtain rfl : u = 1 := Circle.ext hu
      rw [ContinuousAt, show γ 1 = 0 from if_pos rfl, ← nhdsNE_sup_pure (1 : Circle), tendsto_sup]
      refine ⟨?_, tendsto_pure_left.2 fun s hs => by simpa [γ] using mem_of_mem_nhds hs⟩
      have hev : ∀ᶠ v : Circle in 𝓝[≠] 1, (v : ℂ) ≠ 1 :=
        eventually_nhdsWithin_of_forall fun v hv h => hv (Circle.ext h)
      have hd : Tendsto (fun v : Circle => ((v : ℂ) - 1)⁻¹) (𝓝[≠] 1) (Bornology.cobounded ℂ) := by
        refine Filter.tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2
          ⟨?_, hev.mono fun v hv => sub_ne_zero.2 hv⟩)
        exact (((continuous_sub_right (1 : ℂ)).comp continuous_subtype_val).tendsto'
          (1 : Circle) 0 (sub_self _)).mono_left nhdsWithin_le_nhds
      have hn : Tendsto (fun v : Circle => ‖turnLine v‖) (𝓝[≠] 1) atTop := by
        have hn' := tendsto_norm_cobounded_atTop.comp hd
        refine tendsto_atTop.2 fun R => ?_
        filter_upwards [tendsto_atTop.1 hn' (R + 1), hev] with v hv hv1
        have hi : ((v : ℂ) - 1)⁻¹ = ((turnLine v : ℂ) - I) / (2 * I) := by
          obtain ⟨-, -, -, h4⟩ := lineTurn_spec (turnLine v)
          rw [lineTurn_turnLine (Circle.norm_coe v) hv1] at h4
          rw [← inv_inv (((turnLine v : ℂ) - I)), ← h4, inv_div,
            div_div_cancel_left' (by simp : (2 : ℂ) * I ≠ 0)]
        simp only [Function.comp_apply, hi, norm_div, norm_mul, Complex.norm_ofNat,
          Complex.norm_I, mul_one] at hv
        have := norm_sub_le (turnLine v : ℂ) I
        rw [Complex.norm_real, Complex.norm_I] at this
        linarith [norm_nonneg (turnLine v)]
      have hcc : Tendsto (fun v : Circle => turnLine v) (𝓝[≠] 1) (cocompact ℝ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        exact hn
      have hL' : Tendsto (fun v : Circle => L (turnLine v) - x₀) (𝓝[≠] 1)
          (Bornology.cobounded ℂ) := by
        rw [Metric.cobounded_eq_cocompact]
        have : Tendsto (fun w : ℂ => w - x₀) (cocompact ℂ) (cocompact ℂ) :=
          (Homeomorph.subRight x₀).map_cocompact.le
        exact this.comp (hL.tendsto_cocompact.comp hcc)
      refine (tendsto_inv₀_cobounded.comp hL').congr' (hev.mono fun v hv => ?_)
      exact (if_neg hv).symm
    · have hev : ∀ᶠ v : Circle in 𝓝 u, (v : ℂ) ≠ 1 :=
        continuous_subtype_val.continuousAt.eventually_ne hu
      refine ContinuousAt.congr ?_ (hev.mono fun v hv => (if_neg hv).symm)
      exact ((hL.continuous.continuousAt.comp (hline u hu)).sub continuousAt_const).inv₀ (hsub _)
  let q : Circle → ℂ := fun u => ((u : ℂ) - 1) / (2 * I)
  have hqc : Continuous q := (continuous_subtype_val.sub continuous_const).div_const _
  have hqi : Function.Injective q := fun u v h =>
    Circle.ext (sub_left_injective ((div_left_inj' (by simp : (2 : ℂ) * I ≠ 0)).1 h))
  let h₀ : ℂ → ℂ := q ∘ Function.invFun γ
  have hh₀ : ∀ u, h₀ (γ u) = q u := fun u => congrArg q (Function.leftInverse_invFun hγi u)
  have hh₀c : ContinuousOn h₀ (range γ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((hqc.comp (hγc.isClosedEmbedding hγi).isEmbedding.toHomeomorph.symm.continuous)).congr
      fun z => ?_
    obtain ⟨_, u, rfl⟩ := z
    show q _ = h₀ (γ u)
    rw [hh₀]
    exact congrArg q ((hγc.isClosedEmbedding hγi).isEmbedding.toHomeomorph.symm_apply_apply u)
  have hh₀i : InjOn h₀ (range γ) := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ h
    rw [hh₀, hh₀] at h
    rw [hqi h]
  obtain ⟨G₁, hG₁⟩ := Jordan.exists_homeomorph_plane (J := range γ) (J' := range q) (h₀ := h₀)
    ⟨γ, hγc, hγi, rfl⟩ ⟨q, hqc, hqi, rfl⟩ hh₀c hh₀i (by
      rw [← range_comp]; exact congrArg range (funext hh₀))
  have h0 : G₁ 0 = 0 := by
    have := hG₁ ⟨1, if_pos rfl⟩
    have h1 : γ 1 = 0 := if_pos rfl
    rw [← h1] at this ⊢
    rw [this, hh₀]
    simp [q, h1]
  have h0' : G₁.symm 0 = 0 := by rw [Homeomorph.symm_apply_eq, h0]
  refine ⟨{ toFun := fun z => I + (G₁ ((z - x₀)⁻¹))⁻¹
            invFun := fun z => x₀ + (G₁.symm ((z - I)⁻¹))⁻¹
            left_inv := fun z => by simp
            right_inv := fun z => by simp
            continuous_toFun := continuous_inv_conj G₁ h0 x₀ I
            continuous_invFun := continuous_inv_conj G₁.symm h0' I x₀ }, fun t => ?_⟩
  obtain ⟨hn, hne, ht, hq⟩ := lineTurn_spec t
  let u : Circle := ⟨lineTurn t, mem_sphere_zero_iff_norm.2 hn⟩
  have hu : γ u = (L t - x₀)⁻¹ := by
    show (if lineTurn t = 1 then 0 else (L (turnLine (lineTurn t)) - x₀)⁻¹) = _
    rw [if_neg hne, ht]
  show I + (G₁ ((L t - x₀)⁻¹))⁻¹ = t
  rw [← hu, hG₁ ⟨u, rfl⟩, hh₀, show q u = ((t : ℂ) - I)⁻¹ from hq, inv_inv]
  ring

/-- **A side of a closed line becomes the lower half plane.**  The side is open, connected, off
the line and closed in the complement of the line; the homeomorphism makes the line the axis. -/
theorem exists_homeomorph_halfPlane {L : ℝ → ℂ} (hL : IsClosedEmbedding L) {O : Set ℂ}
    (hO : IsOpen O) (hc : IsConnected O) (hdis : Disjoint O (range L))
    (hcl : closure O ⊆ O ∪ range L) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ t : ℝ, G (L t) = t) ∧ G '' O = {z | z.im < 0} := by
  obtain ⟨G, hG⟩ := exists_homeomorph_straighten hL
  have hline : ∀ z : ℂ, z.im = 0 → z ∈ G '' range L := fun z hz =>
    ⟨L z.re, mem_range_self _, (hG z.re).trans (Complex.ext (by simp) (by simp [hz]))⟩
  have hoff : ∀ z ∈ G '' O, z.im ≠ 0 := fun z hz h =>
    disjoint_left.1 (disjoint_image_of_injective G.injective hdis) hz (hline z h)
  have hside : ∀ H : Set ℂ, IsPreconnected H → (∀ z ∈ H, z.im ≠ 0) →
      (G '' O ∩ H).Nonempty → H ⊆ G '' O := by
    intro H hH him hne
    refine hH.subset_of_closure_inter_subset (G.isOpenMap _ hO) (by rwa [inter_comm]) ?_
    rintro z ⟨hz, hzH⟩
    rw [← G.image_closure] at hz
    rcases image_mono hcl hz |> fun h => (image_union _ _ _).le h with h | ⟨_, ⟨t, rfl⟩, rfl⟩
    · exact h
    · exact absurd (by rw [hG t, ofReal_im]) (him _ hzH)
  have hlow : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
  have hup : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hpre := hc.isPreconnected.image G G.continuous.continuousOn
  obtain ⟨z, hz⟩ := hc.nonempty.image G
  rcases hpre.subset_or_subset (isOpen_lt Complex.continuous_im continuous_const)
      (isOpen_lt continuous_const Complex.continuous_im)
      (disjoint_left.2 fun z (h₁ : z.im < 0) (h₂ : 0 < z.im) => lt_asymm h₁ h₂)
      (fun z hz => (hoff z hz).lt_or_gt) with h | h
  · exact ⟨G, hG, h.antisymm (hside _ hlow (fun w hw => ne_of_lt hw) ⟨z, hz, h hz⟩)⟩
  · have heq : G '' O = {z | 0 < z.im} :=
      h.antisymm (hside _ hup (fun w hw => ne_of_gt hw) ⟨z, hz, h hz⟩)
    refine ⟨G.trans Complex.conjCLE.toHomeomorph, fun t => ?_, ?_⟩
    · simp [hG t]
    · rw [show ⇑(G.trans Complex.conjCLE.toHomeomorph) =
        ⇑Complex.conjCLE.toHomeomorph ∘ ⇑G from rfl, image_comp, heq]
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        simpa using hv
      · intro hw
        exact ⟨(starRingEnd ℂ) w, by simpa using hw, by simp⟩

end BorderedFloer.CodeGluing
