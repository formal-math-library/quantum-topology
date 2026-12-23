/-
A disc with a tail in a Jordan domain may be moved to another one.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.Reroute
import Canon.Lemmas.LowDimensionalTopology.Topology.DiscIsotopy
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.PlaneDisc
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Topology.CircleIsotopy
import Canon.Lemmas.Topology.CircleWinding
import Mathlib.Topology.Separation.Connected

/-!
# Discs with a tail

A disc inside a Jordan curve, joined to a point of the curve by an arc, is carried to any other by
a homeomorphism of the plane that fixes the points off the inside, if the two discs are turned the
same way.

Route: the first disc is moved to the second.  The region between a disc and the curve is a product
in which the arc is a fibre; the products along the two arcs differ by a homeomorphism of the curve
which is isotopic to the identity, since it is homotopic to it through the product.

## Main results

* `RefinedNotions.exists_tailCoordinates`: the product along an arc.
* `RefinedNotions.exists_homeomorph_disc_tail`: discs with a tail may be moved.
-/

open Set Metric Jordan Topology
open scoped ComplexConjugate

namespace RefinedNotions

variable {J s s' : Set ℂ} {m q : ℂ}

/-- Beside an arc across the round annulus there is another one. -/
theorem exists_second_arc (hs : IsArc s m q) (hm : ‖m‖ = 1) (hq : ‖q‖ = 2)
    (hin : ∀ z ∈ s, z = m ∨ z = q ∨ 1 < ‖z‖ ∧ ‖z‖ < 2) :
    ∃ (s' : Set ℂ) (u : Circle), IsArc s' u (2 * u) ∧ Disjoint s s' ∧
      ∀ z ∈ s', z = u ∨ z = 2 * u ∨ 1 < ‖z‖ ∧ ‖z‖ < 2 := by
  have : Nontrivial Circle := ⟨_, _, Circle.exp_pi_ne_one⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  have hfin : {v : Circle | (v : ℂ) = m ∨ (v : ℂ) = q / 2}.Finite :=
    (toFinite {m, q / 2}).preimage Circle.coe_injective.injOn
  obtain ⟨u, hu⟩ := hfin.exists_notMem
  have hum : (u : ℂ) ≠ m := fun h => hu (Or.inl h)
  have huq : 2 * (u : ℂ) ≠ q := fun h => hu (Or.inr (by rw [← h]; ring))
  have hn : ‖2 * (u : ℂ)‖ = 2 := by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_ofNat]
  have hM := isArc_radial one_lt_two (Circle.coe_ne_zero u)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at hM
  have hMn : ∀ z ∈ (fun t : ℝ => (t : ℂ) * u) '' Icc 1 2,
      z = u ∨ z = 2 * u ∨ 1 < ‖z‖ ∧ ‖z‖ < 2 := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h1
    · exact Or.inl (by simp)
    rcases ht.2.eq_or_lt with rfl | h2
    · exact Or.inr (Or.inl (by simp))
    · rw [norm_ofReal_mul_circle (by linarith)]
      exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hus : (u : ℂ) ∉ s := fun h => by
    rcases hin _ h with h | h | h
    · exact hum h
    · rw [← h, Circle.norm_coe] at hq
      norm_num at hq
    · exact h.1.ne' (Circle.norm_coe u)
  have hus' : 2 * (u : ℂ) ∉ s := fun h => by
    rcases hin _ h with h | h | h
    · rw [← h, hn] at hm
      norm_num at hm
    · exact huq h
    · exact h.2.ne hn
  have hX : ∀ {r : Set ℂ} {a b : ℂ}, (∀ z ∈ r, z = a ∨ z = b ∨ 1 < ‖z‖ ∧ ‖z‖ < 2) →
      r ⊆ (closedBall (0 : ℂ) 1 ∪ sphere 0 2)ᶜ ∪ {a, b} := fun hr z hz => by
    rcases hr z hz with h | h | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · refine Or.inl fun h => h.elim (fun h => h1.not_ge (mem_closedBall_zero_iff.1 h)) fun h =>
        h2.ne (mem_sphere_zero_iff_norm.1 h)
  obtain ⟨s', hs', x, hx, hsub⟩ := exists_isArc_of_disjoint (isCompact_closedBall (0 : ℂ) 1)
    (isCompact_sphere 0 2) (disjoint_left.2 fun z h1 h2 => by
      rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 h2] at h1
      norm_num at h1) hs (mem_closedBall_zero_iff.2 hm.le) (mem_sphere_zero_iff_norm.2 hq)
    (hX hin) hM (Or.inl (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)) (hX hMn) hus hus'
  have hC := connectedComponentIn_subset (closedBall (0 : ℂ) 1 ∪ sphere 0 2 ∪ s)ᶜ x
  have hx2 : ‖x‖ < 2 := by
    rcases hMn x hx.1 with h | h | h
    · exact absurd (Or.inl h) hx.2
    · exact absurd (Or.inr h) hx.2
    · exact h.2
  refine ⟨s', u, hs', ?_, fun z hz => ?_⟩
  · rw [disjoint_left]
    intro z hz hz'
    rcases hsub hz' with h | rfl | rfl
    · exact hC h (Or.inr hz)
    · exact hus hz
    · exact hus' hz
  · rcases hsub hz with h | h | h
    · refine Or.inr (Or.inr ⟨not_le.1 fun h1 => hC h (Or.inl (Or.inl
        (mem_closedBall_zero_iff.2 h1))), not_le.1 fun h2 => ?_⟩)
      obtain ⟨w, hw, e⟩ := isPreconnected_connectedComponentIn.intermediate_value
        (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, h⟩)) h
        continuous_norm.continuousOn ⟨hx2.le, h2⟩
      exact hC hw (Or.inl (Or.inr (mem_sphere_zero_iff_norm.2 e)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- The round annulus is a product in which a given arc across it is a fibre. -/
theorem exists_round_map_arc (hs : IsArc s m q) (hm : ‖m‖ = 1) (hq : ‖q‖ = 2)
    (hin : ∀ z ∈ s, z = m ∨ z = q ∨ 1 < ‖z‖ ∧ ‖z‖ < 2) :
    ∃ G : ℂ → Circle × ℝ, ContinuousOn G (closedBall 0 2 \ ball 0 1) ∧
      InjOn G (closedBall 0 2 \ ball 0 1) ∧ G '' (closedBall 0 2 \ ball 0 1) = univ ×ˢ Icc 0 1 ∧
        (∀ ζ : Circle, G ζ = (ζ, 0)) ∧ G '' sphere 0 2 = univ ×ˢ {1} ∧
          ∃ ζ₁ : Circle, (ζ₁ : ℂ) = m ∧ G '' s = {ζ₁} ×ˢ Icc 0 1 := by
  obtain ⟨s', u, hs', hss', hin'⟩ := exists_second_arc hs hm hq hin
  set γ₀ : Circle → ℂ := fun ζ => ζ with hγ₀
  have hr : range γ₀ = sphere 0 1 := by simpa using range_ofReal_mul_circle one_pos
  have hins : inside (range γ₀) = ball 0 1 := by rw [hr, inside_sphere one_pos]
  have hbetween : ∀ {A : Set ℂ} {a b : ℂ}, (∀ z ∈ A, z = a ∨ z = b ∨ 1 < ‖z‖ ∧ ‖z‖ < 2) →
      A ⊆ inside (sphere 0 2) ∩ outside (range γ₀) ∪ {a, b} := fun hA z hz => by
    rcases hA z hz with h | h | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · refine Or.inl ⟨by rwa [inside_sphere two_pos, mem_ball_zero_iff],
        (mem_inside_or_mem_outside fun h => ?_).resolve_left fun h => ?_⟩
      · rw [hr, mem_sphere_zero_iff_norm] at h
        linarith
      · rw [hins, mem_ball_zero_iff] at h
        linarith
  obtain ⟨ζ, rfl⟩ := hr.ge (mem_sphere_zero_iff_norm.2 hm)
  have key := exists_annulus_map_cut (γ₀ := γ₀) (ζ₁ := ζ) (ζ₂ := u) continuous_subtype_val
    Circle.coe_injective (isJordanCurve_sphere two_pos) (by
      rw [hr, inside_sphere two_pos]
      exact fun z hz => by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz]; norm_num)
    (mem_sphere_zero_iff_norm.2 hq) (mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_ofNat])) hs hs' hss'
    (hbetween hin) (hbetween hin')
  rw [hins, inside_sphere two_pos, ball_union_sphere] at key
  obtain ⟨G, h1, h2, h3, h4, h5, h6⟩ := key
  exact ⟨G, h1, h2, h3, h4, h5, ζ, rfl, h6⟩

/-- The region between the unit circle and a Jordan curve around it is a product, in which a given
arc between the two curves is a fibre. -/
theorem exists_annulus_map_arc (hJ : IsJordanCurve J) (hB : closedBall 0 1 ⊆ inside J)
    (hm : ‖m‖ = 1) (hq : q ∈ J) (hs : IsArc s m q)
    (hsJ : s ⊆ inside J \ closedBall 0 1 ∪ {m, q}) :
    ∃ G : ℂ → Circle × ℝ, ContinuousOn G (cell J \ ball 0 1) ∧ InjOn G (cell J \ ball 0 1) ∧
      G '' (cell J \ ball 0 1) = univ ×ˢ Icc 0 1 ∧ (∀ ζ : Circle, G ζ = (ζ, 0)) ∧
        G '' J = univ ×ˢ {1} ∧ ∃ ζ₁ : Circle, (ζ₁ : ℂ) = m ∧ G '' s = {ζ₁} ×ˢ Icc 0 1 := by
  set A := cell J \ ball 0 1 with hA
  have hdisj : Disjoint (inside J) J := disjoint_inside J
  have hJA : J ⊆ A := fun z hz => ⟨Or.inr hz, fun h =>
    hdisj.le_bot ⟨hB (ball_subset_closedBall h), hz⟩⟩
  have hA0 : ∀ ζ : Circle, (ζ : ℂ) ∈ A := fun ζ =>
    ⟨Or.inl (hB (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le)), fun h =>
      (mem_ball_zero_iff.1 h).ne (Circle.norm_coe ζ)⟩
  obtain ⟨ζ, rfl⟩ : ∃ ζ : Circle, (ζ : ℂ) = m := ⟨⟨m, mem_sphere_zero_iff_norm.2 hm⟩, rfl⟩
  have hsA : s ⊆ A := fun z hz => by
    rcases hsJ hz with h | rfl | rfl
    · exact ⟨Or.inl h.1, fun h' => h.2 (ball_subset_closedBall h')⟩
    · exact hA0 ζ
    · exact hJA hq
  obtain ⟨γ, hγ, hγi, rfl⟩ := id hJ
  obtain ⟨G, hGc, hGi, hGA, hG0, hGJ⟩ := exists_annulus_map_inner hγ hγi one_pos hB
  simp only [Complex.ofReal_one, one_mul] at hG0
  change ContinuousOn G A at hGc
  change InjOn G A at hGi
  change G '' A = _ at hGA
  -- the region as a round annulus
  have hG2 : ∀ z ∈ A, (G z).2 ∈ Icc (0 : ℝ) 1 := fun z hz => (hGA.le (mem_image_of_mem G hz)).2
  set K : ℂ → ℂ := fun z => ((1 + (G z).2 : ℝ) : ℂ) * (G z).1 with hK
  have hKn : ∀ z ∈ A, ‖K z‖ = 1 + (G z).2 := fun z hz =>
    norm_ofReal_mul_circle (by linarith [(hG2 z hz).1]) _
  have hKc : ContinuousOn K A :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.add (continuous_snd.comp_continuousOn hGc))).mul
      (continuous_subtype_val.comp_continuousOn (continuous_fst.comp_continuousOn hGc))
  have hKi : InjOn K A := fun z hz w hw h => by
    have h2 : (G z).2 = (G w).2 := by
      have := congrArg norm h
      rw [hKn z hz, hKn w hw] at this
      linarith
    refine hGi hz hw (Prod.ext (Circle.coe_injective ?_) h2)
    simp only [hK, h2] at h
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ?_) h
    linarith [(hG2 w hw).1]
  have hK0 : ∀ ζ : Circle, K ζ = ζ := fun ζ => by simp [hK, hG0]
  have hKim : ∀ {B : Set ℂ} {T : Set ℝ}, G '' B = univ ×ˢ T → (∀ t ∈ T, 0 ≤ t) →
      K '' B = {z | ‖z‖ - 1 ∈ T} := fun {B T} hB hT => by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h := (hB.le (mem_image_of_mem G hz)).2
      simp only [hK, mem_ofPred_eq]
      rw [norm_ofReal_mul_circle (by linarith [hT _ h])]
      simpa using h
    · intro hw
      have hw0 : 0 < ‖w‖ := by linarith [hT _ hw]
      obtain ⟨z, hz, h⟩ : (Circle.direction w (norm_pos_iff.1 hw0), ‖w‖ - 1) ∈ G '' B :=
        hB.ge ⟨mem_univ _, hw⟩
      refine ⟨z, hz, ?_⟩
      simp only [hK, h, Circle.coe_direction]
      rw [add_sub_cancel, mul_div_cancel₀]
      exact Complex.ofReal_ne_zero.2 hw0.ne'
  have hKA : K '' A = closedBall 0 2 \ ball 0 1 := by
    rw [hKim hGA fun t ht => ht.1]
    ext z
    simp only [mem_ofPred_eq, mem_Icc, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hKJ : K '' range γ = sphere 0 2 := by
    rw [hKim hGJ fun t ht => by rw [mem_singleton_iff.1 ht]; exact zero_le_one]
    ext z
    simp only [mem_ofPred_eq, mem_singleton_iff, mem_sphere_zero_iff_norm]
    constructor <;> intro h <;> linarith
  have hKs := hs.image (hKc.mono hsA) (hKi.mono hsA)
  rw [hK0] at hKs
  obtain ⟨F, hFc, hFi, hFA, hF0, hF2, ζ₁, hζ₁, hFs⟩ := exists_round_map_arc hKs hm
    (mem_sphere_zero_iff_norm.1 (hKJ.le (mem_image_of_mem K hq))) (by
      rintro _ ⟨z, hz, rfl⟩
      rcases hsJ hz with h | rfl | rfl
      · have hzA : z ∈ A := hsA hz
        have h0 : 0 < (G z).2 := (hG2 z hzA).1.lt_of_ne fun h0 => h.2 (by
          have e : G z = G (G z).1 := by rw [hG0, h0]
          rw [hGi hzA (hA0 _) e, mem_closedBall_zero_iff, Circle.norm_coe])
        have h1 : (G z).2 < 1 := (hG2 z hzA).2.lt_of_ne fun h1 => by
          obtain ⟨w, hw, e⟩ := hGJ.ge (⟨mem_univ _, h1⟩ : G z ∈ univ ×ˢ {(1 : ℝ)})
          exact hdisj.le_bot ⟨h.1, hGi (hJA hw) hzA e ▸ hw⟩
        rw [hKn z hzA]
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
      · exact Or.inl (hK0 ζ)
      · exact Or.inr (Or.inl rfl))
  refine ⟨F ∘ K, hFc.comp hKc fun z hz => hKA ▸ mem_image_of_mem K hz,
    hFi.comp hKi fun z hz => hKA ▸ mem_image_of_mem K hz, ?_, fun ζ => ?_, ?_, ζ₁, hζ₁, ?_⟩
  · rw [image_comp, hKA, hFA]
  · rw [Function.comp_apply, hK0, hF0]
  · rw [image_comp, hKJ, hF2]
  · rw [image_comp, hFs]

variable {h h' : ℂ ≃ₜ ℂ}

/-- The region between a disc and a Jordan curve around it is a product, in which a given arc
between the two curves is a fibre. -/
theorem exists_tailCoordinates (hJ : IsJordanCurve J) (hh : h '' closedBall 0 1 ⊆ inside J)
    (hm : ‖m‖ = 1) (hq : q ∈ J) (hs : IsArc s (h m) q)
    (hsJ : s ⊆ inside J \ h '' closedBall 0 1 ∪ {h m, q}) :
    ∃ G : ℂ → Circle × ℝ, ContinuousOn G (cell J \ h '' ball 0 1) ∧
      InjOn G (cell J \ h '' ball 0 1) ∧ G '' (cell J \ h '' ball 0 1) = univ ×ˢ Icc 0 1 ∧
        (∀ ζ : Circle, G (h ζ) = (ζ, 0)) ∧ G '' J = univ ×ˢ {1} ∧
          ∃ ζ₁ : Circle, (ζ₁ : ℂ) = m ∧ G '' s = {ζ₁} ×ˢ Icc 0 1 := by
  have e : cell J \ h '' ball 0 1 = h '' (cell (h.symm '' J) \ ball 0 1) := by
    rw [image_sdiff h.injective, ← cell_image, image_image]
    simp
  obtain ⟨G, hGc, hGi, hGA, hG0, hGJ, ζ₁, hζ₁, hGs⟩ := exists_annulus_map_arc
    (J := h.symm '' J) (s := h.symm '' s) (q := h.symm q) (hJ.image h.symm)
    (by
      rw [inside_image]
      exact fun z hz => ⟨h z, hh (mem_image_of_mem h hz), h.symm_apply_apply z⟩) hm
    (mem_image_of_mem _ hq)
    (by simpa using hs.image h.symm.continuous.continuousOn h.symm.injective.injOn)
    (by
      rintro _ ⟨z, hz, rfl⟩
      rw [inside_image]
      rcases hsJ hz with hz | rfl | rfl
      · exact Or.inl ⟨mem_image_of_mem _ hz.1, fun hb => hz.2 ⟨_, hb, h.apply_symm_apply z⟩⟩
      · exact Or.inr (Or.inl (h.symm_apply_apply m))
      · exact Or.inr (Or.inr rfl))
  rw [e]
  refine ⟨G ∘ h.symm, hGc.comp h.symm.continuous.continuousOn ?_,
    hGi.comp h.symm.injective.injOn ?_, ?_, fun ζ => ?_, ?_, ζ₁, hζ₁, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rwa [h.symm_apply_apply]
  · rintro _ ⟨z, hz, rfl⟩
    rwa [h.symm_apply_apply]
  · rw [← hGA, image_image]
    simp
  · rw [Function.comp_apply, h.symm_apply_apply, hG0]
  · rw [image_comp, hGJ]
  · rw [image_comp, hGs]

/-- A homeomorphism of the circle of degree one that fixes a point is the end of a map of the
cylinder that fixes the fibre of the point and the other end. -/
theorem exists_cylinder_map (θ : Circle ≃ₜ Circle)
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) {ζ₁ : Circle} (h₁ : θ ζ₁ = ζ₁) :
    ∃ Φ : Circle × ℝ → Circle × ℝ, Continuous Φ ∧ Function.Bijective Φ ∧ (∀ p, (Φ p).2 = p.2) ∧
      (∀ ζ, Φ (ζ, 0) = (ζ, 0)) ∧ (∀ ζ, Φ (ζ, 1) = (θ ζ, 1)) ∧ ∀ t, Φ (ζ₁, t) = (ζ₁, t) := by
  obtain ⟨H, hHc, hHb, hH0, hH1⟩ := Circle.exists_isotopy_id θ hθ
  set ρ : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one (1 - t)
  have hρ : Continuous ρ := continuous_projIcc.comp (continuous_const.sub continuous_id)
  have hρ0 : ρ 0 = 1 := by simp [ρ]
  have hρ1 : ρ 1 = 0 := by simp [ρ]
  refine ⟨fun p => (H (ρ p.2) p.1 * (H (ρ p.2) ζ₁)⁻¹ * ζ₁, p.2), ?_, ⟨?_, ?_⟩, fun p => rfl,
    fun ζ => ?_, fun ζ => ?_, fun t => ?_⟩
  · have h1 : Continuous fun p : Circle × ℝ => H (ρ p.2) p.1 :=
      hHc.comp ((hρ.comp continuous_snd).prodMk continuous_fst)
    have h2 : Continuous fun p : Circle × ℝ => H (ρ p.2) ζ₁ :=
      hHc.comp ((hρ.comp continuous_snd).prodMk continuous_const)
    exact ((h1.mul h2.inv).mul continuous_const).prodMk continuous_snd
  · rintro ⟨ζ, t⟩ ⟨ξ, u⟩ he
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 he
    exact Prod.ext ((hHb _).1 (mul_right_cancel (mul_right_cancel h1))) rfl
  · rintro ⟨ξ, t⟩
    obtain ⟨ζ, hζ⟩ := (hHb (ρ t)).2 (ξ * ζ₁⁻¹ * H (ρ t) ζ₁)
    exact ⟨(ζ, t), Prod.ext (by simp [hζ]) rfl⟩
  · simp [hρ0, hH1]
  · simp [hρ1, hH0, h₁]
  · simp

/-- Two arcs from the same point of a disc to the same point of a Jordan curve around it are
carried to each other by a homeomorphism that fixes the disc and the points off the inside. -/
theorem exists_homeomorph_tail (hJ : IsJordanCurve J) (hh : h '' closedBall 0 1 ⊆ inside J)
    (hm : ‖m‖ = 1) (hq : q ∈ J) (hs : IsArc s (h m) q)
    (hsJ : s ⊆ inside J \ h '' closedBall 0 1 ∪ {h m, q}) (hs' : IsArc s' (h m) q)
    (hsJ' : s' ⊆ inside J \ h '' closedBall 0 1 ∪ {h m, q}) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z ∉ inside J, g z = z) ∧ (∀ w, ‖w‖ ≤ 1 → g (h w) = h w) ∧
      g '' s = s' := by
  classical
  obtain ⟨G, hGc, hGi, hGA, hG0, hGJ, ζ₁, hζ₁, hGs⟩ := exists_tailCoordinates hJ hh hm hq hs hsJ
  obtain ⟨G', hGc', hGi', hGA', hG0', hGJ', ζ₂, hζ₂, hGs'⟩ :=
    exists_tailCoordinates hJ hh hm hq hs' hsJ'
  obtain rfl : ζ₁ = ζ₂ := Circle.coe_injective (hζ₁.trans hζ₂.symm)
  set A := cell J \ h '' ball 0 1 with hA
  have hAc : IsCompact A := hJ.isCompact_cell.diff (h.isOpenMap _ isOpen_ball)
  have hdisj : Disjoint (inside J) J := disjoint_inside J
  have hJA : J ⊆ A := fun z hz => ⟨Or.inr hz, fun hb =>
    hdisj.le_bot ⟨hh (image_mono ball_subset_closedBall hb), hz⟩⟩
  have hA0 : ∀ ζ : Circle, h ζ ∈ A := fun ζ =>
    ⟨Or.inl (hh (mem_image_of_mem h (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le))),
      fun hb => by
        obtain ⟨w, hw, e⟩ := hb
        rw [h.injective e] at hw
        exact (mem_ball_zero_iff.1 hw).ne (Circle.norm_coe ζ)⟩
  have hsub : ∀ {r : Set ℂ}, r ⊆ inside J \ h '' closedBall 0 1 ∪ {h m, q} → r ⊆ A := by
    intro r hr z hz
    rcases hr hz with h1 | rfl | rfl
    · exact ⟨Or.inl h1.1, fun h' => h1.2 (image_mono ball_subset_closedBall h')⟩
    · exact hζ₁ ▸ hA0 ζ₁
    · exact hJA hq
  -- the inverse coordinates
  set E := Function.invFunOn G A
  set E' := Function.invFunOn G' A
  have hE : ∀ {p : Circle × ℝ}, p.2 ∈ Icc (0 : ℝ) 1 → E p ∈ A ∧ G (E p) = p := fun {p} hp =>
    have hp' : p ∈ G '' A := hGA.ge ⟨mem_univ _, hp⟩
    ⟨Function.invFunOn_mem hp', Function.invFunOn_eq hp'⟩
  have hE' : ∀ {p : Circle × ℝ}, p.2 ∈ Icc (0 : ℝ) 1 → E' p ∈ A ∧ G' (E' p) = p := fun {p} hp =>
    have hp' : p ∈ G' '' A := hGA'.ge ⟨mem_univ _, hp⟩
    ⟨Function.invFunOn_mem hp', Function.invFunOn_eq hp'⟩
  have hEc : ContinuousOn E (univ ×ˢ Icc 0 1) := hGA ▸ continuousOn_invFunOn hAc hGc hGi
  have hEc' : ContinuousOn E' (univ ×ˢ Icc 0 1) := hGA' ▸ continuousOn_invFunOn hAc hGc' hGi'
  have hEG : ∀ {z}, z ∈ A → E (G z) = z := fun hz => hGi.leftInvOn_invFunOn hz
  have hEG' : ∀ {z}, z ∈ A → E' (G' z) = z := fun hz => hGi'.leftInvOn_invFunOn hz
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the comparison of the two coordinates along the outer curve
  have hEJ : ∀ ζ, E (ζ, 1) ∈ J := fun ζ => by
    obtain ⟨z, hz, e⟩ := hGJ.ge (⟨mem_univ _, rfl⟩ : (ζ, (1 : ℝ)) ∈ univ ×ˢ {(1 : ℝ)})
    rwa [← e, hEG (hJA hz)]
  set θ₀ : Circle → Circle := fun ζ => (G' (E (ζ, 1))).1 with hθ₀
  have hθ : ∀ ζ, G' (E (ζ, 1)) = (θ₀ ζ, 1) := fun ζ =>
    Prod.ext rfl (hGJ'.le (mem_image_of_mem G' (hEJ ζ))).2
  have hcyl : Continuous fun p : unitInterval × Circle => (G' (E (p.2, p.1))).1 :=
    continuous_fst.comp (hGc'.comp_continuous (hEc.comp_continuous (by fun_prop)
      fun p => ⟨mem_univ _, p.1.2⟩) fun p => (hE p.1.2).1)
  have hθc : Continuous θ₀ :=
    hcyl.comp (continuous_const (y := (1 : unitInterval)).prodMk continuous_id)
  have hθb : Function.Bijective θ₀ := by
    refine ⟨fun ζ ξ e => ?_, fun ξ => ?_⟩
    · have h1 : G' (E (ζ, 1)) = G' (E (ξ, 1)) := by rw [hθ, hθ, e]
      have h2 := congrArg G (hGi' (hJA (hEJ ζ)) (hJA (hEJ ξ)) h1)
      rw [(hE (p := (ζ, 1)) h01).2, (hE (p := (ξ, 1)) h01).2] at h2
      exact congrArg Prod.fst h2
    · obtain ⟨z, hz, e⟩ := hGJ'.ge (⟨mem_univ _, rfl⟩ : (ξ, (1 : ℝ)) ∈ univ ×ˢ {(1 : ℝ)})
      have h1 : G z = ((G z).1, 1) := Prod.ext rfl (hGJ.le (mem_image_of_mem G hz)).2
      refine ⟨(G z).1, ?_⟩
      simp only [hθ₀]
      rw [← h1, hEG (hJA hz), e]
  set θ : Circle ≃ₜ Circle := hθc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ₀ hθb)
  have hdeg : Circle.degree (θ : C(Circle, Circle)) = 1 := by
    rw [← Circle.degree_id]
    refine (Circle.degree_eq_of_homotopic ⟨⟨⟨_, hcyl⟩, fun ζ => ?_, fun ζ => rfl⟩⟩).symm
    change (G' (E (ζ, 0))).1 = ζ
    rw [← hG0, hEG (hA0 ζ), hG0']
  have hqG : ∀ {F : ℂ → Circle × ℝ} {r : Set ℂ}, q ∈ r → F '' r = {ζ₁} ×ˢ Icc 0 1 →
      F '' J = univ ×ˢ {1} → F q = (ζ₁, 1) := fun hqr h1 h2 =>
    Prod.ext (h1.le (mem_image_of_mem _ hqr)).1 (h2.le (mem_image_of_mem _ hq)).2
  have hfix : θ ζ₁ = ζ₁ := by
    change (G' (E (ζ₁, 1))).1 = ζ₁
    rw [← hqG hs.right_mem hGs hGJ, hEG (hJA hq), hqG hs'.right_mem hGs' hGJ']
  obtain ⟨Φ, hΦc, hΦb, hΦ2, hΦ0, hΦ1, hΦs⟩ := exists_cylinder_map θ hdeg hfix
  -- the map of the region
  have hΦG : ∀ {z}, z ∈ A → (Φ (G z)).2 ∈ Icc (0 : ℝ) 1 := fun {z} hz =>
    (hΦ2 _).symm ▸ (hGA.le (mem_image_of_mem G hz)).2
  have hFJ : ∀ z ∈ J, E' (Φ (G z)) = z := fun z hz => by
    have h1 : G z = ((G z).1, 1) := Prod.ext rfl (hGJ.le (mem_image_of_mem G hz)).2
    rw [h1, hΦ1, show θ (G z).1 = θ₀ (G z).1 from rfl, ← hθ, ← h1, hEG (hJA hz), hEG' (hJA hz)]
  have hF0 : ∀ ζ : Circle, E' (Φ (G (h ζ))) = h ζ := fun ζ => by
    rw [hG0, hΦ0, ← hG0', hEG' (hA0 ζ)]
  have hbd : ∀ w : ℂ, ‖w‖ ≤ 1 → h w ∈ A → E' (Φ (G (h w))) = h w := fun w hw hwA => by
    have h1 : ‖w‖ = 1 := hw.antisymm (not_lt.1 fun h1 =>
      hwA.2 (mem_image_of_mem h (mem_ball_zero_iff.2 h1)))
    exact hF0 ⟨w, mem_sphere_zero_iff_norm.2 h1⟩
  set g := A.piecewise (fun z => E' (Φ (G z))) id with hg
  have hgA : ∀ {z}, z ∈ A → g z = E' (Φ (G z)) := fun hz => piecewise_eq_of_mem _ _ _ hz
  have hgA' : ∀ {z}, z ∉ A → g z = z := fun hz => piecewise_eq_of_notMem _ _ _ hz
  have hgc : Continuous g := by
    refine continuous_piecewise (fun z hz => ?_) ?_ continuousOn_id
    · have hzA : z ∈ A := hAc.isClosed.frontier_subset hz
      rcases hzA.1 with h1 | h1
      · by_cases h2 : z ∈ h '' closedBall 0 1
        · obtain ⟨w, hw, rfl⟩ := h2
          exact hbd w (mem_closedBall_zero_iff.1 hw) hzA
        · refine absurd (mem_interior.2
            ⟨inside J \ h '' closedBall 0 1, fun x hx => ?_, ?_, h1, h2⟩) hz.2
          · exact ⟨Or.inl hx.1, fun h' => hx.2 (image_mono ball_subset_closedBall h')⟩
          · exact hJ.isOpen_inside.sdiff (h.isClosedMap _ isClosed_closedBall)
      · exact hFJ z h1
    · rw [hAc.isClosed.closure_eq]
      exact hEc'.comp (hΦc.comp_continuousOn hGc) fun z hz => ⟨mem_univ _, hΦG hz⟩
  have hgm : ∀ {z}, z ∈ A → g z ∈ A := fun hz => hgA hz ▸ (hE' (hΦG hz)).1
  have hgb : Function.Bijective g := by
    refine ⟨fun z w e => ?_, fun w => ?_⟩
    · by_cases hz : z ∈ A <;> by_cases hw : w ∈ A
      · rw [hgA hz, hgA hw] at e
        have h1 := congrArg G' e
        rw [(hE' (hΦG hz)).2, (hE' (hΦG hw)).2] at h1
        exact hGi hz hw (hΦb.1 h1)
      · exact absurd (hgA' hw ▸ e ▸ hgm hz) hw
      · exact absurd (hgA' hz ▸ e ▸ hgm hw) hz
      · rwa [hgA' hz, hgA' hw] at e
    · by_cases hw : w ∈ A
      · obtain ⟨p, hp⟩ := hΦb.2 (G' w)
        have hp2 : p.2 ∈ Icc (0 : ℝ) 1 := by
          rw [← hΦ2, hp]
          exact (hGA'.le (mem_image_of_mem G' hw)).2
        exact ⟨E p, by rw [hgA (hE hp2).1, (hE hp2).2, hp, hEG' hw]⟩
      · exact ⟨w, hgA' hw⟩
  refine ⟨(LowDimensionalTopology.isHomeomorph_of_forall_notMem hgc hgb hAc fun z hz =>
    hgA' hz).homeomorph g, fun z hz => ?_, fun w hw => ?_, ?_⟩
  · change g z = z
    by_cases hzA : z ∈ A
    · rw [hgA hzA, hFJ z (hzA.1.resolve_left hz)]
    · exact hgA' hzA
  · change g (h w) = h w
    by_cases hwA : h w ∈ A
    · rw [hgA hwA, hbd w hw hwA]
    · exact hgA' hwA
  · change g '' s = s'
    have h1 : Φ '' (G '' s) = G' '' s' := by
      rw [hGs, hGs']
      refine Subset.antisymm ?_ fun p hp => ⟨p, hp, ?_⟩
      · rintro _ ⟨⟨ζ, t⟩, ⟨rfl, ht⟩, rfl⟩
        rw [hΦs]
        exact ⟨rfl, ht⟩
      · obtain ⟨ζ, t⟩ := p
        obtain rfl : ζ = ζ₁ := hp.1
        exact hΦs t
    rw [image_congr fun z hz => hgA (hsub hsJ hz), ← image_image (fun p => E' (Φ p)) G,
      ← image_image E' Φ, h1, image_image, image_congr fun z hz => hEG' (hsub hsJ' hz), image_id']

/-- A homeomorphism of the plane that fixes the points far away is not a reflection of the unit
disc. -/
theorem false_of_eq_conj (T : ℂ ≃ₜ ℂ) {ρ : ℝ} (h1 : ∀ w, ‖w‖ ≤ 1 → T w = conj w)
    (hρ : ∀ w, ρ ≤ ‖w‖ → T w = w) : False := by
  set r : unitInterval → ℝ := fun t => 1 + t * (max ρ 1 - 1) with hr
  have hr1 : ∀ t, 1 ≤ r t := fun t => by
    have := mul_nonneg t.2.1 (sub_nonneg.2 (le_max_right ρ 1))
    simp only [hr]
    linarith
  have h0 : ∀ p : unitInterval × Circle, T (r p.1 * p.2) ≠ 0 := fun p e => by
    have h2 : (r p.1 : ℂ) * p.2 = 0 := T.injective (e.trans (by rw [h1 0 (by simp), map_zero]))
    have h3 := norm_ofReal_mul_circle (zero_le_one.trans (hr1 p.1)) p.2
    rw [h2, norm_zero] at h3
    linarith [hr1 p.1]
  have hc : Continuous fun p : unitInterval × Circle => T (r p.1 * p.2) := by fun_prop
  have key := Circle.degree_eq_of_homotopic (f := ⟨fun ζ => ζ ^ (-1 : ℤ), continuous_zpow _⟩)
    (g := ContinuousMap.id Circle) ⟨⟨⟨_, Circle.continuous_direction hc h0⟩, fun ζ => ?_,
      fun ζ => ?_⟩⟩
  · rw [Circle.degree_zpow, Circle.degree_id] at key
    norm_num at key
  · refine Circle.coe_injective ?_
    change T (r 0 * ζ) / ‖T (r 0 * ζ)‖ = _
    have e : (r 0 : ℂ) * ζ = ζ := by simp [hr]
    rw [e, h1 _ (Circle.norm_coe ζ).le, Complex.norm_conj, Circle.norm_coe, Complex.ofReal_one,
      div_one, ← Circle.coe_inv_eq_conj]
    exact congrArg _ (zpow_neg_one ζ).symm
  · refine Circle.coe_injective ?_
    change T (r 1 * ζ) / ‖T (r 1 * ζ)‖ = ζ
    have e : ‖(r 1 : ℂ) * ζ‖ = r 1 := norm_ofReal_mul_circle (zero_le_one.trans (hr1 1)) ζ
    rw [hρ _ (by rw [e]; simp [hr]), e, mul_div_cancel_left₀]
    exact Complex.ofReal_ne_zero.2 (by linarith [hr1 1])

/-- Two parametrised discs in the plane are turned the same way: a homeomorphism of the plane that
fixes the points far away carries one to the other. -/
def SameTurn (h h' : ℂ ≃ₜ ℂ) : Prop :=
  ∃ (g : ℂ ≃ₜ ℂ) (R : ℝ), (∀ z, R ≤ ‖z‖ → g z = z) ∧ ∀ w, ‖w‖ ≤ 1 → g (h w) = h' w

/-- Discs that are turned the same way do not correspond by a reflection. -/
theorem SameTurn.false_of_conj (ht : SameTurn h h') (H : ℂ ≃ₜ ℂ) {R : ℝ}
    (hR : ∀ z, R ≤ ‖z‖ → H z = z) (hH : ∀ w, ‖w‖ ≤ 1 → H (h w) = h' (conj w)) : False := by
  obtain ⟨g, R', hgR, hg⟩ := ht
  obtain ⟨ρ, hρ⟩ := (isBounded_image_homeomorph h'.symm
    (isBounded_closedBall (x := (0 : ℂ)) (r := max R R'))).subset_ball 0
  refine false_of_eq_conj (h'.trans (g.symm.trans (H.trans h'.symm))) (ρ := ρ) (fun w hw => ?_)
    fun w hw => ?_
  · simp only [Homeomorph.trans_apply]
    rw [← hg w hw, g.symm_apply_apply, hH w hw, h'.symm_apply_apply]
  · have h1 : max R R' ≤ ‖h' w‖ := by
      by_contra! h2
      have h3 := hρ ⟨h' w, mem_closedBall_zero_iff.2 h2.le, h'.symm_apply_apply w⟩
      exact (mem_ball_zero_iff.1 h3).not_ge hw
    have h2 : g.symm (h' w) = h' w :=
      g.symm_apply_eq.2 (hgR _ ((le_max_right _ _).trans h1)).symm
    simp only [Homeomorph.trans_apply]
    rw [h2, hR _ ((le_max_left _ _).trans h1), h'.symm_apply_apply]

/-- A disc inside a Jordan curve continues to an open plane inside the curve. -/
theorem exists_plane_of_image_subset (hJ : IsJordanCurve J) (hh : h '' closedBall 0 1 ⊆ inside J) :
    ∃ f : ℂ → ℂ, IsOpenEmbedding f ∧ (∀ w, ‖w‖ ≤ 1 → f w = h w) ∧ range f ⊆ inside J := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hJ.isOpen_inside.preimage h.continuous) (image_subset_iff.1 hh)
  rw [thickening_closedBall hδ zero_le_one] at hsub
  obtain ⟨σ, hσ, hσe, hσr⟩ := FurtherTheorems.MaximalMarkings.exists_isOpenEmbedding_ball
    (lt_add_of_pos_left 1 hδ)
  exact ⟨h ∘ σ, h.isOpenEmbedding.comp hσ,
    fun w hw => congrArg h (hσe (mem_closedBall_zero_iff.2 hw)),
    range_subset_iff.2 fun w => hsub (hσr (mem_range_self w))⟩

/-- **Discs with a tail may be moved.**  Two discs inside a Jordan curve that are turned the same
way, each joined by an arc from the same boundary point to the same point of the curve, correspond
by a homeomorphism that fixes the points off the inside. -/
theorem exists_homeomorph_disc_tail (hJ : IsJordanCurve J) (hh : h '' closedBall 0 1 ⊆ inside J)
    (hh' : h' '' closedBall 0 1 ⊆ inside J) (ht : SameTurn h h') (hm : ‖m‖ = 1) (hq : q ∈ J)
    (hs : IsArc s (h m) q) (hsJ : s ⊆ inside J \ h '' closedBall 0 1 ∪ {h m, q})
    (hs' : IsArc s' (h' m) q) (hsJ' : s' ⊆ inside J \ h' '' closedBall 0 1 ∪ {h' m, q}) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z ∉ inside J, g z = z) ∧ (∀ w, ‖w‖ ≤ 1 → g (h w) = h' w) ∧
      g '' s = s' := by
  obtain ⟨f, hf, hfh, hfJ⟩ := exists_plane_of_image_subset hJ hh
  obtain ⟨f', hf', hfh', hfJ'⟩ := exists_plane_of_image_subset hJ hh'
  obtain ⟨H, r, hH, hr, hHf⟩ := LowDimensionalTopology.exists_isMovedWithin_disc hJ.isOpen_inside
    hJ.isConnected_inside.isPreconnected (fun x _ => Surface.isPlanarAt_complex x) hf hf' hfJ hfJ'
  have hHJ : ∀ z ∉ inside J, H z = z := fun z hz => hH.apply_eq hz
  obtain rfl : r = id := hr.resolve_right fun hr => by
    subst hr
    obtain ⟨R, hR⟩ := (isBounded_inside hJ.isCompact).subset_ball 0
    refine ht.false_of_conj H (R := R) (fun z hz => hHJ z fun h1 =>
      (mem_ball_zero_iff.1 (hR h1)).not_ge hz) fun w hw => ?_
    rw [← hfh w hw, hHf w hw, hfh' _ (by rwa [Complex.norm_conj])]
  have hHh : ∀ w, ‖w‖ ≤ 1 → H (h w) = h' w := fun w hw => by
    rw [← hfh w hw, hHf w hw, id, hfh' w hw]
  have hqJ : q ∉ inside J := fun h1 => (disjoint_inside J).le_bot ⟨h1, hq⟩
  have hHs := hs.image H.continuous.continuousOn H.injective.injOn
  rw [hHh m hm.le, hHJ q hqJ] at hHs
  obtain ⟨g, hgJ, hgh, hgs⟩ := exists_homeomorph_tail hJ hh' hm hq hHs (by
    rintro _ ⟨z, hz, rfl⟩
    rcases hsJ hz with h1 | rfl | rfl
    · refine Or.inl ⟨hH.mapsTo h1.1, ?_⟩
      rintro ⟨w, hw, e⟩
      rw [← hHh w (mem_closedBall_zero_iff.1 hw)] at e
      exact h1.2 ⟨w, hw, H.injective e⟩
    · exact Or.inr (Or.inl (hHh m hm.le))
    · exact Or.inr (Or.inr (hHJ z hqJ))) hs' hsJ'
  exact ⟨H.trans g, fun z hz => by rw [Homeomorph.trans_apply, hHJ z hz, hgJ z hz],
    fun w hw => by rw [Homeomorph.trans_apply, hHh w hw, hgh w hw],
    by rw [← hgs, image_image]; rfl⟩

end RefinedNotions
