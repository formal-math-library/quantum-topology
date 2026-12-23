/-
A tube of a meridian link and the fold of the 3-sphere into the handlebody cut along the discs.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.LinkingMatrix
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.DiscTube
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.MeridianDiscs
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.SlabFold

/-!
# Tubes of meridian links

Every meridian link has tubes in each neighbourhood of the Heegaard surface that give the framing of
the link and are standard in coordinates about the discs of its components.

## Main result

* `ComparisonTheorems.SkeinHermitianForm.exists_meridianTube`
-/

open Set Metric Function Topology Canon.Chartwise WaldhausenSphere WRT Knot
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- Thin rings about a circle of a chart lie in every neighbourhood of the circle. -/
theorem exists_ring_subset {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hr : sphere (0 : ℂ) 1 ×ˢ {0} ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ p : ℂ × ℝ, |‖p.1‖ - 1| < δ → |p.2| < δ → p ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ :=
    ((isCompact_sphere (0 : ℂ) 1).prod isCompact_singleton).exists_thickening_subset_open hU hr
  refine ⟨min δ 1, by positivity, fun p h1 h2 => hsub (mem_thickening_iff.2 ?_)⟩
  have h3 : ‖p.1‖ ≠ 0 := fun h0 => by
    rw [h0] at h1
    have := min_le_right δ 1
    norm_num at h1
  refine ⟨(‖p.1‖⁻¹ • p.1, 0), ⟨by simp [h3], rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_0_eq_abs]
  refine ⟨?_, h2.trans_le (min_le_left _ _)⟩
  rw [show p.1 - ‖p.1‖⁻¹ • p.1 = (1 - ‖p.1‖⁻¹) • p.1 by rw [sub_smul, one_smul], norm_smul,
    Real.norm_eq_abs, ← abs_norm p.1, ← abs_mul, abs_norm, sub_mul, one_mul, inv_mul_cancel₀ h3]
  exact h1.trans_le (min_le_left _ _)

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- **Tubes of meridian links.**  A meridian link has a tube in each neighbourhood of the Heegaard
surface that gives its framing and is standard in coordinates about the discs of the components, and
the rest of the sphere folds into what these discs leave of the handlebody. -/
theorem exists_meridianTube {s : HeegaardSplitting oF g}
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g}
    (hL : IsMeridianLink s L) {W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hW : IsOpen W)
    (hsW : ∀ x, s.bicollar (x, 0) ∈ W) :
    ∃ K B c ε θ, ∃ (u : Fin g → ℝ → ℂ) (T : Tube L.toLink),
      IsSlabFold (s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
        (s.lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ K B c ε θ ∧
      (∀ i, Continuous (u i)) ∧ (∀ i t, ‖u i t‖ = 1) ∧
      (∀ i t t', u i t = u i t' ↔ Complex.exp (t * Complex.I) = Complex.exp (t' * Complex.I)) ∧
      T.PreservesOrientation s.orientation ∧ L.IsFramedBy T ∧ (∀ i p, T i p ∈ W) ∧
      (∀ i (t r : ℝ), T i (t, (r : ℂ)) ∈ range fun x => s.bicollar (x, 0)) ∧
      (∀ i (t φ : ℝ), T i (t, Complex.exp (φ * Complex.I) / 2) =
        c i ((1 + ε * Real.sin φ) • u i t, ε * Real.cos φ)) ∧
      (∀ i, ∀ q ∈ discBox ε, (‖q.1‖ - 1) ^ 2 + q.2 ^ 2 < ε ^ 2 →
        c i q ∈ T i '' (univ ×ˢ ball 0 (1 / 2))) ∧
      ∀ x ∉ s.upper, x ∉ s.lower → (∀ i, x ∉ T i '' (univ ×ˢ ball 0 (1 / 2))) → x ∈ B := by
  obtain ⟨h, D, e, hh, hup, hlow, hrim, hconn, hcard⟩ := exists_meridianDiscs hL
  subst e
  have hrim' : ∀ i, (fun z : ℂ => D.chart i (z, 0)) '' sphere 0 1 = range (L.toLink i) := hrim
  have hsurf : ∀ i, range (L.toLink i) ⊆ range fun x => s.bicollar (x, 0) := by
    obtain ⟨γ, T, -, -, hγ⟩ := hL
    exact fun i => (hγ i).1 ▸ image_subset_range _ _
  -- a common thickness
  have hring : ∀ i, ∃ δ > (0 : ℝ), ∀ p : ℂ × ℝ, |‖p.1‖ - 1| < δ → |p.2| < δ →
      p ∈ (D.chart i).source ∩ D.chart i ⁻¹' W := fun i => by
    refine exists_ring_subset ((D.chart i).isOpen_inter_preimage hW) fun p hp =>
      ⟨(D.isMeridianChart i).disc_subset ⟨sphere_subset_closedBall hp.1, hp.2⟩, ?_⟩
    obtain ⟨x, hx⟩ := hsurf i (hrim' i ▸ mem_image_of_mem _ hp.1)
    rw [mem_preimage, show p = (p.1, 0) from Prod.ext rfl hp.2]
    exact hx ▸ hsW x
  choose η hη hηW using hring
  obtain ⟨τ, hτ, hτ1, hτh, hτη⟩ : ∃ τ > (0 : ℝ), τ < 1 ∧ (∀ i, τ ≤ D.height i) ∧ ∀ i, τ < η i := by
    obtain ⟨τ, hτ, h1⟩ := Pi.exists_forall_pos_add_lt (x := 0)
      (y := fun i => min (D.height i) (η i)) fun i => lt_min (D.height_pos i) (hη i)
    refine ⟨min τ (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun i => ?_,
      fun i => ?_⟩
    · have h2 := h1 i
      simp only [Pi.zero_apply, zero_add] at h2
      exact ((min_le_left _ _).trans h2.le).trans (min_le_left _ _)
    · have h2 := h1 i
      simp only [Pi.zero_apply, zero_add] at h2
      exact ((min_le_left _ _).trans_lt h2).trans_le (min_le_right _ _)
  -- the tube
  have hslab : ∀ i, ∀ p ∈ closedBall (0 : ℂ) (1 + τ) ×ˢ Icc (-τ) τ, p ∈ slab (D.height i) :=
    fun i => slab_subset_slab (hτh i)
  obtain ⟨u, T₀, hu, hu1, huexp, hus, hT₀⟩ := exists_rimTube L.toLink D.chart
    (fun i => (D.isMeridianChart i).contMDiffOn) (fun i => (D.isMeridianChart i).contMDiffOn_symm)
    hτ hτ1 (fun i p hp => D.slab_subset i (hslab i p hp))
    (fun i j p hp q hq he => D.chart_eq (hslab i p hp) (hslab j q hq) he) hrim'
  obtain ⟨δ, T, hδ, hTo, hT⟩ := exists_preservesOrientation_reflect T₀ s.orientation
  set S : ℝ := (τ ^ 2)⁻¹ with hSd
  have hS : 0 < S := by positivity
  set ε : ℝ := (√(4 + S))⁻¹ with hεd
  have hε : 0 < ε := by positivity
  have hε2 : ε ^ 2 = (4 + S)⁻¹ := by rw [hεd, inv_pow, Real.sq_sqrt (by linarith)]
  have hετ : ε < τ := by
    refine lt_of_pow_lt_pow_left₀ 2 hτ.le ?_
    rw [hε2, inv_lt_comm₀ (by linarith) (by positivity)]
    linarith
  have hTe : ∀ i t w, T i (t, w) = D.chart i ((1 + (radialShrink S w).im) • u i t,
      δ i * (radialShrink S w).re) := fun i t w => by
    rw [hT, hT₀, rimMap, radialShrink_reflect (hδ i)]
  let D' : DiscSystem h := D.withHeights (fun _ => ε) (fun _ => hε) fun i => hετ.le.trans (hτh i)
  obtain ⟨K, θ, hθ⟩ := exists_isSlabFold s.orientation hh D' hconn hcard hε (hετ.trans hτ1)
    (fun _ => rfl) hδ
  have hH : {x | 0 ≤ h x} = (s.upper : Set _)ᶜ := Set.ext hup
  have hV : {x | h x ≤ 0} = (s.lower : Set _)ᶜ := Set.ext hlow
  rw [hH, hV] at hθ
  -- the points inside the tube of radius one half
  have hin : ∀ i, ∀ q : ℂ × ℝ, (‖q.1‖ - 1) ^ 2 + q.2 ^ 2 < ε ^ 2 →
      D.chart i (q.1, δ i * q.2) ∈ T i '' (univ ×ˢ ball 0 (1 / 2)) := by
    intro i q hq
    have hε1 : ε ^ 2 < 1 := by nlinarith
    obtain ⟨w, hw, hwq⟩ := exists_radialShrink_eq (S := S) (z := ⟨q.2, ‖q.1‖ - 1⟩) (by
      have h1 := hq
      rw [hε2, ← one_div, lt_div_iff₀ (by linarith)] at h1
      rw [Complex.normSq_apply]
      linarith)
    have h0 : 0 < ‖q.1‖ := by
      by_contra h0
      nlinarith [norm_nonneg q.1, sq_nonneg q.2]
    obtain ⟨t, ht⟩ := hus i (‖q.1‖⁻¹ • q.1) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])
    refine ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, ?_⟩
    rw [hTe, hwq, ht, add_sub_cancel, smul_inv_smul₀ h0.ne']
  -- the bands on the Heegaard surface
  have hband : ∀ i (t r : ℝ), T i (t, (r : ℂ)) ∈ range fun x => s.bicollar (x, 0) := by
    intro i t r
    have h1 : (radialShrink S r).im = 0 := by
      rw [radialShrink, Complex.smul_im, Complex.ofReal_im, smul_zero]
    have h2 := hTe i t r
    rw [h1, add_zero, one_smul] at h2
    have h3 : h (T i (t, (r : ℂ))) = 0 := by
      rw [h2]
      refine ((D.isMeridianChart i).eq_zero_iff _ (hηW i _ ?_ ?_).1).2 (hu1 i t)
      · simp [hu1, hη]
      · rw [abs_mul, hδ, one_mul]
        exact ((Complex.abs_re_le_norm _).trans_lt (norm_radialShrink_lt hτ _)).trans (hτη i)
    have h4 : T i (t, (r : ℂ)) ∈ ((s.lower : Set _) ∪ s.upper)ᶜ := fun h5 =>
      h5.elim ((hlow _).1 h3.le) ((hup _).1 h3.ge)
    rw [← s.image_zero] at h4
    obtain ⟨⟨x, y⟩, ⟨-, hy⟩, hxy⟩ := h4
    exact ⟨x, by rw [← hxy, show y = 0 from hy]⟩
  refine ⟨K, cutSide D', fun i p => D.chart i (p.1, δ i * p.2), ε, θ, u, T, hθ,
    fun i => (hu i).continuous, hu1, huexp, hTo, ?_, fun i p => ?_, hband, fun i t φ => ?_,
    fun i q _ hq => hin i q hq, fun x hxu hxl hx => ?_⟩
  · obtain ⟨γ, T₁, hγ, -, hγ'⟩ := id hL
    have h1 := hL.linkingMatrix_eq_zero
    have h2 := IsMeridianLink.linkingMatrix_eq_zero (s := s)
      (L := ⟨L.toLink, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩)
      ⟨γ, T, hγ, fun i => rfl, fun i => ⟨(hγ' i).1, fun t r _ => hband i t r⟩⟩
    intro i
    have h3 := congrFun (congrFun h1 i) i
    have h4 := congrFun (congrFun h2 i) i
    simp only [Link.linkingMatrix, Matrix.of_apply, if_true, Matrix.zero_apply] at h3 h4
    exact h4.trans h3.symm
  · have h1 := norm_radialShrink_lt hτ p.2
    have h2 := one_add_im_radialShrink_pos hτ hτ1 p.2
    rw [← Prod.mk.eta (p := p), hTe]
    refine (hηW i _ ?_ ?_).2
    · rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg h2.le, add_sub_cancel_left]
      exact ((Complex.abs_im_le_norm _).trans_lt h1).trans (hτη i)
    · rw [abs_mul, hδ, one_mul]
      exact ((Complex.abs_re_le_norm _).trans_lt h1).trans (hτη i)
  · rw [hTe, radialShrink_half_exp, ← hεd, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · refine ⟨(hup x).2 hxu, fun (i : Fin D.card) p hp (hp2 : |p.2| < ε) hpx => hx i ?_⟩
    have hp' : p ∈ slab (D'.height i) := ⟨closedBall_subset_closedBall
      (by linarith [D'.height_pos i]) (mem_closedBall_zero_iff.2 hp), abs_le.1 hp2.le⟩
    have h0 : h x = 0 := le_antisymm ((hlow x).2 hxl) ((hup x).2 hxu)
    have hp1 : ‖p.1‖ = 1 := ((D'.isMeridianChart i).eq_zero_iff p (D'.slab_subset i hp')).1
      (hpx ▸ h0)
    have h1 : D.chart i (p.1, δ i * (δ i * p.2)) ∈ _ := hin i (p.1, δ i * p.2) (by
      rw [hp1, sub_self, zero_pow two_ne_zero, zero_add, sq_lt_sq, abs_mul, hδ, one_mul,
        abs_of_pos hε]
      exact hp2)
    rwa [← mul_assoc, ← abs_mul_abs_self, hδ, one_mul, one_mul,
      show D.chart i (p.1, p.2) = x from hpx] at h1

end ComparisonTheorems.SkeinHermitianForm
