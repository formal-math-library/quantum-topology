/-
The regular zeros of a function in a disc are finitely many arcs and circles.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Mathlib.Analysis.Complex.Isometry

/-!
# Regular zeros in a disc

The regular zeros of a smooth function in a closed disc, when the function does not change along
the radii near the rim, are finitely many disjoint arcs with exactly their ends on the rim and
circles off the rim: lifted to the sphere over the disc they are finitely many circles, each cut
by the equator where they meet it.

## Main results

* `SkeinStructure.Guts.exists_arcs_of_regular`: the arcs and circles.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Guts

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The projection of space to the plane of the first two coordinates. -/
private def shadow : E3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 0) + Complex.I • Complex.ofRealCLM.comp
      (EuclideanSpace.proj 1)

private theorem shadow_re (x : E3) : (shadow x).re = x 0 := by simp [shadow]

private theorem shadow_im (x : E3) : (shadow x).im = x 1 := by simp [shadow]

private theorem norm_sq_eq (x : E3) : ‖x‖ ^ 2 = ‖shadow x‖ ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply,
    shadow_re, shadow_im]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The point of the unit sphere over a point of the disc, above or below. -/
private def lift (σ : ℝ) (z : ℂ) : E3 :=
  WithLp.toLp 2 ![z.re, z.im, σ * √(1 - ‖z‖ ^ 2)]

private theorem shadow_lift (σ : ℝ) (z : ℂ) : shadow (lift σ z) = z :=
  Complex.ext (by simp [shadow_re, lift]) (by simp [shadow_im, lift])

private theorem lift_two (σ : ℝ) (z : ℂ) : lift σ z 2 = σ * √(1 - ‖z‖ ^ 2) := by simp [lift]

private theorem continuous_lift (σ : ℝ) : Continuous (lift σ) := by
  unfold lift
  fun_prop

private theorem eq_of_shadow {x y : E3} (h : shadow x = shadow y) (h2 : x 2 = y 2) : x = y := by
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  rw [shadow_re, shadow_re] at h0
  rw [shadow_im, shadow_im] at h1
  ext i
  fin_cases i <;> assumption

private theorem norm_lift {σ : ℝ} (hσ : σ ^ 2 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖lift σ z‖ = 1 := by
  have h := norm_sq_eq (lift σ z)
  rw [shadow_lift, lift_two, mul_pow, hσ, one_mul,
    Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg _)).2 hz)), add_sub_cancel] at h
  exact (sq_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg (lift σ z)])

/-- **Arcs and circles of regular zeros.** -/
theorem exists_arcs_of_regular {Z : Set (closedBall (0 : ℂ) 1)} (hZ : IsClosed Z) {O : Set ℂ}
    (hO : IsOpen O) {F : ℂ → ℝ} (hF : ContDiffOn ℝ ∞ F O) (hZO : ∀ z ∈ Z, (z : ℂ) ∈ O)
    (hiff : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ O → (z ∈ Z ↔ F z = 0)) {η : ℝ} (hη : 0 < η)
    (hrad : ∀ x ∈ O, |‖x‖ - 1| < η → fderiv ℝ F x x = 0)
    (hreg : ∀ z ∈ Z, fderiv ℝ F z ≠ 0) :
    ∃ (a b : ℕ) (α : Fin a → C(unitInterval, closedBall (0 : ℂ) 1))
      (γ : Fin b → C(Circle, closedBall (0 : ℂ) 1)),
      (∀ j, IsEmbedding (α j)) ∧ (∀ j, IsEmbedding (γ j)) ∧
      Pairwise (fun j j' => Disjoint (range (α j)) (range (α j'))) ∧
      Pairwise (fun j j' => Disjoint (range (γ j)) (range (γ j'))) ∧
      (∀ j j', Disjoint (range (α j)) (range (γ j'))) ∧
      (∀ j s, ‖((α j s : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) ∧
      (∀ j u, ‖((γ j u : closedBall (0 : ℂ) 1) : ℂ)‖ < 1) ∧
      Z = (⋃ j, range (α j)) ∪ ⋃ j, range (γ j) := by
  classical
  have hdF := fun x (hx : x ∈ O) => (hF.differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds hx)
  -- the lift of the zeros to the sphere is a space with arcs
  let W : TopologicalSpace.Opens E3 := ⟨shadow ⁻¹' O, hO.preimage shadow.continuous⟩
  let Φ : W → ℝ × ℝ := fun x => (F (shadow x), ‖(x : E3)‖ ^ 2 - 1)
  set C : Set E3 := {x | shadow x ∈ O ∧ F (shadow x) = 0 ∧ ‖x‖ = 1} with hCdef
  have hshadow_le : ∀ x : E3, ‖x‖ = 1 → ‖shadow x‖ ≤ 1 := fun x hx => by
    have := norm_sq_eq x
    rw [hx, one_pow] at this
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg (x 2)])
  have hCZ : ∀ x ∈ C, ∃ z ∈ Z, (z : ℂ) = shadow x := fun x hx =>
    ⟨⟨shadow x, mem_closedBall_zero_iff.2 (hshadow_le x hx.2.2)⟩, (hiff _ hx.1).2 hx.2.1, rfl⟩
  have hliftC : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ z ∈ Z, lift σ (z : ℂ) ∈ C := fun σ hσ z hz =>
    ⟨by rw [shadow_lift]; exact hZO z hz, by rw [shadow_lift]; exact (hiff z (hZO z hz)).1 hz,
      norm_lift hσ (mem_closedBall_zero_iff.1 z.2)⟩
  have hregC : ∀ x : W, Φ x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) Φ x) := by
    rintro ⟨x, hxO⟩ hx
    simp only [Φ, Prod.mk_eq_zero] at hx
    have hn : ‖x‖ = 1 :=
      (sq_eq_one_iff.1 (by linarith [hx.2])).resolve_right (by linarith [norm_nonneg x])
    obtain ⟨z, hzZ, hzx⟩ := hCZ x ⟨hxO, hx.1, hn⟩
    set L : E3 →L[ℝ] ℝ × ℝ :=
      ((fderiv ℝ F (shadow x)).comp shadow).prod (2 • innerSL ℝ x)
    have hD : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) Φ ⟨x, hxO⟩ = L := by
      have hd : HasFDerivAt (fun y : E3 => (F (shadow y), ‖y‖ ^ 2 - 1)) L x :=
        ((hdF _ hxO).hasFDerivAt.comp x shadow.hasFDerivAt).prodMk
          ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1)
      have hv : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : W → E3) ⟨x, hxO⟩ :=
        (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
      rw [show Φ = (fun y : E3 => (F (shadow y), ‖y‖ ^ 2 - 1)) ∘ (Subtype.val : W → E3) from rfl,
        mfderiv_comp (⟨x, hxO⟩ : W) hd.hasMFDerivAt.mdifferentiableAt hv, hd.hasMFDerivAt.mfderiv,
        Canon.mfderiv_opens_val]
      rfl
    rw [hD]
    obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ F (z : ℂ) u ≠ 0 := by
      by_contra! h
      exact hreg z hzZ (ContinuousLinearMap.ext h)
    rw [hzx] at hu
    obtain ⟨v, hv1, hv2⟩ : ∃ v, fderiv ℝ F (shadow x) (shadow v) = 0 ∧ inner ℝ x v ≠ 0 := by
      rcases eq_or_ne (x 2) 0 with h2 | h2
      · refine ⟨x, hrad _ hxO ?_, by rw [real_inner_self_eq_norm_sq, hn]; norm_num⟩
        have := norm_sq_eq x
        rw [hn, h2] at this
        rw [(sq_eq_one_iff.1 (show ‖shadow x‖ ^ 2 = 1 by linarith)).resolve_right
          (by linarith [norm_nonneg (shadow x)])]
        simpa using hη
      · refine ⟨EuclideanSpace.single 2 1, ?_, by
          simpa [EuclideanSpace.inner_single_right] using h2⟩
        rw [show shadow (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 from
          Complex.ext (by simp [shadow_re]) (by simp [shadow_im]), map_zero]
    set w : E3 := WithLp.toLp 2 ![u.re, u.im, 0]
    have hw : shadow w = u := Complex.ext (by simp [shadow_re, w]) (by simp [shadow_im, w])
    rintro ⟨p, q⟩
    set c := p / fderiv ℝ F (shadow x) u
    refine ⟨c • w + ((q / 2 - inner ℝ x (c • w)) / inner ℝ x v) • v, Prod.ext ?_ ?_⟩
    · show fderiv ℝ F (shadow x) (shadow (_ + _)) = p
      simp only [map_add, map_smul, hw, hv1, smul_eq_mul, mul_zero, add_zero, c]
      exact div_mul_cancel₀ p hu
    · show (2 • innerSL ℝ x) (_ + _) = q
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_add_right,
        real_inner_smul_right, div_mul_cancel₀ _ hv2, nsmul_eq_mul, Nat.cast_ofNat]
      ring
  have hΦs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ Φ := fun x =>
    ((((hF.contDiffAt (hO.mem_nhds x.2)).comp (x : E3) shadow.contDiff.contDiffAt).prodMk
      ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt).contMDiffAt).comp x
      (contMDiff_subtype_val x)
  let eC : {x : W | Φ x = 0} ≃ₜ C :=
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Prod.fst x.2, by
        have h2 : ‖(x.1 : E3)‖ ^ 2 - 1 = 0 := congrArg Prod.snd x.2
        exact (sq_eq_one_iff.1 (by linarith)).resolve_right (by linarith [norm_nonneg (x.1 : E3)])⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, Prod.ext x.2.2.1 (by simp [Φ, x.2.2.2])⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hA : Canon.HasArcs C := (Canon.hasArcs_zeros_of_surjective hΦs hregC).of_homeomorph eC
  have hcd : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hlc : ∀ σ, Continuous fun z : closedBall (0 : ℂ) 1 => lift σ (z : ℂ) := fun σ =>
    (continuous_lift σ).comp continuous_subtype_val
  have hCU : C = (fun z : closedBall (0 : ℂ) 1 => lift 1 (z : ℂ)) '' Z ∪
      (fun z : closedBall (0 : ℂ) 1 => lift (-1) (z : ℂ)) '' Z := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset
        (image_subset_iff.2 (hliftC 1 (by norm_num)))
      (image_subset_iff.2 (hliftC (-1) (by norm_num))))
    obtain ⟨z, hz, hzx⟩ := hCZ x hx
    have h2 : √(1 - ‖(z : ℂ)‖ ^ 2) = |x 2| := by
      have := norm_sq_eq x
      rw [hx.2.2, one_pow, ← hzx] at this
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    rcases le_total 0 (x 2) with h | h
    · exact .inl ⟨z, hz, eq_of_shadow (by rw [shadow_lift, hzx])
        (by rw [lift_two, h2, abs_of_nonneg h, one_mul])⟩
    · exact .inr ⟨z, hz, eq_of_shadow (by rw [shadow_lift, hzx])
        (by rw [lift_two, h2, abs_of_nonpos h]; ring)⟩
  have hCc : IsCompact C := hCU ▸ (hZ.isCompact.image (hlc 1)).union (hZ.isCompact.image (hlc _))
  -- its upper half
  set U : Set E3 := C ∩ {x | 0 ≤ x 2} with hUdef
  have hcoord : Continuous fun x : E3 => x 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hUc : IsCompact U := hCc.inter_right (isClosed_le continuous_const hcoord)
  have hUZ : U = (fun z : closedBall (0 : ℂ) 1 => lift 1 (z : ℂ)) '' Z := by
    refine Subset.antisymm (fun x hx => ?_) (image_subset_iff.2 fun z hz =>
      ⟨hliftC 1 (by norm_num) z hz, by simp [lift_two]⟩)
    obtain ⟨z, hz, hzx⟩ := hCZ x hx.1
    have := norm_sq_eq x
    rw [hx.1.2.2, one_pow, ← hzx] at this
    refine ⟨z, hz, eq_of_shadow (by rw [shadow_lift, hzx]) ?_⟩
    rw [lift_two, one_mul, show 1 - ‖(z : ℂ)‖ ^ 2 = x 2 ^ 2 by linarith,
      Real.sqrt_sq (show 0 ≤ x 2 from hx.2)]
  have hrim : ∀ x ∈ C, ‖shadow x‖ = 1 ↔ x 2 = 0 := fun x hx => by
    have := norm_sq_eq x
    rw [hx.2.2, one_pow] at this
    exact ⟨fun h => by rw [h] at this; exact sq_eq_zero_iff.1 (by linarith), fun h => by
      rw [h] at this
      exact (sq_eq_one_iff.1 (by linarith)).resolve_right (by linarith [norm_nonneg (shadow x)])⟩
  -- the equator is crossed along the radii
  have hseg : ∀ x ∈ C, x 2 = 0 → ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∀ σ : ℝ, σ ^ 2 = 1 →
      ∀ r ∈ Icc (1 - ε) 1, lift σ (r • shadow x) ∈ C := by
    intro x hx hx0
    have hq : ‖shadow x‖ = 1 := (hrim x hx).2 hx0
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hx.1)
    set ε := min (min (ε₀ / 2) (η / 2)) (1 / 2)
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, (min_le_right _ _).trans (by norm_num), fun σ hσ r hr => ?_⟩
    have hεs := min_le_left (min (ε₀ / 2) (η / 2)) (1 / 2)
    have hεa := hεs.trans (min_le_left _ _)
    have hεb := hεs.trans (min_le_right _ _)
    have hr0 : 0 ≤ r := by have := min_le_right (min (ε₀ / 2) (η / 2)) (1 / 2); linarith [hr.1]
    have hin : ∀ s ∈ Icc (1 - ε) 1, s • shadow x ∈ O ∧ |‖s • shadow x‖ - 1| < η := by
      intro s hs
      have hs0 : 0 ≤ s := by have := min_le_right (min (ε₀ / 2) (η / 2)) (1 / 2); linarith [hs.1]
      refine ⟨hball ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, show s • shadow x - shadow x = (s - 1) • shadow x by module,
          norm_smul, hq, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith [hs.2])]
        linarith [hs.1]
      · rw [norm_smul, hq, mul_one, Real.norm_eq_abs, abs_of_nonneg hs0,
          abs_of_nonpos (by linarith [hs.2])]
        linarith [hs.1]
    have hconst : ∀ s ∈ Icc (1 - ε) 1, HasDerivWithinAt (fun s : ℝ => F (s • shadow x)) 0
        (Icc (1 - ε) 1) s := by
      intro s hs
      obtain ⟨hsO, hsη⟩ := hin s hs
      have h0 := hrad _ hsO hsη
      rw [map_smul] at h0
      have hs0 : 0 < s := by
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s by
          have := min_le_right (min (ε₀ / 2) (η / 2)) (1 / 2); linarith [hs.1]) with h | h
        · linarith [hs.1, min_le_right (min (ε₀ / 2) (η / 2)) (1 / 2)]
        · exact h
      refine (((hdF _ hsO).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).smul_const (shadow x))).congr_deriv ?_).hasDerivWithinAt
      rw [one_smul]
      exact (mul_eq_zero.1 h0).resolve_left hs0.ne'
    have hFr : F (r • shadow x) = F ((1 : ℝ) • shadow x) := by
      have h := (convex_Icc (1 - ε) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        hconst (fun _ _ => by simp) (show (1 : ℝ) ∈ _ from ⟨by linarith, le_rfl⟩) hr
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
      exact h
    refine ⟨by rw [shadow_lift]; exact (hin r hr).1, ?_, norm_lift hσ ?_⟩
    · rw [shadow_lift, hFr, one_smul]
      exact hx.2.1
    · rw [norm_smul, hq, mul_one, Real.norm_of_nonneg hr0]
      exact hr.2
  have := isCompact_iff_compactSpace.1 hCc
  have := hA.locallyConnectedSpace
  have hUcl : ∀ x ∈ U, IsClosed (connectedComponentIn U x) := fun x hx => by
    rw [connectedComponentIn_eq_image hx]
    exact hUc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  -- a set of the upper half open in `C` and connected lies in one component of the upper half
  have hnbhd : ∀ x ∈ U, 0 < x 2 → ∃ O' : Set E3, IsOpen O' ∧ x ∈ O' ∧
      O' ∩ C ⊆ connectedComponentIn U x := by
    intro x hx hx2
    obtain ⟨V, hV, hVo, hxV, hVc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› (⟨x, hx.1⟩ : C)
        {y : C | 0 < (y : E3) 2} ((isOpen_lt continuous_const
          (hcoord.comp continuous_subtype_val)).mem_nhds hx2)
    obtain ⟨O', hO', rfl⟩ := hVo
    refine ⟨O', hO', hxV, ?_⟩
    rw [inter_comm, ← Subtype.image_preimage_coe C O']
    refine (hVc.image _
        continuous_subtype_val.continuousOn).isPreconnected.subset_connectedComponentIn
      ⟨⟨x, hx.1⟩, hxV, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, show (0 : ℝ) ≤ (y : E3) 2 from le_of_lt (hV hy : 0 < (y : E3) 2)⟩
  -- a component of the upper half reaching the equator is an arc between two of its points
  have harc : ∀ p ∈ U, p 2 = 0 → ∃ f : C(unitInterval, E3), Injective f ∧
      range f = connectedComponentIn U p ∧ ∀ s, (f s) 2 = 0 ↔ s = 0 ∨ s = 1 := by
    intro p hp hp0
    obtain ⟨ε, hε, hε1, hlift⟩ := hseg p hp.1 hp0
    have hq : ‖shadow p‖ = 1 := (hrim p hp.1).2 hp0
    set K := connectedComponentIn U p with hK
    have hKU : K ⊆ U := connectedComponentIn_subset _ _
    have hpK : p ∈ K := mem_connectedComponentIn hp
    set ℓ := lift (-1) ((1 - ε / 2) • shadow p) with hℓdef
    have hnr : ∀ r : ℝ, 0 ≤ r → ‖r • shadow p‖ = r := fun r hr => by
      rw [norm_smul, hq, mul_one, Real.norm_of_nonneg hr]
    have hℓ2 : ℓ 2 < 0 := by
      rw [hℓdef, lift_two, hnr _ (by linarith)]
      have : 0 < √(1 - (1 - ε / 2) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
      linarith
    have hsegm : ∀ σ : ℝ, σ ^ 2 = 1 →
        IsPreconnected ((fun r : ℝ => lift σ (r • shadow p)) '' Icc (1 - ε) 1) ∧
        p ∈ (fun r : ℝ => lift σ (r • shadow p)) '' Icc (1 - ε) 1 := fun σ hσ =>
      ⟨isPreconnected_Icc.image _ ((continuous_lift σ).comp
        (continuous_id.smul continuous_const)).continuousOn,
        1, ⟨by linarith, le_rfl⟩, eq_of_shadow (by rw [shadow_lift, one_smul])
          (by rw [lift_two, hnr 1 zero_le_one, hp0]; simp)⟩
    obtain ⟨γ, hγi, hγr⟩ := Canon.exists_circle_range_eq hCc hA hp.1
    have hℓγ : ℓ ∈ range γ := by
      rw [hγr]
      refine (hsegm (-1) (by norm_num)).1.subset_connectedComponentIn (hsegm (-1) (by norm_num)).2
        (show _ ⊆ C from image_subset_iff.2 fun r hr => hlift _ (by norm_num) r hr)
            ⟨1 - ε / 2, ?_, rfl⟩
      exact ⟨by linarith, by linarith⟩
    have hKγ : K ⊆ range γ := hγr ▸ isPreconnected_connectedComponentIn.subset_connectedComponentIn
      hpK (hKU.trans inter_subset_left)
    obtain ⟨cl, hcl⟩ := hℓγ
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective cl
    let φ := OpenPartialHomeomorph.univBall (θ + Real.pi) Real.pi
    have hφs : ∀ s, s ∈ φ.source := fun s => by simp [φ]
    have hφI : ∀ s, φ s ∈ Ioo θ (θ + 2 * Real.pi) := fun s => by
      have h := φ.map_source (hφs s)
      rw [OpenPartialHomeomorph.univBall_target _ Real.pi_pos, mem_ball, Real.dist_eq, abs_lt] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hinjexp : InjOn Circle.exp (Ico θ (θ + 2 * Real.pi)) :=
      Circle.exp_injOn_Ico (by linarith)
    have hγC : ∀ c, γ c ∈ C := fun c =>
      connectedComponentIn_subset C p (hγr ▸ mem_range_self c)
    let G : ℝ → C := fun s => ⟨γ (Circle.exp (φ s)), hγC _⟩
    have hφc : Continuous fun s => φ s := φ.continuousOn.comp_continuous continuous_id hφs
    have hGe : IsOpenEmbedding G := hA.isOpenEmbedding (by fun_prop) fun s s' h => by
      have := hγi (congrArg Subtype.val h)
      exact φ.injOn (hφs s) (hφs s')
        (hinjexp (Ioo_subset_Ico_self (hφI s)) (Ioo_subset_Ico_self (hφI s')) this)
    have hKG : K ⊆ (Subtype.val ∘ G) '' univ := by
      intro x hx
      obtain ⟨c, rfl⟩ := hKγ hx
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Ico θ (θ + 2 * Real.pi), Circle.exp u = c := by
        obtain ⟨u, rfl⟩ := Circle.exp_surjective c
        exact ⟨toIcoMod Real.two_pi_pos θ u, toIcoMod_mem_Ico _ _ _, by
          rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq]⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · exact absurd ((hKU hx).2 : 0 ≤ (γ (Circle.exp θ)) 2) (by rw [hcl]; exact hℓ2.not_ge)
      obtain ⟨s, -, hs⟩ : u ∈ φ '' φ.source := by
        rw [φ.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ Real.pi_pos,
          mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [hu.2]⟩
      exact ⟨s, trivial, congrArg (fun v => γ (Circle.exp v)) hs⟩
    have he : IsEmbedding (Subtype.val ∘ G) := IsEmbedding.subtypeVal.comp hGe.isEmbedding
    set J : Set ℝ := (Subtype.val ∘ G) ⁻¹' K
    have hJK : (Subtype.val ∘ G) '' J = K := by
      rw [image_preimage_eq_inter_range, ← image_univ, inter_eq_left.2 hKG]
    have hKc : IsCompact K := hUc.of_isClosed_subset (hUcl p hp) hKU
    have hJc : IsCompact J := by rw [he.isInducing.isCompact_iff, hJK]; exact hKc
    have hJp : IsPreconnected J := by
      rw [← he.isInducing.isPreconnected_image, hJK]
      exact isPreconnected_connectedComponentIn
    have hJne : J.Nonempty :=
      let ⟨s, _, hs⟩ := hKG hpK
      ⟨s, show (Subtype.val ∘ G) s ∈ K from hs.symm ▸ hpK⟩
    obtain ⟨a, b, hJ⟩ : ∃ a b, J = Icc a b :=
      ⟨sInf J, sSup J, eq_Icc_of_connected_compact ⟨hJne, hJp⟩ hJc⟩
    have hab : a < b := by
      obtain ⟨hpre, hpm⟩ := hsegm 1 (by norm_num)
      have hsub := hpre.subset_connectedComponentIn hpm (show _ ⊆ U from
        image_subset_iff.2 fun r hr => ⟨hlift 1 (by norm_num) r hr, by simp [lift_two]⟩)
      have hq' : lift 1 ((1 - ε / 2) • shadow p) ∈ K :=
        hsub ⟨1 - ε / 2, ⟨by linarith, by linarith⟩, rfl⟩
      obtain ⟨u, -, hu⟩ := hKG hq'
      obtain ⟨v, -, hv⟩ := hKG hpK
      have hu' : u ∈ J := show (Subtype.val ∘ G) u ∈ K from hu.symm ▸ hq'
      have hv' : v ∈ J := show (Subtype.val ∘ G) v ∈ K from hv.symm ▸ hpK
      rw [hJ] at hu' hv'
      by_contra hba
      have huv : u = v := le_antisymm (by linarith [hu'.2, hv'.1]) (by linarith [hv'.2, hu'.1])
      rw [huv, hv] at hu
      have h' := congrArg shadow hu
      rw [shadow_lift] at h'
      have := congrArg (‖·‖) h'
      simp only [hq, hnr _ (show (0 : ℝ) ≤ 1 - ε / 2 by linarith)] at this
      linarith
    refine ⟨⟨fun s => (Subtype.val ∘ G) (a + (b - a) * s), by fun_prop⟩, fun s s' h => ?_, ?_,
      fun s => ?_⟩
    · exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hab.ne')
        (add_left_cancel (he.injective h)))
    · rw [← hJK, hJ]
      ext x
      refine ⟨fun ⟨s, hs⟩ => ⟨a + (b - a) * s, ⟨?_, ?_⟩, hs⟩, fun ⟨u, hu, hx⟩ =>
        ⟨⟨(u - a) / (b - a), div_nonneg (sub_nonneg.2 hu.1) (sub_nonneg.2 hab.le),
          (div_le_one (sub_pos.2 hab)).2 (by linarith [hu.2])⟩, ?_⟩⟩
      · nlinarith [s.2.1]
      · nlinarith [s.2.2]
      · show (Subtype.val ∘ G) (a + (b - a) * ((u - a) / (b - a))) = x
        rw [mul_div_cancel₀ _ (sub_ne_zero.2 hab.ne'), add_sub_cancel, hx]
    · show (Subtype.val ∘ G) (a + (b - a) * s) 2 = 0 ↔ _
      set u := a + (b - a) * (s : ℝ) with hu
      have huJ : u ∈ J := hJ ▸ ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
      have huU : (Subtype.val ∘ G) u ∈ U := hKU huJ
      have hopen : IsOpen (G '' Ioo a b) := hGe.isOpenMap _ isOpen_Ioo
      obtain ⟨O₁, hO₁, hO₁eq⟩ := hopen
      constructor
      · intro h0
        by_contra hs
        rw [not_or] at hs
        have h0s : (0 : ℝ) < s := unitInterval.pos_iff_ne_zero.2 hs.1
        have hs1 : (s : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hs.2
        have huI : u ∈ Ioo a b := ⟨by nlinarith, by nlinarith⟩
        have hxO : (Subtype.val ∘ G) u ∈ O₁ :=
          show G u ∈ Subtype.val ⁻¹' O₁ from hO₁eq ▸ mem_image_of_mem G huI
        obtain ⟨ε', hε', hε'1, hlift'⟩ := hseg _ huU.1 h0
        have hnr' : ∀ r : ℝ, 0 ≤ r → ‖r • shadow ((Subtype.val ∘ G) u)‖ = r := fun r hr => by
          rw [norm_smul, (hrim _ huU.1).2 h0, mul_one, Real.norm_of_nonneg hr]
        have hlim : Continuous fun r : ℝ => lift (-1) (r • shadow ((Subtype.val ∘ G) u)) :=
          (continuous_lift _).comp (continuous_id.smul continuous_const)
        have h1 : lift (-1) ((1 : ℝ) • shadow ((Subtype.val ∘ G) u)) = (Subtype.val ∘ G) u :=
          eq_of_shadow (by rw [shadow_lift, one_smul])
            (by rw [lift_two, hnr' 1 zero_le_one, h0]; simp)
        obtain ⟨δ, hδ, hδb⟩ :=
          Metric.mem_nhds_iff.1 ((hO₁.preimage hlim).mem_nhds
              (show lift (-1) _ ∈ O₁ from h1.symm ▸ hxO))
        set r := 1 - min (δ / 2) (ε' / 2) with hr
        have hm : 0 < min (δ / 2) (ε' / 2) := by positivity
        have hrO : lift (-1) (r • shadow ((Subtype.val ∘ G) u)) ∈ O₁ := hδb (by
          rw [mem_ball, Real.dist_eq, hr, abs_lt]
          exact ⟨by linarith [min_le_left (δ / 2) (ε' / 2)], by linarith⟩)
        have hrC := hlift' (-1) (by norm_num) r
          ⟨by linarith [min_le_right (δ / 2) (ε' / 2)], by linarith⟩
        obtain ⟨w, hw, hwe⟩ : (⟨_, hrC⟩ : C) ∈ G '' Ioo a b := hO₁eq ▸ hrO
        have hwU : (Subtype.val ∘ G) w ∈ U :=
          hKU (show w ∈ J from hJ ▸ Ioo_subset_Icc_self hw)
        rw [show (Subtype.val ∘ G) w = lift (-1) (r • shadow ((Subtype.val ∘ G) u)) from
          congrArg Subtype.val hwe] at hwU
        have hneg : lift (-1) (r • shadow ((Subtype.val ∘ G) u)) 2 < 0 := by
          rw [lift_two, hnr' r (by linarith [min_le_right (δ / 2) (ε' / 2), hε'1, hr])]
          have hr0 : 0 ≤ r := by linarith [min_le_right (δ / 2) (ε' / 2), hε'1, hr]
          have : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by nlinarith)
          linarith
        exact absurd hwU.2 hneg.not_ge
      · intro hs
        by_contra h0
        obtain ⟨O', hO', hxO', hO'K⟩ := hnbhd _ huU (lt_of_le_of_ne huU.2 (Ne.symm h0))
        obtain ⟨δ, hδ, hδG⟩ := Metric.mem_nhds_iff.1 ((hO'.preimage he.continuous).mem_nhds hxO')
        have hcomp : connectedComponentIn U ((Subtype.val ∘ G) u) = K :=
          (connectedComponentIn_eq huJ).symm
        have hsub : ball u δ ⊆ J := fun w hw =>
          show (Subtype.val ∘ G) w ∈ K from hcomp ▸ hO'K ⟨hδG hw, (G w).2⟩
        rcases hs with rfl | rfl
        · have h := hsub (show u - δ / 2 ∈ ball u δ by
            rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          rw [hJ] at h
          simp [hu] at h
          linarith [h.1]
        · have h := hsub (show u + δ / 2 ∈ ball u δ by
            rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          rw [hJ] at h
          simp [hu] at h
          linarith [h.2]
  -- a component of the upper half off the equator is a circle
  have hcirc : ∀ x ∈ U, (∀ y ∈ connectedComponentIn U x, y 2 ≠ 0) →
      connectedComponentIn U x = connectedComponentIn C x := by
    intro x hx hne
    refine (connectedComponentIn_mono _ inter_subset_left).antisymm ?_
    set K := connectedComponentIn U x
    set S := connectedComponentIn C x
    have hKU : K ⊆ U := connectedComponentIn_subset _ _
    have hopen : ∀ y ∈ K, ∃ O' : Set E3, IsOpen O' ∧ y ∈ O' ∧ O' ∩ C ⊆ K := fun y hy => by
      obtain ⟨O', h1, h2, h3⟩ := hnbhd y (hKU hy) (lt_of_le_of_ne (hKU hy).2 (Ne.symm (hne y hy)))
      refine ⟨O', h1, h2, ?_⟩
      rwa [← connectedComponentIn_eq hy] at h3
    choose O' hO' hyO hOK using hopen
    intro y hy
    by_contra hyK
    have hKcl : IsClosed K := hUcl x hx
    obtain ⟨w, hwS, hw₁, hw₂⟩ := isPreconnected_connectedComponentIn (⋃ (y) (h : y ∈ K), O' y h) Kᶜ
      (isOpen_iUnion fun y => isOpen_iUnion fun h => hO' y h) hKcl.isOpen_compl
      (fun w hw => by
        by_cases hwK : w ∈ K
        · exact .inl (mem_iUnion₂.2 ⟨w, hwK, hyO w hwK⟩)
        · exact .inr hwK)
      ⟨x, mem_connectedComponentIn hx.1,
        mem_iUnion₂.2 ⟨x, mem_connectedComponentIn hx, hyO x (mem_connectedComponentIn hx)⟩⟩
      ⟨y, hy, hyK⟩
    obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 hw₁
    exact hw₂ (hOK v hv ⟨hwv, connectedComponentIn_subset C x hwS⟩)
  -- finitely many components
  have hfinC : (connectedComponentIn C '' C).Finite :=
      Canon.finite_image_connectedComponentIn hCc hA
  have hfinR : {x ∈ U | x 2 = 0}.Finite := by
    have himg : (shadow '' {x ∈ U | x 2 = 0}).Finite := by
      refine ((hUc.inter_right (isClosed_eq hcoord continuous_const)).image
          shadow.continuous).finite
        (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
      rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
      have hq : ‖shadow x‖ = 1 := (hrim x hx.1).2 hx0
      set Ψ : ℂ → ℝ × ℝ := fun w => (F w, ‖w‖ ^ 2)
      set L : ℂ →L[ℝ] ℝ × ℝ := (fderiv ℝ F (shadow x)).prod (2 • innerSL ℝ (shadow x)) with hL
      have hΨ : HasFDerivAt Ψ L (shadow x) :=
        (hdF _ hx.1.1).hasFDerivAt.prodMk (hasStrictFDerivAt_norm_sq (shadow x)).hasFDerivAt
      obtain ⟨z, hzZ, hzx⟩ := hCZ x hx.1
      have h0 := hrad _ hx.1.1 (by rw [hq, sub_self, abs_zero]; exact hη)
      have hd : fderiv ℝ F (shadow x) (Complex.I * shadow x) ≠ 0 := fun hi => by
        refine hreg z hzZ (hzx.symm ▸ ContinuousLinearMap.ext fun w => ?_)
        have hw : w = (inner ℝ (shadow x) w) • shadow x +
            (inner ℝ (Complex.I * shadow x) w) • (Complex.I * shadow x) := by
          have h1 : (shadow x).re * (shadow x).re + (shadow x).im * (shadow x).im = 1 := by
            rw [← Complex.normSq_apply, ← Complex.sq_norm, hq, one_pow]
          apply Complex.ext <;> simp [Complex.inner] <;> [linear_combination (-w.re) * h1;
            linear_combination (-w.im) * h1]
        rw [hw, map_add, map_smul, map_smul, h0, hi, smul_zero, smul_zero, add_zero]
        rfl
      have hker : LinearMap.ker (L : ℂ →ₗ[ℝ] ℝ × ℝ) = ⊥ := LinearMap.ker_eq_bot'.2 fun w hw => by
        have hw1 : fderiv ℝ F (shadow x) w = 0 := congrArg Prod.fst hw
        have hw2 : 2 * inner ℝ (shadow x) w = (0 : ℝ) := by
          simpa [hL] using congrArg Prod.snd hw
        have h1 : (shadow x).re * (shadow x).re + (shadow x).im * (shadow x).im = 1 := by
          rw [← Complex.normSq_apply, ← Complex.sq_norm, hq, one_pow]
        have hw3 : w = (inner ℝ (Complex.I * shadow x) w) • (Complex.I * shadow x) := by
          have h3 : w.re * (shadow x).re + w.im * (shadow x).im = 0 := by
            simpa [Complex.inner] using hw2
          apply Complex.ext <;> simp [Complex.inner] <;>
            [linear_combination (-w.re) * h1 + (shadow x).re * h3;
            linear_combination (-w.im) * h1 + (shadow x).im * h3]
        rw [hw3, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hd] at hw1
        rw [hw3, hw1, zero_smul]
      obtain ⟨c, -, hc⟩ := (L : ℂ →ₗ[ℝ] ℝ × ℝ).exists_antilipschitzWith hker
      have hev := hΨ.eventually_ne (c := Ψ (shadow x))
        ⟨c, hc⟩
      rw [inf_principal_eq_bot]
      filter_upwards [hev] with w hw
      rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      refine hw (Prod.ext (hy.1.2.1.trans hx.1.2.1.symm) ?_)
      show ‖shadow y‖ ^ 2 = ‖shadow x‖ ^ 2
      rw [(hrim y hy.1).2 hy0, hq]
    refine himg.of_finite_image fun x hx y hy h => ?_
    exact eq_of_shadow h (hx.2.trans hy.2.symm)
  set 𝒜 : Set (Set E3) := connectedComponentIn U '' {x ∈ U | x 2 = 0}
  set 𝒞 : Set (Set E3) :=
    connectedComponentIn U '' {x ∈ U | ∀ y ∈ connectedComponentIn U x, y 2 ≠ 0}
  have h𝒞fin : 𝒞.Finite := hfinC.subset <| by
    rintro _ ⟨x, ⟨hx, hne⟩, rfl⟩
    exact ⟨x, hx.1, (hcirc x hx hne).symm⟩
  obtain ⟨a, eA, heA⟩ : ∃ (a : ℕ) (eA : Fin a → Set E3), Injective eA ∧ range eA = 𝒜 :=
    (hfinR.image _).fin_param.imp fun a => fun ⟨e, he⟩ => ⟨e, he⟩
  obtain ⟨b, eC', heC'⟩ : ∃ (b : ℕ) (eC' : Fin b → Set E3), Injective eC' ∧ range eC' = 𝒞 :=
    h𝒞fin.fin_param.imp fun a => fun ⟨e, he⟩ => ⟨e, he⟩
  have hAj : ∀ j, ∃ f : C(unitInterval, E3), Injective f ∧ range f = eA j ∧
      ∀ s, (f s) 2 = 0 ↔ s = 0 ∨ s = 1 := fun j => by
    obtain ⟨x, hx, he⟩ := (heA.2 ▸ mem_range_self j : eA j ∈ 𝒜)
    exact he ▸ harc x hx.1 hx.2
  choose f hfi hfr hfe using hAj
  have hCj : ∀ j, ∃ g : C(Circle, E3), Injective g ∧ range g = eC' j ∧ ∀ u, (g u) 2 ≠ 0 :=
      fun j => by
    obtain ⟨x, ⟨hx, hne⟩, he⟩ := (heC'.2 ▸ mem_range_self j : eC' j ∈ 𝒞)
    obtain ⟨g, hgi, hgr⟩ := Canon.exists_circle_range_eq hCc hA hx.1
    rw [← hcirc x hx hne] at hgr
    exact ⟨g, hgi, he ▸ hgr, fun u => hne _ (hgr ▸ mem_range_self u)⟩
  choose g hgi hgr hge using hCj
  have hsub : ∀ {K : Set E3}, K ∈ 𝒜 ∪ 𝒞 → K ⊆ U := by
    rintro K (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;> exact connectedComponentIn_subset _ _
  have hfU : ∀ j s, f j s ∈ U := fun j s =>
    hsub (.inl (heA.2 ▸ mem_range_self j)) (hfr j ▸ mem_range_self s)
  have hgU : ∀ j u, g j u ∈ U := fun j u =>
    hsub (.inr (heC'.2 ▸ mem_range_self j)) (hgr j ▸ mem_range_self u)
  have hproj : ∀ x ∈ U, shadow x ∈ closedBall (0 : ℂ) 1 := fun x hx =>
    mem_closedBall_zero_iff.2 (hshadow_le x hx.1.2.2)
  have hinj : ∀ x ∈ U, ∀ y ∈ U, shadow x = shadow y → x = y := fun x hx y hy h => by
    refine eq_of_shadow h ?_
    have h1 := norm_sq_eq x
    have h2 := norm_sq_eq y
    rw [hx.1.2.2] at h1
    rw [hy.1.2.2, ← h] at h2
    exact (sq_eq_sq₀ hx.2 hy.2).1 (by linarith)
  have hsame : ∀ {K K' : Set E3}, K ∈ 𝒜 ∪ 𝒞 → K' ∈ 𝒜 ∪ 𝒞 → ∀ x ∈ K, x ∈ K' → K = K' := by
    intro K K' hK hK' x hx hx'
    have hc : ∀ {K : Set E3}, K ∈ 𝒜 ∪ 𝒞 → x ∈ K → K = connectedComponentIn U x := by
      rintro K (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) hx <;> exact connectedComponentIn_eq hx
    rw [hc hK hx, hc hK' hx']
  refine ⟨a, b, fun j => ⟨fun s => ⟨shadow (f j s), hproj _ (hfU j s)⟩, by fun_prop⟩,
    fun j => ⟨fun u => ⟨shadow (g j u), hproj _ (hgU j u)⟩, by fun_prop⟩, fun j => ?_, fun j => ?_,
    fun j j' hjj => ?_, fun j j' hjj => ?_, fun j j' => ?_, fun j s => ?_, fun j u => ?_, ?_⟩
  · exact ((ContinuousMap.continuous _).isClosedEmbedding fun s s' h =>
      hfi j (hinj _ (hfU j s) _ (hfU j s') (congrArg Subtype.val h))).isEmbedding
  · exact ((ContinuousMap.continuous _).isClosedEmbedding fun s s' h =>
      hgi j (hinj _ (hgU j s) _ (hgU j s') (congrArg Subtype.val h))).isEmbedding
  · show Disjoint (range _) (range _)
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨s', h⟩
    have := hinj _ (hfU j' s') _ (hfU j s) (congrArg Subtype.val h)
    exact hjj (heA.1 (hsame (.inl (heA.2 ▸ mem_range_self j)) (.inl (heA.2 ▸ mem_range_self j'))
      (f j s) (hfr j ▸ mem_range_self s) (this ▸ hfr j' ▸ mem_range_self s')))
  · show Disjoint (range _) (range _)
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨s', h⟩
    have := hinj _ (hgU j' s') _ (hgU j s) (congrArg Subtype.val h)
    exact hjj (heC'.1 (hsame (.inr (heC'.2 ▸ mem_range_self j)) (.inr (heC'.2 ▸ mem_range_self j'))
      (g j s) (hgr j ▸ mem_range_self s) (this ▸ hgr j' ▸ mem_range_self s')))
  · show Disjoint (range _) (range _)
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨u, h⟩
    have := hinj _ (hgU j' u) _ (hfU j s) (congrArg Subtype.val h)
    have hK := hsame (.inl (heA.2 ▸ mem_range_self j)) (.inr (heC'.2 ▸ mem_range_self j'))
      (f j s) (hfr j ▸ mem_range_self s) (this ▸ hgr j' ▸ mem_range_self u)
    obtain ⟨u', hu'⟩ : f j 0 ∈ range (g j') := hgr j' ▸ hK ▸ hfr j ▸ mem_range_self 0
    exact hge j' u' (hu' ▸ (hfe j 0).2 (.inl rfl))
  · show ‖shadow (f j s)‖ = 1 ↔ _
    rw [hrim _ (hfU j s).1, hfe]
  · show ‖shadow (g j u)‖ < 1
    exact (hshadow_le _ (hgU j u).1.2.2).lt_of_ne fun h => hge j u ((hrim _ (hgU j u).1).1 h)
  · ext z
    refine ⟨fun hz => ?_, ?_⟩
    · have hxU : lift 1 (z : ℂ) ∈ U := hUZ ▸ mem_image_of_mem _ hz
      by_cases h : ∀ y ∈ connectedComponentIn U (lift 1 (z : ℂ)), y 2 ≠ 0
      · obtain ⟨j, hj⟩ : connectedComponentIn U (lift 1 (z : ℂ)) ∈ range eC' :=
          heC'.2 ▸ mem_image_of_mem _ (show _ ∈ {x ∈ U | _} from ⟨hxU, h⟩)
        obtain ⟨u, hu⟩ : lift 1 (z : ℂ) ∈ range (g j) :=
          hgr j ▸ hj ▸ mem_connectedComponentIn hxU
        exact .inr (mem_iUnion.2 ⟨j, u, Subtype.ext ((congrArg shadow hu).trans (shadow_lift _ _))⟩)
      · push Not at h
        obtain ⟨y, hy, hy0⟩ := h
        obtain ⟨j, hj⟩ : connectedComponentIn U y ∈ range eA :=
          heA.2 ▸ mem_image_of_mem _ ⟨connectedComponentIn_subset _ _ hy, hy0⟩
        obtain ⟨s, hs⟩ : lift 1 (z : ℂ) ∈ range (f j) :=
          hfr j ▸ hj ▸ connectedComponentIn_eq hy ▸ mem_connectedComponentIn hxU
        exact .inl (mem_iUnion.2 ⟨j, s, Subtype.ext ((congrArg shadow hs).trans (shadow_lift _ _))⟩)
    · rintro (hz | hz) <;> obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hz
      · exact (hiff _ (hfU j s).1.1).2 (hfU j s).1.2.1
      · exact (hiff _ (hgU j s).1.1).2 (hgU j s).1.2.1

end SkeinStructure.Guts

end
