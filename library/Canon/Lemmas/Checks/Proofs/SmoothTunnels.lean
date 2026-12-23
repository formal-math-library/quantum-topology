/-
Smooth arcs attached to a knot have a regular neighbourhood in normal form.
-/
import Canon.Lemmas.Checks.Tunnels.OuterChart
import Canon.Lemmas.Checks.Tunnels.RadialTube
import Canon.Lemmas.Knot.ThinTube
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Links2.Proofs.SkeinCategory.FieldAlong
import Canon.Lemmas.Manifold3.TunnelFilling.NormalForm
import Canon.Manifold3.TunnelNumber

/-!
# Smooth tunnels

The regular neighbourhoods in the definition of the tunnel number are in a normal form: the arcs are
straight inside a tube around the knot.  This is no condition on smooth arcs: disjoint embedded arcs
which meet a knot exactly in their end points and are not tangent to it there have such a
neighbourhood.

## Main definitions and results

* `Checks.Tunnels.IsArcSystem`: smooth arcs attached to a knot.
* `Checks.Tunnels.IsSmoothSystem`: smooth arcs attached to a knot which are not tangent to it.
* `Checks.Tunnels.IsSmoothSystem.exists_tunnelCharts`: a tube in which they are radial, and charts
  about their parts outside it.
* `Checks.Tunnels.IsSmoothSystem.exists_isTunnelNeighbourhood`: the neighbourhood.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

open Manifold3.TunnelFilling

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points of a thinner tube are those with a small disc coordinate. -/
theorem apply_mem_closedTube_scale_iff (T : Knot.Tube K) {ε : ℝ} (hε : 0 < ε) {s : ℝ} {w : ℂ} :
    T 0 (s, w) ∈ (T.scale ε hε.ne').closedTube ↔ ‖w‖ ≤ ε := by
  have h : T 0 (s, w) = T.scale ε hε.ne' 0 (s, (ε : ℂ)⁻¹ * w) := by
    rw [T.scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hε.ne')]
  rw [h, Knot.Tube.apply_mem_closedTube_iff, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hε.le, inv_mul_le_one₀ hε]

/-- A curve which moves outwards on the radius of a meridian disc leaves a thinner tube. -/
theorem leaves_closedTube_scale (T : Knot.Tube K) {ε : ℝ} (hε : 0 < ε) {a : ℝ} {γ : ℝ → M}
    {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hf' : 0 < f') (hf0 : f 0 = ε)
    (hγ : ∀ᶠ s in 𝓝 (0 : ℝ), γ s = T 0 (a, (f s : ℂ))) :
    Leaves (T.scale ε hε.ne').closedTube γ := by
  obtain ⟨Φ, hΦa, hΦ⟩ := T.isLocalDiffeomorphAt_self 0 (a, (ε : ℂ))
  have hTΦ : ∀ x ∈ Φ.target, T 0 (Φ.symm x) = x := fun x hx =>
    (hΦ (Φ.toPartialEquiv.map_target hx)).trans (Φ.toPartialEquiv.right_inv hx)
  have hΦT : ∀ p ∈ Φ.source, Φ.symm (T 0 p) = p := fun p hp => by
    rw [hΦ hp]
    exact Φ.toPartialEquiv.left_inv hp
  have hγ0 : γ 0 = T 0 (a, (ε : ℂ)) := hf0 ▸ hγ.self_of_nhds
  set F : M → ℝ := fun x => ‖(Φ.symm x).2‖ ^ 2 - ε ^ 2
  have hev : F ∘ γ =ᶠ[𝓝 0] fun s => f s ^ 2 - ε ^ 2 := by
    have hc : ContinuousAt (fun s => ((a, (f s : ℂ)) : ℝ × ℂ)) 0 :=
      continuousAt_const.prodMk (Complex.continuous_ofReal.continuousAt.comp hf.continuousAt)
    filter_upwards [hγ, hc (Φ.open_source.mem_nhds (show (a, (f 0 : ℂ)) ∈ Φ.source by rwa [hf0]))]
      with s hs hs'
    rw [comp_apply, hs]
    simp only [F]
    rw [hΦT _ hs', Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨Φ.target, F, Φ.open_target, ?_, (((contDiff_norm_sq ℝ).comp contDiff_snd).sub
    contDiff_const).contMDiff.comp_contMDiffOn Φ.symm.contMDiffOn, ?_, ?_, fun x hx => ?_⟩
  · rw [hγ0, hΦ hΦa]
    exact Φ.map_source hΦa
  · exact hev.self_of_nhds.trans (sub_eq_zero.2 (by rw [hf0]))
  · rw [hev.deriv_eq, ((hf.fun_pow 2).sub_const (ε ^ 2)).deriv, hf0]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    positivity
  · conv_lhs => rw [← hTΦ x hx]
    exact (apply_mem_closedTube_scale_iff T hε).trans
      ((pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).symm.trans sub_nonpos.symm)

/-- **The chart of one tunnel.**  An arc which begins and ends with radii of a tube has a chart
about its part outside a thinner tube. -/
theorem exists_tunnelChart [T2Space M] [SigmaCompactSpace M] (T : Knot.Tube K) {τ : ℝ → M}
    (hτ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ τ)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) τ s (1 : ℝ) ≠ 0) (hinj : InjOn τ (Icc 0 1))
    {a b δ ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ : δ ≤ 1 / 2)
    (h₀ : ∀ u ∈ Icc (0 : ℝ) δ, T 0 (a, (u : ℂ)) = τ u)
    (h₁ : ∀ u ∈ Icc (0 : ℝ) δ, T 0 (b, (u : ℂ)) = τ (1 - u))
    (hout : Disjoint (τ '' Icc δ (1 - δ)) (T.scale ε hε.ne').closedTube) {O : Set M}
    (hO : IsOpen O) (hτO : MapsTo τ (Icc 0 1) O) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Injective φ ∧
      range φ ⊆ O ∧ φ ⁻¹' (T.scale ε hε.ne').closedTube = {q | 1 ≤ |q 2|} ∧
      φ '' {q | q 0 = 0 ∧ q 1 = 0 ∧ |q 2| ≤ 1} = τ '' Icc ε (1 - ε) := by
  have hc : 0 < 1 - 2 * ε := by linarith
  set f : ℝ → ℝ := fun s => ε + (1 - 2 * ε) * s
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hfd : ∀ s, HasDerivAt f (1 - 2 * ε) s := fun s =>
    (((hasDerivAt_id s).const_mul (1 - 2 * ε)).const_add ε).congr_deriv (mul_one _)
  have hfm : ∀ s ∈ Icc (-(ε / (1 - 2 * ε))) (1 + ε / (1 - 2 * ε)), f s ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    have h1 : (1 - 2 * ε) * (ε / (1 - 2 * ε)) = ε := mul_div_cancel₀ ε hc.ne'
    constructor <;> simp only [f] <;> nlinarith [hs.1, hs.2]
  have hf0 : f 0 = ε := by simp [f]
  have hfδ : ∀ᶠ s in 𝓝 (0 : ℝ), f s ∈ Icc (0 : ℝ) δ :=
    hf.continuous.continuousAt (Icc_mem_nhds (hf0 ▸ hε) (hf0 ▸ hεδ))
  have hvel : ∀ s ∈ Icc (-(ε / (1 - 2 * ε))) (1 + ε / (1 - 2 * ε)),
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (τ ∘ f) s (1 : ℝ) ≠ 0 := fun s hs h => hd (f s) (hfm s hs) (by
    rw [mfderiv_comp s (hτ.mdifferentiableAt (by simp)) (hfd s).differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, (hfd s).hasFDerivAt.fderiv] at h
    have h1 : (1 : ℝ) • (1 - 2 * ε) = (1 - 2 * ε) • (1 : ℝ) := by simp
    exact (smul_eq_zero.1 ((map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) τ (f s)) (1 - 2 * ε) (1 : ℝ)).symm.trans
      ((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) τ (f s)) h1).symm.trans h))).resolve_left hc.ne')
  have hoff : ∀ s ∈ Ioo (0 : ℝ) 1, (τ ∘ f) s ∉ (T.scale ε hε.ne').closedTube := fun s hs => by
    have h0 : ε < f s := by simp only [f]; nlinarith [hs.1]
    have h1 : f s < 1 - ε := by simp only [f]; nlinarith [hs.2]
    rw [comp_apply]
    rcases le_total (f s) δ with h | h
    · rw [← h₀ _ ⟨by linarith, h⟩, apply_mem_closedTube_scale_iff T hε, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact h0.not_ge
    rcases le_total (1 - δ) (f s) with h' | h'
    · rw [show f s = 1 - (1 - f s) by ring, ← h₁ _ ⟨by linarith, by linarith⟩,
        apply_mem_closedTube_scale_iff T hε, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · exact disjoint_left.1 hout (mem_image_of_mem τ ⟨h, h'⟩)
  obtain ⟨φ, hφ, hφi, hφO, hφS, hφa⟩ := exists_outerChart (S := (T.scale ε hε.ne').closedTube)
    (γ := τ ∘ f) (T.scale ε hε.ne').isCompact_closedTube.isClosed (hτ.comp hf.contMDiff) hvel
    (hinj.comp (fun x _ y _ h => mul_left_cancel₀ hc.ne' (add_left_cancel h)) hfm)
    (neg_lt_zero.2 (by positivity)) (lt_add_of_pos_right 1 (by positivity)) hO
    (fun s hs => hτO (hfm s hs)) hoff
    (leaves_closedTube_scale T hε (hfd 0) hc hf0 (hfδ.mono fun s hs => (h₀ _ hs).symm))
    (leaves_closedTube_scale T hε (hfd 0) hc hf0 (hfδ.mono fun s hs => by
      rw [h₁ _ hs]
      exact congrArg τ (by simp only [f]; ring)))
  refine ⟨φ, hφ, hφi, hφO, hφS, ?_⟩
  rw [hφa, image_comp, show f = fun s => (1 - 2 * ε) * s + ε from funext fun s => add_comm _ _,
    image_affine_Icc' hc]
  congr 2 <;> ring

/-- The arcs `τ i : [0, 1] → M` are smooth embedded arcs with disjoint images, which meet the knot
`K` exactly in their end points.  They may be tangent to it there. -/
structure IsArcSystem (K : Knot.Link (𝓡 3) M 1) {t : ℕ} (τ : Fin t → ℝ → M) : Prop where
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (τ i) (Icc 0 1)
  velocity_ne_zero : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (τ i) (Icc 0 1) s ≠ 0
  injOn : ∀ i, InjOn (τ i) (Icc 0 1)
  inter_preimage_eq : ∀ i, Icc (0 : ℝ) 1 ∩ τ i ⁻¹' range (K 0) = {0, 1}
  disjoint : Pairwise fun i j => Disjoint (τ i '' Icc 0 1) (τ j '' Icc 0 1)

/-- The arcs `τ i : [0, 1] → M` are smooth embedded arcs with disjoint images, which meet the knot
`K` exactly in their end points and are not tangent to it there. -/
structure IsSmoothSystem (K : Knot.Link (𝓡 3) M 1) {t : ℕ} (τ : Fin t → ℝ → M) : Prop
    extends IsArcSystem K τ where
  not_tangent : ∀ i, ∀ s ∈ ({0, 1} : Set ℝ), ∀ a c : ℝ, K 0 a = τ i s →
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (τ i) (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
      c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) a (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} {t : ℕ} {τ : Fin t → ℝ → M}

/-- **Radial tunnels.**  Smooth arcs attached to a knot with an oriented tube begin and end with
radii of the meridian discs of a tube, also shortly outside the closed tube, and have charts about
their parts outside it. -/
theorem IsSmoothSystem.exists_tunnelCharts [SigmaCompactSpace M] (h : IsSmoothSystem K τ)
    {o : Manifold.Orientation (𝓡 3) M} (T₀ : Knot.Tube K) (hT₀ : T₀.PreservesOrientation o) :
    ∃ (T : Knot.Tube K) (φ : Fin t → EuclideanSpace ℝ (Fin 3) → M) (a : Fin t × Bool → ℝ)
      (ε ρ : ℝ), IsTunnelCharts T.closedTube φ ∧ 0 < ε ∧ 1 < ρ ∧ ε * ρ ≤ 1 / 2 ∧
      (∀ i, ∀ r ∈ Icc 0 ρ, T 0 (a (i, false), (r : ℂ)) = τ i (ε * r) ∧
        T 0 (a (i, true), (r : ℂ)) = τ i (1 - ε * r)) ∧
      (∀ i, Disjoint (τ i '' Icc (ε * ρ) (1 - ε * ρ)) T.closedTube) ∧
      ∀ i, φ i '' {q | q 0 = 0 ∧ q 1 = 0 ∧ |q 2| ≤ 1} = τ i '' Icc ε (1 - ε) := by
  obtain ⟨⟨hτ, hd, hinj, hK, hdis⟩, htr⟩ := h
  choose σ hσ hστ using fun i =>
    Published2.Links.SkeinCategory.exists_contMDiff_eqOn_Icc (hτ i)
  have hvel : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (σ i) s (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (τ i) (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
    intro i s hs
    rw [← mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt
      ((hσ i).mdifferentiableAt (by simp))]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (mfderivWithin_congr_of_mem (hστ i) hs)
  have hI : ∀ b : Bool, (if b then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp
  -- the ends of the arcs
  have hend : ∀ k : Fin t × Bool, ∃ a, K 0 a = τ k.1 (if k.2 then 1 else 0) := fun k => by
    have h : (if k.2 then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ τ k.1 ⁻¹' range (K 0) := by
      rw [hK]
      cases k.2 <;> simp
    exact h.2
  choose a ha using hend
  set γ : Fin t × Bool → ℝ → M := fun k u => σ k.1 (if k.2 then 1 - u else u)
  have hγ0 : ∀ k, γ k 0 = τ k.1 (if k.2 then 1 else 0) := fun k => by
    rw [← hστ k.1 (hI k.2)]
    simp only [γ, sub_zero]
  have hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ k) := by
    rintro ⟨i, b⟩
    cases b
    · exact hσ i
    · exact (hσ i).comp (contDiff_const.sub contDiff_id).contMDiff
  have hne : Injective fun k => γ k 0 := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    simp only [hγ0] at h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdis hij) (mem_image_of_mem _ (hI b)) (h ▸ mem_image_of_mem _ (hI c))
    have h1 := hinj i (hI b) (hI c) h
    cases b <;> cases c <;> first | rfl | simp at h1
  have hγtr : ∀ k (c : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
        c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) (a k) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
    rintro ⟨i, b⟩ c h
    cases b
    · exact htr i 0 (by simp) _ c (ha (i, false)) ((hvel i 0 (hI false)).symm.trans h)
    · have hd1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (σ i) 1 (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (σ i) 1) :=
        ((hσ i).mdifferentiableAt (by simp)).hasMFDerivAt
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (γ (i, true)) 0 _ :=
        HasMFDerivAt.comp (0 : ℝ) (g := σ i) (f := fun u : ℝ => 1 - u)
          (by rw [sub_zero]; exact hd1)
          ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasFDerivAt.hasMFDerivAt
      rw [h1.mfderiv] at h
      refine htr i 1 (by simp) _ (-c) (ha (i, true)) ((hvel i 1 (hI true)).symm.trans ?_)
      have h2 : (1 : ℝ) = -((1 : ℝ) • (-1 : ℝ)) := by simp
      refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (σ i) 1) h2).trans ((map_neg _ _).trans ?_)
      rw [neg_smul]
      exact congrArg Neg.neg h
  obtain ⟨T, δ₀, hδ₀, hT⟩ := exists_radialTube T₀ hT₀ hγ (fun k => (hγ0 k).trans (ha k).symm) hne
    hγtr
  -- a thin tube off the outer parts
  obtain ⟨δ, hδ, hδδ₀, hδ2⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ 1 / 2 :=
    ⟨min δ₀ (1 / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hC : IsClosed (⋃ i, σ i '' Icc δ (1 - δ)) := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image (hσ i).continuous).isClosed
  have hCK : Disjoint (⋃ i, σ i '' Icc δ (1 - δ)) (⋃ j, range (K j)) := by
    rw [disjoint_left]
    intro x hx hxK
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxK
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h : s ∈ Icc (0 : ℝ) 1 ∩ τ i ⁻¹' range (K 0) := ⟨hs', by rwa [mem_preimage, ← hστ i hs']⟩
    rw [hK] at h
    rcases h with rfl | h
    · linarith [hs.1]
    · linarith [hs.2, show s = 1 from h]
  obtain ⟨ρ, hρ, hoff⟩ := T.exists_disjoint_closedTube_scale hC hCK
  obtain ⟨ε, hε, hερ, hεδ⟩ : ∃ ε > 0, ε ≤ ρ ∧ ε < δ :=
    ⟨min ρ (δ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (half_lt_self hδ)⟩
  -- the charts of the tunnels, in disjoint neighbourhoods
  have hcpt : ∀ i, IsCompact (τ i '' Icc 0 1) := fun i =>
    isCompact_Icc.image_of_continuousOn (hτ i).continuousOn
  obtain ⟨O, hO, hOd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝ˢ (τ i '' Icc 0 1))
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (hcpt i) (hcpt j) (hdis hij))
  have hchart := fun i => exists_tunnelChart T (hσ i) (fun s hs h => hd i s hs
    (ContinuousLinearMap.ext_ring ((hvel i s hs).symm.trans h))) ((hστ i).injOn_iff.2 (hinj i))
    hε hεδ hδ2 (fun u hu => hT (i, false) u ⟨hu.1, hu.2.trans hδδ₀⟩)
    (fun u hu => hT (i, true) u ⟨hu.1, hu.2.trans hδδ₀⟩)
    ((hoff ε hε hερ).mono_left (subset_iUnion (fun i => σ i '' Icc δ (1 - δ)) i))
    (O := interior (O i)) isOpen_interior fun s hs =>
      subset_interior_iff_mem_nhdsSet.2 (hO i) (hστ i hs ▸ mem_image_of_mem (τ i) hs)
  choose φ hφ hφi hφO hφS hφa using hchart
  have hρ' : ε * (δ / ε) = δ := mul_div_cancel₀ δ hε.ne'
  refine ⟨T.scale ε hε.ne', φ, a, ε, δ / ε, ⟨fun i => ⟨hφ i, hφi i⟩, fun i j hij =>
    (hOd hij).mono ((hφO i).trans interior_subset) ((hφO j).trans interior_subset), hφS⟩, hε,
    (one_lt_div hε).2 hεδ, hρ'.trans_le hδ2, fun i r hr => ?_, fun i => ?_, fun i => ?_⟩
  · have hr' : ε * r ∈ Icc 0 δ :=
      ⟨mul_nonneg hε.le hr.1, (mul_le_mul_of_nonneg_left hr.2 hε.le).trans_eq hρ'⟩
    rw [T.scale_apply, T.scale_apply, ← Complex.ofReal_mul,
      ← hστ i (show ε * r ∈ Icc 0 1 from ⟨hr'.1, by linarith [hr'.2]⟩),
      ← hστ i (show 1 - ε * r ∈ Icc 0 1 from ⟨by linarith [hr'.2], by linarith [hr'.1]⟩)]
    exact ⟨hT (i, false) _ ⟨hr'.1, hr'.2.trans hδδ₀⟩, hT (i, true) _ ⟨hr'.1, hr'.2.trans hδδ₀⟩⟩
  · rw [hρ', ← ((hστ i).mono (Icc_subset_Icc hδ.le (by linarith))).image_eq]
    exact (hoff ε hε hερ).mono_left (subset_iUnion (fun i => σ i '' Icc δ (1 - δ)) i)
  · rw [hφa, ((hστ i).mono (Icc_subset_Icc hε.le (by linarith))).image_eq]

/-- An arc which begins and ends with radii of a tube is the union of the radii and the part between
them. -/
theorem image_Icc_eq_union {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
    {τ : ℝ → M} {a b ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, T 0 (a, (r : ℂ)) = τ (ε * r) ∧ T 0 (b, (r : ℂ)) = τ (1 - ε * r)) :
    τ '' Icc 0 1 = τ '' Icc ε (1 - ε) ∪ ((fun r : ℝ => T 0 (a, (r : ℂ) * 1)) '' Icc 0 1 ∪
      (fun r : ℝ => T 0 (b, (r : ℂ) * 1)) '' Icc 0 1) := by
  have h1 : (fun r => ε * r) '' Icc 0 1 = Icc 0 ε := by
    rw [image_mul_left_Icc hε.le zero_le_one, mul_zero, mul_one]
  have h2 : (fun r => 1 - ε * r) '' Icc 0 1 = Icc (1 - ε) 1 := by
    rw [← image_image (fun u => 1 - u), h1, image_const_sub_Icc, sub_zero]
  simp only [mul_one]
  rw [image_congr fun r hr => (h r hr).1, image_congr fun r hr => (h r hr).2,
    ← image_image τ fun r => ε * r, ← image_image τ fun r => 1 - ε * r, h1, h2, ← image_union,
    ← image_union, ← union_assoc, union_comm (Icc ε _), Icc_union_Icc_eq_Icc hε.le (by linarith),
    Icc_union_Icc_eq_Icc (by linarith) (by linarith)]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The regular neighbourhood of smooth arcs attached to a knot which is given by a tube and charts
of tunnels. -/
theorem IsSmoothSystem.isTunnelNeighbourhood (h : IsSmoothSystem K τ) {T : Knot.Tube K}
    {φ : Fin t → EuclideanSpace ℝ (Fin 3) → M} (hφ : IsTunnelCharts T.closedTube φ)
    {a : Fin t × Bool → ℝ} {ε ρ : ℝ} (hε : 0 < ε) (hρ : 1 < ρ) (hερ : ε * ρ ≤ 1 / 2)
    (hrad : ∀ i, ∀ r ∈ Icc 0 ρ, T 0 (a (i, false), (r : ℂ)) = τ i (ε * r) ∧
      T 0 (a (i, true), (r : ℂ)) = τ i (1 - ε * r))
    (hax : ∀ i, φ i '' {q | q 0 = 0 ∧ q 1 = 0 ∧ |q 2| ≤ 1} = τ i '' Icc ε (1 - ε)) :
    K.IsTunnelNeighbourhood τ (T.closedTube ∪ ⋃ i, φ i '' Manifold3.tunnelModel) := by
  refine ⟨fun i => ⟨(h.contMDiffOn i).continuousOn, h.injOn i, h.inter_preimage_eq i⟩,
    h.disjoint, T, φ, hφ.1, hφ.2.1, hφ.2.2, fun i => ⟨a (i, false), a (i, true), 1, 1, norm_one,
      norm_one, ?_⟩, rfl⟩
  rw [hax]
  exact image_Icc_eq_union hε (by nlinarith) fun r hr => hrad i r ⟨hr.1, hr.2.trans hρ.le⟩

/-- Smooth arcs attached to a knot with an oriented tube have a regular neighbourhood in normal
form. -/
theorem IsSmoothSystem.exists_isTunnelNeighbourhood_of_tube [SigmaCompactSpace M]
    (h : IsSmoothSystem K τ) {o : Manifold.Orientation (𝓡 3) M} (T₀ : Knot.Tube K)
    (hT₀ : T₀.PreservesOrientation o) : ∃ N, K.IsTunnelNeighbourhood τ N := by
  obtain ⟨T, φ, a, ε, ρ, hφ, hε, hρ, hερ, hrad, -, hax⟩ := h.exists_tunnelCharts T₀ hT₀
  exact ⟨_, h.isTunnelNeighbourhood hφ hε hρ hερ hrad hax⟩

/-- **Smooth tunnels are in normal form.**  In a closed oriented three-manifold let disjoint smooth
arcs meet a knot exactly in their end points, where they are not tangent to it.  Then the union of
the knot and the arcs has a regular neighbourhood in the normal form of the definition of the tunnel
number. -/
theorem IsSmoothSystem.exists_isTunnelNeighbourhood [CompactSpace M] (h : IsSmoothSystem K τ)
    (o : Manifold.Orientation (𝓡 3) M) : ∃ N, K.IsTunnelNeighbourhood τ N := by
  obtain ⟨T₀, hT₀⟩ := K.exists_tube_of_compactSpace o
  exact h.exists_isTunnelNeighbourhood_of_tube T₀ hT₀

end Checks.Tunnels

end
