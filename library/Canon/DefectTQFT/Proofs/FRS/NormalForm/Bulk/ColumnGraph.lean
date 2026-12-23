/-
Vertical ribbons near the double as graphs over the level.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.ColumnEnd
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Prepared
import Canon.Lemmas.Analysis.EndInverse
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.ColumnCoords
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameGerm
import Canon.Lemmas.Analysis.Seeley.Segment

/-!
# Columns near the double

Near the double the place of a vertical ribbon of a carried prepared network is a smooth function
of the level, and after the translation by it and a shear, both smooth in the level and trivial on
the double, the framings lie over one direction: that of the mark.

## Main results

* `DefectTQFT.FRS.Network.IsPrepared.exists_columnGraph`.
-/

open CategoryTheory Set DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier} {F : ∀ b, BulkFrame X b}
  {K : Set X.carrier} {m₀ : ℝ}
  {Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}

/-- The start of a vertical ribbon is free. -/
theorem Network.IsAssembled.isFree_vertical (h : N.IsAssembled) {b : X.Bulk} {above : Bool}
    {r : Fin N.graph.ribbons} (hr : N.IsVertical b above r) : N.graph.IsFree (r, false) :=
  (h.2.2.2.2.2 r false).2 ⟨rfl, Or.inl ⟨b, above, hr⟩⟩

/-- **Near the double a column is a graph over the level.** -/
theorem Network.IsPrepared.exists_columnGraph (hN : N.IsPrepared D depth proj F)
    (hM : IsCarried D N M) (hΦ : IsLevelCoord D.height K m₀ Φ) {b : X.Bulk}
    (hK : F b '' frameRect ⊆ K) {F₀ : BulkFrame X b} {a aF u : ℝ} (ha : F₀.IsMarkSlope D a)
    (hu : 0 < u) (haF : F₀.diff (0, 0) (1, a) = u • (F b).diff (0, 0) (1, aF)) {above : Bool}
    {r : Fin N.graph.ribbons} (hr : N.IsVertical b above r) {g τ : ℝ → ℝ}
    (hc : IsColumnCoords (F b) Φ above (N.strand r) (N.framing r) g τ) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ G e : ℝ → ℝ, ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ e ∧
      G (columnSide above) = 0 ∧ e (columnSide above) = 0 ∧
      ∀ s ∈ Icc 0 η, g s = G (τ s) ∧
        derivWithin g (Icc 0 1) s = deriv G (τ s) * derivWithin τ (Icc 0 1) s ∧
        columnSide above * derivWithin τ (Icc 0 1) s < 0 ∧
        ∀ α β p : ℝ,
          N.framing r s = levelDiff (F b) Φ (columnPoint above (g s), τ s) ((α, β), p) →
            0 < columnSide above * (α - columnSlot above * (deriv G (τ s) * p)) ∧
            β - deriv G (τ s) * p + e (τ s) * (α - columnSlot above * (deriv G (τ s) * p)) =
              aF * (α - columnSlot above * (deriv G (τ s) * p)) := by
  set σ := columnSide above
  set slot := columnSlot above
  have hσ : σ * σ = 1 := columnSide_mul_self above
  have hσabs : |σ| = 1 := abs_columnSide above
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set z₀ : (ℝ × ℝ) × ℝ := ((0, 0), σ)
  have hz₀ : (columnPoint above (g 0), τ 0) = z₀ := by
    rw [hc.zero, hc.level_zero]; simp [z₀, columnPoint, σ]
  have hz₀d : z₀.1 ∈ (F b).dom := (F b).zero_mem_dom
  -- the end of the ribbon
  have hstart : N.strand r 0 =
      (X.bulkPt b, σ * Real.sqrt (D.height (X.bulkPt b))) := ((hN.clear b).column above r hr).start
  have ht0 : (N.strand r 0).2 ≠ 0 := by
    rw [hstart]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hσ)
      (Real.sqrt_pos.2 (D.height_bulkPt_pos b)).ne'
  obtain ⟨mk, hmk, hpt, hcross, δ, hδ, P, hP, hP0, hframe⟩ :=
    exists_columnEnd hM hN.region (hN.assembled.isFree_vertical hr) ht0
  -- vectors in coordinates
  obtain ⟨ζ, hopen, hζ, hζl, hζd⟩ := hΦ.exists_chartInverse (F b)
  have hsubI : Icc (0 : ℝ) δ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hδ.2.le
  let wP : ℝ → (ℝ × ℝ) × ℝ := fun s =>
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ζ (N.strand r s) (P s)
  have hwP : ContDiffOn ℝ ∞ wP (Icc 0 δ) := by
    have hmaps : ∀ s ∈ Icc (0 : ℝ) δ,
        N.strand r s ∈ levelChart (F b) Φ '' ((F b).dom ×ˢ univ) := fun s hs =>
      ⟨_, ⟨hc.mem_dom (hsubI hs), trivial⟩, (hc.eq s (hsubI hs)).symm⟩
    have h1 := (hζ.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      hopen.uniqueMDiffOn).comp hP hmaps
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ).tangent ∞ (fun s =>
        (⟨ζ (N.strand r s), wP s⟩ : TangentBundle 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ)))
        (Icc 0 δ) := by
      refine h1.congr fun s hs => Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show _ = mfderivWithin _ _ ζ _ (N.strand r s) (P s)
      rw [mfderivWithin_of_isOpen hopen (hmaps s hs)]
    exact contMDiffOn_iff_contDiffOn.1 (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.1 h2).2
  have hPw : ∀ s ∈ Icc (0 : ℝ) δ,
      P s = levelDiff (F b) Φ (columnPoint above (g s), τ s) (wP s) := fun s hs => by
    have hd := hc.mem_dom (hsubI hs)
    obtain ⟨w, hw⟩ := ((levelDiff (F b) Φ
      (columnPoint above (g s), τ s)).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod])).1 (hΦ.injective_levelDiff
        (z := (columnPoint above (g s), τ s)) hd) (P s)
    have e := hζd (columnPoint above (g s), τ s) hd w
    rw [← hc.eq s (hsubI hs)] at e
    have hw' : P s = levelDiff (F b) Φ (columnPoint above (g s), τ s) w := hw.symm
    have hwp : wP s = w := by
      show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ζ (N.strand r s) (P s) = w
      rw [hw']
      exact e
    rw [hwp, hw']
  -- at the double
  set Glev : X.carrier × ℝ → ℝ := fun z => D.height z.1 - z.2 ^ 2
  have hGlev : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ Glev :=
    (D.isBoundaryDefining.contMDiff.comp contMDiff_fst).sub
      ((contDiff_id.pow 2).contMDiff.comp contMDiff_snd)
  let dG : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Glev (N.strand r 0)
  have hflat : ∀ w : ℝ × ℝ, dG (levelDiff (F b) Φ z₀ (w, 0)) = 0 := fun w => by
    have hd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (levelChart (F b) Φ) z₀ :=
      (contMDiffAt_levelChart (F b) hz₀d).mdifferentiableAt (by simp)
    have hι : HasFDerivAt (fun y : ℝ × ℝ => ((y, σ) : (ℝ × ℝ) × ℝ))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) (0, 0) := hasFDerivAt_prodMk_left _ σ
    have hlev : (fun y : ℝ × ℝ => Glev (levelChart (F b) Φ (y, σ))) =ᶠ[𝓝 (0, 0)]
        fun _ => (0 : ℝ) := by
      have : frameRect ∈ 𝓝 ((0, 0) : ℝ × ℝ) := prod_mem_nhds
        (Icc_mem_nhds (by norm_num) (by norm_num)) (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [this] with y hy
      exact sub_eq_zero.2 ((hΦ.region (hK (mem_image_of_mem _ hy)) σ).2.2 hσabs).symm
    have h1 := mfderiv_comp_apply ((0, 0) : ℝ × ℝ)
      (g := fun z => Glev (levelChart (F b) Φ z)) (f := fun y : ℝ × ℝ => ((y, σ) : (ℝ × ℝ) × ℝ))
      (((hGlev _).mdifferentiableAt (by simp)).comp z₀ hd) hι.hasMFDerivAt.mdifferentiableAt w
    have h2 := mfderiv_comp_apply z₀ (g := Glev) (f := levelChart (F b) Φ)
      ((hGlev _).mdifferentiableAt (by simp)) hd ((w, 0) : (ℝ × ℝ) × ℝ)
    rw [hι.hasMFDerivAt.mfderiv, show ((fun z => Glev (levelChart (F b) Φ z)) ∘
      fun y : ℝ × ℝ => ((y, σ) : (ℝ × ℝ) × ℝ)) = fun y => Glev (levelChart (F b) Φ (y, σ)) from rfl,
      hlev.mfderiv_eq, mfderiv_const] at h1
    have e : levelChart (F b) Φ z₀ = N.strand r 0 := by rw [hc.eq 0 h01, hz₀]
    rw [e] at h2
    exact h2.symm.trans h1.symm
  have hq0 : derivWithin τ (Icc 0 1) 0 ≠ 0 := fun h => hcross (by
    rw [hc.velocity h01, h, hz₀]
    exact hflat _)
  obtain ⟨c, hcm, hmark⟩ := ha mk hmk (by rw [← hpt, hstart])
  have hcσ : 0 < c * σ := by
    rw [← hpt, hstart] at hcm
    have := Real.sqrt_pos.2 (D.height_bulkPt_pos b)
    exact pos_of_mul_pos_left (by rwa [mul_assoc]) this.le
  have hwP0 : wP 0 = ((c * u * 1, c * u * aF), 0) := by
    have h := hPw 0 (left_mem_Icc.2 hδ.1.le)
    rw [hz₀] at h
    have hP01 : (P 0).1 = c • F₀.diff (0, 0) (1, a) := by
      rw [hP0, D.mfderiv_incl_apply]
      exact hmark
    rw [h, hΦ.levelDiff_fst hz₀d, haF, smul_smul, ← map_smul] at hP01
    refine Prod.ext (((F b).bijective_diff hz₀d).1 (hP01.trans (by simp [z₀]))) ?_
    obtain ⟨Pv, hPv, hv⟩ := hΦ.levelDiff_vertical (F := F b) hz₀d
    have hzero : dG (P 0) = 0 := by
      rw [hP0]
      have hcomp := mfderiv_comp_apply mk.pt (g := Glev) (f := D.incl)
        (hGlev.mdifferentiableAt (by simp)) (D.contMDiff_incl.mdifferentiableAt (by simp)) mk.vec
      have hconst : (Glev ∘ D.incl : D.surface.surface.carrier → ℝ) = fun _ => (0 : ℝ) :=
        funext fun s => sub_eq_zero.2 (D.range_incl.subset (mem_range_self s)).symm
      rw [hconst, mfderiv_const, ← hpt] at hcomp
      exact hcomp.symm
    rw [h, show wP 0 = ((wP 0).1, 0) + (wP 0).2 • ((0, 1) : (ℝ × ℝ) × ℝ) from
      Prod.ext (by simp) (by simp), map_add, map_add, hflat, map_smul, map_smul, zero_add,
      smul_eq_mul, mul_eq_zero] at hzero
    refine hzero.resolve_right fun h0 => ?_
    obtain ⟨⟨w, p⟩, hwp⟩ : ∃ w, levelDiff (F b) Φ z₀ w = curveVelocity (N.strand r) 0 :=
      ⟨(columnPoint above (derivWithin g (Icc 0 1) 0), derivWithin τ (Icc 0 1) 0), by
        rw [hc.velocity h01, hz₀]⟩
    refine hcross ?_
    show dG (curveVelocity (N.strand r) 0) = 0
    rw [← hwp, show ((w, p) : (ℝ × ℝ) × ℝ) = (w, 0) + p • (0, 1) from
      Prod.ext (by simp) (by simp), map_add, map_add, hflat, map_smul, map_smul, h0, smul_zero,
      add_zero]
  -- extensions
  obtain ⟨τ', hτ', eτ⟩ := Skein.KRel.exists_contDiff_extension_Icc zero_lt_one hc.level_smooth
  obtain ⟨g', hg', eg⟩ := Skein.KRel.exists_contDiff_extension_Icc zero_lt_one hc.place_smooth
  obtain ⟨w₁, hw₁, ew₁⟩ := Skein.KRel.exists_contDiff_extension_Icc hδ.1 hwP.fst.fst
  obtain ⟨w₂, hw₂, ew₂⟩ := Skein.KRel.exists_contDiff_extension_Icc hδ.1 hwP.fst.snd
  obtain ⟨w₃, hw₃, ew₃⟩ := Skein.KRel.exists_contDiff_extension_Icc hδ.1 hwP.snd
  have hτd : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin τ (Icc 0 1) s = deriv τ' s := fun s hs => by
    rw [derivWithin_congr (fun y hy => (eτ y hy).symm) (eτ s hs).symm]
    exact ((hτ'.differentiable (by simp)) s).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  have hgd : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin g (Icc 0 1) s = deriv g' s := fun s hs => by
    rw [derivWithin_congr (fun y hy => (eg y hy).symm) (eg s hs).symm]
    exact ((hg'.differentiable (by simp)) s).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  set ρ : ℝ → ℝ := fun s => 1 - σ * τ' s
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub (contDiff_const.mul hτ')
  have hρd : ∀ s, deriv ρ s = -(σ * deriv τ' s) := fun s =>
    (((hτ'.differentiable (by simp)) s).hasDerivAt.const_mul σ |>.const_sub 1).deriv
  have hρ0 : ρ 0 = 0 := by simp [ρ, eτ 0 h01, hc.level_zero, σ, hσ]
  have hρd0 : 0 < deriv ρ 0 := by
    have hne : deriv ρ 0 ≠ 0 := by
      rw [hρd, neg_ne_zero]
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one hσ) (hτd 0 h01 ▸ hq0)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exfalso
      have h1 := MonotoneInterpolation.eventually_pos_of_deriv_pos (f := fun s => -ρ s)
        ((hρ.differentiable (by simp)).differentiableAt.neg) (by simp [hρ0])
        (by rw [deriv.fun_neg]; linarith)
      obtain ⟨s, hs, hs'⟩ := (h1.and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
      obtain ⟨-, habs⟩ := hc.side s hs'
      simp only [ρ, eτ s (Ioo_subset_Icc_self hs')] at hs
      nlinarith [le_abs_self (σ * τ s), abs_mul σ (τ s)]
    · exact hpos
  obtain ⟨η₁, hη₁, hη₁1, hρpos⟩ :
      ∃ η₁ > (0 : ℝ), η₁ < 1 ∧ ∀ s ∈ Icc (0 : ℝ) η₁, 0 < deriv ρ s := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (((hρ.continuous_deriv (by simp)).tendsto
      0).eventually (lt_mem_nhds hρd0))
    refine ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2.trans (min_le_left (ε / 2) (1 / 2))]
  have hρmono : StrictMonoOn ρ (Icc 0 η₁) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hρ.continuous.continuousOn fun s hs => hρpos s (interior_subset hs)
  obtain ⟨lam, ε₁, hε₁, hlam, hlam0, -, hlamρ⟩ :=
    MonotoneInterpolation.exists_contDiff_rightInverse_of_nonneg hη₁ hρ hρ0
      (fun s hs => hρ0 ▸ hρmono.monotoneOn (left_mem_Icc.2 hη₁.le) hs hs.1) hρd0.ne'
  set S : ℝ → ℝ := fun t => lam (1 - σ * t)
  have hS : ContDiff ℝ ∞ S := hlam.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hSσ : S σ = 0 := by simp [S, hσ, hlam0]
  set G : ℝ → ℝ := fun t => g' (S t)
  have hG : ContDiff ℝ ∞ G := hg'.comp hS
  have hG' : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.1 hG).2
  set Af : ℝ → ℝ := fun t => w₁ (S t) - slot * (deriv G t * w₃ (S t))
  set Bf : ℝ → ℝ := fun t => w₂ (S t) - deriv G t * w₃ (S t)
  have hAf : ContDiff ℝ ∞ Af := (hw₁.comp hS).sub (contDiff_const.mul (hG'.mul (hw₃.comp hS)))
  have hBf : ContDiff ℝ ∞ Bf := (hw₂.comp hS).sub (hG'.mul (hw₃.comp hS))
  have hδ0 : (0 : ℝ) ∈ Icc 0 δ := left_mem_Icc.2 hδ.1.le
  have hAσ : Af σ = c * u ∧ Bf σ = c * u * aF := by
    simp [Af, Bf, hSσ, ew₁ 0 hδ0, ew₂ 0 hδ0, ew₃ 0 hδ0, hwP0]
  have hApos : ∀ᶠ t in 𝓝 σ, 0 < σ * Af t :=
    ((continuous_const.mul hAf.continuous).tendsto σ).eventually (lt_mem_nhds (by
      show 0 < σ * Af σ
      rw [hAσ.1, ← mul_assoc, mul_comm σ c]
      exact mul_pos hcσ hu))
  obtain ⟨ε₂, hε₂, hA⟩ : ∃ ε₂ > (0 : ℝ), ∀ t, |t - σ| ≤ 2 * ε₂ → 0 < σ * Af t := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hApos
    exact ⟨ε / 4, by positivity, fun t ht => h (by rw [Metric.mem_ball, Real.dist_eq]; linarith)⟩
  set e : ℝ → ℝ := fun t => heightCutoff ε₂ (2 * ε₂) (t - σ) * (aF - Bf t / Af t)
  have hcut : ContDiff ℝ ∞ fun t => heightCutoff ε₂ (2 * ε₂) (t - σ) :=
    (contDiff_heightCutoff _ _).comp (contDiff_id.sub contDiff_const)
  have he : ContDiff ℝ ∞ e := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : |t - σ| ≤ 2 * ε₂
    · exact hcut.contDiffAt.mul (contDiffAt_const.sub
        (hBf.contDiffAt.div hAf.contDiffAt (right_ne_zero_of_mul (hA t ht).ne')))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hopen : IsOpen {y : ℝ | 2 * ε₂ < |y - σ|} :=
        isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)
      filter_upwards [hopen.mem_nhds (not_le.1 ht)] with y hy
      simp [e, heightCutoff_of_le_abs hε₂.le (by linarith) hy.le]
  -- the interval
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), ρ s < ε₁ ∧ |τ' s - σ| < ε₂ := by
    refine ((hρ.continuous.tendsto 0).eventually (gt_mem_nhds (hρ0.symm ▸ hε₁))).and ?_
    exact ((hτ'.continuous.sub continuous_const).abs.tendsto 0).eventually
      (gt_mem_nhds (by simp [eτ 0 h01, hc.level_zero, hε₂]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hsmall
  set η := min (min η₁ δ) (ε / 2)
  have hηpos : 0 < η := lt_min (lt_min hη₁ hδ.1) (half_pos hε)
  have hηle : η ≤ η₁ ∧ η ≤ δ ∧ η ≤ ε / 2 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hS_τ : ∀ s ∈ Icc 0 η, S (τ s) = s ∧ |τ s - σ| ≤ ε₂ := fun s hs => by
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hηle.1.trans hη₁1.le)⟩
    have hs1 : s ∈ Icc 0 η₁ := ⟨hs.1, hs.2.trans hηle.1⟩
    obtain ⟨hρε, hτε⟩ := hball (show s ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2.trans hηle.2.2])
    rw [eτ s hsI] at hτε
    refine ⟨?_, hτε.le⟩
    obtain ⟨h1, h2⟩ := hlamρ (ρ s) ⟨hρ0 ▸ hρmono.monotoneOn (left_mem_Icc.2 hη₁.le) hs1 hs.1,
      hρε.le⟩
    have : S (τ s) = lam (ρ s) := by simp [S, ρ, eτ s hsI]
    rw [this]
    exact hρmono.injOn h1 hs1 h2
  refine ⟨η, ⟨hηpos, hηle.1.trans_lt hη₁1⟩, G, e, hG, he, ?_, ?_, fun s hs => ?_⟩
  · simp [G, hSσ, eg 0 h01, hc.zero]
  · simp [e, hAσ]
    exact Or.inr (by rw [mul_div_cancel_left₀ aF (mul_ne_zero (left_ne_zero_of_mul hcσ.ne') hu.ne'),
      sub_self])
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hηle.1.trans hη₁1.le)⟩
  have hsδ : s ∈ Icc 0 δ := ⟨hs.1, hs.2.trans hηle.2.1⟩
  obtain ⟨hSs, hτs⟩ := hS_τ s hs
  have hgG : g s = G (τ s) := by simp [G, hSs, eg s hsI]
  have hderiv : derivWithin g (Icc 0 1) s = deriv G (τ s) * derivWithin τ (Icc 0 1) s := by
    have hsub : Icc 0 η ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (hηle.1.trans hη₁1.le)
    have h1 : HasDerivWithinAt g (derivWithin g (Icc 0 1) s) (Icc 0 η) s :=
      (((hc.place_smooth.differentiableOn (by simp)) s hsI).hasDerivWithinAt).mono hsub
    have h2 : HasDerivWithinAt g (deriv G (τ s) * derivWithin τ (Icc 0 1) s) (Icc 0 η) s :=
      (((hG.differentiable (by simp)) (τ s)).hasDerivAt.comp_hasDerivWithinAt s
        ((((hc.level_smooth.differentiableOn (by simp)) s hsI).hasDerivWithinAt).mono hsub)).congr
        (fun y hy => by simp [G, (hS_τ y hy).1, eg y (hsub hy)]) hgG
    exact (uniqueDiffOn_Icc hηpos s hs).eq_deriv _ h1 h2
  refine ⟨hgG, hderiv, ?_, fun α β p hν => ?_⟩
  · rw [hτd s hsI]
    have := hρpos s ⟨hs.1, hs.2.trans hηle.1⟩
    rw [hρd] at this
    linarith
  obtain ⟨β', γ', hβ', hν'⟩ := hframe s hsδ
  rw [hν, hPw s hsδ, hc.velocity hsI, ← map_smul, ← map_smul, ← map_add] at hν'
  have hco := hΦ.injective_levelDiff (z := (columnPoint above (g s), τ s)) (hc.mem_dom hsI) hν'
  simp only [columnPoint, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hco
  obtain ⟨⟨hα, hβe⟩, hp⟩ := hco
  have e1 : α - slot * (deriv G (τ s) * p) = β' * Af (τ s) := by
    simp only [Af, hSs, ew₁ s hsδ, ew₃ s hsδ, hα, hp, hderiv, slot]
    ring
  have e2 : β - deriv G (τ s) * p = β' * Bf (τ s) := by
    simp only [Bf, hSs, ew₂ s hsδ, ew₃ s hsδ, hβe, hp, hderiv]
    ring
  have hA' := hA (τ s) (by linarith)
  have he' : e (τ s) = aF - Bf (τ s) / Af (τ s) := by
    simp only [e]
    rw [heightCutoff_of_abs_le hε₂.le (by linarith) hτs, _root_.one_mul]
  rw [e1, e2, he']
  refine ⟨by rw [← mul_assoc, mul_comm σ β', mul_assoc]; exact mul_pos hβ' hA', ?_⟩
  have := right_ne_zero_of_mul hA'.ne'
  field_simp
  ring

end DefectTQFT.FRS

end
