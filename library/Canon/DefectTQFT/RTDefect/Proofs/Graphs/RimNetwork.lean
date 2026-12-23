/-
Networks of the sheets whose legs run straight along the rims.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetFilling
import Canon.Lemmas.FieldTheoryResults.RTDefect.RimCollar

/-!
# Networks along the rims

The rims of a sheet of a wall model are a collar of its boundary.  A network of the prescription
drawn in this collar has its boundary legs on the lines of the rims over the insertions, and apart
from short straight starts of the legs it lies in a compact set inside the sheet.

## Main results

* `FieldTheoryResults.RTDefect.exists_rimNetwork`: such networks exist and are carried.
* `FieldTheoryResults.RTDefect.exists_rimFigure`: their figures near the boundary.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open RibbonGraphB (level unitSquare)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **Layouts exist in every collar** of a sheet without bulk insertions. -/
theorem exists_layout_of_collar {A : C} [FrobeniusObj A] {X : WorldSheet k A} [IsEmpty X.Bulk]
    (D : Double X) (c : BoundaryCollar X.carrier) :
    ∃ (L : Layout c) (Φ : X.Bulk → ℝ × ℝ → X.carrier) (O : X.Bulk → Set (ℝ × ℝ)),
      (∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p')) ∧
      (∀ p, IsFieldChart p (Φ p) (O p)) ∧
      (∀ i, ∀ p ∈ L.marks i, (L.piece i).part.HasColumns D p (Φ p) (O p)) ∧
      ∀ i, (L.piece i).part.HasTwists := by
  obtain ⟨T⟩ := Net.exists_trivalentNet (P := range X.bulkPt) (Q := range X.bdryPt)
    (germ := fun _ : X.carrier => (0 : EuclideanSpace ℝ (Fin 2))) (finite_range _) (finite_range _)
    (by rintro _ ⟨p, rfl⟩; exact isEmptyElim p)
    (range_subset_iff.2 X.bdryPt_boundary) (by rintro _ ⟨p, rfl⟩; exact isEmptyElim p)
    (chart := chartAt (EuclideanHalfSpace 2))
    fun p _ => ⟨IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p⟩
  obtain ⟨L, Φ, O, h₁, h₂, h₃, h₄, -⟩ := exists_layout_at D T (fun p => isEmptyElim p)
    (fun p => isEmptyElim p) c (fun _ _ p => isEmptyElim (p.2.choose : X.Bulk))
    (B := ∅) isClosed_empty (empty_subset _) (fun _ => disjoint_empty _) (empty_disjoint _)
    (E₀ := ∅) subsingleton_empty (empty_subset _) (empty_subset _)
    (fun _ h => absurd h (notMem_empty _))
    (S₀ := ∅) (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim)
    (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim)
    (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim)
    (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim)
  exact ⟨L, Φ, O, h₁, h₂, h₃, h₄⟩

variable {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}
  (M : WallModel k P P' V) (a : Fin M.count)

/-- **Networks along the rims exist.**  Each sheet has a carried network of the prescription
whose boundary legs leave their insertions along the lines of the rims. -/
theorem exists_rimNetwork (D₀ : Double (M.sheet a)) :
    ∃ N : Network (M.sheet a), N.IsFRS D₀ ∧ (∃ F, FRS.IsCarried D₀ N F) ∧
      ∀ i r, N.IsBoundaryLeg i r → ∀ b,
        sheetRim M a b (halfLineMk 0, 1) = (M.sheet a).bdryPt i →
          ∀ τ₀ > (0 : ℝ), ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), ∃ τ ∈ Icc 0 τ₀,
            N.strand r s = (sheetRim M a b (halfLineMk τ, 1), 0) := by
  have := (M.isWallSheet a).isEmpty_bulk
  have hinj := injective_sheetRim M a
  obtain ⟨c, -, hc⟩ := exists_boundaryCollar_of_rims (M.sheet a).orientation
    (isLocalDiffeomorph_sheetRim M a) hinj (boundary_subset_sheetRim M a)
  obtain ⟨L, Φ, O, hΦd, hΦ, hcols, htw⟩ := exists_layout_of_collar D₀ c
  obtain ⟨N, hN, hd, hsmooth, hcolumn, hnegative⟩ := L.exists_isFRS hΦd hΦ hcols htw
  obtain ⟨W, e, ρ, δ, he, hW⟩ := exists_isAdaptedTo (C := C) D₀ c
  obtain ⟨G, hG⟩ := IsFitted.exists_isCarried he
    (isFitted_of_isAdaptedTo hW hN hd hsmooth hcolumn hnegative)
  refine ⟨N, hN, ⟨_, hG⟩, fun i r hr b hb τ₀ hτ₀ => ?_⟩
  obtain ⟨m, hm⟩ := hc b (1 : Circle)
  filter_upwards [N.eventually_leg_on_line hN hd hr (q := m) ((hm _).trans hb) hτ₀]
    with s ⟨τ, hτ, h⟩
  exact ⟨τ, hτ, h.trans (Prod.ext (hm _) rfl)⟩

/-- **The figure near the boundary.**  Outside a compact set inside the sheet, which holds the
coupons, the figure of a network along the rims consists of the straight starts of its legs. -/
theorem exists_rimFigure {D₀ : Double (M.sheet a)} {N : Network (M.sheet a)} (hN : N.IsFRS D₀)
    (hline : ∀ i r, N.IsBoundaryLeg i r → ∀ b,
      sheetRim M a b (halfLineMk 0, 1) = (M.sheet a).bdryPt i →
        ∀ τ₀ > (0 : ℝ), ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), ∃ τ ∈ Icc 0 τ₀,
          N.strand r s = (sheetRim M a b (halfLineMk τ, 1), 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set (M.sheet a).carrier, IsCompact K ∧ K ⊆ (𝓡∂ 2).interior (M.sheet a).carrier ∧
      (∀ c, N.plaque c '' unitSquare ⊆ K) ∧ ∃ τ₁ > (0 : ℝ),
      (⋃ b, curveFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (rimLine M a b)
        (fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) (M.algebra a).obj (Ioo 0 τ₁)) ⊆
          N.strandFigure D₀.height ∧
      ∀ z ∈ N.strandFigure D₀.height, z.1.1 ∉ K → ∃ b, ∃ v ∈ Ioo 0 δ,
        z ∈ curveFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (rimLine M a b)
          (fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) (M.algebra a).obj {v} := by
  classical
  have := (M.isWallSheet a).isEmpty_bulk
  have hinj := injective_sheetRim M a
  obtain ⟨hshape, -, -, hfield, -, hfree⟩ := hN.1
  obtain ⟨hplanar, -, hleg, -⟩ := hN.2.1
  have hpl : ∀ r, N.IsPlanar r := fun r p => isEmptyElim p
  have hfr := framing_eq_vertical hN fun i => (M.isWallSheet a).positive i
  -- the leg of every rim
  have hex : ∀ b : {b // M.owner b = a}, ∃ i r, N.IsBoundaryLeg i r ∧
      sheetRim M a b (halfLineMk 0, 1) = (M.sheet a).bdryPt i := by
    rintro ⟨b, rfl⟩
    obtain ⟨c₀, hc₀, -⟩ := hfield (M.port b)
    obtain ⟨r, hr⟩ := N.exists_bottom (hshape c₀) (i := 1)
      (by rw [hc₀]; simp [CouponKind.bottom])
    exact ⟨M.port b, r, ⟨c₀, hc₀, hr⟩, (M.bdryPt_port b).symm⟩
  choose ib rb hrb hib using hex
  have hlegs : ∀ i r, N.IsBoundaryLeg i r → ∃ b, rb b = r := by
    intro i r hr
    obtain ⟨b, hb⟩ := exists_sheetRim_eq_bdryPt M a i
    obtain ⟨c₁, hc₁, hl₁⟩ := hr
    obtain ⟨c₂, hc₂, hl₂⟩ := hrb b
    obtain rfl : ib b = i := (M.sheet a).bdryPt_injective ((hib b).symm.trans hb)
    obtain rfl : c₂ = c₁ := (hfield _).unique hc₂ hc₁
    exact ⟨b, congrArg Prod.fst (Option.some.inj (hl₂.symm.trans hl₁))⟩
  have hcol : ∀ b, N.colouring.ribbon (rb b) = (M.algebra a).obj := fun b => by
    obtain ⟨c₀, hc₀, hl⟩ := hrb b
    have h := N.bottom_getElem? (hshape c₀) hl
    rw [hc₀] at h
    simp [CouponKind.bottom, (M.isWallSheet a).colour_eq] at h
    exact h.symm
  have hs₀ : ∀ b, ∃ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc 0 s₁, ∃ τ ∈ Icc 0 (δ / 2),
      N.strand (rb b) s = (sheetRim M a b (halfLineMk τ, 1), 0) := fun b => by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 (hline _ _ (hrb b) b (hib b) _ (half_pos hδ))
    have hε' : (0 : ℝ) < min (ε / 2) (1 / 2) := lt_min (half_pos hε) one_half_pos
    refine ⟨_, ⟨hε', (min_le_right _ _).trans_lt one_half_lt_one⟩, fun s hs => h ⟨?_, hs.1,
      hs.2.trans ((min_le_right _ _).trans one_half_lt_one.le)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2.trans (min_le_left _ _)]
  choose s₁ hs₁ hτ using hs₀
  -- the depth along a leg
  set τf : {b // M.owner b = a} → ℝ → ℝ :=
    fun b s => halfLineCoord (invFun (sheetRim M a b) (N.strand (rb b) s).1).1
  have hrinj : ∀ b, Injective (sheetRim M a b) := fun b p q h =>
    congrArg Prod.snd (hinj (a₁ := (b, p)) (a₂ := (b, q)) h)
  have hτf : ∀ b, ∀ s ∈ Icc 0 (s₁ b), τf b s ∈ Icc 0 (δ / 2) ∧
      N.strand (rb b) s = rimLine M a b (τf b s) := fun b s hs => by
    obtain ⟨τ, h0, e⟩ := hτ b s hs
    have : τf b s = τ := by
      simp only [τf, e, leftInverse_invFun (hrinj b) _, halfLineCoord_mk_of_nonneg h0.1]
    exact ⟨this ▸ h0, this ▸ e⟩
  have hsmooth : ∀ b, ∀ s ∈ Icc 0 (s₁ b),
      ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (τf b) (Icc 0 1) s := fun b s hs => by
    obtain ⟨τ, h0, e⟩ := hτ b s hs
    have hloc := isLocalDiffeomorph_sheetRim M a b (halfLineMk τ, 1)
    have hev : invFun (sheetRim M a b) =ᶠ[𝓝 (sheetRim M a b (halfLineMk τ, 1))]
        hloc.localInverse := by
      filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
        with y hy
      conv_lhs => rw [← hloc.localInverse_right_inv hy]
      exact leftInverse_invFun (hrinj b) _
    have hx : ContMDiffAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ (invFun (sheetRim M a b))
        (N.strand (rb b) s).1 := by
      rw [e]
      exact hloc.localInverse_contMDiffAt.congr_of_eventuallyEq hev
    exact (contMDiff_halfLineCoord.contMDiffAt.comp (N.strand (rb b) s).1
      (contMDiffAt_fst.comp _ hx)).comp_contMDiffWithinAt s
        (contMDiffAt_fst.comp_contMDiffWithinAt s (N.strand_contMDiffOn (rb b) s
          ⟨hs.1, hs.2.trans (hs₁ b).2.le⟩))
  have hτ0 : ∀ b, τf b 0 = 0 := fun b => by
    have h : (N.strand (rb b) 0).1 = sheetRim M a b (halfLineMk 0, 1) :=
      (congrArg Prod.fst (hleg _ _ (hrb b)).1).trans (hib b).symm
    simp only [τf, h, leftInverse_invFun (hrinj b) _, halfLineCoord_mk_of_nonneg le_rfl]
  have hsub : ∀ b, Icc 0 (s₁ b) ⊆ Icc (0 : ℝ) 1 := fun b => Icc_subset_Icc_right (hs₁ b).2.le
  have hcont : ∀ b, ContinuousOn (τf b) (Icc 0 (s₁ b)) := fun b s hs =>
    (hsmooth b s hs).continuousWithinAt.mono (hsub b)
  have hmono : ∀ b, StrictMonoOn (τf b) (Icc 0 (s₁ b)) := fun b => by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc (hs₁ b).1.le
      ((hτ0 b).le.trans (hτf b _ (right_mem_Icc.2 (hs₁ b).1.le)).1.1) (hcont b)
        fun s hs s' hs' h => ?_
    exact (N.strand_injective _ _ s (hsub b hs) s' (hsub b hs')
      ((hτf b s hs).2.trans ((congrArg _ h).trans (hτf b s' hs').2.symm))).2
  have hvel : ∀ b, ∀ s ∈ Ioo 0 (s₁ b), ∃ d > (0 : ℝ), curveVelocity (N.strand (rb b)) s =
      d • curveVel ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (rimLine M a b) (τf b s) := fun b s hs => by
    have hnb : Icc 0 (s₁ b) ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have h01 : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans (hs₁ b).2)
    have hd : DifferentiableAt ℝ (τf b) s := mdifferentiableAt_iff_differentiableAt.1
      (((hsmooth b s (Ioo_subset_Icc_self hs)).contMDiffAt h01).mdifferentiableAt (by simp))
    have hpos : 0 < τf b s := by
      rw [← hτ0 b]
      exact hmono b (left_mem_Icc.2 (hs₁ b).1.le) (Ioo_subset_Icc_self hs) hs.1
    have heq : N.strand (rb b) =ᶠ[𝓝 s] rimLine M a b ∘ τf b := by
      filter_upwards [hnb] with t ht
      exact (hτf b t ht).2
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (rimLine M a b) (τf b s)
    have hcv : curveVelocity (N.strand (rb b)) s =
        deriv (τf b) s • curveVel ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (rimLine M a b) (τf b s) := by
      rw [curveVelocity, mfderivWithin_of_mem_nhds h01]
      refine (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => A 1)
        (heq.mfderiv_eq.trans (mfderiv_comp s (mdifferentiableAt_rimLine a b hpos)
          hd.mdifferentiableAt))).trans ?_
      show L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (τf b) s (1 : ℝ)) = deriv (τf b) s • L 1
      rw [mfderiv_eq_fderiv, ← map_smul]
      congr 1
      rw [smul_eq_mul, mul_one]
      rfl
    have hne : deriv (τf b) s ≠ 0 := fun h0 => by
      have h := LinearIndependent.pair_iff.1
        (N.framing_independent (rb b) s (hsub b (Ioo_subset_Icc_self hs))) 1 0
      rw [one_smul, zero_smul, add_zero, hcv, h0, zero_smul] at h
      exact one_ne_zero (h rfl).1
    have hnn : 0 ≤ deriv (τf b) s := by
      rw [← derivWithin_of_mem_nhds hnb]
      exact (hmono b).monotoneOn.derivWithin_nonneg
    exact ⟨_, hnn.lt_of_ne' hne, hcv⟩
  -- the compact set
  set K : Set (M.sheet a).carrier := (⋃ c, N.plaque c '' unitSquare) ∪
    ((⋃ b, (fun s => (N.strand (rb b) s).1) '' Icc (s₁ b) 1) ∪
      ⋃ r ∈ {r | ∀ b, rb b ≠ r}, (fun s => (N.strand r s).1) '' Icc 0 1)
  have hsc : ∀ r, ContinuousOn (fun s => (N.strand r s).1) (Icc 0 1) := fun r =>
    continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn
  refine ⟨K, ?_, ?_, fun c => ?_, ?_⟩
  · refine (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (N.plaque_contMDiffOn c).continuousOn).union ((isCompact_iUnion fun b =>
        isCompact_Icc.image_of_continuousOn ((hsc _).mono (Icc_subset_Icc_left (hs₁ b).1.le))).union
        ?_)
    exact (toFinite _).isCompact_biUnion fun r _ => isCompact_Icc.image_of_continuousOn (hsc r)
  · refine union_subset (iUnion_subset fun c => image_subset_iff.2 fun q hq =>
      N.plaque_interior c q hq) (union_subset (iUnion_subset fun b => ?_) (iUnion₂_subset ?_))
    · rintro _ ⟨s, hs, rfl⟩
      exact (hplanar _ (hpl _)).2 s ⟨(hs₁ b).1.trans_le hs.1, hs.2⟩
    · rintro r hr _ ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | h0
      · have hnf : ¬ N.graph.IsFree (r, false) := fun hf => by
          obtain ⟨-, ⟨p, -, -⟩ | ⟨i, hi⟩⟩ := (hfree r false).1 hf
          · exact isEmptyElim p
          · obtain ⟨b, hb⟩ := hlegs i r hi
            exact hr b hb
        obtain ⟨c, q, hq, e⟩ := N.exists_plaque_eq_of_not_isFree hnf
        show (N.strand r (level false)).1 ∈ _
        rw [e]
        exact N.plaque_interior c q hq
      · exact (hplanar _ (hpl _)).2 s ⟨h0, hs.2⟩
  · exact subset_union_of_subset_left (subset_iUnion (fun c => N.plaque c '' unitSquare) c) _
  obtain ⟨τ₁, hτ₁, hle⟩ : ∃ τ₁ > (0 : ℝ), ∀ b, τ₁ ≤ τf b (s₁ b) := by
    rcases isEmpty_or_nonempty {b // M.owner b = a} with h | h
    · exact ⟨1, one_pos, fun b => isEmptyElim b⟩
    · obtain ⟨b, hb⟩ := Finite.exists_min fun b => τf b (s₁ b)
      refine ⟨τf b (s₁ b), ?_, hb⟩
      rw [← hτ0 b]
      exact hmono b (left_mem_Icc.2 (hs₁ b).1.le) (right_mem_Icc.2 (hs₁ b).1.le) (hs₁ b).1
  refine ⟨τ₁, hτ₁, ?_, ?_⟩
  · rintro z hz
    obtain ⟨b, v, hv, α, hα, β, hβ, γ, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Ioo (hs₁ b).1.le (hcont b)
      (show v ∈ Ioo (τf b 0) (τf b (s₁ b)) from ⟨(hτ0 b).symm ▸ hv.1, hv.2.trans_le (hle b)⟩)
    subst hsv
    obtain ⟨d, hd, hcv⟩ := hvel b s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := hsub b (Ioo_subset_Icc_self hs)
    refine ⟨rb b, s, hs', (hN.mem_region (rb b) hs').2 fun e _ => ?_, α / d, div_pos hα hd, β, hβ,
      γ / d, ?_⟩
    · cases e <;> simp only [level, Bool.false_eq_true, ↓reduceIte]
      exacts [hs.1.ne', (hs.2.trans (hs₁ b).2).ne]
    · rw [hcol, hfr _ hs', hcv, smul_smul, smul_smul, div_mul_cancel₀ _ hd.ne',
        div_mul_cancel₀ _ hd.ne']
      exact sigma_figure_ext (hτf b s (Ioo_subset_Icc_self hs)).2.symm rfl rfl _
  · rintro _ ⟨r, s, hs, hlt, α, hα, β, hβ, γ, rfl⟩ hK
    obtain ⟨b, rfl⟩ : ∃ b, rb b = r := not_forall_not.1 fun h =>
      hK (Or.inr (Or.inr (mem_iUnion₂.2 ⟨r, h, s, hs, rfl⟩)))
    have hsb : s < s₁ b := not_le.1 fun h =>
      hK (Or.inr (Or.inl (mem_iUnion.2 ⟨b, s, ⟨h, hs.2⟩, rfl⟩)))
    have h0 : 0 < s := hs.1.lt_of_ne fun h => by
      subst h
      rw [(hleg _ _ (hrb b)).1] at hlt
      rw [(D₀.isBoundaryDefining.eq_zero_iff _).2 ((M.sheet a).bdryPt_boundary _)] at hlt
      simp at hlt
    obtain ⟨d, hd, hcv⟩ := hvel b s ⟨h0, hsb⟩
    refine ⟨b, τf b s, ⟨?_, ?_⟩, τf b s, rfl, α * d, mul_pos hα hd, β, hβ, γ * d, ?_⟩
    · rw [← hτ0 b]
      exact hmono b (left_mem_Icc.2 (hs₁ b).1.le) ⟨hs.1, hsb.le⟩ h0
    · exact (hτf b s ⟨hs.1, hsb.le⟩).1.2.trans_lt (half_lt_self hδ)
    · rw [hcol, hfr _ hs, hcv, smul_smul, smul_smul]
      exact sigma_figure_ext (hτf b s ⟨hs.1, hsb.le⟩).2 rfl rfl _

end FieldTheoryResults.RTDefect

end
