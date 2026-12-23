/-
A network of the prescription drawn in an adapted collar is carried by a filling.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Adapted
import Canon.DefectTQFT.Proofs.FRS.Filling.Carry
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic
import Canon.Lemmas.RibbonGraph.Examples

/-!
# Fillings for networks of the prescription

Let the shadow of a network of the prescription lie along the collar `c`, let its framings be
smooth in their classes, its columns start vertically in the direction of the marks, and its
boundary legs with negative germ start with vertical framing.  It is then fitted to a connecting
manifold adapted to `c`, so some cobordism of the construction carries it.

## Main results

* `DefectTQFT.FRS.isFitted_of_isAdaptedTo`: the network is fitted.
* `DefectTQFT.FRS.exists_isFRSCobordism_of_collar`: the cobordism exists.
-/

open CategoryTheory MonoidalCategory Set Function Filter DGGPR Manifold RibbonGraphB Bundle
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {N : Network X} {D : Double X}

namespace Network

/-- The colour of a ribbon that ends at the bottom base of a coupon is that of its place. -/
theorem bottom_getElem? {c : Fin N.graph.coupons} (hc : N.HasShape c) {i : ℕ}
    {r : Fin N.graph.ribbons} (h : (N.graph.legs c false)[i]? = some (r, true)) :
    (N.kind c).bottom[i]? = some (N.colouring.ribbon r) := by
  obtain ⟨bot, top, ⟨hbot, -⟩, hcol, -⟩ := hc
  rw [hbot, List.getElem?_map] at h
  obtain ⟨r', hr', he⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : r' = r := congrArg Prod.fst he
  rw [← hcol, List.getElem?_map, hr']
  rfl

/-- Every place of the bottom base of a coupon has a ribbon ending there. -/
theorem exists_bottom {c : Fin N.graph.coupons} (hc : N.HasShape c) {i : ℕ}
    (hi : i < (N.kind c).bottom.length) :
    ∃ r, (N.graph.legs c false)[i]? = some (r, true) := by
  obtain ⟨bot, top, ⟨hbot, -⟩, hcol, -⟩ := hc
  rw [← hcol, List.length_map] at hi
  exact ⟨bot[i], by rw [hbot, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl⟩

/-- The height of a framing along a ribbon is continuous. -/
theorem continuousOn_framing_snd (r : Fin N.graph.ribbons) :
    ContinuousOn (fun s => (N.framing r s).2) (Icc 0 1) := by
  have h := (contMDiff_equivTangentBundleProd (I := 𝓡∂ 2) (M := X.carrier) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ) (n := 0)).continuous.comp_continuousOn (N.framing_continuousOn r)
  have h' := continuous_snd.comp_continuousOn
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn h))
  exact h'

/-- A framing which is vertical just after the start of a ribbon is vertical at the start. -/
theorem framing_fst_zero {r : Fin N.graph.ribbons}
    (h : ∀ᶠ s in 𝓝[Ioo 0 1] (0 : ℝ), (N.framing r s).1 = 0) : (N.framing r 0).1 = 0 := by
  have : (𝓝[Ioo 0 1] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  have h0 := (continuous_fst.comp_continuousOn
    ((contMDiff_equivTangentBundleProd (I := 𝓡∂ 2) (M := X.carrier) (I' := 𝓘(ℝ, ℝ))
      (M' := ℝ) (n := 0)).continuous.comp_continuousOn (N.framing_continuousOn r)) 0
    (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self
  set φ := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) (N.strand r 0).1
  have hbase : (N.strand r 0).1 ∈ φ.baseSet :=
    mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) _
  let T : ℝ → TangentBundle (𝓡∂ 2) X.carrier := fun s => ⟨(N.strand r s).1, (N.framing r s).1⟩
  have hT : ContinuousWithinAt T (Ioo 0 1) 0 := h0
  have hlim : Tendsto (fun s => (φ (T s)).2) (𝓝[Ioo 0 1] (0 : ℝ)) (𝓝 (φ (T 0)).2) :=
    ((φ.continuousOn.continuousAt (φ.open_source.mem_nhds
      (φ.mem_source.2 hbase))).snd).comp_continuousWithinAt hT
  have hzero : (φ (T 0)).2 = 0 := by
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    have hev : ∀ᶠ s in 𝓝[Ioo 0 1] (0 : ℝ), (N.strand r s).1 ∈ φ.baseSet :=
      ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡∂ 2))).continuousAt.comp_continuousWithinAt hT).eventually_mem
          (φ.open_baseSet.mem_nhds hbase)
    filter_upwards [h, hev] with s hs hsb
    show (0 : EuclideanSpace ℝ (Fin 2)) = (φ ⟨(N.strand r s).1, (N.framing r s).1⟩).2
    rw [hs]
    exact ((φ.linear ℝ hsb).map_zero).symm
  exact (φ.linearEquivAt ℝ _ hbase).injective
    ((show φ.linearEquivAt ℝ _ hbase (N.framing r 0).1 = 0 from hzero).trans (map_zero _).symm)

/-- A ribbon of a network of the prescription stays inside the region except at free ends, which
lie on the double. -/
theorem IsFRS.mem_region (hN : N.IsFRS D) (r : Fin N.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (N.strand r s).2 ^ 2 ≤ D.height (N.strand r s).1 ∧
      ((∀ b, N.graph.IsFree (r, b) → s ≠ level b) →
        (N.strand r s).2 ^ 2 < D.height (N.strand r s).1) := by
  obtain ⟨⟨-, -, -, -, -, hfree⟩, ⟨hplanar, -, hleg, Φ, O, -, hΦ⟩, -⟩ := hN
  have hpos : ∀ x, x ∈ (𝓡∂ 2).interior X.carrier → 0 < D.height x := fun x hx =>
    (D.isBoundaryDefining.nonneg x).lt_of_ne fun h0 =>
      disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hx
        ((D.isBoundaryDefining.eq_zero_iff _).1 h0.symm)
  have hend : ∀ b, ¬ N.graph.IsFree (r, b) →
      (N.strand r (level b)).2 ^ 2 < D.height (N.strand r (level b)).1 := fun b hb => by
    obtain ⟨c, q, hq, he⟩ := N.exists_plaque_eq_of_not_isFree hb
    rw [he]
    simpa using hpos _ (N.plaque_interior c q hq)
  have hinner : s ∈ Ioo (0 : ℝ) 1 → (N.strand r s).2 ^ 2 < D.height (N.strand r s).1 := by
    intro hs'
    by_cases hr : N.IsPlanar r
    · rw [(hplanar r hr).1 s hs]
      simpa using hpos _ ((hplanar r hr).2 s ⟨hs'.1, hs'.2.le⟩)
    · simp only [IsPlanar, not_forall, not_not] at hr
      obtain ⟨p, above, hp⟩ := hr
      obtain ⟨-, -, -, -, -, -, hin, -⟩ := (hΦ p).2.2.2.2.2.2.2.2.2 above r hp
      exact (hin s hs').2
  by_cases hb : ∃ b, N.graph.IsFree (r, b) ∧ s = level b
  · obtain ⟨b, hb, rfl⟩ := hb
    refine ⟨le_of_eq ?_, fun h => absurd rfl (h b hb)⟩
    obtain ⟨rfl, h | h⟩ := (hfree r b).1 hb
    · obtain ⟨p, above, hp⟩ := h
      obtain ⟨-, -, -, -, -, -, hp0, -, -, hcol⟩ := hΦ p
      obtain ⟨g, -, hg0, -, hproj, hsnd, -⟩ := hcol above r hp
      show (N.strand r 0).2 ^ 2 = D.height (N.strand r 0).1
      rw [hproj 0 (left_mem_Icc.2 zero_le_one), hg0, mul_zero, hp0, hsnd, mul_pow,
        Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
      cases above <;> simp
    · obtain ⟨b, hb⟩ := h
      show (N.strand r 0).2 ^ 2 = D.height (N.strand r 0).1
      rw [(hleg b r hb).1, (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)]
      exact zero_pow two_ne_zero
  · push Not at hb
    suffices (N.strand r s).2 ^ 2 < D.height (N.strand r s).1 from ⟨this.le, fun _ => this⟩
    rcases hs.1.eq_or_lt with h | h
    · subst h
      exact hend false fun hf => hb false hf rfl
    rcases hs.2.eq_or_lt with h' | h'
    · subst h'
      exact hend true fun hf => hb true hf rfl
    exact hinner ⟨h, h'⟩

/-- Near its start the ribbon of a boundary field runs on the line of the collar. -/
theorem eventually_leg_on_line {c : BoundaryCollar X.carrier}
    (hN : N.IsFRS D) (hd : N.IsShiftedBoundary c.depth c.proj) {b : X.Bdry}
    {r : Fin N.graph.ribbons} (hb : N.IsBoundaryLeg b r) {q : c.base.carrier}
    (hq : c.point 0 q = X.bdryPt b) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), ∃ τ ∈ Icc 0 τ₀, N.strand r s = (c.point τ q, 0) := by
  obtain ⟨⟨-, -, -, hfield, -, -⟩, ⟨hplanar, -, hleg, -⟩, -⟩ := hN
  obtain ⟨c₀, hc₀, hl₀⟩ := hb
  have hb : N.IsBoundaryLeg b r := ⟨c₀, hc₀, hl₀⟩
  have hslice := (hplanar r hb.isPlanar).1
  set γ : Icc (0 : ℝ) 1 → X.carrier := fun s => (N.strand r s).1 with hγ
  have hγc : Continuous γ :=
    (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn).domRestrict
  have hγi : Injective γ := fun s t h => Subtype.ext (N.strand_injective r r s s.2 t t.2
    (Prod.ext h ((hslice s s.2).trans (hslice t t.2).symm))).2
  have hemb : Topology.IsClosedEmbedding γ := hγc.isClosedEmbedding hγi
  set K : Set X.carrier := ⋃ i, N.plaque i '' unitSquare with hK
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (N.plaque_contMDiffOn i).continuousOn).isClosed
  have hbK : X.bdryPt b ∉ K := fun h => by
    obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (N.plaque_interior i u hu)
      (he ▸ X.bdryPt_boundary b)
  have hpoint : Continuous fun τ => c.point τ q :=
    c.isLocalDiffeomorph.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const)
  obtain ⟨τ₁, hτ₁, hτK⟩ : ∃ τ₁ > (0 : ℝ), ∀ τ ∈ Icc 0 τ₁, c.point τ q ∉ K := by
    have h0 : ∀ᶠ τ in 𝓝 (0 : ℝ), c.point τ q ∉ K :=
      (hpoint.tendsto 0).eventually (hKc.isOpen_compl.mem_nhds (show c.point 0 q ∈ Kᶜ from
        hq ▸ hbK))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h0
    refine ⟨ε / 2, half_pos hε, fun τ hτ => hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    linarith [hτ.2]
  set τ₂ : ℝ := min (min τ₀ τ₁) 1 with hτ₂
  have hτ₂pos : 0 < τ₂ := lt_min (lt_min hτ₀ hτ₁) one_pos
  set L : Set X.carrier := (fun τ => c.point τ q) '' Icc 0 τ₂ with hL
  have hsub : L ⊆ range γ := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ1 : τ ≤ 1 := hτ.2.trans (min_le_right _ _)
    have hline : c.point τ q ∈ collarLine c.depth c.proj (X.bdryPt b) :=
      ⟨(c.depth_point hτ.1 (hτ1.trans one_le_two) q).le.trans hτ1,
        hq ▸ c.proj_point τ q⟩
    rcases hd.2.2.2.1 b _ hline with ⟨r', ⟨c', hc', hl'⟩, s, hs, he⟩ | ⟨c', -, hmem⟩
    · obtain rfl : c' = c₀ := (hfield b).unique hc' hc₀
      obtain rfl : r' = r := congrArg Prod.fst (Option.some.inj (hl'.symm.trans hl₀))
      exact ⟨⟨s, hs⟩, he⟩
    · exact absurd (mem_iUnion.2 ⟨c', hmem⟩)
        (hτK τ ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩)
  have hS : _root_.IsPreconnected ((fun s : Icc (0 : ℝ) 1 => (s : ℝ)) '' (γ ⁻¹' L)) := by
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    rw [← hemb.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
    exact isPreconnected_Icc.image _ hpoint.continuousOn
  obtain ⟨s₁, hs₁⟩ := hsub ⟨τ₂, right_mem_Icc.2 hτ₂pos.le, rfl⟩
  have hs₁0 : (0 : ℝ) < s₁ := s₁.2.1.lt_of_ne fun h0 => by
    have h1 : c.point τ₂ q = c.point 0 q := hs₁.symm.trans
      ((congrArg Prod.fst (show N.strand r s₁ = (X.bdryPt b, 0) by
        rw [← h0]; exact (hleg b r hb).1)).trans hq.symm)
    exact hτ₂pos.ne' (c.point_injective hτ₂pos.le le_rfl h1).1
  have h0mem : (0 : ℝ) ∈ (fun s : Icc (0 : ℝ) 1 => (s : ℝ)) '' (γ ⁻¹' L) :=
    ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, ⟨0, left_mem_Icc.2 hτ₂pos.le,
      hq.trans (congrArg Prod.fst (hleg b r hb).1).symm⟩, rfl⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs₁0))
    self_mem_nhdsWithin] with s ⟨hlt, hs⟩
  obtain ⟨s', ⟨τ, hτ, he⟩, rfl⟩ := hS.Icc_subset h0mem ⟨s₁, ⟨τ₂, right_mem_Icc.2 hτ₂pos.le,
    hs₁.symm⟩, rfl⟩ ⟨hs.1, (hlt : s < s₁).le⟩
  exact ⟨τ, ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩,
    Prod.ext he.symm (hslice _ s'.2)⟩

end Network

omit [RightRigidCategory C] in
/-- A curve in `X × ℝ` which stands over one point has vertical velocity. -/
theorem curveVelocity_fst_eq_zero {f : ℝ → X.carrier × ℝ} {p : X.carrier} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    (hp : ∀ᶠ t in 𝓝[Icc 0 1] s, (f t).1 = p) : (curveVelocity f s).1 = 0 := by
  have h1 := (contMDiff_fst.mdifferentiableAt (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (n := ∞) (by simp)
    (x := f s)).hasMFDerivAt.comp_hasMFDerivWithinAt s
      ((hf s hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (Prod.fst ∘ f) (Icc (0 : ℝ) 1) s 0 :=
    (hasMFDerivWithinAt_const p (Icc (0 : ℝ) 1) s).congr_of_eventuallyEq hp
      (hp.self_of_nhdsWithin hs)
  have h3 := (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc zero_lt_one s hs)).eq h1 h2
  rw [mfderiv_fst] at h3
  exact congrArg (fun L => L (1 : ℝ)) h3

/-- **Fitting**: a network of the prescription along the collar `c` is fitted to a connecting
manifold adapted to `c`. -/
theorem isFitted_of_isAdaptedTo {W : BordismB (DecoratedSurface.empty (C := C)).surface
      D.surface.surface} {e : W.carrier → X.carrier × ℝ} {c : BoundaryCollar X.carrier} {ρ δ : ℝ}
    (hW : IsAdaptedTo D W e c ρ δ) (hN : N.IsFRS D)
    (hd : N.IsShiftedBoundary c.depth c.proj)
    (hsmooth : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasSmoothFramingAt N r s)
    (hcolumn : ∀ p above r, N.IsVertical p above r → ∀ m ∈ D.surface.marks,
      D.incl m.pt = N.strand r 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
        (N.strand r s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ), (N.framing r s).1 =
          β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
            EuclideanSpace ℝ (Fin 2)))
    (hnegative : ∀ b r, N.IsBoundaryLeg b r →
      ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (N.framing r s).1 = 0) :
    IsFitted D W e N := by
  obtain ⟨hshape, hbulk, -, hfield, -, hfree⟩ := hN.1
  obtain ⟨hplanar, hvert, hleg, Φ, O, -, hΦ⟩ := hN.2.1
  have hnhds : (𝓝[Ioo 0 1] (0 : ℝ)) ≤ 𝓝[Icc 0 1] 0 := nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ⟨fun r => exists_smoothFraming_of_local (hsmooth r),
    fun r s hs => (hN.mem_region r hs).1, fun r s hs => (hN.mem_region r hs).2,
    fun b hb => ?_, fun m hm => ?_⟩
  · obtain ⟨r, a⟩ := b
    obtain ⟨rfl, ⟨p, above, hp⟩ | ⟨i, hi⟩⟩ := (hfree r a).1 hb
    · -- a column
      obtain ⟨m, hm, hpt, hpos, hcol, -⟩ := D.marks_bulk p above
      obtain ⟨-, -, -, -, -, -, hp0, -, -, hcolumns⟩ := hΦ p
      obtain ⟨g, -, hg0, -, hproj, hsnd, hin, -⟩ := hcolumns above r hp
      set σ : ℝ := if above then 1 else -1 with hσ
      have hstart : N.strand r 0 = D.incl m.pt := hpt.symm ▸ Prod.ext
        ((hproj 0 (left_mem_Icc.2 zero_le_one)).trans (by rw [hg0, mul_zero, hp0])) hsnd
      refine ⟨m, hm, ?_, hpos.trans (by simp [RibbonGraphB.upward, N.dir_eq]), hstart, ?_⟩
      · obtain ⟨c₀, hc₀, hl⟩ := hp
        have h := N.bottom_getElem? (hshape c₀) hl
        rw [hc₀] at h
        rw [hcol]
        cases above <;> simpa [CouponKind.bottom] using h
      have hroot : 0 < Real.sqrt (D.height (X.bulkPt p)) := Real.sqrt_pos.2
        ((D.isBoundaryDefining.nonneg _).lt_of_ne fun h0 =>
          disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (X.bulkPt_interior p)
            ((D.isBoundaryDefining.eq_zero_iff _).1 h0.symm))
      have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
      set u : ℝ → ℝ := fun s => 1 - σ * (N.strand r s).2 / Real.sqrt (D.height (X.bulkPt p))
        with hu
      have hu0 : u 0 = 0 := by
        show 1 - σ * (N.strand r 0).2 / _ = 0
        rw [hsnd, ← mul_assoc, hσ2, one_mul, div_self hroot.ne', sub_self]
      have huc : ContinuousOn u (Icc 0 1) := continuousOn_const.sub
        ((continuousOn_const.mul (continuous_snd.comp_continuousOn
          (N.strand_contMDiffOn r).continuousOn)).div_const _)
      have hup : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), u s ≤ δ ∧ u s < 1 :=
        (huc 0 (left_mem_Icc.2 zero_le_one)).eventually (show ∀ᶠ x in 𝓝 (u 0), x ≤ δ ∧ x < 1 by
          rw [hu0]
          exact (eventually_le_nhds hW.depth_pos).and (eventually_lt_nhds one_pos))
      have hev := hcolumn p above r hp m hm hstart.symm
      filter_upwards [hup, hev, eventually_eventually_nhdsWithin.2 hev, self_mem_nhdsWithin]
        with s ⟨hle, hlt⟩ ⟨hfst, β, hβ, hν⟩ hnear hs
      have hnn : 0 ≤ u s := by
        show 0 ≤ 1 - σ * (N.strand r s).2 / _
        rw [sub_nonneg, div_le_one hroot]
        have h2 : (N.strand r s).2 ^ 2 ≤ D.height (X.bulkPt p) := hfst ▸ (hN.mem_region r hs).1
        refine (le_abs_self _).trans ?_
        rw [abs_mul, show |σ| = 1 by rw [hσ]; split_ifs <;> norm_num, one_mul]
        exact Real.abs_le_sqrt h2
      have hmp : (D.incl m.pt).1 = X.bulkPt p := congrArg Prod.fst hpt
      obtain ⟨hline, hpush⟩ := hW.over_bulk (u s) ⟨hnn, hle⟩ m p hmp
      have hstr : N.strand r s = e (W.outCollar (halfLineMk (u s), m.pt)) := by
        rw [hline, hpt]
        refine Prod.ext hfst ?_
        show (N.strand r s).2 = (1 - (1 - σ * (N.strand r s).2 / _)) * (σ * _)
        field_simp
        linear_combination (norm := ring_nf) -(N.strand r s).2 * hσ2
      have hvel0 := curveVelocity_fst_eq_zero hs (N.strand_contMDiffOn r)
        (hnear.mono fun t ht => ht.1)
      have hvel : (curveVelocity (N.strand r) s).2 ≠ 0 := fun h0 =>
        one_ne_zero ((LinearIndependent.pair_iff.1 (N.framing_independent r s hs)) 1 0
          (by rw [one_smul, zero_smul, add_zero]; exact Prod.ext hvel0 h0)).1
      refine ⟨u s, β, ((N.framing r s).2 - β * ((1 - u s) *
        rateAlong (fun z => (D.incl z).2) m.pt m.vec)) / (curveVelocity (N.strand r) s).2, hβ,
        hstr, ?_⟩
      rw [hpush]
      refine Prod.ext ?_ ?_
      · let P : EuclideanSpace ℝ (Fin 2) :=
          mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec
        show (N.framing r s).1 = β • P + _ • (curveVelocity (N.strand r) s).1
        rw [hvel0, smul_zero, add_zero]
        exact hν
      · show (N.framing r s).2 =
          β * ((1 - u s) * rateAlong (fun z => (D.incl z).2) m.pt m.vec) +
            _ / (curveVelocity (N.strand r) s).2 * (curveVelocity (N.strand r) s).2
        rw [div_mul_cancel₀ _ hvel]
        ring
    · -- the ribbon of a boundary field
      obtain ⟨m, hm, hpt, hpos, hcol, hvec, hrpos, hrneg⟩ := D.marks_bdry i
      have hstart : N.strand r 0 = D.incl m.pt := (hleg i r hi).1.trans hpt.symm
      refine ⟨m, hm, ?_, hpos.trans (by simp [RibbonGraphB.upward, N.dir_eq]), hstart, ?_⟩
      · obtain ⟨c₀, hc₀, hl⟩ := hi
        have h := N.bottom_getElem? (hshape c₀) hl
        rw [hc₀] at h
        rw [hcol]
        simpa [CouponKind.bottom] using h
      obtain ⟨q, hq⟩ := c.mem_boundary_iff.1 (X.bdryPt_boundary i)
      set rate : ℝ := rateAlong (fun z => (D.incl z).2) m.pt m.vec with hrate
      have hzero : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (N.framing r s).1 = 0 ∧
          0 < (N.framing r s).2 * rate := by
        have hsnd := (N.continuousOn_framing_snd r) 0 (left_mem_Icc.2 zero_le_one)
        by_cases hg : IsBoundaryPositive X.orientation (X.bdryPt i) (X.bdryVec i)
        · have hIoo : ∀ s ∈ Ioo (0 : ℝ) 1, N.framing r s = (0, 1) :=
            hvert r hi.isPlanar fun b hb => by
              obtain ⟨c₁, hc₁, hl₁⟩ := hb
              obtain ⟨c₂, hc₂, hl₂⟩ := hi
              rw [(N.graph.eq_of_mem_legs (List.mem_of_getElem? hl₁)
                (List.mem_of_getElem? hl₂)).1, hc₂] at hc₁
              cases hc₁
              exact hg
          have h0 : (N.framing r 0).1 = 0 :=
            N.framing_fst_zero (eventually_nhdsWithin_of_forall fun s hs => by rw [hIoo s hs])
          have h1 : (N.framing r 0).2 = 1 := by
            have : (𝓝[Ioo 0 1] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
            refine tendsto_nhds_unique (hsnd.mono_left hnhds) (tendsto_const_nhds.congr' ?_)
            exact eventually_nhdsWithin_of_forall fun s hs =>
              (congrArg Prod.snd (hIoo s hs)).symm
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s hs hs1
          rcases hs.1.eq_or_lt with rfl | hpos
          · exact ⟨h0, by rw [h1, one_mul]; exact hrpos hg⟩
          · rw [hIoo s ⟨hpos, hs1⟩]
            exact ⟨rfl, by rw [one_mul]; exact hrpos hg⟩
        · have hneg := hnegative i r hi hg
          filter_upwards [hneg, hsnd.eventually
            (eventually_lt_nhds ((hleg i r hi).2 hg).1.2)] with s h1 h2
          exact ⟨h1, mul_pos_of_neg_of_neg h2 (hrneg hg)⟩
      have hτ : 0 < ρ * δ := mul_pos hW.speed_pos hW.depth_pos
      filter_upwards [N.eventually_leg_on_line hN hd hi hq hτ, hzero]
        with s ⟨τ, hτmem, hstr⟩ ⟨hν, hsign⟩
      set σ : ℝ := τ / ρ with hσ
      have hσmem : σ ∈ Icc 0 δ :=
        ⟨div_nonneg hτmem.1 hW.speed_pos.le, (div_le_iff₀' hW.speed_pos).2 hτmem.2⟩
      obtain ⟨hline, hpush⟩ := hW.at_seam σ hσmem m hm q
        (hpt.trans (by rw [hq]))
      obtain ⟨a, ha, hpush⟩ := hpush hvec
      have hrate0 : rate ≠ 0 := right_ne_zero_of_mul hsign.ne'
      refine ⟨σ, (N.framing r s).2 / (a * rate), 0, ?_, ?_, ?_⟩
      · rw [show (N.framing r s).2 / (a * rate) =
          (N.framing r s).2 * rate / (a * rate ^ 2) by field_simp]
        exact div_pos hsign (mul_pos ha (pow_two_pos_of_ne_zero hrate0))
      · rw [hline, hstr, hσ, mul_div_cancel₀ _ hW.speed_pos.ne']
      · rw [hpush, zero_smul, add_zero]
        refine Prod.ext (hν.trans (smul_zero _).symm) ?_
        show (N.framing r s).2 = (N.framing r s).2 / (a * rate) * (a * rate)
        rw [div_mul_cancel₀ _ (mul_ne_zero ha.ne' hrate0)]
  · rcases D.marks_over m hm with ⟨p, hp⟩ | ⟨i, hi⟩
    · have hsq : (D.incl m.pt).2 ^ 2 = D.height (X.bulkPt p) := hp ▸ D.incl_level m.pt
      obtain ⟨above, habove⟩ : ∃ above : Bool, (D.incl m.pt).2 =
          (if above then 1 else -1) * Real.sqrt (D.height (X.bulkPt p)) := by
        rw [← hsq, Real.sqrt_sq_eq_abs]
        rcases le_total 0 (D.incl m.pt).2 with h | h
        · exact ⟨true, by simp [abs_of_nonneg h]⟩
        · exact ⟨false, by simp [abs_of_nonpos h]⟩
      obtain ⟨c₀, hc₀, -⟩ := hbulk p
      obtain ⟨r, hr⟩ := N.exists_bottom (hshape c₀) (i := if above then 0 else 2)
        (by rw [hc₀]; cases above <;> simp [CouponKind.bottom])
      have hp' : N.IsVertical p above r := ⟨c₀, hc₀, hr⟩
      obtain ⟨-, -, -, -, -, -, hp0, -, -, hcolumns⟩ := hΦ p
      obtain ⟨g, -, hg0, -, hproj, hsnd, -⟩ := hcolumns above r hp'
      refine ⟨(r, false), (hfree r false).2 ⟨rfl, Or.inl ⟨p, above, hp'⟩⟩, Prod.ext ?_ ?_⟩
      · show (N.strand r 0).1 = _
        rw [hproj 0 (left_mem_Icc.2 zero_le_one), hg0, mul_zero, hp0]
        exact hp
      · exact hsnd.trans habove.symm
    · obtain ⟨c₀, hc₀, -⟩ := hfield i
      obtain ⟨r, hr⟩ := N.exists_bottom (hshape c₀) (i := 1)
        (by rw [hc₀]; simp [CouponKind.bottom])
      have hi' : N.IsBoundaryLeg i r := ⟨c₀, hc₀, hr⟩
      refine ⟨(r, false), (hfree r false).2 ⟨rfl, Or.inr ⟨i, hi'⟩⟩,
        (hleg i r hi').1.trans (Prod.ext hi ?_)⟩
      have hsq : (D.incl m.pt).2 ^ 2 = 0 := (D.incl_level m.pt).trans
        ((D.isBoundaryDefining.eq_zero_iff _).2 (hi ▸ X.bdryPt_boundary i))
      exact ((pow_eq_zero_iff two_ne_zero).1 hsq).symm

/-- **Existence of fillings**: a network of the prescription drawn along a collar, with smooth
framings and ends standing at the marks, is carried by a cobordism of the construction. -/
theorem exists_isFRSCobordism_of_collar (hN : N.IsFRS D) (c : BoundaryCollar X.carrier)
    (hd : N.IsShiftedBoundary c.depth c.proj)
    (hsmooth : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasSmoothFramingAt N r s)
    (hcolumn : ∀ p above r, N.IsVertical p above r → ∀ m ∈ D.surface.marks,
      D.incl m.pt = N.strand r 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
        (N.strand r s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ), (N.framing r s).1 =
          β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
            EuclideanSpace ℝ (Fin 2)))
    (hnegative : ∀ b r, N.IsBoundaryLeg b r →
      ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (N.framing r s).1 = 0) :
    ∃ M, IsFRSCobordism D M := by
  obtain ⟨W, e, ρ, δ, he, hW⟩ := exists_isAdaptedTo D c
  obtain ⟨G, hG⟩ := IsFitted.exists_isCarried he
    (isFitted_of_isAdaptedTo hW hN hd hsmooth hcolumn hnegative)
  exact ⟨_, isFRSCobordism_iff.2 ⟨N, hN, hG⟩⟩

end DefectTQFT.FRS

end
