/-
A planar drawing in a column chart moved by an isotopy of the plane.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkMotion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Strip
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs

/-!
# Motions in a column chart

An isotopy of the plane supported in the open square, pushed into the world sheet by a column chart
and cut off near the slice, moves a network which is planar over the rectangle of the chart.  In
the coordinates of the chart the moved network is the image of the first, it agrees with it off the
open square and has the same vectors.

## Main definitions

* `DefectTQFT.FRS.IsChartMove Γ φ M`: the motion `M` reads in the chart as the isotopy `φ`.

## Main results

* `DefectTQFT.FRS.exists_chartMotion`: the motion.
* `DefectTQFT.FRS.IsChartMove.isStripPart`: strips go to strips.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR Function
open RibbonGraphB (unitSquare openSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Over the rectangle of the chart the motion is the map of the isotopy at time `1`. -/
structure IsChartMove (Γ : ColumnChart X) (φ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    {N : Network X} (M : N.Motion) : Prop where
  support : φ.support ⊆ openSquare
  mem_rect : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (M.moved.strand r s).1 ∈ Γ '' columnRect ↔ (N.strand r s).1 ∈ Γ '' columnRect
  strand_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
    M.moved.strand r s = (Γ (φ.toFun 1 (Γ.inv (N.strand r s).1)), 0) ∧
      Γ.inv (M.moved.strand r s).1 = φ.toFun 1 (Γ.inv (N.strand r s).1) ∧
      M.moved.framing r s = (0, 1)
  /-- Off the support nothing moves nearby. -/
  eventually_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
    Γ.inv (N.strand r s).1 ∉ φ.support → M.moved.strand r =ᶠ[𝓝[Icc 0 1] s] N.strand r
  plaque_square : ∀ c, M.moved.plaque c '' unitSquare ⊆ Γ '' openSquare ↔
    N.plaque c '' unitSquare ⊆ Γ '' openSquare
  plaque_disjoint : ∀ c, Disjoint (M.moved.plaque c '' unitSquare) (Γ '' columnRect) ↔
    Disjoint (N.plaque c '' unitSquare) (Γ '' columnRect)
  plaque_eq : ∀ c, N.plaque c '' unitSquare ⊆ Γ '' openSquare → ∀ q ∈ unitSquare,
    M.moved.plaque c q = Γ (φ.toFun 1 (Γ.inv (N.plaque c q))) ∧
      Γ.inv (M.moved.plaque c q) = φ.toFun 1 (Γ.inv (N.plaque c q)) ∧
      Γ.inv (M.moved.plaque c q) ∈ openSquare
  mem_trace : ∀ q ∈ columnRect, Γ q ∈ M.moved.trace ↔ Γ (φ.invFun 1 q) ∈ N.trace
  component : ∀ x ∈ Γ ⁻¹' N.trace ∩ unitSquare,
    connectedComponentIn (Γ ⁻¹' M.moved.trace ∩ unitSquare) (φ.toFun 1 x) =
      φ.toFun 1 '' connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) x

/-- **The motion of a planar drawing in a column chart.** -/
theorem exists_chartMotion {D : Double X} {Γ : ColumnChart X} {N : Network X}
    (φ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (hφV : φ.support ⊆ openSquare)
    (hcoupon : ∀ c, N.plaque c '' unitSquare ⊆ Γ '' openSquare ∨
      Disjoint (N.plaque c '' unitSquare) (Γ '' columnRect))
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
      (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1)) :
    ∃ M : N.Motion, IsChartMove Γ φ M ∧
      Network.AgreeOn D.height N M.moved (Γ '' openSquare)ᶜ ∧
      HaveEqualVectors Z.map Z.unit D N M.moved := by
  have hVd : openSquare ⊆ Γ.dom := openSquare_subset_columnRect.trans Γ.rect_subset
  obtain ⟨ψ, hψs, hψt, hψi⟩ := φ.exists_push Γ.isOpen_dom Γ.dom_subset_interior Γ.contMDiffOn
    Γ.injOn (fun q hq => Γ.bijective_diff hq) (hφV.trans hVd)
  have hsuppS : ψ.support ⊆ Γ '' openSquare := hψs ▸ image_mono hφV
  have hsuppR : ψ.support ⊆ Γ '' columnRect :=
    hsuppS.trans (image_mono openSquare_subset_columnRect)
  -- the cut-off
  have hpos : ∀ x ∈ ψ.support, 0 < D.height x := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hsuppR hx
    refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e => ?_
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
      (Γ.mapsTo_interior (Γ.rect_subset hq)) ((D.isBoundaryDefining.eq_zero_iff _).1 e.symm)
  obtain ⟨m, hm, hmin⟩ := ψ.isCompact_support.exists_forall_le'
    (f := D.height) D.isBoundaryDefining.contMDiff.continuous.continuousOn (a := 0) hpos
  set b := Real.sqrt m / 2 with hb
  have hb0 : 0 < b := by positivity
  have hbh : ∀ x ∈ ψ.support, b ^ 2 < D.height x := fun x hx => by
    refine lt_of_lt_of_le ?_ (hmin x hx)
    rw [hb, div_pow, Real.sq_sqrt hm.le]
    linarith
  set M := N.slabMotion ψ (half_pos hb0) (half_lt_self hb0) with hM
  set N₁ := M.moved
  have hst : ∀ r s, N₁.strand r s = (ψ.toFun (heightCutoff (b / 2) b (N.strand r s).2)
      (N.strand r s).1, (N.strand r s).2) := fun r s => N.slabMotion_strand ψ _ _ r s
  have hpl : ∀ c q, N₁.plaque c q = ψ.toFun 1 (N.plaque c q) := fun _ _ => rfl
  have hone : heightCutoff (b / 2) b 0 = 1 :=
    heightCutoff_of_abs_le (half_pos hb0).le (half_lt_self hb0) (by simpa using (half_pos hb0).le)
  have hRiff : ∀ t x, ψ.toFun t x ∈ Γ '' columnRect ↔ x ∈ Γ '' columnRect :=
    ψ.toFun_mem_iff (Or.inl hsuppR)
  have hSiff : ∀ t x, ψ.toFun t x ∈ Γ '' openSquare ↔ x ∈ Γ '' openSquare :=
    ψ.toFun_mem_iff (Or.inl hsuppS)
  have hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ((N₁.strand r s).1 ∈ Γ '' columnRect ↔
      (N.strand r s).1 ∈ Γ '' columnRect) ∧ ((N.strand r s).1 ∈ Γ '' columnRect →
        N₁.strand r s = (ψ.toFun 1 (N.strand r s).1, 0)) := fun r s hs => by
    refine ⟨by rw [hst]; exact hRiff _ _, fun hR => ?_⟩
    rw [hst, (hslice r s hs hR).1, hone]
  -- the preimages of the traces
  have hfixφ : ∀ q, q ∉ openSquare → φ.toFun 1 q = q ∧ φ.invFun 1 q = q := fun q hq =>
    ⟨φ.fixed 1 q fun h' => hq (hφV h'), φ.inv_fixed 1 fun h' => hq (hφV h')⟩
  have hφrect : ∀ q ∈ columnRect, φ.toFun 1 q ∈ columnRect ∧ φ.invFun 1 q ∈ columnRect :=
    fun q hq => by
    by_cases h' : q ∈ φ.support
    · exact ⟨openSquare_subset_columnRect (hφV (φ.mapsTo_support 1 h')),
        openSquare_subset_columnRect (hφV (φ.mapsTo_support_inv 1 h'))⟩
    · rw [φ.fixed 1 q h', φ.inv_fixed 1 h']
      exact ⟨hq, hq⟩
  have htrace : ∀ x ∈ Γ '' columnRect, ψ.toFun 1 x ∈ N₁.trace ↔ x ∈ N.trace := fun x hx => by
    constructor
    · rintro (hx' | hx')
      · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hx'
        rw [hpl] at e
        exact Or.inl (mem_iUnion.2 ⟨c, q, hq, LeftInverse.injective (ψ.left_inv 1) e⟩)
      · obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 hx'
        have hR : (N.strand r s).1 ∈ Γ '' columnRect :=
          (hstrand r s hs).1.1 (by
            rw [show (N₁.strand r s).1 = ψ.toFun 1 x from e]; exact (hRiff 1 x).2 hx)
        have e' := congrArg Prod.fst ((hstrand r s hs).2 hR)
        exact Or.inr (mem_iUnion.2 ⟨r, s, hs,
          LeftInverse.injective (ψ.left_inv 1) (e'.symm.trans e)⟩)
    · rintro (hx' | hx')
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx'
        exact Or.inl (mem_iUnion.2 ⟨c, q, hq, hpl c q⟩)
      · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx'
        exact Or.inr (mem_iUnion.2 ⟨r, s, hs, congrArg Prod.fst ((hstrand r s hs).2 hx)⟩)
  have hpre : ∀ q ∈ columnRect, Γ q ∈ N₁.trace ↔ Γ (φ.invFun 1 q) ∈ N.trace := fun q hq => by
    have hi := (hφrect q hq).2
    rw [← htrace _ (mem_image_of_mem Γ hi), hψt 1 _ (Γ.rect_subset hi), φ.right_inv]
  have hsquare : ∀ q ∈ unitSquare, φ.invFun 1 q ∈ unitSquare ∧ φ.toFun 1 q ∈ unitSquare :=
    fun q hq => by
    have hsub : openSquare ⊆ unitSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    by_cases h' : q ∈ φ.support
    · exact ⟨hsub (hφV (φ.mapsTo_support_inv 1 h')), hsub (hφV (φ.mapsTo_support 1 h'))⟩
    · rw [φ.fixed 1 q h', φ.inv_fixed 1 h']
      exact ⟨hq, hq⟩
  have hK : Γ ⁻¹' N₁.trace ∩ unitSquare = φ.toFun 1 '' (Γ ⁻¹' N.trace ∩ unitSquare) := by
    refine Subset.antisymm (fun q hq => ⟨φ.invFun 1 q, ⟨?_, (hsquare q hq.2).1⟩, φ.right_inv 1 q⟩)
      ?_
    · exact (hpre q (unitSquare_subset_columnRect hq.2)).1 hq.1
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨(hpre _ (hφrect q (unitSquare_subset_columnRect hq.2)).1).2 ?_, (hsquare q hq.2).2⟩
      rw [φ.left_inv]
      exact hq.1
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (φ.diffeo 1).toHomeomorph
  have hcomp : ∀ x ∈ Γ ⁻¹' N.trace ∩ unitSquare,
      connectedComponentIn (Γ ⁻¹' N₁.trace ∩ unitSquare) (φ.toFun 1 x) =
        φ.toFun 1 '' connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) x := fun x hx => by
    rw [hK]
    exact (e.image_connectedComponentIn hx).symm
  refine ⟨M, ⟨hφV, fun r s hs => (hstrand r s hs).1, fun r s hs hR => ⟨?_, ?_, ?_⟩,
    fun r s hs hR hns => ?_, fun c => ?_, fun c => ?_, fun c hc q hq => ?_, hpre, hcomp⟩, ?_,
    Network.haveEqualVectors_slabMotion Z N ψ _ _ hbh⟩
  · have hdom := image_mono Γ.rect_subset hR
    rw [(hstrand r s hs).2 hR, ← hψt 1 _ (Γ.inv_mem hdom), Γ.apply_inv hdom]
  · obtain ⟨q, hq, e⟩ := hR
    rw [congrArg Prod.fst ((hstrand r s hs).2 ⟨q, hq, e⟩), ← e, hψt 1 _ (Γ.rect_subset hq),
      Γ.inv_apply (Γ.rect_subset (hφrect q hq).1), Γ.inv_apply (Γ.rect_subset hq)]
  · refine (mfderiv_slabLift_one ψ (contDiff_heightCutoff (b / 2) b)
      (heightCutoff_eventuallyEq (half_pos hb0).le (half_lt_self hb0) (by
        rw [(hslice r s hs hR).1, abs_zero]; exact half_pos hb0)) (N.framing r s)).trans ?_
    rw [(hslice r s hs hR).2]
    exact Prod.ext (ContinuousLinearMap.map_zero _) rfl
  · obtain ⟨q, hq, e⟩ := hR
    have hns' : (N.strand r s).1 ∉ ψ.support := by
      rw [hψs]
      rintro ⟨p, hp, e'⟩
      refine hns ?_
      rwa [← e, Γ.inv_apply (Γ.rect_subset hq),
        ← Γ.injOn (hVd (hφV hp)) (Γ.rect_subset hq) (e'.trans e.symm)]
    filter_upwards [((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn) s
      hs).preimage_mem_nhdsWithin (ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds hns')]
      with u hu
    exact slabLift_eq_self ψ _ (contDiff_heightCutoff (b / 2) b) 1 (Or.inl hu)
  · constructor
    · rintro hc _ ⟨q, hq, rfl⟩
      exact (hSiff 1 _).1 (hc ⟨q, hq, hpl c q⟩)
    · rintro hc _ ⟨q, hq, rfl⟩
      rw [hpl]
      exact (hSiff 1 _).2 (hc (mem_image_of_mem _ hq))
  · simp only [disjoint_left, forall_mem_image]
    refine forall₂_congr fun q hq => ?_
    rw [hpl, hRiff]
  · obtain ⟨p, hp, e⟩ := hc (mem_image_of_mem _ hq)
    have hφp : φ.toFun 1 p ∈ openSquare := by
      by_cases h' : p ∈ φ.support
      exacts [hφV (φ.mapsTo_support 1 h'), (φ.fixed 1 p h').symm ▸ hp]
    rw [show M.moved.plaque c q = _ from hpl c q, ← e, hψt 1 _ (hVd hp), Γ.inv_apply (hVd hp),
      Γ.inv_apply (hVd hφp)]
    exact ⟨rfl, rfl, hφp⟩
  · have hkeep : ∀ p : X.carrier × ℝ, p.1 ∉ ψ.support →
        slabLift ψ _ (contDiff_heightCutoff (b / 2) b) 1 p = p ∧
        ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ, (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (slabLift ψ _ (contDiff_heightCutoff (b / 2) b) 1) p v :
            EuclideanSpace ℝ (Fin 2) × ℝ) = v := fun p hp => by
      refine ⟨slabLift_eq_self ψ _ _ 1 (Or.inl hp), fun v => ?_⟩
      have hev : ⇑(slabLift ψ _ (contDiff_heightCutoff (b / 2) b) 1) =ᶠ[𝓝 p] id := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds hp)] with p' hp'
        exact slabLift_eq_self ψ _ _ 1 (Or.inl hp')
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    have hopen : ∀ p, (M.toDiffeomorph p).2 ^ 2 < D.height (M.toDiffeomorph p).1 ↔
        p.2 ^ 2 < D.height p.1 := fun p => by
      show (slabLift ψ _ (contDiff_heightCutoff (b / 2) b) 1 p).2 ^ 2 <
        D.height (slabLift ψ _ (contDiff_heightCutoff (b / 2) b) 1 p).1 ↔ _
      by_cases hp : p.1 ∈ ψ.support ∧ |p.2| < b
      · have hlt : p.2 ^ 2 < b ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
        rw [slabLift_apply]
        exact iff_of_true (hlt.trans (hbh _ (ψ.mapsTo_support _ hp.1))) (hlt.trans (hbh _ hp.1))
      · rw [slabLift_eq_self]
        rcases not_and_or.1 hp with h' | h'
        exacts [Or.inl h', Or.inr
          (heightCutoff_of_le_abs (half_pos hb0).le (half_lt_self hb0) (not_lt.1 h'))]
    have hoff : ∀ x, x ∉ Γ '' openSquare → x ∉ ψ.support := fun x hx h' => hx (hsuppS h')
    have hmove : ∀ z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C,
        z.1.1 ∉ Γ '' openSquare → movePoint M.toDiffeomorph z = z := fun z hz =>
      Network.figurePoint_ext (hkeep _ (hoff _ hz)).1 ((hkeep _ (hoff _ hz)).2 _)
        ((hkeep _ (hoff _ hz)).2 _)
    have hcoupon : ∀ w ∈ N.couponFigure, (∃ q, (w.1 q).1 ∉ Γ '' openSquare) →
        (fun w => (M.toDiffeomorph ∘ w.1, w.2)) w = w := fun w hw ⟨q, hq⟩ => by
      obtain ⟨c, hc⟩ := Network.exists_plaque_of_mem_couponFigure hw
      refine Prod.ext (funext fun q' => ?_) rfl
      obtain ⟨p, hp, e'⟩ := hc q'
      obtain ⟨p₀, hp₀, e₀⟩ := hc q
      refine slabLift_eq_self ψ _ (contDiff_heightCutoff (b / 2) b) 1 (Or.inl ?_)
      rw [e']
      rcases hcoupon c with hs | hd
      · exact absurd (by rw [e₀]; exact hs (mem_image_of_mem _ hp₀)) hq
      · exact fun h' => hd.notMem_of_mem_left (mem_image_of_mem _ hp) (hsuppR h')
    refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun w => ⟨?_, ?_⟩⟩
    · rintro ⟨hz, hzS⟩
      refine ⟨?_, hzS⟩
      rw [M.strandFigure_moved hopen]
      exact ⟨z, hz, hmove z hzS⟩
    · rintro ⟨hz, hzS⟩
      rw [M.strandFigure_moved hopen] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      have hz₀S : z₀.1.1 ∉ Γ '' openSquare := fun h' => hzS ((hSiff _ _).2 h')
      rw [hmove z₀ hz₀S]
      exact ⟨hz₀, hz₀S⟩
    · rintro ⟨hw, q, hq⟩
      refine ⟨?_, q, hq⟩
      rw [M.couponFigure_moved]
      exact ⟨w, hw, hcoupon w hw ⟨q, hq⟩⟩
    · rintro ⟨hw, q, hq⟩
      rw [M.couponFigure_moved] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      have hq₀ : (w₀.1 q).1 ∉ Γ '' openSquare := fun h' => hq ((hSiff _ _).2 h')
      rw [hcoupon w₀ hw₀ ⟨q, hq₀⟩]
      exact ⟨hw₀, q, hq₀⟩

namespace IsChartMove

variable {Γ : ColumnChart X} {φ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} {N : Network X}
  {M : N.Motion}

/-- Points off the open square stay. -/
theorem fixed (hM : IsChartMove Γ φ M) {q : ℝ × ℝ} (hq : q ∉ openSquare) :
    φ.toFun 1 q = q ∧ φ.invFun 1 q = q :=
  ⟨φ.fixed 1 q fun h => hq (hM.support h), φ.inv_fixed 1 fun h => hq (hM.support h)⟩

/-- In a band beyond either edge the moved drawing is the first. -/
theorem exists_band (hM : IsChartMove Γ φ M) : ∃ ε > 0, ∀ q ∈ φ.support, ε < q.2 ∧ q.2 < 1 - ε := by
  rcases φ.support.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun q hq => by rw [he] at hq; exact hq.elim⟩
  obtain ⟨q₀, hq₀, hmax⟩ := φ.isCompact_support.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨q₁, hq₁, hmin⟩ := φ.isCompact_support.exists_isMinOn hne continuous_snd.continuousOn
  have h0 := (hM.support hq₀).2.2
  have h1 := (hM.support hq₁).2.1
  refine ⟨min (q₁.2 / 2) ((1 - q₀.2) / 2), lt_min (by linarith) (by linarith), fun q hq => ?_⟩
  have e0 : q.2 ≤ q₀.2 := hmax hq
  have e1 : q₁.2 ≤ q.2 := hmin hq
  constructor <;>
    linarith [min_le_left (q₁.2 / 2) ((1 - q₀.2) / 2), min_le_right (q₁.2 / 2) ((1 - q₀.2) / 2)]

/-- Places on the top edge keep their linking. -/
theorem component_top_iff (hM : IsChartMove Γ φ M) {x y : ℝ}
    (hx : (x, (1 : ℝ)) ∈ Γ ⁻¹' N.trace ∩ unitSquare) :
    (y, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' M.moved.trace ∩ unitSquare) (x, 1) ↔
      (y, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (x, 1) := by
  have hfix : ∀ z : ℝ, φ.toFun 1 (z, 1) = (z, 1) := fun z =>
    (hM.fixed fun h => lt_irrefl (1 : ℝ) h.2.2).1
  conv_lhs => rw [← hfix x, ← hfix y, hM.component _ hx]
  constructor
  · rintro ⟨p, hp, e⟩
    rwa [LeftInverse.injective (φ.left_inv 1) e] at hp
  · exact fun h => ⟨_, h, rfl⟩

/-- Every point of the moved drawing in the square is linked as the point it comes from. -/
theorem linked {n : ℕ} {a : Fin n → ℝ} (hM : IsChartMove Γ φ M)
    (htop : ∀ i, (a i, (1 : ℝ)) ∈ Γ ⁻¹' N.trace ∩ unitSquare)
    (h : ∀ x ∈ Γ ⁻¹' N.trace ∩ unitSquare,
      ∃ i, x ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (a i, 1)) :
    ∀ x ∈ Γ ⁻¹' M.moved.trace ∩ unitSquare,
      ∃ i, x ∈ connectedComponentIn (Γ ⁻¹' M.moved.trace ∩ unitSquare) (a i, 1) := fun x hx => by
  have hsub : openSquare ⊆ unitSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hinv : φ.invFun 1 x ∈ unitSquare := by
    by_cases h' : x ∈ φ.support
    · exact hsub (hM.support (φ.mapsTo_support_inv 1 h'))
    · rw [φ.inv_fixed 1 h']
      exact hx.2
  obtain ⟨i, hi⟩ := h _ ⟨(hM.mem_trace x (unitSquare_subset_columnRect hx.2)).1 hx.1, hinv⟩
  refine ⟨i, ?_⟩
  rw [← (hM.fixed (q := (a i, 1)) fun h' => lt_irrefl (1 : ℝ) h'.2.2).1, hM.component _ (htop i)]
  exact ⟨_, hi, φ.right_inv 1 x⟩

/-- **Strips go to strips.** -/
theorem isStripPart (hM : IsChartMove Γ φ M) {n m : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}
    (h : IsStripPart Γ N a b) : IsStripPart Γ M.moved a b := by
  obtain ⟨ε, hε, hstr⟩ := h.straight
  obtain ⟨ε₀, hε₀, hband⟩ := hM.exists_band
  refine ⟨h.strictMono, h.strictMono_bottom, h.mem_Ioo, h.mem_Ioo_bottom,
    fun c => (h.coupon c).imp (hM.plaque_square c).2 (hM.plaque_disjoint c).2,
    fun r s hs hR => ?_, fun p hp => ?_, fun q hq hqT => ?_,
    min ε ε₀, lt_min hε hε₀, fun q hq => ⟨fun hqε => ?_, fun hqε => ?_⟩⟩
  · have hR' := (hM.mem_rect r s hs).1 hR
    exact ⟨congrArg Prod.snd (hM.strand_eq r s hs hR').1, (hM.strand_eq r s hs hR').2.2⟩
  · have hlev : RibbonGraphB.level p.2 ∈ Icc (0 : ℝ) 1 := by
      rcases p with ⟨_, _ | _⟩ <;> simp [RibbonGraphB.level]
    exact h.ends p ((hM.mem_rect p.1 _ hlev).1 hp)
  · have hi := (hM.mem_trace q hq).1 hqT
    by_cases h' : q ∈ φ.support
    · exact (hM.support h').1
    · rw [φ.inv_fixed 1 h'] at hi
      exact h.inside q hq hi
  · have hns : q ∉ φ.support := fun h' => by linarith [(hband q h').2, min_le_right ε ε₀]
    rw [hM.mem_trace q hq, φ.inv_fixed 1 hns]
    exact (hstr q hq).1 (by linarith [min_le_left ε ε₀])
  · have hns : q ∉ φ.support := fun h' => by linarith [(hband q h').1, min_le_right ε ε₀]
    rw [hM.mem_trace q hq, φ.inv_fixed 1 hns]
    exact (hstr q hq).2 (by linarith [min_le_left ε ε₀])

end IsChartMove

end DefectTQFT.FRS

end
