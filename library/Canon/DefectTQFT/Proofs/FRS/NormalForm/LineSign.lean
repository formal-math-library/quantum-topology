/-
The direction and the colours of the line of the module ribbons.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.StarLaws
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Depth
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Legs
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.CollarMap
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.LineDirection

/-!
# The line of the module ribbons

A coupon on the line of depth `1` is crossed upwards by it with the boundary on its right, so the
module ribbons run forwards along it, and each carries the module of the boundary segment over
which it runs.

## Main results

* `DefectTQFT.FRS.Network.IsStarred.module_forward`: the direction.
* `DefectTQFT.FRS.Network.IsStarred.colour_line`: the colours.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {N : Network X} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier}

/-- Where a square crosses the line, its vertical vectors keep the depth and its horizontal ones
lower it. -/
theorem squareDeriv_of_crossesAt (hcol : IsCollar depth proj) {c : Fin N.graph.coupons} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hcross : CrossesAt depth (N.plaque c) x₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (N.plaque c (x₀, t))
      (squareDeriv (N.plaque c) (x₀, t) (0, 1))) = 0 ∧
    (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (N.plaque c (x₀, t))
      (squareDeriv (N.plaque c) (x₀, t) (1, 0))) < 0 := by
  have hq : (x₀, t) ∈ RibbonGraphB.unitSquare := ⟨Ioo_subset_Icc_self hx₀, ht⟩
  set p := N.plaque c (x₀, t) with hp
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth p
  let Q : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (N.plaque c) RibbonGraphB.unitSquare (x₀, t)
  have hF : HasFDerivWithinAt (depth ∘ N.plaque c) (L.comp Q) RibbonGraphB.unitSquare (x₀, t) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (((hcol.1.contMDiff.mdifferentiableAt (x := p)
        (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt
        (x₀, t) (((N.plaque_contMDiffOn c) (x₀, t) hq).mdifferentiableWithinAt
          (by simp)).hasMFDerivWithinAt)
  -- along the line the depth is constant
  have hv : HasDerivWithinAt (fun u => (depth ∘ N.plaque c) (x₀, u)) (L (Q (0, 1))) (Icc 0 1) t :=
    hF.comp_hasDerivWithinAt (f := fun u => ((x₀, u) : ℝ × ℝ)) t
      ((hasDerivWithinAt_const t (Icc (0 : ℝ) 1) x₀).prodMk (hasDerivWithinAt_id t _))
      fun u hu => ⟨Ioo_subset_Icc_self hx₀, hu⟩
  have hv0 : L (Q (0, 1)) = 0 :=
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ hv
      ((hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : ℝ)).congr
        (fun u hu => (hcross (x₀, u) ⟨Ioo_subset_Icc_self hx₀, hu⟩).1.2 rfl)
        ((hcross (x₀, t) hq).1.2 rfl))
  have hh : HasDerivAt (fun u => (depth ∘ N.plaque c) (u, t)) (L (Q (1, 0))) x₀ :=
    (hF.comp_hasDerivWithinAt (f := fun u => ((u, t) : ℝ × ℝ)) x₀
      ((hasDerivWithinAt_id x₀ (Icc (0 : ℝ) 1)).prodMk (hasDerivWithinAt_const x₀ _ t))
      fun u hu => ⟨hu, ht⟩).hasDerivAt (Icc_mem_nhds hx₀.1 hx₀.2)
  have hle : L (Q (1, 0)) ≤ 0 := by
    have h := hh.tendsto_slope.mono_left (nhdsWithin_mono x₀ (s := Ioi x₀) fun u (hu : x₀ < u) =>
      hu.ne')
    refine le_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx₀.2)] with u hu hu1
    rw [slope_def_field]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.2 (le_of_lt hu))
    have h1 := (hcross (u, t) ⟨⟨hx₀.1.le.trans (le_of_lt hu), le_of_lt hu1⟩, ht⟩).2.2 hu
    have h2 := (hcross (x₀, t) hq).1.2 rfl
    simp only [Function.comp_apply, sub_nonpos]
    linarith
  refine ⟨hv0, hle.lt_of_ne fun h0 => hcol.mfderiv_ne_zero (x := p) ?_ ?_⟩
  · exact ((hcross (x₀, t) hq).1.2 rfl).le
  · obtain ⟨b, hb, -⟩ := N.plaque_positive c (x₀, t) hq
    refine ContinuousLinearMap.ext fun v => DFunLike.congr_fun
      (b.ext (f₁ := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth p).toLinearMap) (f₂ := 0) fun i => ?_) v
    rw [hb]
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j
    · exact h0
    · exact hv0

variable (hN : N.IsSettled D depth proj W) (hstar : N.IsStarred W U depth proj)
include hN hstar

omit hstar in
/-- A module ribbon crosses the bottom base of its coupon on the line. -/
theorem IsSettled.module_end {r : Fin N.graph.ribbons} (hr : N.EndsAsModule r) :
    ∃ c, N.IsLineCoupon c ∧ (r, true) ∈ N.graph.legs c false ∧
      (N.graph.legs c false)[0]? = some (r, true) ∧
      ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesAt depth (N.plaque c) x₀ ∧
        (∀ y, N.kind c = .boundaryVertex y →
          ∃ t ∈ Icc (0 : ℝ) 1, proj (N.plaque c (x₀, t)) = y.1) ∧
        (N.strand r 1).1 = N.plaque c (x₀, 0) ∧
        IsAttachedAt (N.strand r) (N.framing r) (N.plaque c) true false x₀ := by
  obtain ⟨c, hc, hl⟩ := hr
  have hmem := List.mem_of_getElem? hl
  obtain ⟨x₀, hx₀, hcross, hname⟩ := hN.shifted.2.2.1 c hc
  obtain ⟨xs, -, hxs, hf⟩ := N.legs_attached c false
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  rw [List.forall₂_iff_get] at hf
  have hat := hf.2 i hi (hf.1 ▸ hi)
  simp only [List.get_eq_getElem, he] at hat
  have hi' : i < xs.length := hf.1 ▸ hi
  have hpt : (N.strand r 1).1 = N.plaque c (xs[i], 0) := by
    have := congrArg Prod.fst hat.1
    simpa [RibbonGraphB.level] using this
  have hx : xs[i] = x₀ := by
    refine (hcross (xs[i], 0) ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem hi')),
      left_mem_Icc.2 zero_le_one⟩).1.1 ?_
    rw [← hpt]
    exact hN.shifted.2.1 r ⟨c, hc, hl⟩ 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨c, hc.symm, hmem, hl, x₀, hx₀, hcross, hname, hx ▸ hpt, hx ▸ hat⟩

omit hstar in
/-- **Module ribbons run forwards.** -/
theorem IsSettled.module_forward {r : Fin N.graph.ribbons} (hr : N.EndsAsModule r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {n : TangentSpace (𝓡∂ 2) (N.strand r s).1}
    (hn : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (N.strand r s).1 n) < 0) :
    IsPositivePair X.orientation (N.strand r s).1 n (curveVelocity (N.strand r) s).1 := by
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, depth (N.strand r u).1 = 1 := hN.shifted.2.1 r hr
  have hpl : N.IsPlanar r := hN.isPlanar_of_depth hs (hd s hs).le
  set f : ℝ → X.carrier := fun u => (N.strand r u).1 with hf
  have hvel : ∀ u ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) u (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        (curveVelocity (N.strand r) u).1 := by
    intro u hu
    have h1 := ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
      (N.strand r u)).comp_hasMFDerivWithinAt u
      ((N.strand_contMDiffOn r u hu).mdifferentiableWithinAt
        (n := ∞) (by simp)).hasMFDerivWithinAt).mfderivWithin
      (uniqueDiffOn_Icc zero_lt_one u hu).uniqueMDiffWithinAt
    exact DFunLike.congr_fun h1 (1 : ℝ)
  have hne : ∀ u ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) u (1 : ℝ) ≠ 0 := fun u hu => by
    refine N.mfderivWithin_fst_strand_ne_zero r hu (hN.slice r hpl u hu) ?_
    have : (𝓝[Icc (0 : ℝ) 1 \ {u}] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rcases eq_or_lt_of_le hu.2 with h | h
      · refine closure_mono (show Ico 0 u ⊆ Icc (0 : ℝ) 1 \ {u} from fun v hv =>
          ⟨⟨hv.1, hv.2.le.trans hu.2⟩, hv.2.ne⟩) ?_
        rw [closure_Ico (by linarith)]
        exact ⟨hu.1, le_rfl⟩
      · refine closure_mono (show Ioc u 1 ⊆ Icc (0 : ℝ) 1 \ {u} from fun v hv =>
          ⟨⟨hu.1.trans hv.1.le, hv.2⟩, hv.1.ne'⟩) ?_
        rw [closure_Ioc h.ne]
        exact ⟨le_rfl, hu.2⟩)
    refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with v hv using hN.slice r hpl v hv.1
  have hdesc : ∀ u ∈ Icc (0 : ℝ) 1, ∃ n : TangentSpace (𝓡∂ 2) (f u),
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (f u) n) < 0 := fun u hu => by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hN.isCollar.mfderiv_ne_zero (hd u hu).le)
    rcases lt_or_gt_of_ne (show (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (f u) v) ≠ 0 from hv)
      with h | h
    · exact ⟨v, h⟩
    · refine ⟨-v, ?_⟩
      rw [map_neg]
      exact (neg_lt_zero (α := ℝ)).2 h
  rcases forall_isPositivePair_or_neg X.orientation hN.isCollar.1.contMDiff
    (N.contMDiffOn_fst_strand r) hne hdesc hd with hpos | hneg
  · rw [← hvel s hs]
    exact hpos s hs n hn
  exfalso
  obtain ⟨c, -, -, -, x₀, hx₀, hcross, -, hpt, -, ⟨a, β, hβ, hat⟩, -⟩ := hN.module_end hr
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hv0, hh0⟩ := squareDeriv_of_crossesAt hN.isCollar hx₀ hcross
    (left_mem_Icc.2 zero_le_one)
  have hq : ((x₀, (0 : ℝ)) : ℝ × ℝ) ∈ RibbonGraphB.unitSquare :=
    ⟨Ioo_subset_Icc_self hx₀, left_mem_Icc.2 zero_le_one⟩
  set p := N.plaque c (x₀, 0) with hp
  set ξ : EuclideanSpace ℝ (Fin 2) := squareDeriv (N.plaque c) (x₀, 0) (1, 0) with hξ
  set η : EuclideanSpace ℝ (Fin 2) := squareDeriv (N.plaque c) (x₀, 0) (0, 1) with hη
  set v : EuclideanSpace ℝ (Fin 2) := (curveVelocity (N.strand r) 1).1 with hvdef
  have hve : v = (-a) • ξ + β • η := by
    have h := congrArg Prod.fst hat
    simp only [RibbonGraphB.outward, RibbonGraphB.level, Bool.false_eq_true, ↓reduceIte,
      Prod.smul_fst] at h
    simp only [neg_smul, one_smul, mul_neg, mul_one] at h
    rw [hvdef, ← neg_neg (curveVelocity (N.strand r) 1).1, h]
    module
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth p
  have hker : L v = 0 := by
    have h1' := ((hN.isCollar.1.contMDiff.mdifferentiableAt (x := f 1)
      (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt 1
        ((N.contMDiffOn_fst_strand r 1 h1).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (depth ∘ f) (Icc (0 : ℝ) 1) 1 0 :=
      (hasMFDerivWithinAt_const (1 : ℝ) _ _).congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin fun u hu => hd u hu) (hd 1 h1)
    have hu := (uniqueDiffOn_Icc zero_lt_one 1 h1).uniqueMDiffWithinAt
    have h3 := DFunLike.congr_fun ((h1'.mfderivWithin hu).symm.trans (h2.mfderivWithin hu))
      (1 : ℝ)
    have h4 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (f 1) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = 0 := by
      rw [hvdef, ← hvel 1 h1]
      exact h3
    rw [show f 1 = p from hpt] at h4
    exact h4
  have hLξ : L ξ < 0 := hh0
  have hLη : L η = 0 := hv0
  rw [hve, map_add, map_smul, map_smul, hLη, smul_zero, add_zero, smul_eq_mul] at hker
  have ha : a = 0 := by
    rcases mul_eq_zero.1 hker with h | h
    · linarith
    · exact absurd h hLξ.ne
  rw [ha, neg_zero, zero_smul, zero_add] at hve
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation p
  have hpq := (hσ _ _).1 (N.plaque_positive c _ hq)
  have key : ∀ z : X.carrier, z = p → ∀ w : EuclideanSpace ℝ (Fin 2),
      (∀ n : TangentSpace (𝓡∂ 2) z, (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth z n) < 0 →
        IsPositivePair X.orientation z n (show TangentSpace (𝓡∂ 2) z from -w)) →
      0 < σ * area ξ (-w) := by
    rintro z rfl w h
    exact (hσ _ _).1 (h ξ hLξ)
  have hk := key (f 1) hpt v fun n' hn' => by
    rw [hvdef, ← hvel 1 h1]
    exact hneg 1 h1 n' hn'
  have h5 : area ξ (-v) = -β * area ξ η := by
    rw [hve]
    simp only [area, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h5] at hk
  have h6 : 0 < σ * area ξ η := hpq
  nlinarith

/-- **A module ribbon carries the module of the segment under it.** -/
theorem IsStarred.colour_line (hlegs : N.HasStraightLegs depth proj) (P : RayData N U)
    {r : Fin N.graph.ribbons} (hr : N.EndsAsModule r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)} (hy : proj (N.strand r s).1 = y.1) :
    N.colouring.ribbon r = (X.segmentLabel y).X := by
  obtain ⟨c₀, hc₀, -, hl0, x₀, hx₀, hcross, hname, hpt, hat⟩ := hN.module_end hr
  obtain ⟨⟨bot, top, hlegsAre, hbot, -, -⟩, hout⟩ := hN.boundary c₀ hc₀
  set c : {c // N.IsOuterCoupon W c} := ⟨c₀, hout⟩
  obtain ⟨a, ha, ha2, hsq, -⟩ := P.square c
  obtain ⟨hline, -⟩ := (hstar.star c).line hc₀
  have hmap : ∀ t ∈ Icc (0 : ℝ) 1, ((x₀, t) : ℝ × ℝ) ∈ RibbonGraphB.unitSquare :=
    fun t ht => ⟨Ioo_subset_Icc_self hx₀, ht⟩
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, depth (N.plaque c₀ (x₀, t)) = 1 :=
    fun t ht => (hcross _ (hmap t ht)).1.2 rfl
  have hsqc : ∀ t ∈ Icc (0 : ℝ) 1, N.plaque c₀ (x₀, t) ∈ (U c).carrier := fun t ht => by
    obtain ⟨h1, h2⟩ := (hsq _).1 (mem_image_of_mem _ (hmap t ht))
    refine ⟨h1, ?_⟩
    rw [mem_preimage, mem_closedBall, dist_eq_norm]
    have h3 : P.core (Sum.inl c) < (U c).radius := (P.hasRays (Sum.inl c)).lt
    linarith [Net.norm_le_two_mul_maxAbs ((U c).coord (N.plaque c₀ (x₀, t)) - (U c).centre)]
  -- over a field only the centre of its coupon lies on the line
  have honly : ∀ b, ∀ x : X.carrier, depth x = 1 → proj x = X.bdryPt b →
      ∃ c', N.kind c' = .boundaryField b ∧ x ∈ N.plaque c' '' RibbonGraphB.unitSquare := by
    intro b x hx hxb
    rcases hN.shifted.2.2.2.1 b x ⟨hx.le, hxb⟩ with ⟨r', hb, u, hu, rfl⟩ | h
    · exact absurd ((hlegs.line b r' hb).2 u hu).1 (by simp [hx])
    · exact h
  have hcentre : ∀ b, N.kind c₀ = .boundaryField b → ∀ t ∈ Icc (0 : ℝ) 1,
      proj (N.plaque c₀ (x₀, t)) = X.bdryPt b →
        (U c).coord (N.plaque c₀ (x₀, t)) = (U c).centre := by
    intro b hb t ht he
    have hcm := (U c).openPart_subset_carrier (U c).centrePt_mem_openPart
    have hcd : depth (U c).centrePt = 1 := (hline _ hcm).2.1.2 (by rw [(U c).coord_centrePt])
    rw [hN.isCollar.2.2.2.2.injOn (show depth (N.plaque c₀ (x₀, t)) ≤ 1 from (hd1 t ht).le) hcd.le
      (Prod.ext (he.trans ((hstar.star c).field b hb).symm) ((hd1 t ht).trans hcd.symm)),
      (U c).coord_centrePt]
  have hbase : proj (N.plaque c₀ (x₀, 0)) ∉ range X.bdryPt := by
    rintro ⟨b, hb⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    obtain ⟨c', hk, q, hq, hqe⟩ := honly b _ (hd1 0 h0) hb.symm
    obtain rfl : c₀ = c' := (N.plaque_injective c₀ c' _ (hmap 0 h0) q hq hqe.symm).1
    have hc := hcentre b hk 0 h0 hb.symm
    have h2 := (hstar.abs_coord_of_base hN P (c := c) hc₀ ha ha2 hsq hx₀ false
      (by simpa [RibbonGraphB.level] using hd1 0 h0)).2
    simp only [RibbonGraphB.level, Bool.false_eq_true, ↓reduceIte] at h2
    rw [hc, sub_self, abs_zero] at h2
    exact ha.ne h2
  -- the ribbon stays over one segment
  have hmem : ∀ u ∈ Icc s 1, proj (N.strand r u).1 ∈
      (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
    refine ⟨(hN.isCollar.2.2.2.2.mapsTo (hN.shifted.2.1 r hr u hu').le).1, fun hb => ?_⟩
    obtain ⟨b, hb⟩ := hb
    have hd := hN.shifted.2.1 r hr u hu'
    obtain ⟨c', -, q, hq, hqe⟩ := honly b _ hd hb.symm
    obtain ⟨e, top', -, hue, -⟩ := exists_level_of_mem_plaque hu'
      (hN.slice r (hN.isPlanar_of_depth hu' hd.le) u hu') hq hqe.symm
    cases e
    · obtain rfl : u = 0 := by simpa [RibbonGraphB.level] using hue
      have hs0 : s = 0 := le_antisymm hu.1 hs.1
      exact y.2.2 ⟨b, by rw [← hy, hs0]; exact hb⟩
    · obtain rfl : u = 1 := by simpa [RibbonGraphB.level] using hue
      exact hbase ⟨b, by rw [← hpt]; exact hb⟩
  set f : ℝ → X.carrier := fun u => proj (N.strand r u).1 with hfdef
  have hfc : ContinuousOn f (Icc s 1) := fun u hu =>
    ((hN.isCollar.2.1 _ (hN.shifted.2.1 r hr u
      ⟨hs.1.trans hu.1, hu.2⟩).le).continuousAt).comp_continuousWithinAt
      (f := fun u => (N.strand r u).1) ((N.continuousOn_fst_strand r u ⟨hs.1.trans hu.1, hu.2⟩).mono
        fun v hv => ⟨hs.1.trans hv.1, hv.2⟩)
  have hseg : ∀ (g : ℝ → X.carrier) (I : Set ℝ), _root_.IsPreconnected I → ContinuousOn g I →
      ∀ (hg : ∀ u ∈ I, g u ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt) {u u' : ℝ}
        (hu : u ∈ I) (hu' : u' ∈ I),
        X.segmentLabel ⟨g u, hg u hu⟩ = X.segmentLabel ⟨g u', hg u' hu'⟩ := by
    intro g I hI hgc hg u u' hu hu'
    have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 hI
    exact (X.isLocallyConstant_segmentLabel.comp_continuous
      (f := fun v : I => (⟨g v.1, hg v.1 v.2⟩ :
        ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)))
      (hgc.domRestrict.subtype_mk _)).apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨u', hu'⟩
  have h10 : X.segmentLabel y =
      X.segmentLabel ⟨f 1, hmem 1 (right_mem_Icc.2 hs.2)⟩ := by
    rw [← hseg f _ isPreconnected_Icc hfc hmem (left_mem_Icc.2 hs.2) (right_mem_Icc.2 hs.2)]
    exact congrArg X.segmentLabel (Subtype.ext hy.symm)
  rw [h10]
  set g : ℝ → X.carrier := fun t => proj (N.plaque c₀ (x₀, t)) with hgdef
  have hgc : ContinuousOn g (Icc 0 1) := fun t ht =>
    ((hN.isCollar.2.1 _ (hd1 t ht).le).continuousAt).comp_continuousWithinAt
      (f := fun t => N.plaque c₀ (x₀, t)) (((N.plaque_contMDiffOn c₀).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        hmap) t ht)
  have hf1 : f 1 = g 0 := by rw [hfdef, hgdef]; exact congrArg proj hpt
  have hcol : ∀ M, (N.kind c₀).bottom.head? = some M → N.colouring.ribbon r = M := by
    intro M hM
    rw [← hbot] at hM
    rw [hlegsAre.1] at hl0
    cases hb' : bot with
    | nil => rw [hb'] at hl0; simp at hl0
    | cons m l =>
      rw [hb'] at hl0 hM
      simp at hl0 hM
      rw [← hl0]
      exact hM
  -- the coupon names the segment
  have hg0 : ∀ t₁ ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc 0 t₁, g t ∉ range X.bdryPt) →
      ∀ z : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), z.1 = g t₁ →
        X.segmentLabel ⟨f 1, hmem 1 (right_mem_Icc.2 hs.2)⟩ = X.segmentLabel z := by
    intro t₁ ht₁ hav z hz
    have hg : ∀ t ∈ Icc 0 t₁, g t ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := fun t ht =>
      ⟨(hN.isCollar.2.2.2.2.mapsTo (hd1 t ⟨ht.1, ht.2.trans ht₁.2⟩).le).1, hav t ht⟩
    rw [show (⟨f 1, hmem 1 (right_mem_Icc.2 hs.2)⟩ :
      ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)) = ⟨g 0, hg 0 ⟨le_rfl, ht₁.1⟩⟩ from
        Subtype.ext hf1,
      hseg g _ isPreconnected_Icc (hgc.mono (Icc_subset_Icc_right ht₁.2)) hg
        (left_mem_Icc.2 ht₁.1) (right_mem_Icc.2 ht₁.1)]
    exact congrArg X.segmentLabel (Subtype.ext hz.symm)
  have hfield : ∀ b t, t ∈ Icc (0 : ℝ) 1 → g t = X.bdryPt b → N.kind c₀ = .boundaryField b := by
    intro b t ht he
    obtain ⟨c', hk, q, hq, hqe⟩ := honly b _ (hd1 t ht) he
    exact (N.plaque_injective c₀ c' _ (hmap t ht) q hq hqe.symm).1 ▸ hk
  rcases hc₀ with ⟨b, hb⟩ | ⟨y', hy'⟩
  swap
  · obtain ⟨t₁, ht₁, he⟩ := hname y' hy'
    rw [hg0 t₁ ht₁ (fun t ht ⟨b', hb'⟩ => by
      simpa [hy'] using hfield b' t ⟨ht.1, ht.2.trans ht₁.2⟩ hb'.symm) y' he.symm]
    exact hcol _ (by rw [hy']; rfl)
  refine (hcol (X.bdrySource b).X (by rw [hb]; rfl)).trans (congrArg Mod.X ?_)
  -- the centre of the square over the insertion
  have hcm := (U c).openPart_subset_carrier (U c).centrePt_mem_openPart
  have hcd : depth (U c).centrePt = 1 := (hline _ hcm).2.1.2 (by rw [(U c).coord_centrePt])
  obtain ⟨⟨x', tc⟩, hq, hqe⟩ : (U c).centrePt ∈ N.plaque c₀ '' RibbonGraphB.unitSquare :=
    (hsq _).2 ⟨(U c).centrePt_mem_source, by simp [(U c).coord_centrePt, Net.maxAbs, ha.le]⟩
  obtain rfl : x₀ = x' := ((hcross _ hq).1.1 (by rw [hqe]; exact hcd)).symm
  have htc : tc ∈ Icc (0 : ℝ) 1 := hq.2
  have hgt : g tc = X.bdryPt b := by
    show proj (N.plaque c₀ (x₀, tc)) = X.bdryPt b
    rw [hqe]
    exact (hstar.star c).field b hb
  have hbefore : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ tc → g t ∉ range X.bdryPt := by
    rintro t ht hne ⟨b', hb'⟩
    have hk := hfield b' t ht hb'.symm
    rw [hb] at hk
    obtain rfl : b = b' := (CouponKind.boundaryField.injEq _ _).mp hk
    have h1 := hcentre b hb t ht hb'.symm
    have h2 := hcentre b hb tc htc hgt
    refine hne (Prod.mk.inj (N.plaque_injective c₀ c₀ _ (hmap t ht) _ hq
      ((U c).coord.injOn (by rw [(U c).coord_source]; exact (hsqc t ht).1)
        (by rw [(U c).coord_source]; exact (hsqc tc htc).1) (h1.trans h2.symm))).2).2
  have htc0 : 0 < tc := htc.1.lt_of_ne fun h =>
    hbase ⟨b, by rw [← hgt, hgdef, ← h]⟩
  set p := N.plaque c₀ (x₀, tc) with hpdef
  have hpp : proj p = X.bdryPt b := hgt
  obtain ⟨v, hv⟩ := exists_isBoundaryPositive X.orientation (X.bdryPt b)
  obtain ⟨O, hO, hlabel⟩ := X.segmentLabel_near b v hv
  obtain ⟨η, Ψ, hΨ⟩ := exists_isCollarMap X.orientation hN.isCollar (X.bdryPt_boundary b)
  set z₀ : Net.Plane := !₂[1, 0] with hz₀
  have hz : z₀ ∈ collarBox η := ⟨by simp [hz₀], by simp [hz₀, hΨ.pos]⟩
  have hΨp : Ψ z₀ = p := by
    refine hN.isCollar.2.2.2.2.injOn (show depth (Ψ z₀) ≤ 1 by rw [hΨ.depth_eq _ hz]; simp [hz₀])
      (hd1 tc htc).le (Prod.ext ?_ ?_)
    · show proj (Ψ z₀) = proj p
      rw [hΨ.proj_line _ hz (by simp [hz₀]), hpp]
    · show depth (Ψ z₀) = depth p
      rw [hΨ.depth_eq _ hz, hd1 tc htc]
      simp [hz₀]
  -- the place along the boundary
  set E := extChartAt (𝓡∂ 2) (X.bdryPt b) with hE
  set κ := tangentCoord v 1 with hκ
  set G : X.carrier → ℝ := fun x => (E (proj x) 1 - E (X.bdryPt b) 1) * κ with hG
  set G₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => (z 1 - E (X.bdryPt b) 1) * κ with hG₀
  have hG₀s : ContDiff ℝ ∞ G₀ := by fun_prop
  have hGd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) G p (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) G p) := by
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ E (proj p) := by
      rw [hpp]
      exact contMDiffAt_extChartAt
    exact ((hG₀s.contMDiff.contMDiffAt.comp p (h1.comp p
      (hN.isCollar.2.1 p (hd1 tc htc).le))).mdifferentiableAt (by simp)).hasMFDerivAt
  let LG : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) G p
  let Ld : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth p
  have hdd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) depth p (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth p) :=
    (hN.isCollar.1.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  let T : Net.Plane →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, Net.Plane) (𝓡∂ 2) Ψ (collarBox η) z₀
  have hTd := ((hΨ.drawing.smooth z₀ hz).mdifferentiableWithinAt
    (n := ∞) (by simp)).hasMFDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ (collarBox η) z₀ :=
    uniqueDiffWithinAt_convex (convex_collarBox η) (nonempty_interior_collarBox hΨ.pos)
      (subset_closure hz)
  have hκ0 : κ ≠ 0 := fun h => by
    obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive X.orientation (X.bdryPt b)
    have h' := ((hσ v).1 hv).2
    rw [show tangentCoord v 1 = 0 from h, mul_zero] at h'
    exact lt_irrefl _ h'
  have hGΨ : ∀ z ∈ collarBox η, G (Ψ z) = |κ| * z 1 := fun z hz => by
    obtain ⟨h1, h2⟩ := hΨ.side z hz v hv
    have h3 : |E (proj (Ψ z)) 1 - E (X.bdryPt b) 1| * |κ| = |z 1| * |κ| :=
      congrArg (· * |κ|) (hΨ.place z hz)
    rw [← abs_mul] at h3
    show (E (proj (Ψ z)) 1 - E (X.bdryPt b) 1) * κ = |κ| * z 1
    rcases lt_trichotomy (z 1) 0 with h | h | h
    · rw [abs_of_neg (h2 h), abs_of_neg h] at h3
      linarith
    · rw [h, hΨ.proj_line z hz h, sub_self, zero_mul, mul_zero]
    · rw [abs_of_pos (h1 h), abs_of_pos h] at h3
      linarith
  have hGT : ∀ w, LG (T w) = |κ| * w 1 := by
    intro w
    have h1 : HasFDerivWithinAt (G ∘ Ψ) (LG.comp T) (collarBox η) z₀ := by
      have hGd' : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) G (Ψ z₀) LG := by rw [hΨp]; exact hGd
      exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        (hGd'.comp_hasMFDerivWithinAt z₀ hTd)
    have h2 : HasFDerivWithinAt (G ∘ Ψ)
        (|κ| • (EuclideanSpace.proj (1 : Fin 2) : Net.Plane →L[ℝ] ℝ)) (collarBox η) z₀ :=
      ((EuclideanSpace.proj (1 : Fin 2) : Net.Plane →L[ℝ] ℝ).hasFDerivAt.const_smul
        |κ|).hasFDerivWithinAt.congr (fun z hz => by simpa using hGΨ z hz)
          (by simpa using hGΨ z₀ hz)
    have := DFunLike.congr_fun (hu.eq h1 h2) w
    simpa using this
  have hdT : ∀ w, Ld (T w) = w 0 := by
    intro w
    have h1 : HasFDerivWithinAt (depth ∘ Ψ) (Ld.comp T) (collarBox η) z₀ := by
      have hdd' : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (Ψ z₀) Ld := by rw [hΨp]; exact hdd
      exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        (hdd'.comp_hasMFDerivWithinAt z₀ hTd)
    have h2 : HasFDerivWithinAt (depth ∘ Ψ)
        (EuclideanSpace.proj (0 : Fin 2) : Net.Plane →L[ℝ] ℝ) (collarBox η) z₀ :=
      (EuclideanSpace.proj (0 : Fin 2) : Net.Plane →L[ℝ] ℝ).hasFDerivAt.hasFDerivWithinAt.congr
        (fun z hz => hΨ.depth_eq z hz) (hΨ.depth_eq z₀ hz)
    simpa using DFunLike.congr_fun (hu.eq h1 h2) w
  set e₀ : Net.Plane := !₂[1, 0] with he₀
  set e₁ : Net.Plane := !₂[0, 1] with he₁
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation p
  have hw : 0 < σ * area (T e₀) (T e₁) := by
    have key : ∀ q : X.carrier, q = p → ∀ a' b' : EuclideanSpace ℝ (Fin 2),
        IsPositivePair X.orientation q a' b' → 0 < σ * area a' b' := by
      rintro q rfl a' b' h
      exact (hσ _ _).1 h
    exact key _ hΨp _ _ ((hΨ.positive z₀ hz e₀ e₁).2 (by simp [area, he₀, he₁]))
  set ξ : EuclideanSpace ℝ (Fin 2) := squareDeriv (N.plaque c₀) (x₀, tc) (1, 0) with hξ
  set η' : EuclideanSpace ℝ (Fin 2) := squareDeriv (N.plaque c₀) (x₀, tc) (0, 1) with hη
  have hxt : 0 < σ * area ξ η' := (hσ _ _).1 (N.plaque_positive c₀ _ hq)
  obtain ⟨hv0, hh0⟩ := squareDeriv_of_crossesAt hN.isCollar hx₀ hcross htc
  have hLξ : Ld ξ < 0 := hh0
  have hLη : Ld η' = 0 := hv0
  set w := T e₁ with hwdef
  set n₀ := T e₀ with hn₀
  have hkey : ∀ e, area n₀ w * Ld e = area e w := fun e => by
    have h := congrArg Ld (area_smul_eq n₀ w e)
    rw [map_add, map_smul, map_smul, map_smul, hdT, hdT] at h
    simpa [smul_eq_mul, he₀, he₁] using h
  have hne : area n₀ w ≠ 0 := fun h => by rw [h, mul_zero] at hw; exact lt_irrefl _ hw
  set l := area n₀ η' / area n₀ w with hldef
  have hηl : η' = l • w := by
    have h := area_smul_eq n₀ w η'
    rw [← hkey η', hLη, mul_zero, zero_smul, zero_add] at h
    rw [hldef, div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hl : l < 0 := by
    have h1 : area ξ η' = l * (area n₀ w * Ld ξ) := by
      rw [hkey ξ, hηl]
      simp only [area, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h1] at hxt
    by_contra hl
    nlinarith [mul_nonneg (not_lt.1 hl) hw.le, mul_pos (neg_pos.2 hLξ) hw]
  have hGη : LG η' < 0 := by
    rw [hηl, map_smul, hwdef, hGT]
    simp only [he₁, smul_eq_mul]
    simpa using mul_neg_of_neg_of_pos hl (abs_pos.2 hκ0)
  have hφ : HasDerivWithinAt (fun t => G (N.plaque c₀ (x₀, t))) (LG η') (Icc 0 1) tc := by
    have hF : HasFDerivWithinAt (G ∘ N.plaque c₀) (LG.comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (N.plaque c₀) RibbonGraphB.unitSquare (x₀, tc) :
          ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) RibbonGraphB.unitSquare (x₀, tc) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hGd.comp_hasMFDerivWithinAt (x₀, tc)
        (((N.plaque_contMDiffOn c₀) (x₀, tc) hq).mdifferentiableWithinAt
          (by simp)).hasMFDerivWithinAt)
    exact hF.comp_hasDerivWithinAt (f := fun t => ((x₀, t) : ℝ × ℝ)) tc
      ((hasDerivWithinAt_const tc (Icc (0 : ℝ) 1) x₀).prodMk (hasDerivWithinAt_id tc _))
      fun t ht => ⟨Ioo_subset_Icc_self hx₀, ht⟩
  -- so just before the field the segment is the one of its source
  have hsub : Ico 0 tc ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.le.trans htc.2⟩
  have hne' : (𝓝[Ico 0 tc] tc).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico htc0.ne]; exact ⟨htc0.le, le_rfl⟩)
  have hev : ∀ᶠ t in 𝓝[Ico 0 tc] tc, 0 < G (N.plaque c₀ (x₀, t)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.1 hφ).eventually (Iio_mem_nhds hGη)
    have hle : 𝓝[Ico 0 tc] tc ≤ 𝓝[Icc 0 1 \ {tc}] tc :=
      nhdsWithin_mono _ fun t ht => ⟨hsub ht, ht.2.ne⟩
    filter_upwards [h.filter_mono hle, self_mem_nhdsWithin] with t ht htI
    have h0 : G (N.plaque c₀ (x₀, tc)) = 0 := by
      show (E (proj p) 1 - E (X.bdryPt b) 1) * κ = 0
      rw [hpp, sub_self, zero_mul]
    rw [slope_def_field, h0, sub_zero] at ht
    have hneg : t - tc < 0 := sub_neg.2 htI.2
    exact ((div_neg_iff.1 ht).resolve_right fun hh => absurd hh.2 (not_lt.2 hneg.le)).1
  have hOev : ∀ᶠ t in 𝓝[Ico 0 tc] tc, g t ∈ O := by
    have hc : ContinuousWithinAt g (Ico 0 tc) tc := (hgc tc htc).mono hsub
    exact hc.eventually_mem (by rw [hgt]; exact hO)
  obtain ⟨t, ⟨htpos, htO⟩, ht⟩ := ((hev.and hOev).and self_mem_nhdsWithin).exists
  have htb : g t ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt :=
    ⟨(hN.isCollar.2.2.2.2.mapsTo (hd1 t (hsub ht)).le).1, hbefore t (hsub ht) ht.2.ne⟩
  rw [hg0 t (hsub ht) (fun u hu => hbefore u ⟨hu.1, hu.2.trans (hsub ht).2⟩
    (hu.2.trans_lt ht.2).ne) ⟨g t, htb⟩ rfl]
  exact ((hlabel ⟨g t, htb⟩ htO).1 htpos).symm

end DefectTQFT.FRS.Network

end
