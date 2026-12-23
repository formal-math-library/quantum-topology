/-
The index of the equation at the centre of a model of a simple curve.
-/
import Canon.Lemmas.BorderedFloer.DomainCornerJumps
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerField
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitLevels
import Canon.Lemmas.BorderedFloer.Strips.Index.AngularLineField
import Canon.Lemmas.BorderedFloer.Strips.Index.ModelBranched
import Canon.Lemmas.BorderedFloer.Strips.Index.ModelHomotopy
import Canon.Lemmas.BorderedFloer.Strips.Index.PushDegree
import Canon.Lemmas.BorderedFloer.Strips.Index.PushFrame
import Canon.Lemmas.BorderedFloer.Strips.Index.PushIndex
import Canon.Lemmas.BorderedFloer.Strips.Source.RamificationBound

/-!
# The index at the centre of a model

At the centre of a model of a simple curve the operator is that of a branched system, whose index
is twice the sum of the orders of an angular field less the branching, corrected by the changes of
the field: the index read from the field less the branching.  The parameters of the model are
twice the branching and one height for each moving point, and the index read from the field is
twice the Euler measure.  So the index and the number of parameters together are the weight of the
curve.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.ramification_eq_sum_order`: branch discs of orders at least
  two hold exactly the ramification.
* `BorderedFloer.Strips.CurveModel.index_operator_centre`: the index at the centre.
* `BorderedFloer.Strips.CurveModel.index_operator_add_finrank_eq_levelWeight`: **the index
  formula**, at families below a change radius.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- **Branch discs hold exactly the ramification.** -/
theorem IsSimpleCurve.ramification_eq_sum_order {ι κ : Type*} [Fintype ι]
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (D : DeformationData v ι κ) :
    ramification H Pm Pp v {w | w.re ∈ Ioo (0 : ℝ) 1} = ∑ i, (D.order i - 1) := by
  classical
  have := h.source.1
  have := h.source.2
  have h0 : ∀ i, (0 : ℂ) ∈ (D.disc i).target := fun i =>
    D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
  set z : ι → X := fun i => (D.disc i).symm 0 with hz
  have hzs : ∀ i, z i ∈ (D.disc i).source := fun i => (D.disc i).map_target (h0 i)
  have hnP : ∀ i, ∀ q ∈ (D.disc i).source, q ∉ Pm ∪ Pp := fun i q hq hP =>
    D.inside i q hq (h.punctures.2.1 (.inl hP))
  have hval : ∀ i, v (z i) = D.value i := fun i => by
    rw [D.eq_pow i _ (hzs i), (D.disc i).right_inv (h0 i), zero_pow (D.order_pos i).ne', add_zero]
  have hre : ∀ i, (D.value i).re ∈ Ioo (0 : ℝ) 1 := fun i =>
    hval i ▸ h.isStripMap.re_mem_Ioo (D.inside i _ (hzs i))
  have hinj : Function.Injective z := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (D.disjoint hne) (hzs i) (hij ▸ hzs j)
  refine le_antisymm (h.ramification_le D) ?_
  -- every disc takes its branching from the sheets over its value
  have hfib : ∀ i₀ : ι, {q | q ∉ Pm ∪ Pp ∧ v q = D.value i₀}.ncard +
      ∑ i ∈ Finset.univ.filter (fun i => D.value i = D.value i₀), (D.order i - 1) ≤ H.genus :=
    fun i₀ => h.ncard_add_sum_le (hre i₀) _ hinj.injOn
      (fun i hi => ⟨hnP i _ (hzs i), by rw [hval, (Finset.mem_filter.1 hi).2]⟩)
      fun i hi U hU => by
        set Φ := D.disc i
        set m := D.order i
        have hm : m - 1 + 1 = m := Nat.sub_add_cancel (D.order_pos i)
        have hnhd : Φ.symm ⁻¹' U ∩ Φ.target ∈ 𝓝 (0 : ℂ) := inter_mem
          ((Φ.continuousAt_symm (h0 i)).preimage_mem_nhds hU) (Φ.open_target.mem_nhds (h0 i))
        obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hnhd
        rw [← (Finset.mem_filter.1 hi).2]
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (D.value i) (pow_pos hε m)),
          self_mem_nhdsWithin] with c hc hcne
        set a := c - D.value i
        have ha0 : a ≠ 0 := sub_ne_zero.2 hcne
        obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ m = a := ⟨_, Complex.cpow_nat_inv_pow a (D.order_pos i).ne'⟩
        have hroot := Complex.isPrimitiveRoot_exp m (D.order_pos i).ne'
        set roots := (Polynomial.nthRoots m a).toFinset with hroots
        have hrpow : ∀ b ∈ roots, b ^ m = a := fun b hb =>
          (Polynomial.mem_nthRoots (D.order_pos i)).1 (Multiset.mem_toFinset.1 hb)
        have hrb : ∀ b ∈ roots, b ∈ Φ.symm ⁻¹' U ∩ Φ.target := fun b hb => hsub <| by
          rw [mem_ball_zero_iff]
          refine lt_of_pow_lt_pow_left₀ m hε.le ?_
          rw [← norm_pow, hrpow b hb]
          exact mem_ball_iff_norm.1 hc
        refine ⟨roots.image Φ.symm, ?_, ?_, ?_⟩
        · rw [hm, Finset.card_image_of_injOn fun b hb b' hb' e =>
              Φ.symm.injOn (hrb b hb).2 (hrb b' hb').2 e,
            Multiset.toFinset_card_of_nodup (hroot.nthRoots_nodup ha0), hroot.card_nthRoots,
            if_pos ⟨r, hr⟩]
        · rw [Finset.coe_image]
          rintro _ ⟨b, hb, rfl⟩
          exact (hrb b hb).1
        · intro q hq
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
          refine ⟨hnP i _ (Φ.map_target (hrb b hb).2), ?_⟩
          rw [D.eq_pow i _ (Φ.map_target (hrb b hb).2), Φ.right_inv (hrb b hb).2, hrpow b hb]
          simp [a]
  -- and the values are among the deficient points
  obtain ⟨F, hF, he⟩ := h.exists_ramification_eq_sum
    (S := {w | w.re ∈ Ioo (0 : ℝ) 1}) fun w hw => Ioo_subset_Icc_self hw
  rw [he, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image D.value) (g := D.value) fun i _ =>
      Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩]
  refine le_trans (Finset.sum_le_sum fun c hc => ?_)
    (Finset.sum_le_sum_of_ne_zero fun c hc hne => ?_)
  · obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hc
    exact Nat.le_sub_of_add_le (by rw [add_comm]; exact hfib i₀)
  · obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hc
    exact (hF _).2 ⟨hre i₀, fun e => hne (show H.genus - _ = 0 by rw [e, Nat.sub_self])⟩

/-- The parameters of deformation data are twice the branching and one height for each moving
point. -/
theorem DeformationData.finrank_parameter {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : DeformationData v ι κ) :
    Module.finrank ℝ D.Parameter = 2 * ∑ l, (D.order l - 1) + Fintype.card κ := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Finset.mul_sum,
    Complex.finrank_real_complex, mul_comm]

namespace CurveModel

open Linear

variable [BorderedRiemannSurface X] [CompactSpace X] {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P]
  {V : Set H.Surface} {Jf : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {ι κ : Type} [Fintype ι] [Fintype κ] (M : CurveModel H V Jf U₀ p₀ u v Pm Pp E ι κ)
  {W : H.Surface → ℂ} {N : Set H.Surface} {n : H.Surface → ℤ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

include hv hbd in
/-- **The index at the centre** is the index read from the field less the branching. -/
theorem index_operator_centre (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hn : H.IsDomain u n) (hW : IsAngularField H W) (hg : 0 < H.genus)
    (hord : ∀ l, 2 ≤ M.data.order l)
    (hcentre : ∀ q, M.centre =ᶠ[𝓝 q] u ∨ W (u q) ≠ 0 ∧ W (M.centre q) ≠ 0)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hL₀ : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre)
      (M.valueStructure (0 : Fin M.cover.size → TR.StripSections 1 p)))) :
    ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL₀) p
      (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL₀)
      (M.operatorLead (0 : Fin M.cover.size → TR.StripSections 1 p))
      (M.operatorZero hv hbd (0 : Fin M.cover.size → TR.StripSections 1 p))).toLinearMap.index =
      Adjunction.maslovNumber H W n x y - ((∑ l, (M.data.order l - 1) : ℕ) : ℤ) := by
  classical
  refine (M.exists_branchedSystem hv hbd hord h.ncard_bot hp hp').elim fun hL₁ hB =>
    hB.elim fun B hspec => ?_
  have hproj := hspec.1
  have hbot := hspec.2.1
  have htop := hspec.2.2.1
  have hchart := hspec.2.2.2.1
  have hbranched := hspec.2.2.2.2.1
  have horder := hspec.2.2.2.2.2.1
  have hchange := hspec.2.2.2.2.2.2.1
  have hlead := hspec.2.2.2.2.2.2.2.1
  have hpsi := hspec.2.2.2.2.2.2.2.2.2.1
  have hr := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hc := hspec.2.2.2.2.2.2.2.2.2.2.2
  refine (M.exists_isChangeRadius).elim fun δ hδ => ?_
  have hzero : ∀ i q, M.cover.patch (M.cover.frameChange M.centre)
      (0 : Fin M.cover.size → TR.StripSections 1 p) i q = 0 := fun i q => by
    simp [SourceCover.patch]
  refine (M.exists_isFredholm_operator hv hbd hp hp' hδ
    (η := (0 : Fin M.cover.size → TR.StripSections 1 p))
    (fun i => ⟨(contDiffOn_const (c := (0 : Fin 1 → ℂ))).congr fun x _ => by simp [map_zero],
      fun ε hε => ⟨0, fun x _ _ => by
        simp [map_zero, fderivWithin_const_apply, Pi.zero_def, hε.le]⟩⟩)
    (fun i q _ => by rw [hzero, norm_zero]; exact hδ.pos)
    ⟨M.isOpen_domain.2, fun j => ⟨M.isOpen_domain.2, 0, M.radius_pos, fun x => by
      simp [readAt_apply, map_zero]⟩⟩).elim fun hL₂ hFr => ?_
  refine (Index.nonempty_pushFrame (D := B) hg).elim fun F => ?_
  -- the field of the line along the centre
  refine (exists_lineField h hN hJ hn hW h.ncard_bot hproj hbot htop hchart hchange hlead hpsi
    hcentre).elim fun w hw => hw.elim fun left hl => hl.elim fun right hfield => ?_
  have hindex := (B.index_operator_eq F hg hp hp' hr hc hFr).trans
    (F.sum_speed_eq w hfield.2.1)
  rw [hfield.2.2] at hindex
  have hbr : ∑ l ∈ B.branched, ((B.order l : ℝ) - 1) =
      ((∑ l, (M.data.order l - 1) : ℕ) : ℝ) := by
    rw [hbranched, Finset.sum_image M.disc_injective.injOn, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(horder l).1, Nat.cast_sub (M.data.order_pos l), Nat.cast_one]
  rw [hbr, ← Int.cast_sum, hfield.1] at hindex
  refine Int.cast_injective (α := ℝ) (hindex.trans ?_)
  rw [Adjunction.maslovNumber]
  push_cast
  ring

/-- **The index formula.**  At smooth decaying families below a change radius the index of the
operator and the number of parameters of the model add up to the weight of the curve. -/
theorem index_operator_add_finrank_eq_levelWeight (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hn : H.IsDomain u n) (hW : IsAngularField H W) (hg : 0 < H.genus)
    (hord : ∀ l, 2 ≤ M.data.order l) (hκ : Fintype.card κ = ρs.length)
    (hcentre : ∀ q, M.centre =ᶠ[𝓝 q] u ∨ W (u q) ≠ 0 ∧ W (M.centre q) ≠ 0)
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ : ℝ} (hδ : M.IsChangeRadius δ)
    {η : Fin M.cover.size → TR.StripSections 1 p} (hη : ∀ i, IsSmoothDecaying (CR.rep (η i)))
    {c₀ : ℝ} (hc₀ : c₀ < δ)
    (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ ≤ c₀)
    (hz : (M.base, η) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius)
    (hL' : M.cover.IsFrame
      (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η))) :
    ((((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL') p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL') (M.operatorLead η)
        (M.operatorZero hv hbd η)).toLinearMap.index : ℤ) : ℚ) +
      Module.finrank ℝ M.data.Parameter = levelWeight H W x y n ρs Pm Pp v := by
  refine (M.exists_branchedSystem hv hbd hord h.ncard_bot hp hp').elim fun hL₀ _ => ?_
  rw [M.index_operator_eq_centre hv hbd hp hp' hδ hη hc₀ hsmall hz hL' hL₀,
    M.index_operator_centre hv hbd h hN hJ hn hW hg hord hcentre hp hp' hL₀,
    M.data.finrank_parameter,
    levelWeight, h.ramification_eq_sum_order M.data, hκ]
  -- the weight
  have heuler := Adjunction.maslovNumber_eq_two_mul_eulerMeasure hW hn.1
    (DomainCorners.hasCornerJumps h hJ.1 (fun s hs => (hJ.2 s hs).1) hn)
  push_cast
  linarith

end CurveModel

end BorderedFloer.Strips
