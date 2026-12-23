/-
Kinks away from a closed set that the tangle meets in finitely many points.
-/
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Vertical

/-!
# Vertical framing with kinks off a closed set

Turns of the framing are traded for kinks at times away from a closed set over which the tangle
has finitely many points, so that nothing changes over that set.

## Main results

* `Skein.MarkedBridge.exists_windows_avoiding`
* `Skein.MarkedBridge.exists_isRegular_isIsotopic_avoiding`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology Real

namespace Skein.MarkedBridge

open Canon.Skein.LineKink (Space axis framed windowCoord oneTurn turned)
open Canon.Skein.Tangle (exists_windowChart vertStrands)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- A component is over a set at finitely many times of `Ioo 0 1` if the tangle has finitely many
points over it. -/
lemma finite_times_over {V : Set F} (hV : {y | y ∈ T.image ∧ y.1 ∈ V}.Finite)
    (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    {t | t ∈ Ioo (0 : ℝ) 1 ∧ (T.compPath k t).proj.1 ∈ V}.Finite := by
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, t ∈ times k := fun t ht => by
    rcases k with i | i
    exacts [trivial, Ioo_subset_Icc_self ht]
  refine Finite.of_finite_image (f := fun t => (T.compPath k t).proj) (hV.subset ?_)
    fun t ht t' ht' e => ?_
  · rintro _ ⟨t, ⟨ht, hx⟩, rfl⟩
    refine ⟨Tangle.mem_image_iff_componentImage.2 ⟨k, ?_⟩, hx⟩
    rcases k with i | i
    exacts [mem_range_self t, mem_image_of_mem _ (hmem t ht)]
  · obtain ⟨-, m, hm, -⟩ :=
      T.isTangle_strands.sameTime_of_proj_eq (hmem t ht.1) (hmem t' ht'.1) e
    have h1 : (((-1) : ℤ) : ℝ) < m := by push_cast; linarith [ht.1.2, ht'.1.1]
    have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.1.1, ht'.1.2]
    obtain rfl : m = 0 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
    simpa using hm.symm

variable [T2Space F] {ν : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The windows of `Canon.Skein.Tangle.HasImmersedShadow.exists_windows` can avoid a closed set
over which the tangle has only finitely many points, also on components with turns. -/
theorem exists_windows_avoiding (hT : T.HasImmersedShadow)
    (hfin : T.shadowCrossings.Finite) (htr : ∀ x ∈ T.shadowCrossings, T.IsTransverseAt x)
    (hν : ∀ k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨(T.compPath k t).proj, (ν k t, (0 : ℝ))⟩ : FramedPoint F)) (times k))
    (hli : ∀ k, ∀ t ∈ times k, LinearIndependent ℝ ![(T.compVelocity k t).1, ν k t])
    (n : Fin T.numLoops ⊕ Fin T.numArcs → ℤ) {V : Set F} (hV : IsClosed V)
    (hVfin : {y | y ∈ T.image ∧ y.1 ∈ V}.Finite) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (comp : Fin N → Fin T.numLoops ⊕ Fin T.numArcs) (s : Fin N → ℤ)
      (time : Fin N → ℝ) (χ : Fin N → EuclideanSpace ℝ (Fin 2) → F) (h : Fin N → ℝ → ℝ),
      IsWindowSystem (hT.verticalized hδ) comp time χ h δ ∧ (∀ a, s a = 1 ∨ s a = -1) ∧
      (∀ k, ∑ a ∈ Finset.univ.filter (comp · = k), s a = n k) ∧
      (∀ a, Disjoint (range (χ a)) V) ∧
      ∀ a, ∀ u : ℝ, |u| ≤ 1 → mfderiv (𝓡 2) (𝓡∂ 2) (χ a) !₂[0, u]
        (EuclideanSpace.single 0 1) = (δ * s a) • ν (comp a) (time a + δ * u) := by
  classical
  have hinf : ∀ k, {t | t ∈ Ioo (0 : ℝ) 1 ∧
      ((T.compPath k t).proj.1 ∉ T.shadowCrossings ∧
        (T.compPath k t).proj.1 ∉ V)}.Infinite := fun k => by
    refine ((Ioo_infinite zero_lt_one).sdiff
      ((Tangle.finite_crossingTimes hfin htr k).union (finite_times_over hVfin k))).mono ?_
    exact fun t ht => ⟨ht.1, fun hx => ht.2 (.inl ⟨ht.1, hx⟩), fun hx => ht.2 (.inr ⟨ht.1, hx⟩)⟩
  let e := (Fintype.equivFin (Σ k, Fin (n k).natAbs)).symm
  let comp : Fin _ → Fin T.numLoops ⊕ Fin T.numArcs := fun a => (e a).1
  let g : (Σ k, Fin (n k).natAbs) → ℝ := fun p => (hinf p.1).natEmbedding _ p.2
  let time : Fin _ → ℝ := fun a => g (e a)
  have hg : ∀ p q, p.1 = q.1 → g p = g q → p = q := by
    rintro ⟨k, i⟩ ⟨k', j⟩ (rfl : k = k') hgg
    exact Sigma.ext rfl (heq_of_eq (Fin.ext
      (((hinf k).natEmbedding _).injective (Subtype.ext hgg))))
  have htime : ∀ a, time a ∈ Ioo (0 : ℝ) 1 ∧
      ((T.compPath (comp a) (time a)).proj.1 ∉ T.shadowCrossings ∧
        (T.compPath (comp a) (time a)).proj.1 ∉ V) :=
    fun a => ((hinf (comp a)).natEmbedding _ (e a).2).2
  have hmem : ∀ a, time a ∈ times (comp a) := fun a => by
    rcases comp a with i | i
    exacts [trivial, Ioo_subset_Icc_self (htime a).1]
  let s : Fin _ → ℤ := fun a => Int.sign (n (comp a))
  have hn0 : ∀ a, n (comp a) ≠ 0 := fun a h0 => by
    have := (e a).2.isLt
    simp [comp] at h0
    omega
  have hs : ∀ a, s a = 1 ∨ s a = -1 := fun a => by
    rcases lt_or_gt_of_ne (hn0 a) with h | h
    exacts [.inr (Int.sign_eq_neg_one_of_neg h), .inl (Int.sign_eq_one_of_pos h)]
  let pt : Fin _ → F := fun a => (T.compPath (comp a) (time a)).proj.1
  have hpt : Injective pt := fun a b hab => by
    have himg : ∀ a, (T.compPath (comp a) (time a)).proj ∈ T.image := fun a => by
      refine Tangle.mem_image_iff_componentImage.2 ⟨comp a, ?_⟩
      have := hmem a
      revert this
      generalize comp a = k
      intro ht
      rcases k with i | i
      exacts [mem_range_self _, mem_image_of_mem _ ht]
    have he : (T.compPath (comp a) (time a)).proj = (T.compPath (comp b) (time b)).proj := by
      by_contra hne
      exact (htime a).2.1 ⟨_, himg a, _, himg b, hne, rfl, hab.symm⟩
    obtain ⟨hk, m, hm, -⟩ := T.isTangle_strands.sameTime_of_proj_eq (hmem a) (hmem b) he
    have h1 : (((-1) : ℤ) : ℝ) < m := by push_cast; linarith [(htime a).1.2, (htime b).1.1]
    have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [(htime a).1.1, (htime b).1.2]
    obtain rfl : m = 0 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
    exact e.injective (hg _ _ hk (by simpa using hm.symm))
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range pt).t2_separation
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a, time a ∈ Ioo δ (1 - δ) ∧
      (∀ x : ℝ, |x| < 3 → time a + δ * x ∈ Ioo (0 : ℝ) 1 ∧
        (T.compPath (comp a) (time a + δ * x)).height ∈ Ioo δ (1 - δ)) ∧
      ∃ χ, IsPlaneChartMap χ ∧ range χ ⊆ U (pt a) ∩ Vᶜ ∧
        (∀ u : ℝ, |u| ≤ 1 → χ !₂[0, u] = (T.compPath (comp a) (time a + δ * u)).proj.1 ∧
          mfderiv (𝓡 2) (𝓡∂ 2) χ !₂[0, u] (EuclideanSpace.single 0 1) =
            (δ * s a) • ν (comp a) (time a + δ * u)) ∧
        ∀ k', ∀ t ∈ times k', (T.compPath k' t).proj.1 ∈ χ '' (planePoint '' modelBox) →
          k' = comp a ∧ ∃ m : ℤ, |t - time a - m| < δ := by
    refine eventually_all.2 fun a => ?_
    obtain ⟨ha0, ha1⟩ := (htime a).1
    have hnear : ∀ᶠ u in 𝓝 (time a), u ∈ Ioo (0 : ℝ) 1 ∧
        (T.compPath (comp a) u).height ∈ Ioo ((T.compPath (comp a) (time a)).height / 2)
          (((T.compPath (comp a) (time a)).height + 1) / 2) := by
      have h0 := T.isTangle_strands.height_mem (hmem a)
      change (T.compPath (comp a) (time a)).height ∈ _ at h0
      have hc : ContinuousAt (fun u => (T.compPath (comp a) u).height) (time a) := by
        refine (continuous_snd.comp_continuousOn
          (T.contMDiffOn_compCurve (comp a)).continuousOn).continuousAt ?_
        rcases comp a with i | i
        exacts [univ_mem, Icc_mem_nhds ha0 ha1]
      exact Filter.Eventually.and (Ioo_mem_nhds ha0 ha1) (hc.preimage_mem_nhds
        (Ioo_mem_nhds (by linarith [h0.1]) (by linarith [h0.2])))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    have h0 := T.isTangle_strands.height_mem (hmem a)
    change (T.compPath (comp a) (time a)).height ∈ _ at h0
    have hσ : (s a : ℝ) ≠ 0 := by rcases hs a with h | h <;> simp [h]
    filter_upwards [exists_windowChart hν hli (htime a).1 (htime a).2.1
      (((hU (pt a)).2.inter hV.isOpen_compl).mem_nhds
        ⟨(hU (pt a)).1, (htime a).2.2⟩) hσ,
      Ioo_mem_nhdsGT (show (0 : ℝ) < min (min (1 / 4) (η / 3)) (min (min (time a) (1 - time a))
        (min ((T.compPath (comp a) (time a)).height / 2)
          ((1 - (T.compPath (comp a) (time a)).height) / 2))) by
        refine lt_min (lt_min (by norm_num) (by linarith))
          (lt_min (lt_min ha0 (by linarith)) (lt_min ?_ ?_)) <;> linarith [h0.1, h0.2])]
      with δ hχ hδ
    obtain ⟨hδ0, hδ'⟩ := hδ
    simp only [lt_min_iff] at hδ'
    obtain ⟨⟨d1, d2⟩, ⟨d3, d4⟩, d5, d6⟩ := hδ'
    refine ⟨⟨d3, by linarith⟩, fun x hx => ?_, hχ⟩
    have hd : dist (time a + δ * x) (time a) < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ0]
      nlinarith [abs_nonneg x]
    obtain ⟨hu, hh⟩ := hball hd
    exact ⟨hu, by linarith [hh.1], by linarith [hh.2]⟩
  obtain ⟨δ, ⟨hδ, hlt⟩, hall⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) hev).exists
  choose htm hx χ hχ hrange haxis honly using hall
  have hx1 : ∀ x, |Torus.squash x| < 3 := Torus.squash_abs_lt
  let h : Fin _ → ℝ → ℝ := fun a x =>
    (T.compPath (comp a) (time a + δ * Torus.squash x)).height
  refine ⟨δ, hδ, _, comp, s, time, χ, h,
    ⟨hδ, hlt, htm, hχ, fun a => ?_, fun a p hp => ?_, fun a u hu => ?_, fun a k t ht hk => ?_,
      fun a b hab => ?_⟩, hs, fun k => ?_,
    fun a => disjoint_left.2 fun x hx => (hrange a hx).2,
    fun a u hu => (haxis a u hu).2⟩
  · have hcurve : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (h a) := by
      refine (contMDiff_snd.comp_contMDiffOn (T.contMDiffOn_compCurve (comp a))).comp_contMDiff
        (contDiff_const.add (contDiff_const.mul Torus.contDiff_squash)).contMDiff fun x => ?_
      have := (hx a _ (hx1 x)).1
      rcases comp a with i | i
      exacts [trivial, Ioo_subset_Icc_self this]
    exact hcurve.contDiff
  · have h1 : |p 1| < 1 := hp 1
    obtain ⟨h2, h3⟩ := abs_lt.1 (hp 2)
    obtain ⟨h4, h5⟩ := (hx a (p 1) (by linarith)).2
    show h a (p 1) + δ * p 2 ∈ Ioo (0 : ℝ) 1
    simp only [h, Torus.squash_eq_self h1.le]
    constructor <;> nlinarith
  · rw [hT.compPath_verticalized hδ, vertStrands, (haxis a u hu).1]
    simp only [h, Torus.squash_eq_self hu]
  · rw [hT.compPath_verticalized hδ] at hk
    exact honly a k t ht hk
  · refine (hUd (mem_range_self a) (mem_range_self b) fun e => hab (hpt e)).mono ?_ ?_ <;>
      exact (image_subset_range _ _).trans ((hrange _).trans inter_subset_left)
  · have hcard : (Finset.univ.filter (comp · = k)).card = (n k).natAbs := by
      rw [← Fintype.card_subtype, ← Fintype.card_fin (n k).natAbs]
      exact Fintype.card_congr ((e.subtypeEquiv fun a => Iff.rfl).trans
        (Equiv.sigmaSubtype k))
    rw [Finset.sum_congr rfl fun a ha => show s a = Int.sign (n k) by
      simp only [s, (Finset.mem_filter.1 ha).2], Finset.sum_const, hcard, nsmul_eq_mul,
      mul_comm, Int.sign_mul_natAbs]

variable [SecondCountableTopology F]

/-- A stated tangle with immersed shadow and transversal, finitely many double points is isotopic
to a regular one with the same signed ends and the same points over a closed set over which it has
only finitely many points. -/
theorem exists_isRegular_isIsotopic_avoiding (hT : T.HasImmersedShadow)
    (o : ManifoldOrientation (𝓡∂ 2) F) (hfin : T.shadowCrossings.Finite)
    (htr : ∀ x ∈ T.shadowCrossings, T.IsTransverseAt x) (σ : T.End → ℤˣ) {V : Set F}
    (hV : IsClosed V) (hVfin : {y | y ∈ T.image ∧ y.1 ∈ V}.Finite) :
    ∃ α : StatedTangle F, (⟨T, σ⟩ : StatedTangle F).IsIsotopic α ∧ α.toTangle.IsRegular ∧
      α.statedEnds = StatedTangle.statedEnds ⟨T, σ⟩ ∧
      ∀ y : F × ℝ, y.1 ∈ V → (y ∈ α.image ↔ y ∈ T.image) := by
  obtain ⟨ν, hν, hli, hper⟩ := hT.exists_normal o
  obtain ⟨n, -, hn⟩ := Tangle.exists_isIsotopic_turned hν hli hper
  obtain ⟨δ, hδ, N, comp, s, time, χ, h, W, hs, hsum, hVd, hχ⟩ :=
    exists_windows_avoiding hT hfin htr hν hli n hV hVfin
  have hreg := hT.isRegular_verticalized hfin htr hδ
  obtain ⟨hT₁, hiso⟩ := hn (windowAngle comp s time δ)
    (fun k => hsum k ▸ isAngle_windowAngle hδ W.lt.le k) (fun i => by
      refine exists_windowAngle_eq Finset.univ fun a _ _ => ?_
      have hr : round (0 - time a) = 0 ∨ round (0 - time a) = -1 := by
        obtain ⟨h1, h2⟩ := W.time_mem a
        obtain ⟨h3, h4⟩ := abs_le.1 (abs_sub_round (0 - time a))
        have l1 : ((-2 : ℤ) : ℝ) < round (0 - time a) := by push_cast; linarith [W.pos]
        have l2 : (round (0 - time a) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [W.pos]
        have := Int.cast_lt.1 l1
        have := Int.cast_lt.1 l2
        omega
      obtain ⟨h1, h2⟩ := W.time_mem a
      rw [LineKink.windowCoord, abs_div, abs_of_pos W.pos, le_div_iff₀ W.pos]
      rcases hr with e | e <;> rw [e] <;> push_cast
      · rw [abs_of_neg (by linarith [W.pos])]; linarith [W.pos]
      · rw [abs_of_pos (by linarith [W.pos])]; linarith [W.pos])
    δ hδ σ
  refine ⟨W.kinked hreg.isVertical σ, hiso.trans _ _ _ ((Relation.EqvGen.rel _ _
    (StatedTangle.isAdmissibleStep_ofStrands (ι := Empty) (b := nofun) (r := nofun) hT₁
      (W.isTangle_splicedStrand hreg.isVertical LineKink.isLocalFamily_turned 0)
      (fun k t ht => splicedStrand_turned_eq hT hδ W hs hχ hper ht)
      fun e => e.elim).isotopyStep).trans _ _ _ (W.isIsotopic_kinked hreg.isVertical σ)),
    W.isRegular_kinked σ hreg, W.statedEnds_spliced hreg.isVertical
      LineKink.isLocalFamily_kinkRaise σ 0, fun y hy => ?_⟩
  rw [← hT.image_verticalized hδ]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · rcases W.mem_image_kinked hreg.isVertical σ hk with ⟨a, u, -, rfl⟩ | ⟨hk, -⟩
    · exact absurd hy ((hVd a).notMem_of_mem_left (mem_range_self _))
    · exact hk
  · obtain ⟨c, t, ht, rfl⟩ := (Tangle.mem_image_iff_strands _).1 hk
    refine (Tangle.mem_image_iff_strands _).2 ⟨c, t, ht, ?_⟩
    erw [W.strands_kinked hreg.isVertical σ c t]
    rw [show splicedStrand (hT.verticalized hδ) comp time χ h δ LineKink.kinkRaise c (0, t) =
      (hT.verticalized hδ).strands c t from dif_neg fun ⟨a, ha, hlt⟩ => by
        subst ha
        rw [W.strands_eq_axis ht hlt] at hy
        exact (hVd a).notMem_of_mem_left (mem_range_self _) hy]

end Skein.MarkedBridge
