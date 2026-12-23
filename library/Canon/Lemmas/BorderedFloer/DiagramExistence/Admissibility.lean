/-
Admissible bordered diagrams by fingers of the β-circles.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.ArcSubstitute
import Canon.Lemmas.BorderedFloer.DiagramExistence.ClosedSetLift
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.Manifold.DiscNonseparating

/-!
# Admissible bordered diagrams

The β-circles of a bordered diagram are pushed by fingers to the basepoint side of a small disc at
the puncture, one finger for each circle and each sign, and translated into general position.
The changes of a periodic domain along the fingers then show that the coefficients of the circles
vanish, and the complement of the α-curves is connected, so a non-negative periodic domain
vanishes.  The chart at the puncture is shrunk to the disc.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.withBeta`: a diagram with other β-circles and the chart
  shrunk.
* `BorderedFloer.AnalyticBorderedDiagram.exists_isotopy_isAdmissible`: the isotopy.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The chart at the puncture restricted to the disc of radius `r` and rescaled to the unit
disc. -/
def shrunkChart {r : ℝ} (hr : r ≠ 0) : OpenPartialHomeomorph H.Surface ℂ :=
  (H.endChart.trans
    (Homeomorph.mulLeft₀ ((r : ℂ)⁻¹) (by simpa using hr)).toOpenPartialHomeomorph).symm.restrOpen
      (ball 0 1) isOpen_ball |>.symm

theorem shrunkChart_apply {r : ℝ} (hr : r ≠ 0) (x : H.Surface) :
    H.shrunkChart hr x = (r : ℂ)⁻¹ * H.endChart x := rfl

theorem shrunkChart_symm_apply {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    (H.shrunkChart hr).symm z = H.endChart.symm ((r : ℂ) * z) := by
  show H.endChart.symm ((r : ℂ)⁻¹⁻¹ * z) = _
  rw [inv_inv]

theorem mul_mem_ball {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg z) hr.2).trans_lt hz

theorem shrunkChart_target {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (H.shrunkChart hr.1.ne').target = ball 0 1 := by
  ext z
  show (z ∈ univ ∩ _ ⁻¹' H.endChart.target) ∧ z ∈ ball 0 1 ↔ _
  refine ⟨And.right, fun hz => ⟨⟨mem_univ _, ?_⟩, hz⟩⟩
  show ((r : ℂ)⁻¹⁻¹ * z) ∈ H.endChart.target
  rw [inv_inv, H.endChart_spec.2.2.1]
  exact mul_mem_ball hr hz

theorem shrunkChart_source {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (H.shrunkChart hr.1.ne').source = H.endChart.symm '' ball 0 r := by
  rw [← OpenPartialHomeomorph.symm_image_target_eq_source, shrunkChart_target H hr,
    funext (shrunkChart_symm_apply H hr.1.ne'), ← image_image (g := H.endChart.symm)]
  congr 1
  ext z
  refine ⟨fun ⟨u, hu, he⟩ => ?_, fun hz => ⟨(r : ℂ)⁻¹ * z, ?_, ?_⟩⟩
  · rw [← he, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.1 hu)
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      inv_mul_lt_iff₀ hr.1, mul_one]
    exact hz
  · show (r : ℂ) * ((r : ℂ)⁻¹ * z) = z
    rw [mul_inv_cancel_left₀ (by exact_mod_cast hr.1.ne')]

/-- The diagram with the β-circles `b` off the disc of radius `r` at the puncture, and the chart
shrunk to that disc. -/
def withBeta {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (b : Fin H.genus → Circle → H.Surface)
    (hb : (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j) ∧
        Disjoint (range (b j)) (H.endChart.symm '' ball 0 r)) ∧
      Pairwise fun j j' => Disjoint (range (b j)) (range (b j')))
    (ht : (∀ i j s t, H.alpha i s = b j t →
        ((starRingEnd ℂ) (velocity (H.alpha i) s) * velocity (b j) t).im ≠ 0) ∧
      ∀ i j s t, H.arc i s = b j t →
        ((starRingEnd ℂ) (velocity (H.arc i) s) * velocity (b j) t).im ≠ 0)
    (hc : IsConnected ({H.puncture} ∪ ⋃ j, range (b j))ᶜ) : AnalyticBorderedDiagram Z where
  Surface := H.Surface
  alphaCount := H.alphaCount
  genus_spec := H.genus_spec
  puncture := H.puncture
  endChart := H.shrunkChart hr.1.ne'
  endChart_spec := by
    obtain ⟨hp, hp0, htgt, hd, hd'⟩ := H.endChart_spec
    have hsrc := H.shrunkChart_source hr
    have hsub : (H.shrunkChart hr.1.ne').source ⊆ H.endChart.source := by
      rw [hsrc]
      rintro _ ⟨z, hz, rfl⟩
      exact H.endChart.map_target (htgt ▸ ball_subset_ball hr.2 hz)
    refine ⟨?_, by simp [shrunkChart_apply, hp0], H.shrunkChart_target hr, ?_, ?_⟩
    · rw [hsrc]
      exact ⟨0, mem_ball_self hr.1, by rw [← hp0, H.endChart.left_inv hp]⟩
    · have h : Differentiable ℂ fun z : ℂ => (r : ℂ)⁻¹ * z := differentiable_id.const_mul _
      exact h.mdifferentiable.comp_mdifferentiableOn (hd.mono hsub)
    · rw [shrunkChart_target H hr]
      have h : Differentiable ℂ fun z : ℂ => (r : ℂ) * z := differentiable_id.const_mul _
      refine (hd'.comp (h.mdifferentiable.mdifferentiableOn (s := ball (0 : ℂ) 1))
        fun z hz => ?_).congr fun z _ => shrunkChart_symm_apply H hr.1.ne' z
      rw [htgt]
      exact mul_mem_ball hr hz
  angle := H.angle
  angle_spec := H.angle_spec
  beta := b
  alpha := H.alpha
  arc := H.arc
  circle_spec := by
    rw [shrunkChart_source H hr]
    refine ⟨hb.1, fun i => ⟨(H.circle_spec.2.1 i).1, (H.circle_spec.2.1 i).2.mono_right ?_⟩,
      hb.2, H.circle_spec.2.2.2⟩
    rintro _ ⟨z, hz, rfl⟩
    exact H.endChart.map_target (H.endChart_spec.2.2.1 ▸ ball_subset_ball hr.2 hz)
  arc_spec := H.arc_spec
  arc_rays := fun i z hz => by
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    rw [shrunkChart_symm_apply, H.arc_rays i _ (mul_mem_ball hr hz)]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, Complex.ofReal_mul,
      mul_assoc, mul_eq_zero, hr0, false_or, mul_right_inj' hr0]
  transverse := ht
  connected := ⟨H.connected.1, hc⟩

/-- A closed disc at the puncture. -/
theorem isClosed_image_closedBall {r : ℝ} (hr : r < 1) :
    IsClosed (H.endChart.symm '' closedBall (0 : ℂ) r) :=
  ((isCompact_closedBall _ _).image_of_continuousOn (H.endChart.symm.continuousOn.mono
    (by rw [H.endChart.symm_source, H.endChart_spec.2.2.1]; exact closedBall_subset_ball hr))).isClosed

/-- The β-circles alone do not separate. -/
theorem isPreconnected_compl_betaSet : IsPreconnected H.betaSetᶜ := by
  have hd : Dense ({H.puncture} : Set H.Surface)ᶜ :=
    Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_singleton _)
  refine H.connected.2.isPreconnected.subset_closure ?_ ?_
  · exact compl_subset_compl.2 subset_union_right
  · rw [compl_union, inter_comm]
    exact hd.open_subset_closure_inter (DomainFiniteness.isClosed_betaSet H).isOpen_compl

/-- **Admissibility by an isotopy.**  The β-circles are carried by an isotopy of the surface,
fixed on a closed disc at the puncture, to circles which, with the chart shrunk to that disc,
give an admissible diagram. -/
theorem exists_isotopy_isAdmissible :
    ∃ (b : Fin H.genus → Circle → H.Surface) (e : unitInterval → H.Surface ≃ₜ H.Surface)
      (hb : (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j) ∧
          Disjoint (range (b j)) (H.endChart.symm '' ball 0 (1 / 2))) ∧
        Pairwise fun j j' => Disjoint (range (b j)) (range (b j')))
      (ht : (∀ i j s t, H.alpha i s = b j t →
          ((starRingEnd ℂ) (velocity (H.alpha i) s) * velocity (b j) t).im ≠ 0) ∧
        ∀ i j s t, H.arc i s = b j t →
          ((starRingEnd ℂ) (velocity (H.arc i) s) * velocity (b j) t).im ≠ 0)
      (hc : IsConnected ({H.puncture} ∪ ⋃ j, range (b j))ᶜ),
      (Continuous fun p : unitInterval × H.Surface => e p.1 p.2) ∧ (∀ x, e 0 x = x) ∧
      (∀ t, ∀ x ∈ H.endChart.symm '' closedBall (0 : ℂ) (1 / 2), e t x = x) ∧
      (∀ j, e 1 '' range (H.beta j) = range (b j)) ∧
      (H.withBeta ⟨one_half_pos, half_le_self zero_le_one⟩ b hb ht hc).IsAdmissible := by
  classical
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  have : LocallyPathConnectedSpace H.Surface := ChartedSpace.locallyPathConnectedSpace ℂ H.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  set r : ℝ := 1 / 2 with hrdef
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨one_half_pos, half_le_self zero_le_one⟩
  have hr1 : r < 1 := one_half_lt_one
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  set D : Set H.Surface := H.endChart.symm '' closedBall (0 : ℂ) r with hD
  have hDc : IsClosed D := H.isClosed_image_closedBall hr1
  have hball : closedBall (0 : ℂ) r ⊆ H.endChart.target := htgt ▸ closedBall_subset_ball hr1
  have hDs : D ⊆ H.endChart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact H.endChart.map_target (hball hz)
  have hDβ : Disjoint D H.betaSet := disjoint_left.2 fun x hx hxb => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxb
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj (hDs hx)
  have hpD : H.puncture ∈ D :=
    ⟨0, mem_closedBall_self hr.1.le, by rw [← hp0, H.endChart.left_inv hp]⟩
  set w : H.Surface := H.endChart.symm (r : ℂ)
  have hrmem : (r : ℂ) ∈ closedBall (0 : ℂ) r := by
    simp [Complex.norm_real, abs_of_pos hr.1]
  have hwD : w ∈ D := mem_image_of_mem _ hrmem
  have hwA : w ∉ H.alphaSet :=
    (DomainFiniteness.baseRay_subset H ⟨r, ⟨hr.1, hr1⟩, rfl⟩).2
  have hAc := DomainFiniteness.isClosed_alphaSet H
  have hwb : w ∉ H.betaSet := disjoint_left.1 hDβ hwD
  have hwD' : w ∈ closure Dᶜ := by
    have hin : Ioo r 1 ⊆ (fun u : ℝ => H.endChart.symm (u : ℂ)) ⁻¹' Dᶜ := by
      rintro u hu ⟨z, hz, he⟩
      have hut : (u : ℂ) ∈ H.endChart.target := by
        rw [htgt, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hr.1.trans hu.1)]
        exact hu.2
      have h1 : z = (u : ℂ) := H.endChart.symm.injOn (hball hz) hut he
      rw [h1, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hr.1.trans hu.1)] at hz
      exact absurd hz (not_le.2 hu.1)
    refine closure_mono (image_subset_iff.2 hin) (ContinuousWithinAt.mem_closure_image
      (x := r) ?_ ?_)
    · exact (ContinuousAt.comp (g := H.endChart.symm) (H.endChart.continuousAt_symm (hball hrmem))
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    · rw [closure_Ioo hr1.ne]
      exact left_mem_Icc.2 hr1.le
  -- the fingers
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles (fun j => (H.circle_spec.1 j).1)
    H.circle_spec.2.2.1
  have hFu : F.union = H.betaSet := by simp only [Isotopy.CutFamily.union, betaSet, hF]
  have hFo : IsOpen F.unionᶜ := F.isClosed_union.isOpen_compl
  have hjoin : ∀ x, x ∉ F.union → JoinedIn F.unionᶜ w x := fun x hx =>
    (hFo.isConnected_iff_isPathConnected.1
      ⟨⟨w, hFu ▸ hwb⟩, hFu ▸ H.isPreconnected_compl_betaSet⟩).joinedIn w (hFu ▸ hwb) x hx
  have hT : IsPreconnected (connectedComponentIn F.unionᶜ w \ D) := by
    have hφ : D = (fun z : ℂ => H.endChart.symm ((r : ℂ) * z)) '' closedBall 0 1 := by
      show _ = (H.endChart.symm ∘ fun z : ℂ => (r : ℂ) * z) '' closedBall 0 1
      rw [hD, image_comp]
      congr 1
      rw [show (fun z : ℂ => (r : ℂ) * z) = fun z => (r : ℂ) • z from rfl, image_smul,
        _root_.smul_closedBall _ _ zero_le_one, smul_zero, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
    have hmaps : MapsTo (fun z : ℂ => (r : ℂ) * z) (closedBall 0 1) (closedBall 0 r) := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact mul_le_of_le_one_right hr.1.le hz
    have hsub : D ⊆ connectedComponentIn F.unionᶜ w :=
      ((convex_closedBall (0 : ℂ) r).isPreconnected.image _
        (H.endChart.symm.continuousOn.mono hball)).subset_connectedComponentIn hwD
        fun x hx => hFu ▸ disjoint_left.1 hDβ hx
    rw [hφ] at hsub ⊢
    refine Manifold.isPreconnected_sdiff_image_closedBall hFo.connectedComponentIn
      isPreconnected_connectedComponentIn ?_ ?_ hsub
    · exact H.endChart.symm.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        fun z hz => hball (hmaps hz)
    · intro z hz z' hz' h
      exact mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.1.ne')
        (H.endChart.symm.injOn (hball (hmaps hz)) (hball (hmaps hz')) h)
  obtain ⟨L, -, A, Q, hQf, hQD, hQF, hfing⟩ := Isotopy.exists_fingers_of_isClosed
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) F hDc
    (b := {w}) (singleton_subset_iff.2 hwD) (singleton_subset_iff.2 hwD')
    (hFu ▸ hDβ) (fun x hx => (mem_singleton_iff.1 hx) ▸ hT)
    (fun x hx => ⟨w, rfl, hjoin x hx⟩) (U := fun _ => H.alphaSetᶜ)
    fun x hx => ⟨hAc.isOpen_compl, (mem_singleton_iff.1 hx) ▸ hwA⟩
  set b₁ : Fin H.genus → Circle → H.Surface := fun j => A.map 1 ∘ H.beta j with hb₁
  set F₁ := F.comap (A.back 1) with hF₁
  have hF₁c : ∀ j, F₁.curve j = range (b₁ j) := fun j => by
    ext x
    show A.back 1 x ∈ F.curve j ↔ _
    rw [hF]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by show A.map 1 (H.beta j u) = x; rw [hu, A.map_back_one]⟩,
      fun ⟨u, hu⟩ => ⟨u, by rw [← hu]; exact (A.back_one_map _).symm⟩⟩
  have hK : ∀ j, Disjoint (range (b₁ j)) (D ∪ Q) := fun j => by
    refine disjoint_union_right.2 ⟨disjoint_left.2 ?_, (hQF.mono_right
      ((hF₁c j).symm.subset.trans (subset_iUnion F₁.curve j))).symm⟩
    rintro _ ⟨u, rfl⟩ hu
    refine disjoint_left.1 hDβ ?_ (mem_iUnion.2 ⟨j, u, rfl⟩)
    have h := (A.map 1).injective (A.map_eq_self 1 _ (Or.inl hu)).symm
    rwa [h]
  -- the translation
  choose c hc hcarc using fun i => H.exists_arcSubstitute i
    (H.endChart.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hball))
    (show H.puncture ∈ H.endChart.symm '' ball 0 r from
      ⟨0, mem_ball_self hr.1, by rw [← hp0, H.endChart.left_inv hp]⟩)
  obtain ⟨b, e, hemb, hdis, hbK, -, htr, he, he0, heK, he1⟩ :=
    MOV.exists_transverse_translate (fun j => (H.circle_spec.1 j).1.diffeomorph_comp (A.map 1))
      (fun i j hij => by
        simp only [range_comp]
        exact disjoint_image_of_injective (A.map 1).injective (H.circle_spec.2.2.1 hij))
      (hDc.union hQf.isClosed) hK (b := Sum.elim H.alpha c)
      (by rintro (i | i); exacts [(H.circle_spec.2.1 i).1.contMDiff, hc i])
  let e' : unitInterval → H.Surface ≃ₜ H.Surface := fun t =>
    (A.map (t : ℝ)).toHomeomorph.trans (e t)
  have hbD : ∀ j, Disjoint (range (b j)) D := fun j => (hbK j).mono_right subset_union_left
  have hswap : ∀ x y : ℂ, (conj x * y).im = -(conj y * x).im := fun x y => by
    simp [Complex.mul_im]
    ring
  have ht : (∀ i j s t, H.alpha i s = b j t →
        ((starRingEnd ℂ) (velocity (H.alpha i) s) * velocity (b j) t).im ≠ 0) ∧
      ∀ i j s t, H.arc i s = b j t →
        ((starRingEnd ℂ) (velocity (H.arc i) s) * velocity (b j) t).im ≠ 0 := by
    refine ⟨fun i j s t h => ?_, fun i j s t h => ?_⟩
    · rw [hswap]
      exact neg_ne_zero.2 (htr j (.inl i) t s h.symm)
    · obtain ⟨hcs, hcv⟩ := hcarc i s fun hs =>
        disjoint_left.1 (hbD j) ⟨t, h.symm⟩ (image_mono ball_subset_closedBall hs)
      rw [hswap, ← hcv]
      exact neg_ne_zero.2 (htr j (.inr i) t s (h.symm.trans hcs.symm))
  have hfix : ∀ t, ∀ x ∈ D, e' t x = x := fun t x hx => by
    show e t (A.map (t : ℝ) x) = x
    rw [A.map_eq_self _ x (Or.inl hx), heK t x (Or.inl hx)]
  have hrange : ∀ j, e' 1 '' range (H.beta j) = range (b j) := fun j => by
    rw [← he1 j]
    simp only [range_comp, ← image_comp]
    refine image_congr fun x _ => ?_
    show e 1 (A.map ((1 : unitInterval) : ℝ) x) = e 1 (A.map 1 x)
    rw [Set.Icc.coe_one]
  have hconn : IsConnected ({H.puncture} ∪ ⋃ j, range (b j))ᶜ := by
    have hu : ({H.puncture} ∪ ⋃ j, range (b j)) =
        e' 1 '' ({H.puncture} ∪ ⋃ j, range (H.beta j)) := by
      rw [image_union, image_singleton, hfix 1 _ hpD, image_iUnion]
      simp only [hrange]
    rw [hu, ← image_compl_eq (e' 1).bijective]
    exact H.connected.2.image _ (e' 1).continuous.continuousOn
  refine ⟨b, e', ⟨fun j => ⟨hemb j, (hbD j).mono_right (image_mono ball_subset_closedBall)⟩,
    hdis⟩, ht, hconn, ?_, fun x => ?_, hfix, hrange, ?_⟩
  · exact he.comp (continuous_fst.prodMk (A.contMDiff_map.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  · show e 0 (A.map ((0 : unitInterval) : ℝ) x) = x
    rw [Set.Icc.coe_zero, A.map_zero, he0]
  -- admissibility
  have hinv : Continuous fun p : unitInterval × H.Surface => (e p.1).symm p.2 := by
    let Φ : unitInterval × H.Surface ≃ₜ unitInterval × H.Surface :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.prodCongrRight fun t => (e t).toEquiv)
        (continuous_fst.prodMk he)
    exact continuous_snd.comp Φ.symm.continuous
  set F₂ := F₁.comap (e 1).symm with hF₂
  have hF₂c : ∀ j, F₂.curve j = range (b j) := fun j => by
    show (e 1).symm ⁻¹' F₁.curve j = _
    rw [hF₁c, ← (e 1).image_eq_preimage_symm, he1]
  have hF₂u : F₂.union = ⋃ j, range (b j) := by simp only [Isotopy.CutFamily.union, hF₂c]
  have hfixK : ∀ x ∈ D ∪ Q, x ∉ F₂.union := fun x hx h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hF₂u ▸ h)
    exact disjoint_left.1 (hbK j) hj hx
  set H' := H.withBeta hr b ⟨fun j => ⟨hemb j, (hbD j).mono_right
    (image_mono ball_subset_closedBall)⟩, hdis⟩ ht hconn
  intro φ hφ hpos
  -- the basepoint lies on the region of the direction of the basepoint
  have hφw : φ w = 0 := by
    set S : Set H.Surface := (fun u : ℝ => H.endChart.symm (u : ℂ)) '' Ioc 0 r
    have hsub : ∀ u ∈ Ioc (0 : ℝ) r, (u : ℂ) ∈ closedBall (0 : ℂ) r := fun u hu => by
      simpa [Complex.norm_real, abs_of_pos hu.1] using hu.2
    have hS : IsPreconnected S := isPreconnected_Ioc.image _
      (H.endChart.symm.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun u hu => hball (hsub u hu))
    have hoff : S ⊆ univ \ (H.alphaSet ∪ ⋃ j, range (b j)) := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      rintro (h | h)
      · exact (DomainFiniteness.baseRay_subset H ⟨u, ⟨hu.1, hu.2.trans_lt hr1⟩, rfl⟩).2 h
      · exact hfixK _ (Or.inl (mem_image_of_mem _ (hsub u hu))) (hF₂u ▸ h)
    have hy : H.endChart.symm ((r / 2 : ℝ) : ℂ) ∈ H'.baseRay :=
      ⟨1 / 2, by norm_num, by
        show (H.shrunkChart hr.1.ne').symm _ = _
        rw [shrunkChart_symm_apply]
        push_cast
        ring_nf⟩
    rw [← hφ.2.1 _ hy]
    exact (hφ.1 w (hoff ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩) _ (hS.subset_connectedComponentIn
      ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩ hoff ⟨r / 2, ⟨half_pos hr.1, half_le_self hr.1.le⟩, rfl⟩)).symm
  have hB : H'.betaSet = F₂.union := hF₂u.symm
  have hA : H'.alphaSet = H.alphaSet := rfl
  rw [IsPeriodicDomain, hA, hB] at hφ
  rw [hA, hB] at hpos ⊢
  intro x hx
  refine Isotopy.periodicDomain_eq_zero_of_crossing hAc
    (hfixK w (Or.inl hwD)) (fun p hp => ?_) (fun i s hs => ?_) (fun y hy => ?_) hφ hφw hpos hx
  · have := H'.exists_isCrossingChart (p := p) (by rwa [hA, hB])
    rwa [hA, hB] at this
  · obtain ⟨w', hw', y, hy, -, γ, hγ, h1, h2⟩ := hfing i s hs
    obtain rfl : w' = w := hw'
    have hkeep : ∀ j, Isotopy.crossing (F₂.isCut j) γ = Isotopy.crossing (F₁.isCut j) γ := fun j =>
      Isotopy.crossing_comp_eq_self (e := fun t => (e t).symm) hinv
        (fun z => (Homeomorph.symm_apply_eq _).2 (he0 z).symm) (F₁.isCut j)
        (fun t => (Homeomorph.symm_apply_eq _).2 (heK t _ (Or.inl hwD)).symm)
        (fun t => (Homeomorph.symm_apply_eq _).2 (heK t _ (Or.inr hy)).symm) γ
    exact ⟨y, hfixK y (Or.inr hy), γ, hγ, (hkeep i).trans h1, fun j hj => (hkeep j).trans (h2 j hj)⟩
  · exact (hAc.isOpen_compl.isConnected_iff_isPathConnected.1 H.connected.1).joinedIn w hwA y hy

end BorderedFloer.AnalyticBorderedDiagram

end
