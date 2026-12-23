/-
Holomorphic strips in a symmetric product whose middle line stays near a crossing.
-/
import Canon.Lemmas.FloerAnalysis.CPT.AvoidDivisor
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.CompactJoining
import Canon.Lemmas.FloerAnalysis.NICE.ModelLocalisation
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Complex.Hadamard

/-!
# Strips whose middle stays near a crossing

The edges of a holomorphic strip in the symmetric product of a compact Riemann surface lie on the
tori of two families of circles, and the strip tends at both ends to a common point `x` of the tori.
If its middle line stays near `x` and if no tuple contains a basepoint, then the strip is constant:
a connected set off the points of the edges, which contains a point that is in no tuple, contains
only such points. This is used for a connected set off one of the families with the basepoint, for
each half of the strip, and then for the components of the complement of both families.

## Main results

* `FloerAnalysis.forall_notMem_points_of_isPreconnected`: connected sets off the edges.
* `FloerAnalysis.exists_nhds_forall_eq`: strips whose middle stays near a crossing.
-/

open Complex Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open FloerAnalysis.StripPath (bottomPoint stripPoint topPoint)
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {f : ℝ × ℝ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g}

/-- A holomorphic map of the strip with one limit at both ends is a holomorphic disc. -/
theorem exists_isHolomorphicDisk_of_strip (hf : ContinuousOn f (Icc 0 1 ×ˢ univ))
    (hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) (fun ζ : ℂ => f (ζ.re, ζ.im)) (verticalStrip 0 1))
    (hl : Tendsto f (𝓟 (Icc 0 1 ×ˢ univ) ⊓ comap (fun p => |p.2|) atTop) (𝓝 x)) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) StandardDisk.smulI u ∧ u bottomPoint = x ∧
        u topPoint = x ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u z = f z := by
  have hR : ∀ U ∈ 𝓝 x, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, R ≤ |z.2| → f z ∈ U := fun U hU => by
    obtain ⟨R, -, hR⟩ := ((atTop_basis.comap _).principal_inf _).eventually_iff.1 (hl hU)
    exact ⟨R, fun z hz h => hR ⟨hz, h⟩⟩
  obtain ⟨u, hub, hut, hu⟩ := exists_disc_of_strip hf
    (fun U hU => by
      obtain ⟨R, hR⟩ := hR U hU
      exact ⟨-R, fun z hz => hR z ⟨hz.1, mem_univ _⟩ (by
        have := mem_Iic.1 hz.2
        linarith [neg_le_abs z.2])⟩)
    (fun U hU => by
      obtain ⟨R, hR⟩ := hR U hU
      exact ⟨R, fun z hz => hR z ⟨hz.1, mem_univ _⟩ (le_trans (mem_Ici.1 hz.2) (le_abs_self _))⟩)
  have hS : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  have hF : ∀ w ∈ ball (0 : ℂ) 1,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) (diskExtension u) w := fun w hw => by
    have hmem : ∀ z ∈ ball (0 : ℂ) 1, stripInv z ∈ verticalStrip 0 1 := fun z hz =>
      ⟨re_stripInv_pos (mem_ball_zero_iff.1 hz), re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩
    refine MDifferentiableAt.congr_of_eventuallyEq
      (((hd _ (hmem w hw)).mdifferentiableAt (hS.mem_nhds (hmem w hw))).comp w
        (differentiableOn_stripInv.differentiableAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt) ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    have h := hu ((stripInv z).re, (stripInv z).im) ⟨Ioo_subset_Icc_self (hmem z hz), mem_univ _⟩
    rwa [stripForm, re_add_im, stripMap_stripInv (mem_ball_zero_iff.1 hz)] at h
  refine ⟨u, StandardDisk.isHolomorphicDisk_of_differentiableAt fun z hz => ?_, hub, hut, hu⟩
  filter_upwards [isOpen_ball.mem_nhds hz, (hF z hz).continuousAt.eventually_mem
    ((chartAt (Fin g → ℂ) (diskExtension u z)).open_source.mem_nhds (mem_chart_source _ _))]
    with w hw hwc
  exact mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas _ _) hwc).comp w (hF w hw))

/-- **Connected sets off the edges** of a holomorphic strip, which contain a point that is in none
of its tuples, contain only such points. -/
theorem forall_notMem_points_of_isPreconnected [CompactSpace S]
    (hf : ContinuousOn f (Icc 0 1 ×ˢ univ))
    (hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) (fun ζ : ℂ => f (ζ.re, ζ.im)) (verticalStrip 0 1))
    (hl : Tendsto f (𝓟 (Icc 0 1 ×ˢ univ) ⊓ comap (fun p => |p.2|) atTop) (𝓝 x)) {C : Set S}
    (hC : IsPreconnected C) (h0 : ∀ t, ∀ q ∈ points (f (0, t)), q ∉ C)
    (h1 : ∀ t, ∀ q ∈ points (f (1, t)), q ∉ C) (hx : ∀ q ∈ points x, q ∉ C) {z : S} (hz : z ∈ C)
    (hzf : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, z ∉ points (f p)) :
    ∀ q ∈ C, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, q ∉ points (f p) := by
  obtain ⟨u, hu, hub, hut, huf⟩ := exists_isHolomorphicDisk_of_strip hf hd hl
  have hpt (p : ℝ × unitInterval) : u (stripPoint p) = f (p.2, p.1) := by
    rw [← huf (p.2, p.1) ⟨p.2.2, mem_univ _⟩, ← StripPath.stripArc_eq_stripForm]
    rfl
  let U : Set S := {q | ∀ r : Fin g → S, (∃ k, r k = q) → SymmetricProductSpace.mk r ∈ (range u)ᶜ}
  have hUo : IsOpen U :=
    isOpen_setOf_divisor_subset (isCompact_range u.continuous).isClosed.isOpen_compl
  have hU (q : S) : q ∈ U ↔ ∀ w, q ∉ points (u w) := by
    refine ⟨fun h w hw => ?_, fun h r hr => ?_⟩
    · obtain ⟨r, hr⟩ := mk_surjective (u w)
      exact h r (mem_points_mk.1 (hr ▸ hw)) ⟨w, hr.symm⟩
    · rintro ⟨w, hw⟩
      exact h w (hw ▸ mem_points_mk.2 hr)
  have hin : ∀ q ∈ C, ∀ w, q ∈ points (u w) → (w : ℂ) ∈ ball (0 : ℂ) 1 := fun q hq w hw => by
    obtain rfl | rfl | ⟨p, rfl⟩ := StripPath.eq_or_mem_range w
    · exact absurd hq (hx q (hub ▸ hw))
    · exact absurd hq (hx q (hut ▸ hw))
    · rw [hpt] at hw
      refine StripDisc.stripMap_mem_ball ?_
      rw [StripPath.re_stripPair]
      refine ⟨p.2.2.1.lt_of_ne fun h => ?_, p.2.2.2.lt_of_ne fun h => ?_⟩
      · exact h0 p.1 q (by rwa [← h] at hw) hq
      · exact h1 p.1 q (by rwa [h] at hw) hq
  have hCU : C ⊆ U := by
    refine hC.subset_of_closure_inter_subset hUo ⟨z, hz, (hU z).2 fun w hw => ?_⟩ ?_
    · obtain rfl | rfl | ⟨p, rfl⟩ := StripPath.eq_or_mem_range w
      · exact hx z (hub ▸ hw) hz
      · exact hx z (hut ▸ hw) hz
      · exact hzf (p.2, p.1) ⟨p.2.2, mem_univ _⟩ (hpt p ▸ hw)
    · rintro q ⟨hqU, hqC⟩
      refine (hU q).2 fun w hw => hx q ?_ hqC
      have hUa : U ⊆ NICE.avoidedPoints u := fun r hr w hw h => by
        rw [StripDisc.diskExtension_apply (ball_subset_closedBall hw)] at h
        exact (hU r).1 hr _ h
      have h2 := NICE.mem_points_of_mem_closure hu (hin q hqC w hw)
        (by rwa [StripDisc.diskExtension_apply w.2]) (closure_mono hUa hqU) _ topPoint.2
      rwa [StripDisc.diskExtension_apply topPoint.2, hut] at h2
  intro q hq p hp h
  refine (hU q).1 (hCU hq) (stripPoint (p.2, ⟨p.1, hp.1⟩)) ?_
  rwa [hpt]

/-- A holomorphic strip is constant if the points in none of its tuples are dense. -/
theorem forall_eq_of_dense (hf : ContinuousOn f (Icc 0 1 ×ˢ univ))
    (hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) (fun ζ : ℂ => f (ζ.re, ζ.im)) (verticalStrip 0 1))
    (hl : Tendsto f (𝓟 (Icc 0 1 ×ˢ univ) ⊓ comap (fun p => |p.2|) atTop) (𝓝 x)) {C : Set S}
    (hC : Dense C) (hfC : ∀ q ∈ C, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, q ∉ points (f p))
    (hx : (points x).Nodup) : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, f p = x := by
  obtain ⟨u, hu, -, hut, huf⟩ := exists_isHolomorphicDisk_of_strip hf hd hl
  have hCa : C ⊆ NICE.avoidedPoints u := fun q hq w hw h => by
    have h1 : ((stripInv w).re, (stripInv w).im) ∈ Icc (0 : ℝ) 1 ×ˢ univ :=
      ⟨⟨(re_stripInv_pos (mem_ball_zero_iff.1 hw)).le,
        (re_stripInv_lt_one (mem_ball_zero_iff.1 hw)).le⟩, mem_univ _⟩
    refine hfC q hq _ h1 ?_
    rwa [← huf _ h1, stripForm, re_add_im, stripMap_stripInv (mem_ball_zero_iff.1 hw)]
  have h1 {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {q : S} (hq : q ∈ points (diskExtension u w)) :=
    NICE.mem_points_of_mem_closure hu hw hq ((hC.mono hCa).closure_eq ▸ mem_univ q)
  have h2 : ∀ q ∈ points x, q ∈ points (diskExtension u 0) := by
    classical
    have h3 := closure_minimal (s := diskExtension u '' ball (0 : ℂ) 1)
      (t := {s | ∀ q ∈ points s, q ∈ (points (diskExtension u 0)).toFinset}) ?_
      (NICE.isClosed_setOf_forall_mem (Finset.finite_toSet _).isClosed)
      (((MultiplicityUnique.continuousOn_diskExtension u _ topPoint.2).mono
        ball_subset_closedBall).mem_closure_image (by
          rw [closure_ball _ one_ne_zero]
          exact topPoint.2))
    · rw [StripDisc.diskExtension_apply topPoint.2, hut] at h3
      exact fun q hq => Multiset.mem_toFinset.1 (h3 q hq)
    · rintro _ ⟨w, hw, rfl⟩ q hq
      exact Multiset.mem_toFinset.2 (h1 hw hq 0 (by simp))
  intro p hp
  refine (SymmetricProductSpace.ext (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hx).2
    fun q hq => ?_) (by simp [card_points]))).symm
  rw [← huf p hp, stripForm]
  exact h1 (mem_ball_self one_pos) (h2 q hq) _
    (StripDisc.stripMap_mem_closedBall (by simpa using hp.1))

/-- **Connected sets off the edges** of a part of width one half of a holomorphic strip. -/
theorem forall_notMem_points_of_isPreconnected_half [CompactSpace S]
    (hf : ContinuousOn f (Icc 0 1 ×ˢ univ))
    (hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) (fun ζ : ℂ => f (ζ.re, ζ.im)) (verticalStrip 0 1))
    (hl : Tendsto f (𝓟 (Icc 0 1 ×ˢ univ) ⊓ comap (fun p => |p.2|) atTop) (𝓝 x)) {e : ℝ}
    (he : e ∈ Icc (0 : ℝ) 1) {C : Set S} (hC : IsPreconnected C)
    (h0 : ∀ t, ∀ q ∈ points (f (e / 2, t)), q ∉ C)
    (h1 : ∀ t, ∀ q ∈ points (f ((e + 1) / 2, t)), q ∉ C) (hx : ∀ q ∈ points x, q ∉ C) {z : S}
    (hz : z ∈ C) (hzf : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, z ∉ points (f p)) :
    ∀ q ∈ C, ∀ p ∈ Icc (e / 2) ((e + 1) / 2) ×ˢ univ, q ∉ points (f p) := by
  have hmap {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ univ) :
      ((e + p.1) / 2, p.2 / 2) ∈ Icc (0 : ℝ) 1 ×ˢ univ :=
    ⟨⟨by linarith [he.1, hp.1.1], by linarith [he.2, hp.1.2]⟩, mem_univ _⟩
  have key := forall_notMem_points_of_isPreconnected (f := fun p => f ((e + p.1) / 2, p.2 / 2))
    (x := x) (hf.comp (by fun_prop) fun p hp => hmap hp) ?_ (hl.comp (tendsto_inf.2 ⟨?_, ?_⟩)) hC
    (fun t => by simpa using h0 (t / 2)) (fun t => h1 (t / 2)) hx hz fun p hp => hzf _ (hmap hp)
  · intro q hq p hp
    have := key q hq (2 * p.1 - e, 2 * p.2)
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    simpa using this
  · have h2 : (fun ζ : ℂ => f ((e + ζ.re) / 2, ζ.im / 2)) =
        (fun ζ : ℂ => f (ζ.re, ζ.im)) ∘ fun ζ : ℂ => (e + ζ) / 2 := funext fun ζ => by simp
    have h4 : Differentiable ℂ fun ζ : ℂ => (e + ζ) / 2 := by fun_prop
    rw [h2]
    refine hd.comp h4.mdifferentiable.mdifferentiableOn fun ζ hζ => ?_
    have h3 : 0 < ζ.re ∧ ζ.re < 1 := hζ
    change ((e + ζ) / 2).re ∈ Ioo (0 : ℝ) 1
    simp only [div_ofNat_re, add_re, ofReal_re]
    exact ⟨by linarith [he.1], by linarith [he.2]⟩
  · exact (tendsto_principal_principal.2 fun p hp => hmap hp).mono_left inf_le_left
  · refine tendsto_comap_iff.2 (((tendsto_comap.atTop_div_const two_pos).mono_left
      inf_le_right).congr fun p => ?_)
    simp [abs_div]

/-- **Strips whose middle stays near a crossing** and which do not contain the basepoint are
constant. -/
theorem exists_nhds_forall_eq [CompactSpace S] {a b : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hx : Crosses a b) (hca : IsConnected (circleSet a)ᶜ)
    (hcb : IsConnected (circleSet b)ᶜ) {z : S} (hza : z ∉ circleSet a) (hzb : z ∉ circleSet b)
    {x : SymmetricProductSpace S g}
    (hxt : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
    ∃ V ∈ 𝓝 x, ∀ f : ℝ × ℝ → SymmetricProductSpace S g, ContinuousOn f (Icc 0 1 ×ˢ univ) →
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) (fun ζ : ℂ => f (ζ.re, ζ.im)) (verticalStrip 0 1) →
      (∀ t, f (0, t) ∈ torus (fun j => range (b j)) ∧ f (1, t) ∈ torus fun j => range (a j)) →
      Tendsto f (𝓟 (Icc 0 1 ×ˢ univ) ⊓ comap (fun p => |p.2|) atTop) (𝓝 x) →
      (∀ t, f (1 / 2, t) ∈ V) → (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, z ∉ points (f p)) →
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, f p = x := by
  have hclosed {c : Fin g → Circle → S} (hc : IsCurveFamily c) : IsClosed (circleSet c) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed
  have hmem {c : Fin g → Circle → S} {s : SymmetricProductSpace S g}
      (hs : s ∈ torus fun j => range (c j)) : ∀ q ∈ points s, q ∈ circleSet c := by
    obtain ⟨p, hp, rfl⟩ := hs
    intro q hq
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
    exact mem_iUnion.2 ⟨k, hp k⟩
  obtain ⟨B, hB, -, hBo, hBm⟩ := Diag.exists_finite_meets_compl (C := circleSet a ∪ circleSet b)
    (Diag.exists_preconnected_cover ha hb hx) finite_empty (empty_disjoint _)
  rw [disjoint_union_right] at hBo
  obtain ⟨K, hK, hKp, hKa, hBK, hzK⟩ := Stab.exists_isCompact_isPreconnected
    (hclosed ha).isOpen_compl hca.isPreconnected hB.isCompact hBo.1.subset_compl_right hza
  obtain ⟨L, hL, hLp, hLb, hBL, hzL⟩ := Stab.exists_isCompact_isPreconnected
    (hclosed hb).isOpen_compl hcb.isPreconnected hB.isCompact hBo.2.subset_compl_right hzb
  refine ⟨{w | ∀ q ∈ points w, q ∈ (K ∪ L)ᶜ}, (isOpen_setOf_forall_mem
    (hK.union hL).isClosed.isOpen_compl).mem_nhds fun q hq => ?_,
      fun f hf hd hedge hl hmid hz => ?_⟩
  · exact fun h => h.elim (fun h => hKa h (hmem hxt.1 q hq)) fun h => hLb h (hmem hxt.2 q hq)
  have h1 := forall_notMem_points_of_isPreconnected_half hf hd hl (e := 0) (by simp) hLp
    (fun t q hq h => hLb h (hmem (hedge t).1 q (by simpa using hq)))
    (fun t q hq h => hmid t q (by simpa using hq) (Or.inr h))
    (fun q hq h => hLb h (hmem hxt.2 q hq)) hzL hz
  have h2 := forall_notMem_points_of_isPreconnected_half hf hd hl (e := 1) (by simp) hKp
    (fun t q hq h => hmid t q hq (Or.inl h))
    (fun t q hq h => hKa h (hmem (hedge t).2 q (by simpa [one_add_one_eq_two] using hq)))
    (fun q hq h => hKa h (hmem hxt.1 q hq)) hzK hz
  have h3 : ∀ q ∈ B, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, q ∉ points (f p) := fun q hq p hp => by
    obtain h | h := le_total p.1 (1 / 2)
    · exact h1 q (hBL hq) p ⟨⟨by linarith [hp.1.1], by linarith⟩, mem_univ _⟩
    · exact h2 q (hBK hq) p ⟨⟨h, by linarith [hp.1.2]⟩, mem_univ _⟩
  refine forall_eq_of_dense hf hd hl ((dense_compl_iUnion_range ha).inter_of_isOpen_left
    (dense_compl_iUnion_range hb) (hclosed ha).isOpen_compl) (fun q hq => ?_) ?_
  · have hq' : q ∉ circleSet a ∪ circleSet b := fun h => h.elim hq.1 hq.2
    obtain ⟨r, hr, hrq⟩ := hBm q hq'
    have hsub := connectedComponentIn_subset (circleSet a ∪ circleSet b)ᶜ q
    exact forall_notMem_points_of_isPreconnected hf hd hl isPreconnected_connectedComponentIn
      (fun t q hq h => hsub h (Or.inr (hmem (hedge t).1 q hq)))
      (fun t q hq h => hsub h (Or.inl (hmem (hedge t).2 q hq)))
      (fun q hq h => hsub h (Or.inl (hmem hxt.1 q hq))) hrq (h3 r hr) q
      (mem_connectedComponentIn hq')
  · obtain ⟨p, hp, rfl⟩ := hxt.1
    refine nodup_points_mk.2 fun i j hij => by_contra fun h => ?_
    exact disjoint_left.1 (ha.disjoint h) (hp i) (hij ▸ hp j)

end FloerAnalysis
