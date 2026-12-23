/-
A half disc under an arc of a tangle gives a disc between a band and the wall.
-/
import Canon.Bridge.Proofs.Skein.Marked.EdgePush
import Canon.Bridge.Proofs.Skein.Marked.Subband
import Canon.Lemmas.Skein.HalfDiscLift
import Canon.Lemmas.Skein.HalfDiscSide
import Canon.Lemmas.Skein.InjectiveNearLine
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ParallelArc
import Canon.Skein.MarkedSkein

/-!
# From parallel arcs of tangles to parallel arcs of links

An arc of a stated tangle is parallel to the boundary when a half disc of the surface lies under
it and under nothing else.  The ends of the tangle are moved onto the dual points by one
diffeomorphism of the thickened surface which keeps heights; it carries the lift of the half disc
to a disc between the moved arc and the wall.  A thin band along the moved arc on the side away
from the half disc, with the arc as one of its edges, then has an arc parallel to the boundary.

## Main results

* `Skein.MarkedBridge.exists_thin_hasBoundaryParallelArc`: the disc for thin bands along moved
  curves.
* `Skein.MarkedBridge.exists_curves_hasBoundaryParallelArc`: every link of the other part of the library with
  an arc parallel to the boundary is isotopic to the tangle of framed curves which are the axis of
  a link with an arc parallel to the boundary.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

section Thin

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A continuous map of the rectangle which sends the middle line off a closed set sends every
thin enough rectangle about it off the set. -/
theorem exists_pos_forall_notMem {g : ℝ × ℝ → F} (hg : ContinuousOn g bandRect) {K : Set F}
    (hK : IsClosed K) (h : ∀ t ∈ Icc (0 : ℝ) 1, g (t, 0) ∉ K) :
    ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, |s| < ρ → g (t, s) ∉ K := by
  have key : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, (t, s) ∈ bandRect → g (t, s) ∉ K := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h1 : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℝ), q ∈ bandRect → g q ∉ K :=
      eventually_nhdsWithin_iff.1
        ((hg _ ⟨ht, by norm_num⟩).eventually (hK.isOpen_compl.mem_nhds (h t ht)))
    exact (continuous_swap.tendsto ((0 : ℝ), t)).eventually h1
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 key
  exact ⟨ρ, hρ, fun t ht s hs hsr => hρ' (by simpa [Real.dist_eq] using hsr) t ht ⟨ht, hs⟩⟩

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {B : Set F} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A point of the thickened surface lies on the boundary when its shadow does. -/
theorem mem_boundary_thickening_iff {z : F × ℝ} :
    z ∈ thickeningModel.boundary (F × ℝ) ↔ (𝓡∂ 2).IsBoundaryPoint z.1 :=
  TangleStack.mem_boundary_prod_real_iff

variable [CompactSpace F]

/-- Good bands along curves which come, by a motion of every level, from curves with a half disc
under one vertically framed arc and under nothing else, contain thin bands with an arc parallel
to the boundary. -/
theorem exists_thin_hasBoundaryParallelArc {Ψ : ℝ → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (hΨ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × F => Ψ p.1 p.2)
    (h : IsGoodParam B c a) (hT : IsAxis B c a loop arc)
    (h0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, coreLevel B (a j) t = 0) (j : Fin m)
    {f : closedBall (0 : ℂ) 1 → F} (hf : Topology.IsEmbedding f)
    (hlow : f '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ (𝓡∂ 2).boundary F)
    (hup : (fun t => (Ψ (arc j t).proj.2).symm (arc j t).proj.1) '' Icc 0 1 =
      f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im})
    (hinj : InjOn (fun t => (Ψ (arc j t).proj.2).symm (arc j t).proj.1) (Icc 0 1))
    (hvert : ∀ t ∈ Icc (0 : ℝ) 1, ∃ C > (0 : ℝ),
      tangentMap thickeningModel thickeningModel (layerMap (fun u => (Ψ u).symm) id) (arc j t) =
        ⟨((Ψ (arc j t).proj.2).symm (arc j t).proj.1, (arc j t).proj.2), ((0 : EuclideanSpace ℝ
          (Fin 2)), C)⟩)
    (harcs : ∀ i, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1,
      (Ψ (arc i t).proj.2).symm (arc i t).proj.1 ∉ range f)
    (hloops : ∀ i t, (Ψ (loop i t).proj.2).symm (loop i t).proj.1 ∉ range f) :
    ∃ (r : ℝ) (e : Fin m → ℝ), 0 < r ∧ r ≤ 1 / 2 ∧ (∀ i, |e i| ≤ 1) ∧
      ∀ L : MarkedLink (𝓡∂ 2) B, L.1 = bandSystemSet (thinBand r c) (thinArc r e a) →
        L.HasBoundaryParallelArc := by
  classical
  have hΨs := contMDiff_symm_family Ψ hΨ
  set back : F × ℝ → F × ℝ := layerMap (fun u => (Ψ u).symm) id
  have hback : ContMDiff thickeningModel thickeningModel ∞ back :=
    contMDiff_layerMap hΨs contDiff_id
  obtain ⟨⟨hbs, hlev, huniq, hunt⟩, hgood⟩ := id h
  obtain ⟨hbf, hs, hd, -, hbd, -⟩ := hbs
  obtain ⟨hmc, hl, -, hp, hn⟩ := id hT
  have hmid : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc i t).proj = a i (t, 0) := fun i t ht => by
    rw [hp i t ht, h0 i t ht]
  -- the rectangle of the arc, moved back
  set φ : ℝ × ℝ → F := fun p => (back (a j p)).1
  have hφs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ φ bandRect :=
    contMDiff_fst.comp_contMDiffOn (hback.comp_contMDiffOn (hs j))
  have hφmid : ∀ t ∈ Icc (0 : ℝ) 1, φ (t, 0) = (Ψ (arc j t).proj.2).symm (arc j t).proj.1 :=
    fun t ht => by rw [hmid j t ht]; rfl
  have hφd : ∀ t ∈ Icc (0 : ℝ) 1,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) φ bandRect (t, 0)) := by
    intro t ht
    have hmem : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht, by norm_num⟩
    obtain ⟨C, hC, hv⟩ := hvert t ht
    have hind := (hn j).2.1 t ht
    rw [h0 j t ht] at hind
    set D : Vec3 →L[ℝ] Vec3 := mfderiv thickeningModel thickeningModel back (a j (t, 0))
    have hDi : Injective D := injective_mfderiv_layerMap hΨs contDiff_id _
    have hDw : D (arc j t).vector = (0, C) := by
      have := congrArg FramedPoint.vector hv
      show mfderiv thickeningModel thickeningModel back (a j (t, 0)) (arc j t).vector = _
      rw [← hmid j t ht]
      exact this
    have hmap := hind.map' D.toLinearMap (LinearMap.ker_eq_bot.2 hDi)
    have e : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) φ bandRect (t, 0) =
        ((mfderiv thickeningModel (𝓡∂ 2) Prod.fst (back (a j (t, 0)))).comp D).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) bandRect (t, 0)) := by
      have e1 : mfderiv thickeningModel (𝓡∂ 2) (Prod.fst ∘ back) (a j (t, 0)) =
          (mfderiv thickeningModel (𝓡∂ 2) Prod.fst (back (a j (t, 0)))).comp D :=
        mfderiv_comp (a j (t, 0)) mdifferentiableAt_fst (hback.mdifferentiableAt (by simp))
      refine (mfderiv_comp_mfderivWithin (g := Prod.fst ∘ back) (t, 0)
        ((contMDiff_fst.comp hback).mdifferentiableAt (by simp))
        ((hs j).mdifferentiableOn (by simp) _ hmem)
        (TangleStack.uniqueMDiffOn_bandRect _ hmem)).trans ?_
      rw [e1]
      rfl
    rw [e, mfderiv_fst]
    refine (injective_iff_map_eq_zero _).2 fun v hv0 => ?_
    obtain ⟨x, y⟩ := v
    have hsplit : mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) bandRect (t, 0) (x, y) =
        x • bandVel (a j) (t, 0) + y • bandAcross (a j) (t, 0) := by
      have hxy : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
      conv_lhs => rw [hxy]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ x _) (map_smul _ y _))
    have hz : (D (x • bandVel (a j) (t, 0) + y • bandAcross (a j) (t, 0))).1 = 0 := by
      rw [← hsplit]
      exact hv0
    set z := D (x • bandVel (a j) (t, 0) + y • bandAcross (a j) (t, 0))
    have hzw : z = (z.2 / C) • D (arc j t).vector := by
      rw [hDw]
      exact Prod.ext (by simp [hz]) (by simp [hC.ne'])
    have h3 := Fintype.linearIndependent_iff.1 hmap ![x, y, -(z.2 / C)] (by
      simp only [Fin.sum_univ_three, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        ContinuousLinearMap.coe_coe]
      rw [← map_smul, ← map_smul, ← map_add, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
      exact hzw)
    have hx := h3 0
    have hy := h3 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
    rw [hx, hy]
    rfl
  obtain ⟨δ, hδ, hδ1, hδi⟩ := exists_pos_injOn_thinRect (hφs.of_le (by simp))
    (fun s hs t ht e => hinj hs ht (((hφmid s hs).symm.trans e).trans (hφmid t ht))) hφd
  have hmapsδ : MapsTo (fun p : ℝ × ℝ => (p.1, δ * p.2)) (Icc 0 1 ×ˢ Icc (-1) 1)
      (Icc 0 1 ×ˢ Icc (-δ) δ) := fun p hp =>
    ⟨hp.1, by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩
  have hδrect : Icc (0 : ℝ) 1 ×ˢ Icc (-δ) δ ⊆ bandRect :=
    prod_mono_right (Icc_subset_Icc (neg_le_neg hδ1) hδ1)
  have hbdry : ∀ p ∈ bandRect, (𝓡∂ 2).IsBoundaryPoint (φ p) ↔ p.1 = 0 ∨ p.1 = 1 := fun p hp =>
    (isBoundaryPoint_diffeomorph _ _).trans (mem_boundary_thickening_iff.symm.trans (hbd j p hp))
  obtain ⟨σ, hσ, hside⟩ := HalfDiscSide.exists_side_notMem hf
    (φ := fun p => φ (p.1, δ * p.2))
    (hφs.continuousOn.comp (by fun_prop) fun p hp => hδrect (hmapsδ hp))
    (fun p hp q hq e => Prod.ext (congrArg Prod.fst (hδi (hmapsδ hp) (hmapsδ hq) e) :)
      (mul_left_cancel₀ hδ.ne' (congrArg Prod.snd (hδi (hmapsδ hp) (hmapsδ hq) e) :)))
    (fun p hp => by
      have hp' := hδrect (hmapsδ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
      refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
      rcases (hbdry _ hp').1 hb with e | e
      · exact hp.1.1.ne' e
      · exact hp.1.2.ne e)
    (fun t ht s hs => (hbdry _ (hδrect (hmapsδ ⟨by rcases ht with rfl | rfl <;> simp, hs⟩))).2 ht)
    hlow (by
      refine Eq.trans (image_congr fun t ht => ?_) hup
      rw [mul_zero]
      exact hφmid t ht)
  -- the other components stay off the half disc near their middle lines
  have hK : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hA : ∀ i, ∃ ρ > 0, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, |s| < ρ →
      (back (a i (t, s))).1 ∉ range f := fun i => by
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun hne => absurd hij hne⟩
    obtain ⟨ρ, hρ, hρ'⟩ := exists_pos_forall_notMem
      (g := fun p => (back (a i p)).1)
      (continuous_fst.comp_continuousOn (hback.continuous.comp_continuousOn (hs i).continuousOn))
      hK fun t ht => by
        show (back (a i (t, 0))).1 ∉ range f
        rw [← hmid i t ht]
        exact harcs i hij t ht
    exact ⟨ρ, hρ, fun _ => hρ'⟩
  have hL : ∀ i, ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, |s| < ρ →
      (back (c i (t, s))).1 ∉ range f := fun i =>
    exists_pos_forall_notMem (g := fun p => (back (c i p)).1)
      (continuous_fst.comp_continuousOn
        (hback.continuous.comp_continuousOn (hbf.1 i).continuous.continuousOn))
      hK fun t _ => by
        show (back (c i (t, 0))).1 ∉ range f
        rw [← hl i t]
        exact hloops i t
  choose ρA hρA hA' using hA
  choose ρL hρL hL' using hL
  obtain ⟨ρ, hρ, hρA', hρL'⟩ : ∃ ρ > 0, (∀ i, ρ ≤ ρA i) ∧ ∀ i, ρ ≤ ρL i := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ ≤ ρA i := eventually_all.2 fun i =>
      nhdsWithin_le_nhds (ge_mem_nhds (hρA i))
    have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ ≤ ρL i := eventually_all.2 fun i =>
      nhdsWithin_le_nhds (ge_mem_nhds (hρL i))
    obtain ⟨ρ, ⟨ha, hb⟩, hρ⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ, ha, hb⟩
  set r := min (δ / 3) (min (ρ / 2) (1 / 2))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hrδ : r ≤ δ / 3 := min_le_left _ _
  have hrρ : r ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr2 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set e : Fin m → ℝ := fun i => if i = j then σ else 0 with he
  have he1 : ∀ i, |e i| ≤ 1 := fun i => by by_cases hij : i = j <;> simp [he, hij, hσ]
  refine ⟨r, e, hr, hr2, he1, fun L hLset => ?_⟩
  -- the disc
  set γ : ℝ → F × ℝ := fun t => back (a j (t, 0))
  have hγf : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = (Ψ (arc j t).proj.2).symm (arc j t).proj.1 :=
    hφmid
  obtain ⟨g, hgc, hgi, hg0, hgf, hgb⟩ := HalfDiscLift.exists_square hf (γ := γ)
    (hback.continuous.comp_continuousOn ((hs j).continuousOn.comp (by fun_prop)
      fun t ht => ⟨ht, by norm_num⟩))
    (fun s hs t ht e' => hinj hs ht (((hγf s hs).symm.trans e').trans (hγf t ht)))
    ((image_congr hγf).trans hup)
  have hgood' := isGoodParam_thin h (fun i b => by
    rw [← hmid i _ (by cases b <;> simp [endTime])]
    exact hmc.end_mem i b) hr hr2 he1
  have hfwd : ∀ z : F × ℝ, layerMap Ψ id (back z) = z := fun z =>
    Prod.ext ((Ψ z.2).apply_symm_apply z.1) rfl
  have hbwd : ∀ z : F × ℝ, back (layerMap Ψ id z) = z := fun z =>
    Prod.ext ((Ψ z.2).symm_apply_apply z.1) rfl
  have hcore : r * e j + r * -σ = 0 := by simp [he]
  refine ⟨n, m, thinBand r c, thinArc r e a, hgood'.1, hLset, j, -σ, layerMap Ψ id ∘ g,
    by rw [abs_neg, hσ], (contMDiff_layerMap hΨ contDiff_id).continuous.comp_continuousOn hgc,
    injective_layerMap.comp_injOn hgi, fun t ht => ?_, fun p hp hp' => ?_, ?_⟩
  · show layerMap Ψ id (g (t, 0)) = a j (t, r * e j + r * -σ)
    rw [hg0 t ht, hcore]
    exact hfwd _
  · refine mem_boundary_thickening_iff.2 ((isBoundaryPoint_diffeomorph (Ψ (g p).2) (g p).1).2 ?_)
    exact hlow (hgb p hp hp')
  rw [hLset]
  apply Subset.antisymm
  · rintro z ⟨⟨p, hp, rfl⟩, hz⟩
    have hzf : (back (layerMap Ψ id (g p))).1 ∈ range f := by
      rw [hbwd]
      exact (hgf p hp).1
    change layerMap Ψ id (g p) ∈ _ at hz
    show layerMap Ψ id (g p) ∈ _
    rcases hz with ⟨i, t, s, hs', heq⟩ | hz
    · refine absurd hzf ?_
      rw [← heq, thinBand_apply]
      have hper : c i (t, r * s) = c i (Int.fract t, r * s) := by
        conv_lhs => rw [show t = Int.fract t + (⌊t⌋ : ℝ) from (Int.fract_add_floor t).symm]
        exact apply_add_int_of_periodic (hbf.2.1 i) _ _ _
      rw [hper]
      have hrs : |r * s| ≤ r := by
        rw [abs_mul, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le hs'
      exact hL' i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ _
        (abs_le.1 (hrs.trans (by linarith))) (by linarith [hρL' i])
    · obtain ⟨i, ⟨t, s⟩, hts, heq⟩ := mem_iUnion.1 hz
      have hlvl : r * e i + r * s ∈ Icc (-1 : ℝ) 1 := mem_Icc_thin hr hr2 (he1 i) hts.2
      by_cases hij : i = j
      · subst hij
        refine ⟨(t, s), ⟨hts.1, mem_singleton_iff.2 (by_contra fun hne => ?_)⟩, heq⟩
        have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
        have hσs : -1 < σ * s := by
          refine lt_of_le_of_ne ?_ fun h1 => hne ?_
          · nlinarith [abs_mul σ s, abs_le.2 hts.2, neg_abs_le (σ * s), hσ]
          · linear_combination -s * hσ2 + σ * h1.symm
        have hσs1 : σ * s ≤ 1 := (le_abs_self _).trans (by
          rw [abs_mul, hσ, one_mul]; exact abs_le.2 hts.2)
        set u := r * (1 + σ * s) / δ with hu
        have hu0 : 0 < u := div_pos (mul_pos hr (by linarith)) hδ
        have hu1 : u < 1 := by
          rw [hu, div_lt_one hδ]
          nlinarith
        have hδu : δ * (σ * u) = r * σ + r * s := by
          rw [hu, mul_left_comm, mul_div_cancel₀ _ hδ.ne']
          linear_combination r * s * hσ2
        refine hside t hts.1 u ⟨hu0, hu1⟩ ?_
        show (back (a i (t, δ * (σ * u)))).1 ∈ range f
        rw [hδu]
        rw [← heq] at hzf
        simpa [thinArc_apply, he] using hzf
      · refine absurd hzf ?_
        rw [← heq, thinArc_apply]
        have hsr : |r * e i + r * s| ≤ r := by
          simp only [he, hij, if_false, mul_zero, zero_add, abs_mul, abs_of_pos hr]
          exact mul_le_of_le_one_right hr.le (abs_le.2 hts.2)
        exact hA' i hij t hts.1 _ hlvl (by linarith [hρA' i])
  · rintro _ ⟨⟨t, s⟩, ⟨ht, rfl : s = -σ⟩, rfl⟩
    refine ⟨⟨(t, 0), ⟨ht, le_rfl, zero_le_one⟩, ?_⟩, .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _
      ⟨ht, abs_le.1 (by rw [abs_neg, hσ])⟩⟩)⟩
    show layerMap Ψ id (g (t, 0)) = a j (t, r * e j + r * -σ)
    rw [hg0 t ht, hcore]
    exact hfwd _

end Thin

/-- A link of the other part of the library with an arc parallel to the boundary is isotopic to the tangle of
framed curves along which every system of good bands with the curves as middle lines contains a
link with an arc parallel to the boundary and with the same axis. -/
theorem exists_curves_hasBoundaryParallelArc {S : Canon.MarkedSurface} {X : Set S.carrier}
    (hX : IsDual S X) {α : Canon.Skein.StatedTangle S.punctured}
    (hα : S.IsLink α) (hpar : S.HasBoundaryParallelArc α) :
    ∃ T : MarkedCurves S.carrier X, (T.toTangle hX).IsIsotopic α ∧
      ∀ (c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ) (a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ),
        IsGoodParam X c a → IsAxis X c a T.loop T.arc →
        (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, coreLevel X (a j) t = 0) →
        ∃ (c' : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ)
          (a' : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ),
          IsGoodParam X c' a' ∧ IsAxis X c' a' T.loop T.arc ∧
          ∀ L : MarkedLink (𝓡∂ 2) X, L.1 = bandSystemSet c' a' → L.HasBoundaryParallelArc := by
  obtain ⟨β, j, f, hαβ, hβ, -, hj⟩ := hpar.exists_isParallelArc hα
  obtain ⟨loop, arc, hb, Ψ, hiso, hend, hΨ, hloop, harc⟩ := exists_layered_endsOver hX β hβ
  set γ : Canon.Skein.StatedTangle S.punctured := ⟨⟨_, _, loop, arc, hb⟩, β.state⟩
  refine ⟨curvesOf hX γ hend, ?_, fun c a hg hT h0 => ?_⟩
  · exact .trans _ _ _ (.rel _ _ (isotopyStep_toTangle_curvesOf hX γ hend hβ.1))
      (.symm _ _ (hαβ.trans _ _ _ hiso))
  set Θ : ℝ → S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier := fun u => Ψ (Real.sigmoid u) with hΘdef
  have hΘ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × S.carrier => Θ p.1 p.2 :=
    hΨ.comp (((contDiff_sigmoid.of_le le_top).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  -- lowering turns the motion of a level into the motion of the lowered level
  have key : ∀ (q : FramedPoint S.punctured), q.height ∈ Ioo (0 : ℝ) 1 →
      ∀ q' : FramedPoint S.punctured,
        inclPoint q' = tangentMap thickeningModel thickeningModel (layerMap Ψ id) (inclPoint q) →
        tangentMap thickeningModel thickeningModel (layerMap (fun u => (Θ u).symm) id)
          (raisePoint (inclPoint q')) = raisePoint (inclPoint q) := by
    intro q hq q' hq'
    have hG : MDifferentiable thickeningModel thickeningModel (layerMap Ψ id) :=
      (contMDiff_layerMap hΨ contDiff_id).mdifferentiable (by simp)
    have hG' : MDifferentiable thickeningModel thickeningModel (layerMap Θ id) :=
      (contMDiff_layerMap hΘ contDiff_id).mdifferentiable (by simp)
    have hB : MDifferentiable thickeningModel thickeningModel
        (layerMap (fun u => (Θ u).symm) id) :=
      (contMDiff_layerMap (contMDiff_symm_family Θ hΘ) contDiff_id).mdifferentiable (by simp)
    have hsq : MDifferentiable thickeningModel thickeningModel
        (squashMap : S.carrier × ℝ → S.carrier × ℝ) := contMDiff_squashMap.mdifferentiable (by simp)
    have hh : (q'.proj.2 : ℝ) = q.proj.2 := by
      have := congrArg (fun z : FramedPoint S.carrier => z.proj.2) hq'
      exact this
    have e1 : raisePoint (inclPoint q') =
        tangentMap thickeningModel thickeningModel (layerMap Θ id) (raisePoint (inclPoint q)) := by
      refine injective_squashPoint ?_
      rw [squashPoint_raisePoint_inclPoint (show q'.height ∈ Ioo (0 : ℝ) 1 by
        rw [FramedPoint.height, hh]; exact hq), hq']
      have e2 := congrFun (tangentMap_comp hsq hG') (raisePoint (inclPoint q))
      have e3 := congrFun (tangentMap_comp hG hsq) (raisePoint (inclPoint q))
      rw [show squashMap ∘ layerMap Θ id = layerMap Ψ id ∘ squashMap from rfl] at e2
      rw [comp_apply, tangentMap_squashMap, squashPoint_raisePoint_inclPoint hq] at e3
      rw [← tangentMap_squashMap]
      exact e3.symm.trans e2
    rw [e1, ← comp_apply (f := tangentMap thickeningModel thickeningModel
      (layerMap (fun u => (Θ u).symm) id)), ← tangentMap_comp hB hG',
      show layerMap (fun u => (Θ u).symm) id ∘ layerMap Θ id = id from
        funext fun z => Prod.ext ((Θ z.2).symm_apply_apply z.1) rfl, tangentMap_id]
    rfl
  have hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      tangentMap thickeningModel thickeningModel (layerMap (fun u => (Θ u).symm) id)
        ((curvesOf hX γ hend).arc i t) = raisePoint (inclPoint (β.arc i t)) := fun i t ht =>
    key _ (β.isTangleBand.arc_height i t ht) _ (harc i t)
  have hA1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (Θ ((curvesOf hX γ hend).arc i t).proj.2).symm
      ((curvesOf hX γ hend).arc i t).proj.1 = ((β.arc i t).proj.1 : S.carrier) := fun i t ht =>
    congrArg (fun z : FramedPoint S.carrier => z.proj.1) (hA i t ht)
  have hL1 : ∀ i t, (Θ ((curvesOf hX γ hend).loop i t).proj.2).symm
      ((curvesOf hX γ hend).loop i t).proj.1 = ((β.loop i t).proj.1 : S.carrier) := fun i t =>
    congrArg (fun z : FramedPoint S.carrier => z.proj.1)
      (key _ (β.isTangleBand.loop_height i t) _ (hloop i t))
  obtain ⟨r, e, hr, hr2, he, hdisc⟩ := exists_thin_hasBoundaryParallelArc hΘ hg hT h0 j
    hj.isEmbedding hj.lower ((image_congr (hA1 j)).trans hj.upper)
    (fun s hs t ht e => hj.injOn hs ht (by simpa only [hA1 j s hs, hA1 j t ht] using e))
    (fun t ht => by
      obtain ⟨C, hC, hv⟩ := hj.vertical t ht
      refine ⟨C / squashSpeed (Real.log ((β.arc j t).proj.2 / (1 - (β.arc j t).proj.2))),
        div_pos hC (squashSpeed_pos _), (hA j t ht).trans ?_⟩
      refine framedPoint_ext ?_ ?_
      · exact (congrArg Bundle.TotalSpace.proj (hA j t ht)).symm
      · show ((((β.arc j t).vector).1, (β.arc j t).vector.2 / _) : Vec3) = _
        rw [hv]
        rfl)
    (fun i hij t ht hmem => by
      rw [hA1 i t ht] at hmem
      obtain ⟨u, hu, eu⟩ := hj.only (β.arc i t).proj
        ⟨_, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩), rfl⟩ hmem
      exact hij (β.isTangleBand.injective j i u hu t ht eu).1.symm)
    fun i t hmem => by
      rw [hL1 i t] at hmem
      obtain ⟨u, hu, eu⟩ := hj.only (β.loop i t).proj
        ⟨_, .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩), rfl⟩ hmem
      exact β.isTangleBand.disjoint i j t u hu eu.symm
  refine ⟨_, _, isGoodParam_thin hg (fun i b => ?_) hr hr2 he, isAxis_thin hg hT h0 hr hr2 he,
    hdisc⟩
  have hp := hT.2.2.2.1 i (endTime b) (endTime_mem_Icc b)
  rw [h0 i _ (endTime_mem_Icc b)] at hp
  rw [← hp]
  exact hT.1.end_mem i b

end Skein.MarkedBridge
